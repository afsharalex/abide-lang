"""Milestone gate for native build provenance and a standalone Abide executable."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib

import prepare_cvc5 as cvc5

ROOT = Path(__file__).resolve().parents[1]
Z3_VERSION = '5.4.1.0'
MAC_RUNTIME = {'/usr/lib/libc++.1.dylib', '/usr/lib/libSystem.B.dylib', '/usr/lib/libiconv.2.dylib',
               '/System/Library/Frameworks/CoreFoundation.framework/Versions/A/CoreFoundation'}
LINUX_RUNTIME = {'libc.so.6', 'libstdc++.so.6', 'libgcc_s.so.1', 'libm.so.6',
                 'libpthread.so.0', 'libdl.so.2', 'librt.so.1', 'libatomic.so.1'}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check_environment(env):
    for name in ('Z3_SRC_SOURCE_DIR', 'Z3_SYS_Z3_VERSION', 'Z3_SYS_Z3_HEADER',
                 'Z3_LIBRARY_PATH_OVERRIDE', 'DOCS_RS'):
        require(name not in env, f'Unset {name} for the pinned build')
    for name, subdir in [('CVC5_LIB_DIR', 'lib'), ('CVC5_INCLUDE_DIR', 'include')]:
        if name in env:
            require(Path(env[name]).resolve() == cvc5.DEFAULT_DESTINATION / subdir,
                    f'{name} must use the pinned installation')


def check_libraries(names, system, loader=None):
    require(names, 'missing dynamic dependency inventory')
    allowed = {'macOS': MAC_RUNTIME, 'Linux': LINUX_RUNTIME}[system]
    if system == "Linux" and loader:
        # glibc can list the verified ELF interpreter again in DT_NEEDED.
        allowed = allowed | {Path(loader).name}
    for name in names:
        require(name in allowed, f'unexpected dependency: {name}')


def inspect_binary(binary, platform):
    def read(*cmd):
        return subprocess.check_output([*cmd, binary], text=True, timeout=30, env={'LC_ALL': 'C'})

    system, arch = platform.split('-')
    if system == 'macOS':
        require(read('lipo', '-archs').strip() == arch, 'wrong Mach-O architecture')
        load = read('otool', '-l')
        require('LC_RPATH' not in load, 'unexpected Mach-O search path')
        minimum = re.search(r'\bminos\s+([\d.]+)', load)
        require(minimum, 'missing macOS deployment target')
        details = {'min_macos': minimum[1]}
        names = [line.strip().split(' (compatibility version')[0]
                 for line in read('otool', '-L').splitlines()[1:]]
    else:
        machine = 'AArch64' if arch == 'arm64' else 'Advanced Micro Devices X86-64'
        require(re.search(r'Machine:\s+' + machine, read('readelf', '-hW')), 'wrong ELF architecture')
        loader = '/lib/ld-linux-aarch64.so.1' if arch == 'arm64' else '/lib64/ld-linux-x86-64.so.2'
        require(f'[Requesting program interpreter: {loader}]' in read('readelf', '-lW'),
                'unexpected Linux program interpreter')
        dynamic = read('readelf', '-dW')
        require(not re.search(r'\((?:RPATH|RUNPATH)\)', dynamic), 'unexpected ELF search path')
        names = re.findall(r'\(NEEDED\).*?\[([^\]]+)\]', dynamic)
        versions = read('readelf', '-VW')
        details = {'loader': loader,
                   'runtime_versions': sorted(set(re.findall(r'\b(?:GLIBCXX|GLIBC|CXXABI)_[\d.]+', versions)))}
        require(details['runtime_versions'], 'missing Linux runtime version information')
    check_libraries(names, system, details.get('loader'))
    return dict(details, dependencies=names)


def check_build(messages, binary):
    """Use this Cargo invocation's link directives, never an arbitrary cache glob."""
    builds = {}
    manifests = {}
    executable = None
    success = False
    for item in messages:
        if item['reason'] == 'build-finished':
            success = item['success']
        if item['reason'] == 'compiler-artifact':
            path = Path(item['manifest_path'])
            manifests[item['target']['name']] = path
            if item['target']['name'] == 'abide' and item['executable']:
                executable = Path(item['executable'])
        if item['reason'] == 'build-script-executed':
            name = item['package_id'].split('#')[-1].split('@')[0]
            builds[name] = item
    require(success and executable and executable.resolve() == binary.resolve(), 'missing or different CLI build')
    for crate, libraries in [('z3-sys', ['z3']), ('cvc5-sys', cvc5.LIBRARIES)]:
        for library in libraries:
            require(f'static={library}' in builds[crate]['linked_libs'], f'missing static {library}')
    require(builds['cvc5-sys']['linked_paths'] == [f'native={cvc5.DEFAULT_DESTINATION}/lib'],
            'wrong CVC5 link directory')
    paths = builds['z3-sys']['linked_paths']
    require(len(paths) == 1 and paths[0].startswith('native='), 'ambiguous Z3 library path')
    lib = Path(paths[0].removeprefix('native='))
    require(lib.parent == Path(builds['z3-sys']['out_dir']), 'Z3 outside the Cargo build directory')
    cache = (lib.parent / 'build/CMakeCache.txt').read_text()
    source = manifests['z3_src'].parent / 'z3'
    require(f'CMAKE_HOME_DIRECTORY:INTERNAL={source}\n' in cache, 'wrong Z3 source directory')
    require(re.search(r'^Z3_BUILD_LIBZ3_SHARED:\w+=false$', cache, re.M), 'expected static Z3 build')
    headers = cvc5.inventory(lib.parent / 'include')
    require({'z3.h', 'z3_version.h', 'z3_api.h'} <= headers.keys(), 'missing Z3 headers')
    lock = ROOT / 'Cargo.lock'
    packages = {p['name']: p for p in tomllib.loads(lock.read_text())['package']}
    inputs = {}
    for name in ('cvc5', 'cvc5-sys', 'z3', 'z3-sys', 'z3-src'):
        manifest = manifests[name.replace('-', '_')]
        package = tomllib.loads(manifest.read_text())['package']
        locked = packages[name]
        require((package['name'], package['version']) == (name, locked['version']), f'wrong {name} version')
        inputs[name] = {k: locked[k] for k in ('version', 'checksum') if k in locked}
        inputs[name]['license'] = package['license']
    return dict(packages=inputs, lock_sha256=cvc5.digest(lock),
                z3_archive_sha256=cvc5.digest(lib / 'libz3.a'),
                z3_headers=headers,
                z3_license_sha256=cvc5.digest(source / 'LICENSE.txt'),
                z3_patch_note_sha256=cvc5.digest(ROOT / 'vendor/z3-rs/ABIDE-PATCH.md'))


def standalone(binary):
    with tempfile.TemporaryDirectory(prefix='abide-standalone-') as directory:
        root = Path(directory)
        exe = root / 'abide'
        shutil.copy(binary, exe)
        env = {'HOME': directory, 'TMPDIR': directory, 'PATH': ''}
        versions = subprocess.check_output([exe, '--version'], cwd=root, env=env, text=True, timeout=15)
        require(versions.splitlines()[1:] == [f'Z3 {Z3_VERSION}', f'CVC5 {cvc5.VERSION}'],
                f'unexpected runtime versions: {versions}')
        model = root / 'standalone.ab'
        model.write_text("""module Standalone;
fn increment(x: int): int ensures result == x + 1 { x + 1 }
fn wrong(x: int): int requires x == 0 ensures result == x { x + 1 }
""")
        checks = {}
        for solver in ('z3', 'cvc5'):
            out = root / solver
            out.mkdir()
            result = subprocess.run([exe, 'verify', model, '--solver', solver, '--timeout', '15',
                                     '--report', 'json', out], cwd=root, env=env, capture_output=True,
                                    text=True, timeout=25)
            require(result.returncode == 1, f'{solver} expected contract failure: {result}')
            report = json.loads((out / 'standalone.report.json').read_text())
            rows = report['results']
            require(report['config']['solver'] == solver and not report['diagnostics'] and len(rows) == 2
                    and sorted((r['name'], r['kind']) for r in rows) ==
                    [('increment', 'fn_contract_proved'), ('wrong', 'fn_contract_failed')]
                    and next(r for r in rows if r['name'] == 'wrong')['counterexample'] == [['x', '0']],
                    f'{solver} unexpected standalone verification: {report}')
            checks[solver] = {r['name']: r['kind'] for r in rows}
        return dict(versions=versions.splitlines(), controls=checks)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--inputs', action='store_true')
    mode.add_argument('--binary', type=Path, help='Read Cargo JSON build messages on stdin')
    args = parser.parse_args()
    check_environment(os.environ)
    platform = cvc5.platform_name()
    inputs = cvc5.check_install(cvc5.DEFAULT_DESTINATION, platform)
    if args.inputs:
        print(f'Pinned CVC5 inputs verified for {platform}')
        return
    binary = args.binary.resolve()
    receipt = dict(platform=platform, rustc=subprocess.check_output(['rustc', '-vV'], text=True),
                   binary_sha256=cvc5.digest(binary), cvc5=inputs,
                   build=check_build(map(json.loads, sys.stdin), binary),
                   linkage=inspect_binary(binary, platform), standalone=standalone(binary))
    destination = binary.with_name('abide-native.json')
    destination.write_text(json.dumps(receipt, indent=2) + '\n')
    print(f'Standalone solver distribution passed: {destination}')


if __name__ == '__main__':
    try:
        main()
    except (KeyError, OSError, ValueError, subprocess.SubprocessError) as error:
        sys.exit(f'Native distribution check failed: {error}')

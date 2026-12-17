"""Native distribution controls, including platforms other than the test host."""
import unittest
from unittest.mock import patch
from pathlib import Path

import check_native


class DistributionTests(unittest.TestCase):
    def test_link_metadata_requires_all_static_archives(self):
        binary = Path('/build/abide')
        for name in ('z3', *check_native.cvc5.LIBRARIES):
            with self.subTest(name=name):
                records = [{'reason': 'compiler-artifact', 'executable': str(binary),
                            'manifest_path': 'Cargo.toml', 'target': {'name': 'abide'}}]
                for package, libraries in [('z3-sys', ['z3']), ('cvc5-sys', check_native.cvc5.LIBRARIES)]:
                    records.append(dict(reason='build-script-executed', package_id=f'#{package}@1',
                                        linked_libs=[('dylib=' if lib == name else 'static=') + lib
                                                     for lib in libraries]))
                records.append(dict(reason='build-finished', success=True))
                with self.assertRaisesRegex(ValueError, 'missing static ' + name):
                    check_native.check_build(records, binary)

    def test_system_runtimes_only(self):
        for system, allowed, denied in [
            ('macOS', ['/usr/lib/libc++.1.dylib', '/System/Library/Frameworks/CoreFoundation.framework/Versions/A/CoreFoundation'],
             ['/usr/lib/libz3.dylib', '/opt/homebrew/lib/libgmp.dylib', '@rpath/libcvc5.dylib', '/usr/local/lib/libfoo.dylib']),
            ('Linux', ['libstdc++.so.6', 'libgcc_s.so.1', 'libm.so.6', 'libc.so.6'],
             ['libcvc5.so.1', 'libz3.so', 'libgmp.so.10', '/tmp/libc.so.6']),
        ]:
            check_native.check_libraries(allowed, system)
            for name in denied:
                with self.subTest(name=name), self.assertRaisesRegex(ValueError, 'dependency'):
                    check_native.check_libraries([*allowed, name], system)

    def test_empty_loader_output_does_not_certify_linkage(self):
        with self.assertRaises(ValueError):
            check_native.check_libraries([], 'Linux')

    def test_ambient_solver_substitutions_are_rejected(self):
        check_native.check_environment({})
        for name in ['Z3_SRC_SOURCE_DIR', 'Z3_SYS_Z3_VERSION', 'CVC5_LIB_DIR', 'CVC5_INCLUDE_DIR', 'DOCS_RS']:
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, name):
                check_native.check_environment({name: '/opt/alternate'})

    def test_elf_needed_may_repeat_only_the_declared_platform_loader(self):
        for arch, machine, loader, other in [
            ('x86_64', 'Advanced Micro Devices X86-64', '/lib64/ld-linux-x86-64.so.2', 'ld-linux-aarch64.so.1'),
            ('arm64', 'AArch64', '/lib/ld-linux-aarch64.so.1', 'ld-linux-x86-64.so.2'),
        ]:
            outputs = [f'Machine: {machine}', f'[Requesting program interpreter: {loader}]',
                       f'(NEEDED) Shared library: [libc.so.6]\n(NEEDED) Shared library: [{Path(loader).name}]',
                       'Name: GLIBC_2.39']
            with self.subTest(arch=arch), patch('subprocess.check_output', side_effect=outputs):
                info = check_native.inspect_binary(Path('abide'), 'Linux-' + arch)
                self.assertEqual(info['dependencies'], ['libc.so.6', Path(loader).name])
            outputs[2] += f'\n(NEEDED) Shared library: [{other}]'
            with patch('subprocess.check_output', side_effect=outputs), self.assertRaisesRegex(ValueError, other):
                check_native.inspect_binary(Path('abide'), 'Linux-' + arch)

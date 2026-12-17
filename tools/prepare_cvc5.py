#!/usr/bin/env python3
"""Install checksum-pinned CVC5 1.4.2 static build inputs, without a source build.

Binary users do not need these files. Run once before Cargo when building Abide.
An existing installation is checked, never silently replaced.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import platform as host_platform
import stat
import subprocess
import tempfile
import zipfile

VERSION = '1.4.2'
ASSETS = {
    'macOS-arm64': '24397f7d022e755876ca836193d4c5f9c1d4326f0f6c01f7d7fc1ddd6bc5096c',
    'macOS-x86_64': 'f2bbbfe089c77c4a676dd05f262eee86b9718c32374c424138c416024ff42477',
    'Linux-x86_64': '7eb18f8c814c36a46c5a7d003983e9cfbc4b0a9828d6dd596239291bd4cc61d8',
    'Linux-arm64': '765ebee59d9e5efccb60a445fa66fbddfb07a8de9fe7a5b6d128e5c2aafec974',
}
# SHA-256 of the canonical file inventory extracted from each verified zip.
# A receipt restored from the same cache as the files is not a trust anchor.
INVENTORIES = {
    'macOS-arm64': 'abc5efaccce50fcb8291f9198274ed588bcb84a7cdd44a852cd3488763444b05',
    'macOS-x86_64': '2fc69a4866ce02c09f0e1d201493a19cf0ea7db279675119174adab88bf25c97',
    'Linux-x86_64': '3e87392e00c380982d77707a665c662ebde30d36238793072e40a8ca784ec809',
    'Linux-arm64': '3699f41a1bdf3e59e6177433299ce101fd560cfcdab3a3bcf2cc6f241075fde6',
}
LIBRARIES = ('cvc5', 'cadical', 'picpoly', 'picpolyxx', 'mpfr', 'gmp')
RECEIPT = 'abide-native-inputs.json'
DEFAULT_DESTINATION = Path(__file__).resolve().parents[1] / '.native/cvc5'


def digest(path):
    with path.open('rb') as source:
        return hashlib.file_digest(source, 'sha256').hexdigest()


def verify_digest(archive, expected):
    actual = digest(archive)
    if actual != expected:
        raise ValueError(f'SHA-256 mismatch for {archive}: expected {expected}, got {actual}')


def platform_name():
    system = {'Darwin': 'macOS', 'Linux': 'Linux'}.get(host_platform.system())
    machine = {'aarch64': 'arm64', 'arm64': 'arm64', 'x86_64': 'x86_64', 'AMD64': 'x86_64'}.get(host_platform.machine())
    name = f'{system}-{machine}'
    if name not in ASSETS:
        raise ValueError('No pinned CVC5 archive for this host; cross builds need an explicit --platform and matching toolchain')
    return name


def inventory(root):
    files = {}
    for path in sorted(root.rglob('*')):
        if path.is_symlink():
            raise ValueError(f'Unexpected symlink in native inputs: {path}')
        if path.is_file() and path != root / RECEIPT:
            files[path.relative_to(root).as_posix()] = digest(path)
    return files


def inventory_digest(files):
    encoded = json.dumps(files, sort_keys=True, separators=(',', ':')).encode()
    return hashlib.sha256(encoded).hexdigest()


def pinned_inventory(root, platform):
    files = inventory(root)
    if inventory_digest(files) != INVENTORIES[platform]:
        raise ValueError(f'Native inputs changed or differ from the pin: {root}')
    return files


def validate_layout(root):
    required = [root / 'lib' / f'lib{name}.a' for name in LIBRARIES]
    required += [root / 'include/cvc5/c/cvc5.h', root / 'COPYING']
    for path in required:
        if not path.is_file() or path.stat().st_size == 0:
            raise ValueError(f'Incomplete static CVC5 archive: missing {path.relative_to(root)}')


def check_install(destination, platform):
    receipt = json.loads((destination / RECEIPT).read_text())
    validate_layout(destination)
    if (receipt.get('version') != VERSION or receipt.get('platform') != platform
            or receipt.get('sha256') != ASSETS[platform]
            or receipt.get('files') != pinned_inventory(destination, platform)):
        raise ValueError(f'Existing native inputs changed or differ from the pin: {destination}')
    return receipt


def install_archive(archive, destination, platform):
    verify_digest(archive, ASSETS[platform])
    if destination.exists():
        check_install(destination, platform)
        return
    destination.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix='cvc5-', dir=destination.parent) as temporary:
        staging = Path(temporary)
        with zipfile.ZipFile(archive) as bundle:
            for member in bundle.infolist():
                path = PurePosixPath(member.filename)
                if (path.is_absolute() or '..' in path.parts or '\\' in member.filename
                        or stat.S_ISLNK(member.external_attr >> 16)):
                    raise ValueError(f'Unsafe archive entry: {member.filename}')
            bundle.extractall(staging)
        contents = staging / f'cvc5-{platform}-static'
        validate_layout(contents)
        receipt = dict(version=VERSION, platform=platform, sha256=ASSETS[platform],
                       files=pinned_inventory(contents, platform))
        (contents / RECEIPT).write_text(json.dumps(receipt, indent=2) + '\n')
        # Destination did not exist; keep unrelated/stale inputs intact on error.
        if destination.exists():
            raise ValueError(f'Native destination appeared during installation: {destination}')
        os.rename(contents, destination)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', type=Path, help='Offline copy of the exact upstream release zip')
    parser.add_argument('--destination', type=Path, default=DEFAULT_DESTINATION)
    parser.add_argument('--platform', choices=ASSETS)
    args = parser.parse_args()
    selected = args.platform or platform_name()
    try:
        if args.archive:
            install_archive(args.archive, args.destination, selected)
        elif args.destination.exists():
            check_install(args.destination, selected)
        else:
            asset = f'cvc5-{selected}-static.zip'
            url = f'https://github.com/cvc5/cvc5/releases/download/cvc5-{VERSION}/{asset}'
            with tempfile.TemporaryDirectory(prefix='abide-native-') as directory:
                archive = Path(directory) / asset
                subprocess.run(['curl', '--fail', '--location', '--retry', '2', '--max-time', '300',
                                '--proto', '=https', '--proto-redir', '=https', '--output', str(archive), url], check=True)
                install_archive(archive, args.destination, selected)
        print(f'CVC5 {VERSION} static inputs verified: {args.destination}')
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError, zipfile.BadZipFile) as error:
        parser.exit(1, f'{error}\n')


if __name__ == '__main__':
    main()

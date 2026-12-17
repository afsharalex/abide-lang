"""Pinned native inputs must fail closed before replacing any existing install."""
from pathlib import Path
import hashlib
import json
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch
import zipfile
import prepare_cvc5

SCRIPT = Path(__file__).with_name('prepare_cvc5.py')


def forged_install(root):
    platform = 'Linux-x86_64'
    files = ['include/cvc5/c/cvc5.h', 'COPYING']
    files.extend(f'lib/lib{name}.a' for name in prepare_cvc5.LIBRARIES)
    for name in files:
        (root / name).parent.mkdir(parents=True, exist_ok=True)
        (root / name).write_bytes(b'substituted native input')
    receipt = dict(version=prepare_cvc5.VERSION, platform=platform,
                   sha256=prepare_cvc5.ASSETS[platform], files=prepare_cvc5.inventory(root))
    (root / prepare_cvc5.RECEIPT).write_text(json.dumps(receipt))
    return platform


class NativeArchiveAcceptanceTests(unittest.TestCase):
    def test_rewritten_cache_receipt_cannot_bless_replaced_inputs(self):
        with tempfile.TemporaryDirectory() as directory:
            platform = forged_install(Path(directory))
            result = subprocess.run([
                sys.executable, str(SCRIPT), '--destination', directory, '--platform', platform,
            ], capture_output=True, text=True, timeout=10)
            self.assertNotEqual(result.returncode, 0, result.stdout)
            self.assertIn('pin', result.stderr)
            self.assertEqual((Path(directory) / 'lib/libcvc5.a').read_bytes(), b'substituted native input')

    def test_untrusted_archive_cannot_install_or_replace_native_inputs(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            archive = root / 'tampered.zip'
            with zipfile.ZipFile(archive, 'w') as bundle:
                bundle.writestr('lib/libcvc5.a', b'not the pinned release')
            destination = root / 'install'
            destination.mkdir()
            (destination / 'keep').write_text('existing build inputs')
            result = subprocess.run([
                sys.executable, str(SCRIPT), '--archive', str(archive),
                '--destination', str(destination), '--platform', 'macOS-arm64',
            ], capture_output=True, text=True, timeout=10)
            self.assertNotEqual(result.returncode, 0, 'untrusted native archive was accepted')
            self.assertEqual(list(destination.iterdir()), [destination / 'keep'])
            self.assertIn('SHA-256', result.stderr)


class NativeArchiveUnitTests(unittest.TestCase):
    def test_cache_pin_is_independent_of_local_receipt(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            platform = forged_install(root)
            with self.assertRaisesRegex(ValueError, "pin"):
                prepare_cvc5.check_install(root, platform)

    def test_digest_mismatch_is_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            archive = Path(directory) / 'archive'
            archive.write_bytes(b'tampered')
            with self.assertRaisesRegex(ValueError, 'SHA-256'):
                prepare_cvc5.verify_digest(archive, '0' * 64)


    def test_valid_archive_installs_and_changed_library_is_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            archive = root / 'fixture.zip'
            prefix = 'cvc5-macOS-arm64-static/'
            with zipfile.ZipFile(archive, 'w') as bundle:
                for name in prepare_cvc5.LIBRARIES:
                    bundle.writestr(prefix + f'lib/lib{name}.a', b'fixture static library')
                bundle.writestr(prefix + 'include/cvc5/c/cvc5.h', b'fixture header')
                bundle.writestr(prefix + 'COPYING', b'fixture license')
            destination = root / 'install'
            # This is a local fixture, not a substitution for upstream validation.
            with zipfile.ZipFile(archive) as bundle:
                files = {name.removeprefix(prefix): hashlib.sha256(bundle.read(name)).hexdigest()
                         for name in bundle.namelist()}
            with patch.dict(prepare_cvc5.ASSETS, {'macOS-arm64': prepare_cvc5.digest(archive)}), \
                 patch.dict(prepare_cvc5.INVENTORIES, {'macOS-arm64': prepare_cvc5.inventory_digest(files)}):
                prepare_cvc5.install_archive(archive, destination, 'macOS-arm64')
                prepare_cvc5.check_install(destination, 'macOS-arm64')
                prepare_cvc5.install_archive(archive, destination, 'macOS-arm64')
                library = destination / 'lib/libcvc5.a'
                alias = destination / 'lib/alias.a'
                alias.symlink_to(library)
                with self.assertRaisesRegex(ValueError, 'symlink'):
                    prepare_cvc5.check_install(destination, 'macOS-arm64')
                alias.unlink()
                library.write_bytes(b'changed')
                with self.assertRaisesRegex(ValueError, 'changed'):
                    prepare_cvc5.install_archive(archive, destination, 'macOS-arm64')
                self.assertEqual(library.read_bytes(), b'changed')

    def test_archive_cannot_escape_staging(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            archive = root / 'fixture.zip'
            with zipfile.ZipFile(archive, 'w') as bundle:
                bundle.writestr('../escape', b'bad')
            with patch.dict(prepare_cvc5.ASSETS, {'macOS-arm64': prepare_cvc5.digest(archive)}):
                with self.assertRaisesRegex(ValueError, 'Unsafe'):
                    prepare_cvc5.install_archive(archive, root / 'install', 'macOS-arm64')
            self.assertFalse((root / 'escape').exists())
            self.assertFalse((root / 'install').exists())


if __name__ == '__main__':
    unittest.main()

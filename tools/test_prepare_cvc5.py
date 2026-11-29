"""Pinned native inputs must fail closed before replacing any existing install."""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch
import zipfile
import prepare_cvc5

SCRIPT = Path(__file__).with_name('prepare_cvc5.py')


class NativeArchiveAcceptanceTests(unittest.TestCase):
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
            with patch.dict(prepare_cvc5.ASSETS, {'macOS-arm64': prepare_cvc5.digest(archive)}):
                prepare_cvc5.install_archive(archive, destination, 'macOS-arm64')
                prepare_cvc5.check_install(destination, 'macOS-arm64')
                prepare_cvc5.install_archive(archive, destination, 'macOS-arm64')
                library = destination / 'lib/libcvc5.a'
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

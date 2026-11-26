"""Exercise the workspace's Cargo configuration on fresh macOS debug builds.

The isolated, dependency-free fixture avoids cleaning a contributor's cache.
Cargo runs from the workspace root so its .cargo/config.toml applies.
"""

import os
from pathlib import Path
import platform
import re
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]


@unittest.skipUnless(platform.system() == "Darwin", "macOS debug artifact contract")
class MacOSDebugArtifacts(unittest.TestCase):
    def test_rebuilds_preserve_tests_and_debugging_without_loose_objects(self):
        with tempfile.TemporaryDirectory(prefix="abide-debug-artifacts-") as tmp:
            fixture = Path(tmp)
            (fixture / "src").mkdir()
            (fixture / "Cargo.toml").write_text(
                '[package]\nname = "debug_artifact_probe"\nversion = "0.0.0"\n'
                'edition = "2021"\n[workspace]\n'
            )
            env = dict(os.environ, CARGO_TARGET_DIR=str(fixture / "target"),
                       RUSTC_WRAPPER="")
            for value in (1, 2, 3):
                (fixture / "src/lib.rs").write_text(
                    f'pub fn checked_value() -> u32 {{ {value} }}\n'
                    '#[test] fn retains_assertions() { '
                    f'assert_eq!(checked_value(), {value}); }}\n'
                )
                run = subprocess.run(
                    ["cargo", "test", "--workspace", "--offline", "--lib",
                     "--manifest-path", str(fixture / "Cargo.toml")],
                    cwd=ROOT, env=env, capture_output=True, text=True, timeout=180,
                )
                self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
                self.assertIn("1 passed; 0 failed", run.stdout)

            deps = fixture / "target/debug/deps"
            objects = list(deps.glob("*.rcgu.o"))
            self.assertEqual(len(objects), 0,
                             f"rebuilds left {len(objects)} loose debug objects in deps")
            bundles = list(deps.glob("*.dSYM"))
            self.assertTrue(bundles, "retain debug information in a dSYM bundle")
            for bundle in bundles:
                binary = bundle.with_suffix("")
                uuids = []
                for artifact in (binary, bundle):
                    output = subprocess.check_output(
                        ["dwarfdump", "--uuid", str(artifact)], text=True, timeout=30)
                    uuids.append(re.findall(r"UUID: ([A-Fa-f0-9-]+)", output))
                self.assertTrue(uuids[0])
                self.assertEqual(uuids[0], uuids[1])
                debug = subprocess.check_output(
                    ["dwarfdump", "--debug-info", str(bundle)], text=True, timeout=30)
                self.assertIn("checked_value", debug)


if __name__ == "__main__":
    unittest.main()

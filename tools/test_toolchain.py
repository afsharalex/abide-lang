"""Check the contributor toolchain contract with Python 3.11+ and rustup."""

import json
from pathlib import Path
import subprocess
import tomllib
import unittest


ROOT = Path(__file__).resolve().parents[1]


class ToolchainAcceptance(unittest.TestCase):
    def test_active_compiler_and_all_packages_use_the_supported_version(self):
        def run(*args):
            return subprocess.check_output(args, cwd=ROOT, text=True, timeout=30)

        version = run("rustc", "--version").split()[1]
        active = run("rustup", "show", "active-toolchain").split()[0]
        self.assertTrue(active.startswith(version + "-"),
                        f"expected an exact compiler pin, got {active}")
        metadata = json.loads(run("cargo", "metadata", "--no-deps", "--locked",
                                  "--offline", "--format-version", "1"))
        members = set(metadata["workspace_members"])
        for package in metadata["packages"]:
            if package["id"] in members:
                with self.subTest(package=package["name"]):
                    self.assertEqual(package["rust_version"], version)


class ToolchainManifest(unittest.TestCase):
    def test_pin_includes_quality_tools_and_matches_workspace_minimum(self):
        path = ROOT / "rust-toolchain.toml"
        self.assertTrue(path.is_file(), "declare the supported toolchain")
        pin = tomllib.loads(path.read_text())["toolchain"]
        self.assertRegex(pin["channel"], r"^\d+\.\d+\.\d+$")
        self.assertTrue({"clippy", "rustfmt"}.issubset(pin["components"]))
        workspace = tomllib.loads((ROOT / "Cargo.toml").read_text())["workspace"]
        self.assertEqual(workspace["package"]["rust-version"], pin["channel"])
        for member in workspace["members"]:
            with self.subTest(member=member):
                package = tomllib.loads((ROOT / member / "Cargo.toml").read_text())["package"]
                self.assertEqual(package["rust-version"], {"workspace": True})


if __name__ == "__main__":
    unittest.main()

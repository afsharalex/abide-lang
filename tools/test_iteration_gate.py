"""Acceptance controls for the fast gate, without invoking native solvers."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from ignored_tests_inventory import nextest_inventory
from iteration_gate import MANIFEST, validate_inventory, validate_manifest

ROOT = Path(__file__).resolve().parents[1]


class InventoryControls(unittest.TestCase):
    def test_ignored_inventory_discovers_the_whole_locked_workspace(self):
        with patch("ignored_tests_inventory.subprocess.run") as cargo:
            cargo.return_value.stdout = '{"rust-build-meta": {}, "rust-suites": {}}'
            nextest_inventory()
        command = cargo.call_args.args[0]
        self.assertEqual(command[:3], ["cargo", "nextest", "list"])
        for flag in ("--workspace", "--locked", "--ignore-default-filter"):
            self.assertIn(flag, command)
        self.assertEqual(command[command.index("--run-ignored") + 1], "all")
        for flag in ("-E", "--lib", "--test", "--binaries-metadata"):
            self.assertNotIn(flag, command)

    def test_manifest_rejects_empty_duplicate_and_malformed_controls(self):
        control = {"binary": "suite", "name": "must", "purpose": "positive"}
        for required in [[], [control, control], [{"binary": "suite"}]]:
            with self.subTest(required=required), self.assertRaises(ValueError):
                validate_manifest({"version": 1, "filter": "all()", "required": required})

    def test_malformed_or_unknown_discovery_metadata_fails_closed(self):
        manifest = {"required": [{"binary": "suite", "name": "must"}]}
        for inventory in [{}, {"rust-suites": []}, {"rust-suites": {"suite": {
            "testcases": {"must": {"ignored": False, "filter-match": {"status": "unknown"}}}
        }}}]:
            with self.subTest(inventory=inventory), self.assertRaises(ValueError):
                validate_inventory(inventory, manifest)

    def test_missing_control_fails_even_when_other_tests_are_selected(self):
        manifest = {"required": [{"binary": "suite", "name": "must"}]}
        inventory = {"rust-suites": {"suite": {"testcases": {
            "other": {"ignored": False, "filter-match": {"status": "matches"}},
        }}}}
        with self.assertRaisesRegex(ValueError, "must"):
            validate_inventory(inventory, manifest)

    def test_filtered_and_ignored_controls_are_not_runnable(self):
        manifest = {"required": [{"binary": "suite", "name": "must"}]}
        for ignored, status in [(True, "matches"), (False, "mismatch")]:
            with self.subTest(ignored=ignored, status=status):
                inventory = {"rust-suites": {"suite": {"testcases": {
                    "must": {"ignored": ignored, "filter-match": {"status": status}},
                }}}}
                with self.assertRaisesRegex(ValueError, "must"):
                    validate_inventory(inventory, manifest)


class IterationGateAcceptance(unittest.TestCase):
    def complete_inventory(self):
        suites = {}
        for control in json.loads(MANIFEST.read_text())["required"]:
            cases = suites.setdefault(control["binary"], {"testcases": {}})["testcases"]
            cases[control["name"]] = {"ignored": False, "filter-match": {"status": "matches"}}
        return {"rust-suites": suites}

    def run_gate(self, inventory, fail="", mode="--fast", limit="1", target=None):
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            (directory / "inventory.json").write_text(json.dumps(inventory))
            cargo = directory / "cargo"
            cargo.write_text(
                '#!/bin/sh\n'
                'echo "$*" >> "$GATE_CALLS"\n'
                'if [ "$1 $2" = "$GATE_FAIL" ]; then exit 17; fi\n'
                'if [ "$1 $2" = "nextest list" ]; then cat "$GATE_INVENTORY"; fi\n'
                'exit 0\n'
            )
            cargo.chmod(0o755)
            # The old milestone script invokes Python tooling. Isolate it;
            # only the new fast-gate entry point runs the real interpreter.
            python = directory / "python3"
            python.write_text(
                '#!/bin/sh\n'
                'echo "python $*" >> "$GATE_CALLS"\n'
                'if [ "$1" = "tools/iteration_gate.py" ]; then exec "$GATE_PYTHON" "$@"; fi\n'
                'exit 0\n'
            )
            python.chmod(0o755)
            env = dict(os.environ, PATH=f"{directory}:{os.environ['PATH']}",
                       GATE_CALLS=str(directory / "calls"),
                       GATE_INVENTORY=str(directory / "inventory.json"),
                       GATE_PYTHON=sys.executable, CARGO_TARGET_DIR=target or str(directory / "target"),
                       GATE_FAIL=fail, ABIDE_TEST_THREADS=limit, CARGO_BUILD_JOBS="2")
            report_path = directory / "target/iteration-gate.json"
            report_path.parent.mkdir()
            report_path.write_text('{"passed": true}')
            result = subprocess.run(
                ["bash", str(ROOT / "tools/ci_quality.sh"), mode],
                cwd=ROOT, env=env, text=True, capture_output=True, timeout=15,
            )
            calls = (directory / "calls").read_text()
            return result, calls, json.loads(report_path.read_text())

    def test_successful_but_empty_discovery_cannot_pass(self):
        result, calls, report = self.run_gate({"rust-suites": {}})
        self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertNotIn("nextest run", calls)
        self.assertFalse(report["passed"])

    def test_complete_discovery_runs_only_the_declared_subset(self):
        result, calls, report = self.run_gate(self.complete_inventory())
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertTrue(report["passed"])
        self.assertEqual(report["scope"], "iteration-subset")
        self.assertEqual(len(report["steps"]), 2)
        self.assertEqual(report["steps"][0]["name"], "build-and-discover")
        self.assertIn("milestone checks were not run", result.stdout)
        for command in [step["command"] for step in report["steps"]]:
            for required in ["--workspace", "--lib", "--locked", "--ignore-default-filter", "--run-ignored"]:
                self.assertIn(required, command)
        discovery, execution = [step["command"] for step in report["steps"]]
        self.assertEqual(discovery[3:discovery.index("--message-format")],
                         execution[3:execution.index("--test-threads")])
        self.assertIn("--test-threads 1 --no-tests fail", calls)
        self.assertIn("--retries 0", calls)
        self.assertNotIn("check_vm.py", calls)
        self.assertNotIn("\nfmt ", "\n" + calls)

    def test_a_single_missing_ignored_or_filtered_control_stops_execution(self):
        for mode in ["missing", "ignored", "filtered"]:
            with self.subTest(mode=mode):
                inventory = self.complete_inventory()
                cases = next(iter(inventory["rust-suites"].values()))["testcases"]
                name = next(iter(cases))
                if mode == "missing":
                    del cases[name]
                elif mode == "ignored":
                    cases[name]["ignored"] = True
                else:
                    cases[name]["filter-match"]["status"] = "mismatch"
                result, calls, report = self.run_gate(inventory)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(name, result.stderr)
                self.assertNotIn("nextest run", calls)
                self.assertFalse(report["passed"])

    def test_native_lifecycle_acceptance_is_discovered_and_run(self):
        result, _, report = self.run_gate(self.complete_inventory())
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        for step in report["steps"]:
            command = step["command"]
            self.assertIn("--test", command)
            self.assertEqual(command[command.index("--test") + 1], "cvc5_migration")

    def test_atomic_computation_acceptance_is_discovered_and_run(self):
        result, _, report = self.run_gate(self.complete_inventory())
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        for step in report["steps"]:
            command = step["command"]
            targets = [command[i + 1] for i, arg in enumerate(command) if arg == "--test"]
            self.assertIn("atomic_computation", targets)
            self.assertIn("example_requirements", targets)
            self.assertIn("process_execution", targets)
            self.assertIn("process_contract_trust", targets)
            self.assertIn("process_verification", targets)
            self.assertIn("operation_syntax", targets)
            self.assertIn("module_declaration_scope", targets)
            self.assertIn("integration", targets)
            self.assertIn("static_fallback_audit", targets)

    def test_discovery_and_execution_failures_replace_stale_success(self):
        for fail in ["nextest list", "nextest run"]:
            with self.subTest(fail=fail):
                result, calls, report = self.run_gate(self.complete_inventory(), fail=fail)
                self.assertNotEqual(result.returncode, 0)
                self.assertFalse(report["passed"])
                self.assertEqual(report["steps"][-1]["exit_code"], 17)
                if fail == "nextest list":
                    self.assertNotIn("nextest run", calls)

    def test_invalid_worker_limit_fails_before_cargo(self):
        result, calls, report = self.run_gate(self.complete_inventory(), limit="0")
        self.assertNotEqual(result.returncode, 0)
        self.assertNotIn("nextest", calls)
        self.assertFalse(report["passed"])

    def test_milestone_preserves_full_workspace_and_vm_checks(self):
        result, calls, _ = self.run_gate(self.complete_inventory(), mode="--milestone", limit="2")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        ordinary = next(line for line in calls.splitlines() if line.startswith("nextest run"))
        self.assertIn("--workspace --locked --ignore-default-filter --test-threads 2", ordinary)
        self.assertNotIn("--lib", ordinary)
        self.assertNotIn("-E", ordinary)
        for check in ["ignored_tests_inventory.py", "verifier_lowering_code_documents_silent_fallback_patterns",
                      "theorem_proved_by_induction", "check_vm.py", "examples/task-scheduler/check.py",
                      "examples/task-scheduler/processes/check_processes.py"]:
            self.assertIn(check, calls)
        self.assertLess(calls.index("build --workspace --bin abide --locked"), calls.index("check_vm.py"))

    def test_milestone_filters_discovery_without_switching_cargo_targets(self):
        result, calls, _ = self.run_gate(self.complete_inventory(), mode="--milestone")
        self.assertEqual(result.returncode, 0, result.stderr)
        full, audit, proof = [line for line in calls.splitlines() if line.startswith("nextest run")]
        for command in (full, audit, proof):
            self.assertTrue(command.startswith("nextest run --workspace --locked --ignore-default-filter"))
            for flag in ("--lib", "--bin", "--test", "-p", "--binaries-metadata"):
                self.assertNotIn(flag, command.split())
        self.assertNotIn("-E", full)
        self.assertIn("binary_id(=abide-verify::static_fallback_audit) & test(", audit)
        self.assertIn("binary_id(=abide-verify) & (test(theorem_proved_by_induction) | "
                      "test(theorem_unprovable_when_not_inductive))", proof)
        self.assertIn("--run-ignored all", proof)
        for command in (audit, proof):
            self.assertIn("--no-tests fail --test-threads 1", command)

    def test_milestone_resolves_relative_target_before_example_directory_changes(self):
        result, calls, _ = self.run_gate(self.complete_inventory(), mode="--milestone", target="target")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(f"--abide {ROOT}/target/debug/abide", calls)


if __name__ == "__main__":
    unittest.main()

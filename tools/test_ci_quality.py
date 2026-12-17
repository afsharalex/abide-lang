"""Exercise gate exit propagation with a failing tool, without native builds."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]


class QualityGateFailureTests(unittest.TestCase):
    def test_milestone_requires_verified_native_inputs_and_standalone_audit(self):
        with tempfile.TemporaryDirectory() as tmp:
            tools = Path(tmp)
            log = tools / "calls"
            for name in ("cargo", "git", "python3"):
                tool = tools / name
                tool.write_text("""#!/bin/bash
echo "$1 $2" >> "$GATE_LOG"
if [[ "$1" == tools/check_native.py && "$2" == "$FAIL_STAGE" ]]; then exit 34; fi
exit 0
""")
                tool.chmod(0o755)
            for stage in ("--inputs", "--binary"):
                with self.subTest(stage=stage):
                    log.write_text("")
                    env = dict(os.environ, PATH=f"{tools}:{os.environ['PATH']}",
                               GATE_LOG=str(log), FAIL_STAGE=stage, CARGO_TARGET_DIR=tmp)
                    result = subprocess.run(["bash", str(ROOT / "tools/ci_quality.sh")],
                                            env=env, capture_output=True, text=True, timeout=10)
                    self.assertEqual(result.returncode, 34, log.read_text())
                    self.assertNotIn("tools/check_vm.py", log.read_text())
                    if stage == "--inputs":
                        self.assertNotIn("check --workspace", log.read_text())

    def test_macos_gate_selects_native_debug_tools_without_replacing_path(self):
        script = (ROOT / "tools/ci_quality.sh").read_text()
        setup = script.split("cargo fmt", 1)[0]
        with tempfile.TemporaryDirectory() as tmp:
            tools = Path(tmp)
            (tools / "uname").write_text("#!/bin/sh\necho Darwin\n")
            (tools / "uname").chmod(0o755)
            inherited = f"{tools}:{os.environ['PATH']}"
            result = subprocess.run(
                ["bash", "-c", setup + '\nprintf "%s\\n" "$PATH"\n',
                 str(ROOT / "tools/ci_quality.sh")],
                env=dict(os.environ, PATH=inherited), capture_output=True, text=True,
                timeout=10,
            )
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(result.stdout.strip(), f"{ROOT}/tools/macos:{inherited}")

    def test_release_runs_both_vm_solvers_with_separate_receipts_and_propagates_failure(self):
        with tempfile.TemporaryDirectory() as tmp:
            tools = Path(tmp)
            log = tools / "calls"
            for name in ("cargo", "git", "python3"):
                tool = tools / name
                tool.write_text("""#!/bin/bash
if [[ "$1" == tools/check_vm.py ]]; then
    echo "$VM_SOLVER $VM_TIMEOUT $VM_REPORT_DIR" >> "$GATE_LOG"
    if [[ "$VM_SOLVER" == "$FAIL_SOLVER" ]]; then exit 26; fi
fi
exit 0
""")
                tool.chmod(0o755)
            for failure, expected in [("", ["z3", "cvc5"]), ("z3", ["z3"]), ("cvc5", ["z3", "cvc5"])]:
                with self.subTest(failure=failure):
                    log.write_text("")
                    env = dict(os.environ, PATH=f"{tools}:{os.environ['PATH']}", GATE_LOG=str(log),
                               CARGO_TARGET_DIR=tmp, FAIL_SOLVER=failure)
                    result = subprocess.run(["bash", str(ROOT / "tools/ci_quality.sh")], env=env,
                                            capture_output=True, text=True, timeout=10)
                    self.assertEqual(result.returncode, 26 if failure else 0, result.stderr)
                    self.assertEqual(log.read_text().splitlines(), [
                        f"{solver} 15 {tmp}/vm-conformance/{solver}" for solver in expected
                    ])

    def test_default_test_failure_stops_before_later_gates(self):
        with tempfile.TemporaryDirectory() as tmp:
            tools = Path(tmp)
            log = tools / "calls"
            for name in ("cargo", "git", "python3"):
                tool = tools / name
                tool.write_text('#!/bin/bash\nprintf "%s\\n" "$0 $*" >> "$GATE_LOG"\n'
                                'if [[ "$1 $2 $3" == "nextest run --workspace" ]]; then exit 17; fi\n')
                tool.chmod(0o755)
            env = dict(os.environ, PATH=f"{tools}:{os.environ['PATH']}", GATE_LOG=str(log))
            result = subprocess.run(["bash", str(ROOT / "tools/ci_quality.sh")],
                                    env=env, capture_output=True, text=True, timeout=10)
            self.assertEqual(result.returncode, 17, result.stdout + result.stderr)
            calls = log.read_text()
            self.assertIn("nextest run --workspace --locked", calls)
            self.assertNotIn("ignored_tests_inventory", calls)
            self.assertNotIn("check_vm.py", calls)


if __name__ == "__main__":
    unittest.main()

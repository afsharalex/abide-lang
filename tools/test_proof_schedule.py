"""Run the public proof recipes without starting any native solvers."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]


class ProofSchedule(unittest.TestCase):
    def gate(self, target):
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            cargo = directory / "cargo"
            cargo.write_text("""#!/bin/sh
case "$1" in
    test) sleep 0.25; echo workspace >> "$LOG" ;;
    nextest) echo "proof $NEXTEST_TEST_THREADS $ABIDE_RUN_UNBOUNDED_PROOF_TESTS ${ABIDE_ENABLE_INPROCESS_CVC5_SYGUS:-0}" >> "$LOG" ;;
esac
""")
            cargo.chmod(0o755)
            log = directory / "order"
            env = dict(os.environ, LOG=str(log), NEXTEST_TEST_THREADS="2",
                       ABIDE_ENABLE_INPROCESS_CVC5_SYGUS="0", MAKEFLAGS="")
            result = subprocess.run(
                ["make", "-j2", "-o", "check-toolchain", f"CARGO={cargo}",
                 "UNBOUNDED_NEXTEST_ARGS=--no-fail-fast", target],
                cwd=ROOT, env=env, text=True, capture_output=True, timeout=20,
            )
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            return log.read_text().splitlines()

    def test_parallel_make_finishes_workspace_before_proofs(self):
        calls = self.gate("check-strict")
        self.assertEqual([line.split()[0] for line in calls], ["workspace", "proof", "proof"])

    def test_both_proof_lanes_default_to_serial_even_with_diagnostic_args(self):
        self.assertEqual(self.gate("test-unbounded"), ["proof 1 1 0", "proof 1 1 1"])

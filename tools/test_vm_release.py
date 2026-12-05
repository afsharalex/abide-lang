"""Exercise the published VM gate with well-formed, semantically different reports."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
CLI = '''#!/usr/bin/env python3
import json, os, re, sys
from pathlib import Path
args = sys.argv[1:]
mutation = os.environ.get("MUTATION")
if args[0] != "verify":
    sys.exit(1 if mutation == "simulation failure" and args[0] == "run" else 0)
files = [Path(a) for a in args if a.endswith(".ab")]
path = files[-1]
if path.name.startswith("fixture_"):
    kinds = {n: "scene_pass" for n in re.findall(r"^scene (fixture_\\w+)", path.read_text(), re.M)}
elif path.name == "vm.ab":
    kinds = dict.fromkeys("arithmetic next_output next_pc push_value next_stack remaining_steps".split(), "fn_contract_proved")
elif path.name == "checks.ab":
    kinds = {"empty_run":"proved", "empty_termination":"proved", "empty_execution":"scene_pass"}
    if mutation == "bounded termination":
        kinds["empty_termination"] = "checked"
elif path.name == "capabilities.ab":
    kinds = {"count_to":"fn_contract_proved","countdown":"fn_contract_proved","addition_identity":"proved","bounded_safety":"checked"}
else:
    kinds = {"drop":"fn_contract_proved"}
    if mutation == "missing tail proof":
        kinds.clear()
report = {"results":[{"name":k,"kind":v} for k,v in kinds.items()], "diagnostics":[], "summary":{"failure_count":0, "diagnostic_count":0}}
if mutation == "reported failure":
    report["summary"]["failure_count"] = 1
if mutation == "reported diagnostic":
    report["summary"]["diagnostic_count"] = 1
(Path(args[-1])/"test.report.json").write_text(json.dumps(report))
'''


class VmRelease(unittest.TestCase):
    def test_vm_gate_requires_exact_proofs_and_successful_repros(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            cli = root / "fixture-abide"
            cli.write_text(CLI)
            cli.chmod(0o755)
            for mutation in ("", "bounded termination", "missing tail proof", "simulation failure",
                             "reported failure", "reported diagnostic"):
                with self.subTest(mutation=mutation):
                    out = root / (mutation or "positive")
                    result = subprocess.run([sys.executable, str(ROOT / "tools/check_vm.py")],
                                            env=dict(os.environ, ABIDE=str(cli), VM_REPORT_DIR=str(out),
                                                     VM_TIMEOUT="15", MUTATION=mutation),
                                            capture_output=True, text=True, timeout=30)
                    self.assertTrue((out / "verification.json").is_file(), result.stderr)
                    report = json.loads((out / "verification.json").read_text())
                    self.assertEqual(report["passed_fixture_count"], 22)
                    self.assertEqual(result.returncode, int(bool(mutation)), result.stdout)
                    self.assertEqual(report["regression_gate_passed"], not mutation)

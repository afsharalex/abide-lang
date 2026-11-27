#!/usr/bin/env python3
"""Check process syntax, bounded workflow contracts and exact scene outcomes."""
import argparse
import importlib.util
from pathlib import Path
import shutil
import sys
import tempfile

sys.dont_write_bytecode = True

ROOT = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("scheduler_check", ROOT.parent / "check.py")
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)
VARIANTS = ("completion", "arrows", "joins", "conditions", "match", "reusable", "nested-use", "system-owned")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--abide", default="abide")
    parser.add_argument("--report-dir", type=Path)
    parser.add_argument("--probe-workflows", action="store_true", help="compatibility flag; workflow checks always run")
    args = parser.parse_args()
    cli = shutil.which(args.abide)
    if cli is None:
        parser.error("Provide an already-built Abide CLI")
    output = (args.report_dir or Path(tempfile.mkdtemp(prefix="abide-proc-report-"))).resolve()
    output.mkdir(parents=True, exist_ok=True)
    suite = module.Suite(cli, output)
    for name in VARIANTS:
        destination, text, receipt = suite.command(name, ["elaborate", ROOT / (name + ".ab")])
        if receipt["exit_code"] != 0 or "error[" in text or "×" in text:
            raise SystemExit(f"{name}: elaboration failed; see {destination}")
        print(f"ELABORATED {name}; no execution guarantee implied", flush=True)
    expected = {name: "scene_pass" for name in (
        "sequence", "same_step", "concurrent_scan_first", "unordered_build_first", "exclusive_branch")}
    expected["exclusive_both_impossible"] = "scene_fail"
    for solver in ("z3", "cvc5"):
        suite.verify(solver + "-scenes", "scene-operators.ab", solver, expected, root=ROOT)
        for name in VARIANTS:
            # A selected system exposes its public commands as well as its proc.
            safety = "counterexample" if name == "system-owned" else "checked"
            suite.verify(solver + "-" + name, name + ".ab", solver, {
                "workflow_safety": safety, "publication_witness": "counterexample",
                "rejection_witness": "counterexample"}, root=ROOT)
    print(f"Reports: {output}")


if __name__ == "__main__":
    main()

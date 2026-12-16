#!/usr/bin/env python3
"""Serial, exact-verdict scheduler acceptance and semantic mutation checks.

Uses an already-built CLI; never builds Cargo targets or starts parallel solvers.
Reports persist outside the example. Unknown/unsupported/admitted/timeouts are
never accepted as proof or counterexample. Known ambition files are not gates.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parent
FUNCTIONS = {
    name: "fn_contract_proved" for name in (
        "remaining", "charge", "replace_priority", "reserve_units", "update_budget",
        "decode_attempt", "admitted_units", "increment_byte", "total_backoff", "retry_delay"
    )
}
LEMMAS = {name: "proved" for name in (
    "reservation_preserves_credit", "refund_preserves_credit", "nonnegative_budget_partition"
)}
STORIES = {name: "scene_pass" for name in (
    "admission_can_decline", "reservation_is_reachable", "completion_charges_once",
    "cancel_refunds_reservation", "retry_then_succeed", "retry_budget_exhausted",
    "cancel_before_dispatch", "two_jobs_two_workers", "full_capacity_job"
)}
ADMISSION = {"prop_admission_does_not_charge": "checked"}

# Every edit changes implementation only. Requirements, scopes, depth and
# fairness stay byte-for-byte unchanged, including in the mutant reports.
MUTATIONS = {
    "lost_reservation_debit": [("src/domain/job.ab", "available' = available - cost", "available' = available")],
    "lost_completion_charge": [("src/domain/job.ab", "spent' = spent + cost", "spent' = spent")],
    "leaked_worker_capacity": [("src/domain/worker.ab", "used' = 0", "used' = used")],
    "wrong_owner": [("src/systems/scheduler.ab", "job.start(worker.id)", "job.start(job.id)")],
    "retry_counter_jump": [("src/domain/job.ab", "attempts' = attempts + 1", "attempts' = attempts + 3")],
    "nonunique_worker_id": [("src/domain/worker.ab", "identity id", "id: identity")],
    "approval_bypass": [
        ("src/domain/job.ab", ' and authorization == "approved"', ''),
        ("src/domain/job.ab", ' and j.authorization == "approved"', ''),
    ],
    "publication_without_tuning": [
        ("src/planning.ab", "status == @Draft and tuned", "status == @Draft"),
        ("src/planning.ab", "policy.status == @Draft and policy.tuned", "policy.status == @Draft"),
    ],
    "priority_neighbor_corruption": [("src/planning.ab", "priorities[1 := 5]", "priorities[0 := 5]")],
    "charge_sign": [("src/algorithms.ab", "{ available - price }", "{ available + price }")],
}


def manifest(root):
    return {str(p.relative_to(root)): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(root.rglob("*")) if p.is_file() and "__pycache__" not in p.parts}


class Suite:
    def __init__(self, cli, output):
        self.cli, self.output, self.receipts = cli, output, []

    def command(self, label, args, cwd=None):
        destination = self.output / label
        destination.mkdir(parents=True, exist_ok=False)
        command = [self.cli, *map(str, args)]
        started = time.monotonic()
        # A wall deadline bounds the whole CLI and its worker children, in
        # addition to the individual solver deadlines passed below.
        process = subprocess.Popen(command, cwd=cwd or destination, stdout=subprocess.PIPE,
                                   stderr=subprocess.STDOUT, text=True, start_new_session=True)
        try:
            output, _ = process.communicate(timeout=240)
        except subprocess.TimeoutExpired:
            os.killpg(process.pid, signal.SIGKILL)
            output, _ = process.communicate()
            (destination / "output.log").write_text(output)
            raise RuntimeError(f"{label}: 240-second wall timeout (not a verdict)")
        seconds = round(time.monotonic() - started, 3)
        (destination / "output.log").write_text(output)
        receipt = {"case": label, "command": command, "exit_code": process.returncode,
                   "seconds": seconds, "accepted": False}
        self.receipts.append(receipt)
        return destination, output, receipt

    def verify(self, label, relative, solver, expected, target=None, root=ROOT):
        report_dir = self.output / label / "report"
        args = ["verify", root / relative, "--solver", solver, "--bounded-only",
                "--timeout", "180", "--proof-timeout", "180", "--bounded-timeout", "120",
                "--report", "json", report_dir]
        if target:
            args += ["--target", target]
        destination, output, receipt = self.command(label, args)
        reports = list(report_dir.glob("*.report.json"))
        if len(reports) != 1:
            raise RuntimeError(f"{label}: expected one report; see {destination}")
        report = json.loads(reports[0].read_text())
        if report["diagnostics"]:
            raise RuntimeError(f"{label}: unexpected diagnostics: {report['diagnostics']}")
        actual = {}
        for result in report["results"]:
            # Imported definitions retain module identity; synthetic properties
            # also retain their result-kind prefix after shortening the name.
            raw_name = result["name"]
            if raw_name.startswith("prop_"):
                name = "prop_" + raw_name[len("prop_"):].split("::")[-1]
            else:
                name = raw_name.split("::")[-1]
            if name in actual:
                raise RuntimeError(f"{label}: duplicate result name {name}")
            actual[name] = result["kind"]
        receipt["verdicts"] = actual
        if actual != expected:
            raise RuntimeError(f"{label}: expected {expected}, got {actual}; see {destination}")
        negative = any(kind in {"counterexample", "scene_fail", "fn_contract_failed"}
                       for kind in expected.values())
        expected_exit = 1 if negative else 0
        if receipt["exit_code"] != expected_exit:
            raise RuntimeError(f"{label}: expected exit {expected_exit}, got {receipt['exit_code']}")
        receipt["accepted"] = True
        print(f"PASS {label} ({receipt['seconds']}s)", flush=True)

    def qa(self, filename, passed, failed):
        label = "qa-" + Path(filename).stem
        destination, output, receipt = self.command(label, ["qa", ROOT / filename])
        # Embedded Abide blocks still print a text confirmation in JSON mode.
        # Require the exact human summary and exit status for all three scripts.
        summaries = re.findall(r"=== QA: (\d+) passed, (\d+) failed \((\d+) executed\) ===", output)
        if len(summaries) != 1 or tuple(map(int, summaries[0][:2])) != (passed, failed):
            raise RuntimeError(f"{label}: unexpected assertion summary; see {destination}")
        if receipt["exit_code"] != (1 if failed else 0):
            raise RuntimeError(f"{label}: unexpected exit status")
        receipt.update(accepted=True, assertions_passed=passed, assertions_failed=failed)
        print(f"PASS {label} ({receipt['seconds']}s)", flush=True)

    def run(self, solvers):
        _, output, receipt = self.command("project-elaboration", ["elaborate", ROOT / "src/project.ab"])
        if receipt["exit_code"] != 0 or "error[" in output:
            raise RuntimeError("Project failed elaboration")
        receipt["accepted"] = True
        for solver in solvers:
            for label, path, expected in (
                ("contracts-and-lemmas", "src/algorithms.ab", FUNCTIONS | LEMMAS),
                ("collection-values", "checks/algorithms.ab", FUNCTIONS | {
                    "finite_sequence_update": "checked", "finite_map_update": "checked"}),
                ("dependencies", "checks/dependencies.ab", {"transitive_dependencies": "checked"}),
                ("planning", "checks/planning.ab", FUNCTIONS | {
                    "policy_updates_preserve_frames": "checked", "create_policy": "scene_pass", "publish_policy": "scene_pass"}),
                ("scheduler-safety", "checks/safety.ab", {"ownership_and_accounting": "checked"} | ADMISSION),
                ("stories", "checks/stories.ab", STORIES | ADMISSION),
            ):
                self.verify(f"{solver}-{label}", path, solver, expected)
            self.verify(f"{solver}-double-booking", "controls/double-booking.ab", solver,
                        {"cannot_double_book": "scene_fail"}, target="scene:cannot_double_book")
            self.verify(f"{solver}-oversized-job", "controls/oversized-job.ab", solver,
                        {"cannot_dispatch_oversized_job": "scene_fail"}, target="scene:cannot_dispatch_oversized_job")
            for name, changes in MUTATIONS.items():
                with tempfile.TemporaryDirectory(prefix="abide-scheduler-mutant-") as temporary:
                    mutant = Path(temporary) / "task-scheduler"
                    shutil.copytree(ROOT, mutant, ignore=shutil.ignore_patterns("__pycache__"))
                    for filename, old, new in changes:
                        path = mutant / filename
                        source = path.read_text()
                        if source.count(old) != 1:
                            raise RuntimeError(f"{name}: patch must match exactly once in {filename}")
                        path.write_text(source.replace(old, new))
                    if name == "charge_sign":
                        path, target, expected = "src/algorithms.ab", "fn:charge", {"charge": "fn_contract_failed"}
                    elif name in {"publication_without_tuning", "priority_neighbor_corruption"}:
                        # These controls also require every algorithm contract.
                        # Request the whole file to keep that independent proof coverage.
                        path, target = "checks/planning.ab", None
                        expected = FUNCTIONS | {
                            "policy_updates_preserve_frames": "counterexample",
                            "create_policy": "scene_pass",
                            "publish_policy": "scene_fail" if name == "priority_neighbor_corruption" else "scene_pass",
                        }
                    else:
                        path, target = "checks/safety.ab", "verify:ownership_and_accounting"
                        expected = {"ownership_and_accounting": "counterexample"}
                    self.verify(f"{solver}-mutant-{name}", path, solver, expected, target, mutant)
        # Deliberately Z3 only: no unsupported CVC5 float result counts as proof.
        self.verify("z3-ieee-telemetry", "checks/telemetry.ab", "z3", {
            "exact_and_approximate": "checked", "three_samples": "scene_pass"})
        self.qa("qa/structure.qa", 9, 0)
        self.qa("qa/hypotheticals.qa", 2, 0)
        self.qa("qa/negative.qa", 0, 2)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--abide", default=os.environ.get("ABIDE", "abide"))
    parser.add_argument("--report-dir", type=Path)
    parser.add_argument("--solvers", nargs="+", choices=("z3", "cvc5"), default=["z3", "cvc5"])
    args = parser.parse_args()
    cli = shutil.which(args.abide)
    if not cli:
        parser.error("Provide an already-built CLI with --abide or ABIDE")
    output = (args.report_dir or Path(tempfile.mkdtemp(prefix="abide-scheduler-report-"))).resolve()
    if output == ROOT or ROOT in output.parents:
        parser.error("Keep reports outside the example tree")
    output.mkdir(parents=True, exist_ok=True)
    initial = manifest(ROOT)
    suite = Suite(str(Path(cli).resolve()), output)
    error = None
    try:
        suite.run(args.solvers)
    except (RuntimeError, OSError, ValueError) as failure:
        error = str(failure)
    finally:
        if manifest(ROOT) != initial:
            error = (error + "; " if error else "") + "Example source changed during verification"
        result = {"passed": error is None, "error": error, "solvers": args.solvers,
                  "source_sha256": initial, "checks": suite.receipts,
                  "boundaries_are_not_proofs": True}
        (output / "summary.json").write_text(json.dumps(result, indent=2) + "\n")
    print(f"Report: {output}", flush=True)
    if error:
        raise SystemExit(error)
    print(f"All {len(suite.receipts)} checks matched their exact expected outcomes.")


if __name__ == "__main__":
    main()

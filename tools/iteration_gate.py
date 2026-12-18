"""Run a declared regression subset; never report it as a full quality gate."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = ROOT / "tools/iteration-tests.json"


def validate_manifest(manifest):
    if manifest.get("version") != 1 or not isinstance(manifest.get("filter"), str):
        raise ValueError("invalid iteration manifest version or filter")
    required = manifest.get("required")
    if not manifest["filter"].strip() or not isinstance(required, list) or not required:
        raise ValueError("iteration manifest must contain a filter and required controls")
    identities = []
    for control in required:
        if not isinstance(control, dict) or any(
            not isinstance(control.get(key), str) or not control[key].strip()
            for key in ("binary", "name", "purpose")
        ):
            raise ValueError("invalid required control in iteration manifest")
        identities.append((control["binary"], control["name"]))
    if len(set(identities)) != len(identities):
        raise ValueError("duplicate required control in iteration manifest")


def validate_inventory(inventory, manifest):
    """Return runnable test identities from nextest discovery."""
    try:
        selected = set()
        for binary, suite in inventory["rust-suites"].items():
            for name, case in suite["testcases"].items():
                status = case["filter-match"]["status"]
                if type(case["ignored"]) is not bool or status not in ("matches", "mismatch"):
                    raise ValueError("unknown nextest test metadata")
                if not case["ignored"] and status == "matches":
                    selected.add((binary, name))
    except (KeyError, TypeError, AttributeError) as error:
        raise ValueError("malformed nextest inventory") from error
    required = {(item["binary"], item["name"]) for item in manifest["required"]}
    missing = required - selected
    if missing:
        raise ValueError("required controls absent, ignored or filtered out: " +
                         ", ".join(f"{binary}::{name}" for binary, name in sorted(missing)))
    if not selected:
        raise ValueError("iteration selection contains no runnable tests")
    return selected


def positive_limit(env, key, default):
    value = env.get(key, default)
    if not value.isdecimal() or int(value) < 1:
        raise ValueError(f"{key} must be a positive integer")
    return value


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--report", type=Path, help="JSON receipt (default: target/iteration-gate.json)")
    args = parser.parse_args()
    target = Path(os.environ.get("CARGO_TARGET_DIR", ROOT / "target"))
    if not target.is_absolute():
        target = ROOT / target
    report = args.report or target / "iteration-gate.json"
    report = report.resolve()
    receipt = {"scope": "iteration-subset", "passed": False, "steps": []}
    started = time.monotonic()
    try:
        report.parent.mkdir(parents=True, exist_ok=True)
        # Replace an earlier success before discovery/build can fail.
        report.write_text(json.dumps(receipt, indent=2) + "\n")
        manifest_bytes = MANIFEST.read_bytes()
        manifest = json.loads(manifest_bytes)
        validate_manifest(manifest)
        env = dict(os.environ, RUSTC_WRAPPER="")
        env["CARGO_BUILD_JOBS"] = positive_limit(env, "CARGO_BUILD_JOBS", "2")
        threads = positive_limit(env, "ABIDE_TEST_THREADS", "1")
        env["RUST_TEST_THREADS"] = threads
        if sys.platform == "darwin":
            env["PATH"] = str(ROOT / "tools/macos") + os.pathsep + env.get("PATH", "")
        receipt.update(manifest_sha256=hashlib.sha256(manifest_bytes).hexdigest(),
                       build_jobs=int(env["CARGO_BUILD_JOBS"]), test_threads=int(threads))
        # Keep the complete workspace library feature graph, and include the
        # small native lifecycle, exact-computation and workflow acceptance binaries,
        # and the static silent-fallback audit.
        common = ["--workspace", "--lib", "--bin", "abide-lsp", "--test", "cvc5_migration", "--test", "solver_isolation", "--test", "simulation_errors", "--test", "bitvectors", "--test", "atomic_computation", "--test", "finite_bmc", "--test", "system_induction", "--test", "example_requirements", "--test", "process_execution", "--test", "operation_contracts", "--test", "imperative_system_helpers", "--test", "process_contract_trust", "--test", "process_verification", "--test", "quantified_liveness", "--test", "proc_workflows", "--test", "operation_syntax", "--test", "module_declaration_scope", "--test", "static_fallback_audit", "--test", "state_expression_soundness", "--test", "string_operators", "--test", "recursive_types", "--test", "composition_operands", "--test", "blocked_targets", "--test", "collection_operations", "--test", "collection_type_diagnostics", "--test", "diamond_operator", "--test", "lemma_recursive_calls", "--test", "refinement_domains", "--test", "qa_assertions", "--test", "qa_reporting", "--test", "real_literals", "--test", "float_semantics", "--test", "float_remainder", "--test", "escrow_contracts", "--test", "collection_state", "--test", "identity_free_traces", "--test", "integration", "--locked", "--ignore-default-filter",
                  "--run-ignored", "default", "-E", manifest["filter"]]

        def run(label, command, capture=False):
            step = {"name": label, "command": command}
            receipt["steps"].append(step)
            start = time.monotonic()
            try:
                result = subprocess.run(command, cwd=ROOT, env=env, text=True,
                                        stdout=subprocess.PIPE if capture else None)
                step["exit_code"] = result.returncode
                if result.returncode:
                    raise ValueError(f"{label} failed with exit {result.returncode}")
                return result.stdout
            finally:
                step["seconds"] = time.monotonic() - start

        inventory = json.loads(run("build-and-discover", ["cargo", "nextest", "list", *common,
                                                        "--message-format", "json"], capture=True))
        selected = validate_inventory(inventory, manifest)
        receipt["selected_tests"] = [list(item) for item in sorted(selected)]
        receipt["required_count"] = len(manifest["required"])
        print(f"Iteration subset: {len(selected)} tests; {len(manifest['required'])} required controls present.", flush=True)
        run("test-run", ["cargo", "nextest", "run", *common, "--test-threads", threads,
                         "--no-tests", "fail", "--retries", "0",
                         "--status-level", "fail", "--final-status-level", "fail"])
        receipt["passed"] = True
        print("PASS: iteration subset only; milestone checks were not run.", flush=True)
        return 0
    except (ValueError, OSError, TypeError, AttributeError) as error:
        receipt["error"] = str(error)
        print(f"Iteration gate failed: {error}", file=sys.stderr)
        return 1
    except KeyboardInterrupt:
        receipt["error"] = "interrupted"
        return 130
    finally:
        receipt["seconds"] = time.monotonic() - started
        report.write_text(json.dumps(receipt, indent=2) + "\n")


if __name__ == "__main__":
    raise SystemExit(main())

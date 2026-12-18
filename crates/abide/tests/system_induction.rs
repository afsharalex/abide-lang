//! Public proof and counterexample controls for system state and transition guards.
use serde_json::Value;
use std::process::Command;

fn verify(source: &str, solver: &str, mode: &str) -> Value {
    verify_import(source, "", solver, mode)
}

fn verify_import(source: &str, library: &str, solver: &str, mode: &str) -> Value {
    let dir = tempfile::tempdir().unwrap();
    if !library.is_empty() {
        std::fs::write(dir.path().join("domain.ab"), library).unwrap();
    }
    let path = dir.path().join("model.ab");
    std::fs::write(&path, source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("verify")
        .arg(&path)
        .args([
            mode,
            "--solver",
            solver,
            "--timeout",
            "15",
            "--report",
            "json",
        ])
        .arg(dir.path())
        .output()
        .unwrap();
    let text = std::fs::read_to_string(dir.path().join("model.report.json"))
        .unwrap_or_else(|error| panic!("{error}: {output:?}"));
    let report: Value = serde_json::from_str(&text).unwrap();
    assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
    report
}

fn result<'a>(report: &'a Value, name: &str) -> &'a Value {
    report["results"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| row["name"] == name)
        .unwrap_or_else(|| panic!("missing {name}: {report}"))
}

const LEDGER: &str = r"
system Ledger {
  total: int = 0;
  command post(amount: int) when total < 1000 and amount > 0 = {
    total' = total + amount;
  }
}
verify ledger_root [depth: 4] {
  assume { let l = Ledger {}; }
  assert always total >= 0;
}";

#[test]
fn symbolic_ledger_uses_defaults_only_at_the_base() {
    for solver in ["z3", "cvc5"] {
        let report = verify(LEDGER, solver, "--unbounded-only");
        let row = result(&report, "ledger_root");
        assert_eq!(row["kind"], "proved", "{solver}: {row}");
        assert_eq!(row["method"], "1-induction");
        for source in [
            LEDGER.replace("int = 0", "int = -1"),
            LEDGER.replace("total + amount", "total - amount"),
            // The first post is safe. Reasserting the default in the step
            // would hide the second post, which can make the balance negative.
            LEDGER.replace("total + amount", "if total == 0 { amount } else { -1 }"),
        ] {
            let report = verify(&source, solver, "--unbounded-only");
            assert_eq!(
                result(&report, "ledger_root")["kind"],
                "unprovable",
                "{report}"
            );
            let report = verify(&source, solver, "--bounded-only");
            let hit = result(&report, "ledger_root");
            assert_eq!(hit["kind"], "counterexample", "{solver}: {hit}");
            assert_eq!(hit["replay"]["property_violated"], true, "{hit}");
        }
    }
}
#[test]
fn multi_target_propositions_keep_the_system_with_the_violation() {
    let source = r"
entity Cell { n: int = 0; action corrupt() = { n' = 1; } }
system A { command noop() = {} }
system B(items: Store<Cell>) {
  command add() = { create Cell {} }
  command update(c: Cell) = { c.corrupt(); }
}
prop untouched for A, B = always all c: Cell | c.n == 0;";
    for solver in ["z3", "cvc5"] {
        for targets in ["B", "A, B", "B, A"] {
            let model = source.replace("A, B", targets);
            let report = verify(&model, solver, "--bounded-only");
            let row = result(&report, "prop_untouched");
            assert_eq!(row["kind"], "counterexample", "{targets} {row}");
            assert_eq!(row["replay"]["property_violated"], true, "{row}");
            let safe = verify(&model.replace("n' = 1", "n' = 0"), solver, "--bounded-only");
            assert_eq!(result(&safe, "prop_untouched")["kind"], "checked", "{safe}");
        }
    }
}

#[test]
fn multi_target_propositions_reject_unknown_systems() {
    let source = "system Live { command ping() = {} } prop ok for Live, Missing = always true;";
    for solver in ["z3", "cvc5"] {
        for mode in ["--bounded-only", "--unbounded-only"] {
            let report = verify(source, solver, mode);
            let row = result(&report, "prop_ok");
            assert_eq!(row["kind"], "unprovable", "{row}");
            assert!(row["hint"].as_str().unwrap().contains("Missing"), "{row}");
        }
    }
}
#[test]
fn flat_system_propositions_and_theorems_need_no_dummy_store() {
    let source = r"
system Counter { value: int = 0; command up() = { value' = 1; } }
prop state_bound for Counter = always value <= 1;
theorem bounded_value for Counter { show always value <= 1; }";
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver, "--unbounded-only");
        for name in ["prop_state_bound", "bounded_value"] {
            let row = result(&report, name);
            assert_eq!(row["kind"], "proved", "{solver}: {row}");
            assert_eq!(row["method"], "1-induction");
        }
        for (bad, failure, prop_kind) in [
            (
                source.replace("int = 0", "int = 2"),
                "base case failed",
                "unprovable",
            ),
            (
                source.replace("value' = 1", "value' = 2"),
                "inductive step",
                "counterexample",
            ),
        ] {
            let report = verify(&bad, solver, "--unbounded-only");
            let theorem = result(&report, "bounded_value");
            assert_eq!(theorem["kind"], "unprovable", "{report}");
            assert!(
                theorem["hint"].as_str().unwrap().contains(failure),
                "{theorem}"
            );
            let prop = result(&report, "prop_state_bound");
            assert_eq!(prop["kind"], prop_kind, "{report}");
            if prop_kind == "counterexample" {
                assert_eq!(prop["replay"]["property_violated"], true, "{prop}");
            }
            let report = verify(&bad, solver, "--bounded-only");
            let hit = result(&report, "prop_state_bound");
            assert_eq!(hit["kind"], "counterexample", "{hit}");
            assert_eq!(hit["replay"]["property_violated"], true, "{hit}");
        }
    }
}

#[test]
fn theorem_preserves_the_declared_population_instead_of_proving_over_empty_stores() {
    let source = r"
entity Cell { n: int = 1; }
system Bank(cells: Store<Cell>) { command skip() = {} }
theorem must_fail for Bank {
  assume { store cells: Cell[1]; let b = Bank {cells: cells}; }
  show always all c: Cell | c.n == 0;
}
verify negative [depth: 1] {
  assume { store cells: Cell[1]; let b = Bank {cells: cells}; }
  assert always all c: Cell | c.n == 0;
}";
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver, "--unbounded-only");
        let hit = result(&report, "negative");
        assert_eq!(hit["kind"], "counterexample", "{report}");
        assert_eq!(hit["replay"]["property_violated"], true);
        let theorem = result(&report, "must_fail");
        assert_eq!(theorem["kind"], "unprovable", "{report}");
        assert!(
            theorem["hint"]
                .as_str()
                .unwrap()
                .contains("base case failed"),
            "{theorem}"
        );
        let valid = verify(
            &source.replace("n == 0", "n == 1"),
            solver,
            "--unbounded-only",
        );
        let proof = result(&valid, "must_fail");
        assert_eq!(proof["kind"], "proved", "{valid}");
        assert_eq!(proof["method"], "1-induction (finite entity scope: Cell=1)");
    }
}

#[test]
fn imported_guard_controls_theorem_transitions_in_its_defining_module() {
    let library = r"
module Limits;
pred positive(n: int) = n > 0;
system Idle { command skip() = {} }
system Count { n: int = 0; command step(x: int) when positive(x) = { n' = n + x; } }
";
    let source = r#"
module Check;
include "domain.ab";
use Limits::Idle as Left;
use Limits::Count as Right;
pred positive(n: int) = n < 0;
prop safe for Left, Right = always n >= 0;
theorem also_safe for Right { show always n >= 0; }
verify actual [depth: 1] { assume { let c = Right {}; } assert always n >= 0; }
"#;
    for solver in ["z3", "cvc5"] {
        let report = verify_import(source, library, solver, "--unbounded-only");
        for name in ["also_safe", "prop_safe", "actual"] {
            let row = result(&report, name);
            assert_eq!(row["kind"], "proved", "{solver}: {row}");
            assert_eq!(row["method"], "1-induction", "{row}");
        }
        let bad = library.replace("n > 0", "n != 0");
        let report = verify_import(source, &bad, solver, "--unbounded-only");
        let row = result(&report, "also_safe");
        assert_eq!(row["kind"], "unprovable", "{row}");
        assert!(
            row["hint"].as_str().unwrap().contains("inductive step"),
            "{row}"
        );
        let report = verify_import(source, &bad, solver, "--bounded-only");
        for name in ["prop_safe", "actual"] {
            let hit = result(&report, name);
            assert_eq!(hit["kind"], "counterexample", "{report}");
            assert_eq!(hit["replay"]["property_violated"], true, "{hit}");
        }
    }
}

#[test]
fn scheduler_credit_proves_the_full_inferred_scope_and_rejects_a_lost_debit() {
    scheduler_credit_check(&["--unbounded-only"]);
}

#[test]
fn scheduler_default_checks_include_the_full_bounded_credit_search() {
    scheduler_credit_check(&[]);
    scheduler_credit_check(&["--bounded-only"]);
}

fn scheduler_credit_check(mode: &[&str]) {
    let root =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/task-scheduler");
    let broken = tempfile::tempdir().unwrap();
    let file = "ambitions/unbounded.ab";
    for relative in [
        file,
        "src/project.ab",
        "src/planning.ab",
        "src/algorithms.ab",
        "src/domain/job.ab",
        "src/domain/worker.ab",
        "src/systems/scheduler.ab",
        "src/systems/admission.ab",
    ] {
        let copy = broken.path().join(relative);
        std::fs::create_dir_all(copy.parent().unwrap()).unwrap();
        std::fs::copy(root.join(relative), copy).unwrap();
    }
    let job = broken.path().join("src/domain/job.ab");
    let source = std::fs::read_to_string(&job).unwrap();
    let debit = "available' = available - cost;";
    assert_eq!(source.matches(debit).count(), 1);
    std::fs::write(job, source.replace(debit, "")).unwrap();

    for solver in ["z3", "cvc5"] {
        for (path, valid) in [(root.join(file), true), (broken.path().join(file), false)] {
            let out = tempfile::tempdir().unwrap();
            let status = Command::new(env!("CARGO_BIN_EXE_abide"))
                .arg("verify")
                .arg(path)
                .args(mode)
                .args(["--solver", solver, "--timeout", "15", "--report", "json"])
                .arg(out.path())
                .output()
                .unwrap();
            let report: Value = serde_json::from_slice(
                &std::fs::read(out.path().join("unbounded.report.json")).unwrap(),
            )
            .unwrap();
            assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
            let bounded = mode == ["--bounded-only"];
            assert_eq!(report["results"].as_array().unwrap().len(), 3, "{report}");
            assert_eq!(
                status.status.success(),
                valid && !bounded,
                "{solver}: {report}"
            );
            for (name, scope) in [
                (
                    "credit_conservation",
                    "SchedulerDomain::Job=1, SchedulerDomain::Worker=1",
                ),
                (
                    "prop_SchedulerServices::admission_does_not_charge",
                    "SchedulerDomain::Job=2",
                ),
                (
                    "prop_credit_is_conserved",
                    "SchedulerDomain::Job=6, SchedulerDomain::Worker=2",
                ),
            ] {
                if bounded && !name.starts_with("prop_") {
                    let row = result(&report, name);
                    assert_eq!(row["kind"], "unprovable", "{row}");
                    assert!(row["hint"]
                        .as_str()
                        .unwrap()
                        .contains("theorems require unbounded proof"));
                    continue;
                }
                let row = result(&report, name);
                // Bounded props start with no live jobs. An absent debit is
                // observable in the populated theorem and inductive step only.
                if bounded || (mode.is_empty() && !valid && name == "prop_credit_is_conserved") {
                    assert_eq!(row["kind"], "checked", "{solver}: {row}");
                    assert_eq!(row["depth"], 10, "{solver}: {row}");
                } else if valid || name.contains("admission_does_not_charge") {
                    assert_eq!(row["kind"], "proved", "{solver}: {row}");
                    assert_eq!(
                        row["method"],
                        format!("1-induction (finite entity scope: {scope})")
                    );
                } else {
                    assert_eq!(row["kind"], "unprovable", "{solver}: {row}");
                    assert!(
                        row["hint"]
                            .as_str()
                            .unwrap()
                            .contains("invariant is not preserved"),
                        "{row}"
                    );
                }
            }
        }
    }
}

#[test]
fn scheduler_imported_guards_preserve_credit_at_declared_scope() {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples/task-scheduler/ambitions/unbounded.ab");
    for solver in ["z3", "cvc5"] {
        let dir = tempfile::tempdir().unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_abide"))
            .arg("verify")
            .arg(&path)
            .args([
                "--target",
                "theorem:credit_conservation",
                "--unbounded-only",
                "--solver",
                solver,
                "--timeout",
                "15",
                "--report",
                "json",
            ])
            .arg(dir.path())
            .output()
            .unwrap();
        let report: Value = serde_json::from_slice(
            &std::fs::read(dir.path().join("unbounded.report.json"))
                .unwrap_or_else(|error| panic!("{error}: {output:?}")),
        )
        .unwrap();
        assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
        assert!(output.status.success(), "{solver}: {report}");
        let theorem = result(&report, "credit_conservation");
        assert_eq!(theorem["kind"], "proved", "{solver}: {theorem}");
        assert_eq!(
            theorem["method"],
            "1-induction (finite entity scope: SchedulerDomain::Job=1, SchedulerDomain::Worker=1)"
        );
    }
}

#[test]
fn theorem_and_prop_check_partial_arithmetic_in_imported_guards() {
    let library = r"
module Limits;
pred positive(x: int) = 1 / x > 0;
system Count { n: int = 0; command step(x: int) when positive(x) = { n' = n + 1; } }";
    let source = r#"
module Check;
include "domain.ab";
use Limits::Count;
prop safe for Count = always n >= 0;
theorem also_safe for Count { show always n >= 0; }
verify actual [depth: 1] { assume { let c = Count {}; } assert always n >= 0; }
"#;
    for solver in ["z3", "cvc5"] {
        let report = verify_import(source, library, solver, "--unbounded-only");
        let guarded = library.replace("1 / x", "x != 0 and 1 / x");
        let good = verify_import(source, &guarded, solver, "--unbounded-only");
        for name in ["also_safe", "prop_safe", "actual"] {
            let row = result(&report, name);
            assert_eq!(row["kind"], "unprovable", "{row}");
            assert!(
                row["hint"]
                    .as_str()
                    .unwrap()
                    .contains("division/modulo by zero"),
                "{row}"
            );
            assert_eq!(result(&good, name)["kind"], "proved", "{good}");
        }
    }
}

#[test]
fn unused_entity_argument_still_requires_an_active_member() {
    let source = include_str!("fixtures/unused-entity-input.ab");
    for solver in ["z3", "cvc5"] {
        let empty = verify(source, solver, "--bounded-only");
        assert_eq!(result(&empty, "empty")["kind"], "checked", "{empty}");
        let populated = verify(
            &source.replace("Item[0..1]", "Item[1..2]"),
            solver,
            "--bounded-only",
        );
        let hit = result(&populated, "empty");
        assert_eq!(hit["kind"], "counterexample", "{hit}");
        assert_eq!(hit["replay"]["checked"], true, "{hit}");
        assert_eq!(hit["replay"]["property_violated"], true, "{hit}");
    }
}

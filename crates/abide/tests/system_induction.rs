//! Public proof and counterexample controls for system state and transition guards.
use serde_json::Value;
use std::process::Command;

fn verify(source: &str, solver: &str, mode: &str) -> Value {
    let dir = tempfile::tempdir().unwrap();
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

use serde_json::Value;
use std::process::Command;

fn verify(source: &str, solver: &str, extra: &[&str]) -> Value {
    verify_with_timeout(source, solver, extra, "5")
}

fn verify_with_timeout(source: &str, solver: &str, extra: &[&str], timeout: &str) -> Value {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("escrow.ab");
    std::fs::write(&path, source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("verify")
        .arg(&path)
        .args(["--solver", solver, "--timeout", timeout, "--report", "json"])
        .arg(dir.path())
        .args(extra)
        .output()
        .unwrap();
    let report: Value = serde_json::from_str(
        &std::fs::read_to_string(dir.path().join("escrow.report.json"))
            .unwrap_or_else(|e| panic!("{e}: {output:?}")),
    )
    .unwrap();
    assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
    report
}

#[test]
fn cli_proves_exact_escrow_bulk_retry_and_rejects_added_stock() {
    let source = include_str!("fixtures/escrow_bulk.ab");
    for solver in ["z3", "cvc5"] {
        let report = verify_with_timeout(source, solver, &[], "15");
        let results = report["results"].as_array().unwrap();
        assert_eq!(results.len(), 10, "{report}");
        assert!(
            results.iter().all(|r| r["kind"] == "fn_contract_proved"),
            "{report}"
        );
        let mutant = source.replace(
            "cancel_all(first_pass)",
            "Ledger { stock: first_pass.stock + 1, cells: first_pass.cells }",
        );
        assert_ne!(mutant, source);
        let bad = verify_with_timeout(&mutant, solver, &[], "15");
        let rows = bad["results"].as_array().unwrap();
        assert_eq!(rows.len(), results.len(), "{bad}");
        for good in results {
            let name = &good["name"];
            let row = rows.iter().find(|row| row["name"] == *name).unwrap();
            if name == "cancel_retry" {
                assert_eq!(row["kind"], "fn_contract_failed", "{bad}");
                assert_eq!(row["counterexample"][0][0], "s", "{bad}");
            } else {
                assert_eq!(row["kind"], "fn_contract_proved", "{bad}");
            }
        }
    }
}

#[test]
fn cli_reuses_verified_recursive_postconditions_at_subsequent_calls() {
    let source = r"
fn nonnegative(n: int): int
 requires n >= 0
 ensures result >= 0
 decreases n
{ if n == 0 { 0 } else { nonnegative(n - 1) } }
fn twice(n: int): int
 requires n >= 0
 ensures result >= 0
{ var first_pass = nonnegative(n);
  nonnegative(first_pass) }
";
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver, &[]);
        let results = report["results"].as_array().unwrap();
        assert_eq!(results.len(), 2, "{report}");
        assert!(
            results.iter().all(|r| r["kind"] == "fn_contract_proved"),
            "{report}"
        );
        let bad = verify(
            &source.replace("nonnegative(first_pass)", "nonnegative(-1)"),
            solver,
            &[],
        );
        assert!(
            bad["results"]
                .as_array()
                .unwrap()
                .iter()
                .any(|r| r["kind"] == "unprovable"
                    && r["hint"].as_str().unwrap_or("").contains("precondition")),
            "{bad}"
        );
    }
}

#[test]
fn cli_reports_complete_record_and_sequence_counterexample_arguments() {
    let source = r"
struct Cell { qty: int, xs: Seq<int> }
fn faulty(c: Cell): int
 requires c.qty == 7
 requires #c.xs == 2 and c.xs[0] == 3 and c.xs[1] == 4
 ensures result == c.qty
{ c.qty + 1 }
";
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver, &[]);
        let result = &report["results"][0];
        assert_eq!(result["kind"], "fn_contract_failed", "{report}");
        assert_eq!(
            result["counterexample"],
            serde_json::json!([["c", "{qty: 7, xs: [3, 4]}"]]),
            "{report}"
        );
        let good = verify(&source.replace("c.qty + 1", "c.qty"), solver, &[]);
        assert_eq!(good["results"][0]["kind"], "fn_contract_proved", "{good}");
    }
}

#[test]
fn cli_selected_function_proves_recursive_dependencies_and_rejects_bad_ones() {
    let source = r"
fn identity(n: int): int
 requires n >= 0 ensures result == n decreases n
{ if n == 0 { 0 } else { 1 + identity(n - 1) } }
fn selected(n: int): int requires n >= 0 ensures result == n { identity(n) }
fn unrelated(n: int): int ensures result != n { n }
";
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver, &["--target", "fn:selected"]);
        let results = report["results"].as_array().unwrap();
        assert!(
            results
                .iter()
                .any(|r| r["name"] == "selected" && r["kind"] == "fn_contract_proved"),
            "{report}"
        );
        assert!(
            results
                .iter()
                .all(|r| r["kind"] == "fn_contract_proved" && r["name"] != "unrelated"),
            "{report}"
        );
        let bad = verify(
            &source.replace("1 + identity", "2 + identity"),
            solver,
            &["--target", "fn:selected"],
        );
        assert!(
            bad["results"]
                .as_array()
                .unwrap()
                .iter()
                .any(|r| r["name"] == "identity" && r["kind"] == "fn_contract_failed"),
            "{bad}"
        );
        assert!(
            !bad["results"]
                .as_array()
                .unwrap()
                .iter()
                .any(|r| r["name"] == "selected" && r["kind"] == "fn_contract_proved"),
            "{bad}"
        );
    }
}

#[test]
fn cli_rejects_nondecreasing_recursion_after_sibling_local_binding() {
    for solver in ["z3", "cvc5"] {
        for binding in ["let n = 0 in 0", "var n = 0;\n0"] {
            for decreasing in [false, true] {
                let argument = if decreasing { "n - 1" } else { "n" };
                let source = format!("fn recurse(n: int): int requires n >= 0 ensures result == 0 decreases n {{ if n == 0 {{ {binding} }} else {{ recurse({argument}) }} }}");
                let report = verify(&source, solver, &[]);
                assert_eq!(
                    report["results"][0]["kind"],
                    if decreasing {
                        "fn_contract_proved"
                    } else {
                        "unprovable"
                    },
                    "{report}"
                );
                if !decreasing {
                    assert!(
                        report["results"][0]["hint"]
                            .as_str()
                            .unwrap()
                            .contains("decrease"),
                        "{report}"
                    );
                }
            }
        }
    }
}

#[test]
fn cli_checks_actual_mutated_arguments_for_recursive_termination() {
    for solver in ["z3", "cvc5"] {
        for assignment in ["k = n;", "if n > 0 { k = n; } else { k = 0; }"] {
            let source = format!(
                r"fn recurse(n: int): int requires n >= 0 ensures result == 0 decreases n {{ if n == 0 {{ 0 }} else {{ var k = n - 1;
{assignment}
recurse(k) }} }}"
            );
            let report = verify(&source, solver, &[]);
            assert_eq!(report["results"][0]["kind"], "unprovable", "{report}");
            assert!(
                report["results"][0]["hint"]
                    .as_str()
                    .unwrap()
                    .contains("decrease"),
                "{report}"
            );
            let good = verify(&source.replace("k = n", "k = n - 1"), solver, &[]);
            assert_eq!(good["results"][0]["kind"], "fn_contract_proved", "{good}");
        }
    }
}

#[test]
fn cli_does_not_prove_recursion_using_pre_loop_argument_values() {
    let source = r"fn recurse(n: int): int
 requires n >= 0 ensures result == 0 decreases n
{ if n == 0 { 0 } else {
 var k = n - 1;
 while k < n invariant k >= 0 and k <= n decreases n - k { k = k + 1; }
 recurse(k)
} }";
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver, &[]);
        assert_eq!(report["results"][0]["kind"], "unprovable", "{report}");
    }
}

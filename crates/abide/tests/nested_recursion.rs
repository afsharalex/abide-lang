use serde_json::{json, Value};
use std::process::Command;

const ACK: &str = r"module Nested;
fn ack(m: int, n: int): int
  requires m >= 0
  requires n >= 0
  ensures result >= 0
  decreases m, n
{
  match m {
    _ if m == 0 => n + 1
    _ if n == 0 => ack(m - 1, 1)
    _ => ack(m - 1, ack(m, n - 1))
  }
}
fn client(m: int, n: int): int
  requires m >= 0 and n >= 0
  ensures result >= 0
{ ack(m, n) }
";

fn verify(source: &str, solver: &str) -> Value {
    let report = verify_target(source, solver, None);
    assert_eq!(report["diagnostics"], json!([]), "{report}");
    report
}

fn verify_target(source: &str, solver: &str, target: Option<&str>) -> Value {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("nested.ab");
    std::fs::write(&path, source).unwrap();
    let mut command = Command::new(env!("CARGO_BIN_EXE_abide"));
    if let Some(target) = target {
        command.args(["verify", "--target", target]);
    } else {
        command.arg("verify");
    }
    let output = command
        .arg(&path)
        .args(["--solver", solver, "--timeout", "10", "--report", "json"])
        .arg(dir.path())
        .output()
        .unwrap();
    let report: Value = serde_json::from_str(
        &std::fs::read_to_string(dir.path().join("nested.report.json"))
            .unwrap_or_else(|e| panic!("{e}: {output:?}")),
    )
    .unwrap();
    report
}

#[test]
fn nested_ackermann_proves_termination_postcondition_and_client_on_both_solvers() {
    for solver in ["z3", "cvc5"] {
        let report = verify(ACK, solver);
        for name in ["ack", "client"] {
            assert!(
                report["results"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|r| r["name"] == name && r["kind"] == "fn_contract_proved"),
                "{report}"
            );
        }
    }
}

#[test]
fn nested_recursion_never_exports_invalid_induction_hypotheses() {
    let mutants = [
        ACK.replace("ack(m, n - 1)", "ack(m, n + 1)"),
        ACK.replace("ack(m - 1, ack", "ack(m, ack"),
        ACK.replace("n + 1", "-1"),
        ACK.replace("decreases m, n", "decreases n, m"),
        ACK.replace("ack(m, n - 1)", "ack(m, -1)"),
        ACK.replace("ensures result >= 0", "ensures false"),
    ];
    for solver in ["z3", "cvc5"] {
        for mutant in &mutants {
            let report = verify(mutant, solver);
            assert!(
                !report["results"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|r| r["kind"] == "fn_contract_proved"),
                "invalid recursive facts escaped: {report}"
            );
        }
    }
}

#[test]
fn recursive_postcondition_cannot_hide_a_false_base_case() {
    let source = "fn impossible(n: int): int requires n >= 0 ensures false decreases n { if n == 0 { 0 } else { impossible(n - 1) } }";
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver);
        assert!(
            report["results"]
                .as_array()
                .unwrap()
                .iter()
                .any(|r| r["name"] == "impossible" && r["kind"] == "fn_contract_failed"),
            "{report}"
        );
        assert!(
            !report["results"]
                .as_array()
                .unwrap()
                .iter()
                .any(|r| r["kind"] == "fn_contract_proved"),
            "false induction: {report}"
        );
    }
}

#[test]
fn public_ackermann_example_proves_its_stated_contract() {
    for solver in ["z3", "cvc5"] {
        let report = verify_target(
            include_str!("../../../examples/algorithms.ab"),
            solver,
            Some("fn:ack"),
        );
        // The file also intentionally demonstrates `decreases *`. Its warning
        // is file-wide even when only Ackermann is selected for verification.
        let diagnostics = report["diagnostics"].as_array().unwrap();
        assert_eq!(diagnostics.len(), 1, "{report}");
        assert_eq!(diagnostics[0]["severity"], "Warning", "{report}");
        assert_eq!(
            diagnostics[0]["message"],
            "decreases * skips termination checking — ensure termination manually",
            "{report}"
        );
        assert!(
            report["results"]
                .as_array()
                .unwrap()
                .iter()
                .any(|r| r["name"] == "ack" && r["kind"] == "fn_contract_proved"),
            "{report}"
        );
    }
}

use serde_json::Value;
use std::process::Command;

#[test]
fn cli_checks_imperative_calls_using_established_facts() {
    for solver in ["z3", "cvc5"] {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("calls.ab");
        std::fs::write(&path, include_str!("fixtures/imperative_calls.ab")).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_abide"))
            .arg("verify")
            .arg(&path)
            .args(["--solver", solver, "--timeout", "15", "--report", "json"])
            .arg(dir.path())
            .output()
            .unwrap();
        let report: Value = serde_json::from_str(
            &std::fs::read_to_string(dir.path().join("calls.report.json"))
                .unwrap_or_else(|err| panic!("{err}: {output:?}")),
        )
        .unwrap();
        assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
        let results = report["results"].as_array().unwrap();
        for name in ["positive", "after_loop", "guarded_branch"] {
            assert!(
                results
                    .iter()
                    .any(|r| r["name"] == name && r["kind"] == "fn_contract_proved"),
                "{report}"
            );
        }
        for name in [
            "invalid_initializer",
            "invalid_assignment",
            "invalid_loop_call",
            "mutated_parameter",
            "invalid_loop_condition",
        ] {
            assert!(
                results.iter().any(|r| r["name"] == format!("fn_{name}")
                    && r["kind"] == "unprovable"
                    && r["hint"].as_str().unwrap_or("").contains("precondition")),
                "{report}"
            );
        }
        assert!(
            !output.status.success(),
            "invalid calls must fail verification"
        );
    }
}

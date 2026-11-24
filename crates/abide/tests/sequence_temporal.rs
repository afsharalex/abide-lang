use serde_json::Value;
use std::process::Command;

#[test]
fn cli_exhaustively_checks_sequence_state_with_fairness() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("sequence.ab");
    std::fs::write(&path, include_str!("fixtures/sequence_temporal.ab")).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("verify")
        .arg(&path)
        .args(["--solver", "cvc5", "--timeout", "15", "--report", "json"])
        .arg(dir.path())
        .output()
        .unwrap();
    let report: Value = serde_json::from_str(
        &std::fs::read_to_string(dir.path().join("sequence.report.json"))
            .unwrap_or_else(|err| panic!("{err}: {output:?}")),
    )
    .unwrap();
    assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
    let results = report["results"].as_array().unwrap();
    for name in ["fair_drain", "ordered_output"] {
        assert!(
            results.iter().any(|r| r["name"] == name
                && r["kind"] == "proved"
                && r["method"]
                    .as_str()
                    .unwrap_or("")
                    .contains("explicit-state")),
            "{report}"
        );
    }
    assert!(
        results
            .iter()
            .any(|r| r["name"] == "unfair_drain" && r["kind"] == "liveness_violation"),
        "{report}"
    );
    assert!(
        !output.status.success(),
        "unfair run must have a counterexample"
    );
}

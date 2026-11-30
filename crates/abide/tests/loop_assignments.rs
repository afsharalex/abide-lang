//! Unsupported writes must not disappear during function-contract verification.
use serde_json::Value;
use std::process::Command;

const SOURCE: &str =
    include_str!("../../abide-verify/tests/fixtures/adversarial/loop_index_assignment.ab");

fn verify(source: &str) -> (Value, bool) {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("loop_assignment.ab");
    std::fs::write(&path, source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("verify")
        .arg(&path)
        .args(["--solver", "z3", "--timeout", "5", "--report", "json"])
        .arg(dir.path())
        .output()
        .unwrap();
    let report_path = dir.path().join("loop_assignment.report.json");
    let report: Value =
        serde_json::from_str(&std::fs::read_to_string(report_path).unwrap_or_else(|err| {
            panic!(
                "{err}: stdout={} stderr={}",
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr)
            )
        }))
        .unwrap();
    assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
    assert_eq!(report["results"].as_array().unwrap().len(), 1, "{report}");
    (report["results"][0].clone(), output.status.success())
}

#[test]
fn loop_index_assignment_is_rejected_without_losing_supported_updates() {
    let (result, success) = verify(SOURCE);
    assert!(!success, "unsupported write must fail: {result}");
    assert_eq!(result["kind"], "unprovable", "{result}");
    assert_eq!(result["name"], "fn_update", "{result}");
    assert!(
        result["hint"]
            .as_str()
            .unwrap()
            .contains("unsupported assignment target in loop body"),
        "{result}"
    );

    let supported = SOURCE.replace("    mm[0] = 5;\n", "");
    let (result, success) = verify(&supported);
    assert!(
        success,
        "supported variable assignment must prove: {result}"
    );
    assert_eq!(result["kind"], "fn_contract_proved", "{result}");
    assert_eq!(result["name"], "update", "{result}");

    let (result, success) =
        verify(&supported.replace("ensures result == 1", "ensures result == 0"));
    assert!(
        !success,
        "the loop update must invalidate the false contract: {result}"
    );
    assert_eq!(result["kind"], "fn_contract_failed", "{result}");
    assert_eq!(result["name"], "update", "{result}");
}

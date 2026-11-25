use serde_json::Value;
use std::process::Command;

#[test]
fn cli_retains_completed_verdicts_when_native_solver_exits() {
    // This currently reaches CVC5's native fatal error: SELECT on a lambda
    // (function) term advertised as an array by the backend facade.
    let source = r"
module NativeFailure
fn baseline(x: int): int ensures result == x { x }
fn union_member(s: Set<int>, t: Set<int>, x: int): bool
  ensures result == ((x in s) or (x in t))
{ (x in Set::union(s, t)) and baseline(x) == x }
";
    for (solver, stream) in [("both", false), ("cvc5", false), ("both", true)] {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("failure.ab");
        std::fs::write(&path, source).unwrap();
        let mut command = Command::new(env!("CARGO_BIN_EXE_abide"));
        if stream {
            command.arg("verify").arg("--stream");
        } else {
            command.arg("verify");
        }
        let output = command
            .arg(&path)
            .args(["--solver", solver, "--timeout", "5", "--report", "json"])
            .arg(dir.path())
            .output()
            .unwrap();
        let report_path = dir.path().join("failure.report.json");
        assert!(
            report_path.exists(),
            "{solver} must survive native worker failure: {output:?}"
        );
        let report: Value =
            serde_json::from_str(&std::fs::read_to_string(report_path).unwrap()).unwrap();
        assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
        let results = report["results"].as_array().unwrap();
        assert!(
            results
                .iter()
                .any(|r| r["name"] == "baseline" && r["kind"] == "fn_contract_proved"),
            "{report}"
        );
        let failure = results
            .iter()
            .find(|r| r["name"] == "union_member")
            .unwrap();
        assert_eq!(failure["kind"], "verification_error", "{report}");
        assert_eq!(failure["category"], "internal", "{report}");
        assert_eq!(failure["phase"], "worker", "{report}");
        assert_eq!(failure["backend"], "cvc5", "{report}");
        assert!(
            failure["file"].is_string() && failure["span"].is_object(),
            "{report}"
        );
        if solver == "both" {
            assert_eq!(failure["completed_results"][0]["backend"], "z3", "{report}");
            assert_eq!(
                failure["completed_results"][0]["result"]["kind"], "fn_contract_proved",
                "{report}"
            );
        }
        assert!(!output.status.success());
    }
}

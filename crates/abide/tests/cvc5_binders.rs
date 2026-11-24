use serde_json::Value;
use std::process::Command;

#[test]
fn cli_symbolic_subset_quantifies_elements_on_both_solvers() {
    let source = r"
module QuantifiedSets
fn subset_reflexive(s: Set<int>): bool
  ensures result
{ Set::subset(s, s) }
fn subset_arbitrary(s: Set<int>, t: Set<int>): bool
  ensures result
{ Set::subset(s, t) }
";
    for solver in ["z3", "cvc5"] {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("binders.ab");
        std::fs::write(&path, source).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_abide"))
            .arg("verify")
            .arg(&path)
            .args(["--solver", solver, "--timeout", "5", "--report", "json"])
            .arg(dir.path())
            .output()
            .unwrap();
        let report_path = dir.path().join("binders.report.json");
        assert!(
            report_path.exists(),
            "{solver} must return a report: {output:?}"
        );
        let report: Value =
            serde_json::from_str(&std::fs::read_to_string(report_path).unwrap()).unwrap();
        assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
        let results = report["results"].as_array().unwrap();
        for (name, kind) in [
            ("subset_reflexive", "fn_contract_proved"),
            ("subset_arbitrary", "fn_contract_failed"),
        ] {
            assert!(
                results
                    .iter()
                    .any(|r| r["name"] == name && r["kind"] == kind),
                "{solver}: {report}"
            );
        }
        assert!(!output.status.success());
    }
}

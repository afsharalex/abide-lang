use serde_json::Value;
use std::process::Command;

#[test]
fn standalone_version_reports_the_linked_solver_releases() {
    let dir = tempfile::tempdir().unwrap();
    let exe = dir.path().join("abide");
    std::fs::copy(env!("CARGO_BIN_EXE_abide"), &exe).unwrap();
    let output = Command::new(exe)
        .current_dir(dir.path())
        .env_clear()
        .arg("--version")
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    assert_eq!(
        String::from_utf8(output.stdout).unwrap(),
        concat!(
            "abide ",
            env!("CARGO_PKG_VERSION"),
            "\nZ3 5.4.1.0\nCVC5 1.4.2\n"
        )
    );
}

#[test]
fn cli_collection_repair_completes_isolated_and_dual_solver_runs() {
    // Former native-failure reproducer. Native-exit transport coverage remains
    // in solver_worker::tests::supervisor_preserves_results_before_native_exit.
    let source = r"
module NativeFailure;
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
            "{solver} must return completed worker results: {output:?}"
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
        assert_eq!(failure["kind"], "fn_contract_proved", "{report}");
        assert!(
            failure["file"].is_string() && failure["span"].is_object(),
            "{report}"
        );
        assert!(output.status.success(), "{output:?}");
    }
}

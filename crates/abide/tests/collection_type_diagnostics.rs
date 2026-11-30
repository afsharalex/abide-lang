use serde_json::Value;
use std::process::Command;

fn report(source: &str, solver: &str, bounded: bool) -> (Value, bool) {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("scope.ab");
    std::fs::write(&path, source).unwrap();
    let mut command = Command::new(env!("CARGO_BIN_EXE_abide"));
    command.arg("verify").arg(&path);
    if bounded {
        command.arg("--bounded-only");
    }
    let output = command
        .args(["--solver", solver, "--timeout", "10", "--report", "json"])
        .arg(dir.path())
        .output()
        .unwrap();
    let report: Value = serde_json::from_str(
        &std::fs::read_to_string(dir.path().join("scope.report.json"))
            .unwrap_or_else(|error| panic!("{error}: {output:?}")),
    )
    .unwrap();
    (report, output.status.success())
}

fn verdict(source: &str, solver: &str, bounded: bool, expected: &str) -> Value {
    let (report, success) = report(source, solver, bounded);
    assert_eq!(
        report["diagnostics"],
        serde_json::json!([]),
        "{source}\n{report}"
    );
    assert_eq!(report["results"].as_array().unwrap().len(), 1, "{report}");
    assert_eq!(report["results"][0]["kind"], expected, "{source}\n{report}");
    assert_eq!(
        success,
        matches!(expected, "checked" | "scene_pass"),
        "{report}"
    );
    report
}

#[test]
fn invalid_map_updates_are_rejected_before_backend_execution() {
    for solver in ["z3", "cvc5"] {
        let source = "verify update { assert Map((1, 10), (2, 20))[1 := 15][1] == 15; }";
        let (report, success) = report(source, solver, false);
        assert!(!success, "{report}");
        assert!(
            report["diagnostics"].as_array().unwrap().iter().any(|d| {
                d["severity"] == "Error"
                    && d["message"]
                        .as_str()
                        .is_some_and(|s| s.contains("update") && s.contains("expects"))
            }),
            "{report}"
        );
        assert!(report["results"].as_array().unwrap().is_empty(), "{report}");
        for (expected, kind) in [(15, "checked"), (16, "counterexample")] {
            verdict(
                &format!("verify update {{ assert Map(1, 10, 2, 20)[1 := 15][1] == {expected}; }}"),
                solver,
                false,
                kind,
            );
        }
    }
}

#[test]
fn set_membership_updates_preserve_insertion_deletion_and_other_members() {
    for solver in ["z3", "cvc5"] {
        for (claim, expected) in [
            ("3 in Set(1, 2)[3 := true]", "checked"),
            ("not (3 in Set(1, 2)[3 := true])", "counterexample"),
            ("not (3 in Set(1, 2, 3)[3 := false])", "checked"),
            ("3 in Set(1, 2, 3)[3 := false]", "counterexample"),
            ("1 in Set(1, 2, 3)[3 := false]", "checked"),
        ] {
            verdict(
                &format!("verify membership {{ assert {claim}; }}"),
                solver,
                false,
                expected,
            );
        }
    }
}

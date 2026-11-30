use std::process::Command;

fn source(filter: &str, update: &str) -> String {
    format!(
        r"
entity Counter {{
  zero: int = 0;
  value: int = 0;
  action tick() = {{ value' = {update}; }}
}}
system Demo(counters: Store<Counter>) {{
  ready: bool = false;
  command initialize() when not ready = {{ create Counter {{}} ready' = true; }}
  command step() when ready = {{ choose c: Counter where {filter} {{ c.tick(); }} }}
}}
"
    )
}

#[test]
fn cli_reports_choose_and_action_evaluation_failures_instead_of_deadlock() {
    for (filter, update, context) in [
        ("1 / c.zero == 0", "value + 1", "choose"),
        ("true", "1 / zero", "Demo::step"),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("broken.ab");
        std::fs::write(&path, source(filter, update)).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_abide"))
            .arg("run")
            .arg(&path)
            .args(["--system", "Demo", "--steps", "2", "--slots", "1"])
            .output()
            .unwrap();
        let message = String::from_utf8_lossy(&output.stdout).to_string()
            + &String::from_utf8_lossy(&output.stderr);
        assert!(
            !output.status.success(),
            "evaluation failure was treated as successful simulation: {message}"
        );
        assert!(
            message.contains("division by zero") && message.contains(context),
            "{message}"
        );
    }
}

#[test]
fn cli_false_choose_filter_is_still_an_ordinary_disabled_command() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("disabled.ab");
    std::fs::write(&path, source("false", "value + 1")).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("run")
        .arg(&path)
        .args(["--system", "Demo", "--steps", "2", "--slots", "1"])
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    let text = String::from_utf8_lossy(&output.stdout);
    assert!(text.to_lowercase().contains("deadlock"), "{output:?}");
}

#[test]
fn cli_guarded_partial_expressions_do_not_raise_unreachable_errors() {
    for filter in [
        "c.zero == 0 or 1 / c.zero == 0",
        "c.zero != 0 implies 1 / c.zero == 0",
    ] {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("guarded.ab");
        std::fs::write(&path, source(filter, "value + 1")).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_abide"))
            .arg("run")
            .arg(&path)
            .args(["--system", "Demo", "--steps", "2", "--slots", "1"])
            .output()
            .unwrap();
        assert!(output.status.success(), "{filter}: {output:?}");
    }
}

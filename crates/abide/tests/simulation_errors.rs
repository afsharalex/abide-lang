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

fn run_helper(definition: &str, value: i32, update: &str) -> (bool, String) {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("counter.ab");
    let source = format!(
        "{definition}
        system Counter {{
            serial: int = {value};
            command tick() = {{ serial' = {update}; }}
        }}"
    );
    std::fs::write(&path, source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("run")
        .arg(&path)
        .args(["--system", "Counter", "--steps", "1"])
        .output()
        .unwrap();
    (
        output.status.success(),
        String::from_utf8_lossy(&output.stdout).to_string()
            + &String::from_utf8_lossy(&output.stderr),
    )
}

#[test]
fn cli_checks_reached_helper_preconditions_before_running_the_body() {
    let defs = "fn fit(x: int): int requires x >= 0 requires x < 256 { x }
        fn wrap(n: int): int { fit(n) }
        fn guarded(n: int): int { if n >= 0 and n < 256 { fit(n) } else { 42 } }";
    for call in ["fit(serial)", "wrap(serial)"] {
        for n in [0, 255] {
            let (ok, text) = run_helper(defs, n, call);
            assert!(
                ok && text.contains("steps: 1/1") && text.contains(&format!("serial = {n}")),
                "{text}"
            );
        }
        for n in [256, -1] {
            let (ok, text) = run_helper(defs, n, call);
            assert!(
                !ok && text.contains("precondition")
                    && text.contains("fit")
                    && text.contains("Counter::tick")
                    && !text.contains("state 1"),
                "{call} at {n}: {text}"
            );
        }
    }
    let (ok, text) = run_helper(defs, 256, "guarded(serial)");
    assert!(ok && text.contains("serial = 42"), "{text}");
    let (ok, text) = run_helper(
        "fn divide(x: int): int requires x != 0 { 1 / x }",
        0,
        "divide(serial)",
    );
    assert!(
        !ok && text.contains("precondition")
            && text.contains("divide")
            && !text.contains("division by zero"),
        "{text}"
    );
}

#[test]
fn cli_checks_nullary_helpers_and_refuses_sampled_precondition_proofs() {
    for (definition, call, expected) in [
        (
            "fn fit(): int requires false { 42 }",
            "fit()",
            "precondition",
        ),
        (
            "fn fit(x: int): int requires all n: int | n != 42 { x }",
            "fit(serial)",
            "incomplete",
        ),
        (
            "fn fit(x: int): int requires all b: bool | b { x }",
            "fit(serial)",
            "precondition",
        ),
    ] {
        let (ok, text) = run_helper(definition, 1, call);
        assert!(
            !ok && text.contains(expected) && text.contains("fit") && !text.contains("state 1"),
            "{text}"
        );
    }
    for (definition, call) in [
        ("fn fit(): int requires true { 42 }", "fit()"),
        (
            "fn fit(x: int): int requires all b: bool | b or not b { x + 41 }",
            "fit(serial)",
        ),
    ] {
        let (ok, text) = run_helper(definition, 1, call);
        assert!(ok && text.contains("serial = 42"), "{text}");
    }
}

#[test]
fn cli_helper_requirements_do_not_capture_the_callers_local_values() {
    let defs = "fn bound(): int requires false { 42 }
        fn check(n: int): int requires n <= bound() { n }
        fn outer(bound: int): int { check(bound) }";
    let (ok, text) = run_helper(defs, 1, "outer(serial)");
    assert!(
        !ok && text.contains("precondition") && text.contains("bound"),
        "{text}"
    );
    let (ok, text) = run_helper(
        &defs.replace("requires false", "requires true"),
        43,
        "outer(serial)",
    );
    assert!(
        !ok && text.contains("precondition") && text.contains("check"),
        "{text}"
    );
}

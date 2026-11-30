//! Acceptance controls for QA's CI verdicts, independent of SMT verification.

const MODEL: &str = r"
enum Status = Ready | Retired;
entity Worker {
    id: identity;
    status: Status = @Ready;
    action retire() when status == @Ready = { status' = @Retired; }
}
system Workers(workers: Store<Worker>) {
    command retire() = { choose w: Worker where w.status == @Ready { w.retire(); } }
}
";

fn qa(statement: &str, json: bool) -> (i32, String) {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("model.ab"), MODEL).unwrap();
    std::fs::write(
        dir.path().join("check.qa"),
        format!("load \"model.ab\"\n{statement}\n"),
    )
    .unwrap();
    let mut command = std::process::Command::new(env!("CARGO_BIN_EXE_abide"));
    command.current_dir(dir.path()).args(["qa", "check.qa"]);
    if json {
        command.args(["--format", "json"]);
    }
    let output = command.output().unwrap();
    (
        output.status.code().unwrap(),
        format!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        ),
    )
}

#[test]
fn qa_wrong_terminal_set_is_a_semantic_failure() {
    let (code, output) = qa("assert terminal Worker.status == { @Ready }", false);
    assert!(
        output.contains("FAIL:"),
        "expected false comparison: {output}"
    );
    assert_eq!(code, 1, "{output}");
}

#[test]
fn qa_state_set_equality_and_negation_have_exact_verdicts() {
    for (statement, expected) in [
        ("assert terminal Worker.status == { @Retired }", 0),
        ("assert terminal Worker.status == {@Retired,@Retired}", 0),
        ("assert initial Worker.status == { @Ready }", 0),
        ("assert initial Worker.status == { @Retired }", 1),
        ("assert terminal Worker.status == {@Retired} // exact", 0),
        ("assert terminal Worker.status == {}", 1),
        ("assert terminal Worker.status == { @Ready, @Retired }", 1),
        ("assert not terminal Worker.status == { @Ready }", 0),
        ("assert not terminal Worker.status == { @Retired }", 1),
    ] {
        for json in [false, true] {
            let (code, output) = qa(statement, json);
            assert_eq!(code, expected, "{statement} (json={json}): {output}");
            assert!(!output.contains("ERROR:"), "{output}");
        }
    }
}

#[test]
fn qa_non_boolean_assertions_are_errors_not_passes() {
    for query in [
        "terminal Worker.status",
        "entities",
        "path Worker.status @Ready -> @Retired",
    ] {
        for json in [false, true] {
            let (code, output) = qa(&format!("assert {query}"), json);
            assert_eq!(code, 1, "{output}");
            assert!(output.contains("Boolean"), "{output}");
        }
    }
}

#[test]
fn qa_temporal_negation_reverses_the_verdict() {
    for (statement, expected) in [
        ("assert always on Worker.status (true)", 0),
        ("assert not always on Worker.status (true)", 1),
        ("assert not always on Worker.status (false)", 0),
        ("assert not not always on Worker.status (true)", 0),
    ] {
        let (code, output) = qa(statement, false);
        assert_eq!(code, expected, "{statement}: {output}");
    }
}

#[test]
fn qa_trailing_conditions_cannot_be_discarded() {
    for statement in [
        "assert reachable Worker.status -> @Retired and false",
        "assert not cycles Worker.status and false",
        "assert terminal Worker.status == { @Retired } and false",
        "ask entities garbage",
    ] {
        let (code, output) = qa(statement, false);
        assert_eq!(code, 1, "{statement}: {output}");
        assert!(!output.contains("PASS:"), "{output}");
    }
}

#[test]
fn qa_invalid_references_stay_errors_under_equality_and_negation() {
    for statement in [
        "assert not terminal Missing.status == { @Retired }",
        "assert not reachable Worker.missing -> @Retired",
        "assert not entities",
    ] {
        let (code, output) = qa(statement, false);
        assert_eq!(code, 1, "{statement}: {output}");
        assert!(
            output.contains("ERROR:") || output.contains("error"),
            "{output}"
        );
    }
}

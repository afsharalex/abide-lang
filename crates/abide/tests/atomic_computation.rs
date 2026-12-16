//! One actual algorithm must serve proof and atomic-transition clients.
use serde_json::Value;
use std::process::Command;

fn verify(source: &str, solver: &str) -> Value {
    run_verify(source, solver).0
}

fn run_verify(source: &str, solver: &str) -> (Value, std::process::ExitStatus) {
    run_verify_options(source, solver, &["--bounded-only"])
}

fn run_verify_options(
    source: &str,
    solver: &str,
    options: &[&str],
) -> (Value, std::process::ExitStatus) {
    let (report, status) = raw_report(source, solver, options);
    assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
    (report, status)
}

fn raw_report(source: &str, solver: &str, options: &[&str]) -> (Value, std::process::ExitStatus) {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("atomic.ab");
    std::fs::write(&path, source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("verify")
        .arg(path)
        .args(options)
        .args(["--solver", solver, "--timeout", "15", "--report", "json"])
        .arg(dir.path())
        .output()
        .unwrap();
    let text = std::fs::read_to_string(dir.path().join("atomic.report.json"))
        .unwrap_or_else(|error| panic!("{error}: {output:?}"));
    let report: Value = serde_json::from_str(&text).unwrap();
    (report, output.status)
}

fn assert_kind(report: &Value, name: &str, expected: &str) {
    let result = report["results"]
        .as_array()
        .unwrap()
        .iter()
        .find(|result| result["name"] == name)
        .unwrap_or_else(|| panic!("missing {name}: {report}"));
    assert_eq!(result["kind"], expected, "{report}");
}

#[test]
fn atomic_flat_simulation_agrees_with_verified_replay() {
    for (fields, body, expected) in [
        ("", "let fit: int = 8; serial' = fit;", 8),
        ("derived fit = 5;", "let fit: int = 8; serial' = fit;", 8),
        (
            "x: int = 2; y: int = 7;",
            "let old_x: int = x; x' = y; y' = x; let after: int = y;
         serial' = 100 * old_x + 10 * x + after;",
            272,
        ),
    ] {
        let source = format!("system Counter {{
          serial: int = 0; {fields} command tick() = {{ {body} }}
        }}
        verify exact [depth: 1] {{ assume {{ let c = Counter {{}}; }} assert always (serial == 0 or serial == {expected}); }}
        verify changed [depth: 1] {{ assume {{ let c = Counter {{}}; }} assert always serial == 0; }}");
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("local.ab");
        let trace = dir.path().join("trace.json");
        std::fs::write(&path, &source).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_abide"))
            .arg("run")
            .arg(path)
            .args(["--system", "Counter", "--steps", "1", "--trace-artifact"])
            .arg(&trace)
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{body}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        let artifact: Value = serde_json::from_slice(&std::fs::read(trace).unwrap()).unwrap();
        let simulation = &artifact["artifacts"][0]["payload"]["payload"]["behavior"];
        assert_eq!(simulation["transitions"].as_array().unwrap().len(), 1);
        assert_eq!(
            simulation["states"][1]["system_fields"]["Counter"]["serial"]["value"],
            expected
        );
        for solver in ["z3", "cvc5"] {
            let report = verify(&source, solver);
            assert_kind(&report, "exact", "checked");
            assert_kind(&report, "changed", "counterexample");
            let result = report["results"]
                .as_array()
                .unwrap()
                .iter()
                .find(|r| r["name"] == "changed")
                .unwrap();
            assert_eq!(result["replay"]["checked"], true, "{result}");
            assert_eq!(result["replay"]["property_violated"], true);
            assert_eq!(result["replay"]["steps"], 1);
            let replay =
                &result["evidence"]["payload"]["payload"]["payload"]["payload"]["behavior"];
            assert_eq!(simulation["states"], replay["states"], "{solver} {body}");
        }
    }
}

#[test]
fn atomic_flat_simulation_refuses_unchecked_postconditions() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("contract.ab");
    std::fs::write(
        &path,
        "system Counter { serial: int = 0;
        command tick() ensures serial' == 9 = { let fit: int = 8; serial' = fit; } }",
    )
    .unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("run")
        .arg(path)
        .args(["--steps", "1"])
        .output()
        .unwrap();
    let error = String::from_utf8_lossy(&output.stderr);
    assert!(
        !output.status.success() && error.contains("operation postcondition failed: Counter::tick"),
        "{output:?}"
    );
    assert!(output.stdout.is_empty());
    let path = dir.path().join("valid.ab");
    std::fs::write(
        &path,
        "system Counter { serial: int = 2;
        command tick() -> int ensures serial' == serial + 8 and result == serial' =
        { let fit: int = 8; serial' = fit + serial; return serial; } }",
    )
    .unwrap();
    let valid = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("run")
        .arg(path)
        .args(["--steps", "1"])
        .output()
        .unwrap();
    let trace = String::from_utf8_lossy(&valid.stdout);
    assert!(
        valid.status.success()
            && trace.contains("serial: 2 -> 10")
            && trace.contains("result = 10"),
        "{valid:?}"
    );
}

#[test]
fn atomic_flat_simulation_preserves_faults_and_refuses_nested_groups() {
    for (body, expected) in [
        ("let fit: int { $ > 0 } = 0; serial' = fit;", "local refinement"),
        ("let fit: int = 8; serial' = fit; let divisor: int = serial - 8; serial' = 1 / divisor;", "division by zero"),
        ("let fit: int = 8; serial' = fit; Other::tick();", "unsupported"),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("bad.ab");
        std::fs::write(&path, format!("system Other {{ command tick() = {{}} }}
            system Counter {{ serial: int = 0; command tick() = {{ {body} }} }}")).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_abide")).arg("run").arg(path)
            .args(["--system", "Counter", "--steps", "1"]).output().unwrap();
        let error = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success() && error.contains("Counter::tick") && error.contains(expected), "{body}: {error}");
        assert!(output.stdout.is_empty(), "failure published a partial trace");
    }
}

#[test]
fn atomic_scene_same_step_staged_systems_keep_independent_frames() {
    let source = r"
        system A { total: int = 0; command run() -> int = { var n = 2; total' = n; return n; } }
        system B { total: int = 0; command run() = { total' = 7; } }
        scene together {
            given { let a = A {}; let b = B {}; }
            when { let x = a.run(); let y = b.run(); assume x & y; }
            then { assert a.total == 2 and b.total == 7; }
        }
    ";
    for solver in ["z3", "cvc5"] {
        assert_kind(&verify(source, solver), "together", "scene_pass");
        assert_kind(
            &verify(&source.replace("a.total == 2", "a.total == 7"), solver),
            "together",
            "scene_fail",
        );
    }
}

#[test]
fn atomic_scene_system_frames_cover_groups_optional_events_and_stutter() {
    let prefix = "system A { total: int = 0; frame: int = 41; command run() = { total' = 2; } } system B { total: int = 0; command run() = { total' = 7; } }";
    for (when, assertion) in [
        ("", "a.total == 0 and b.total == 0 and a.frame == 41"),
        (
            "a.run(){lone};",
            "a.total == 0 and b.total == 0 and a.frame == 41",
        ),
        (
            "let x = a.run(); let y = b.run(); assume x & y;",
            "a.total == 2 and b.total == 7 and a.frame == 41",
        ),
        (
            "let x = a.run(); let y = b.run(){lone}; assume x & y;",
            "a.total == 2 and b.total == 0 and a.frame == 41",
        ),
    ] {
        let source = format!("{prefix} scene framed {{ given {{ let a = A {{}}; let b = B {{}}; }} when {{ {when} }} then {{ assert {assertion}; }} }}");
        for solver in ["z3", "cvc5"] {
            assert_kind(&verify(&source, solver), "framed", "scene_pass");
            assert_kind(
                &verify(&source.replace("a.frame == 41", "a.frame == 99"), solver),
                "framed",
                "scene_fail",
            );
        }
    }
}

#[test]
fn atomic_scene_system_aliases_select_the_correct_fields() {
    let source = r"
        system A { total: int = 0; command run() = { total' = 2; } }
        system B { total: int = 0; command run() = { total' = 7; } }
        scene distinct {
            given { let a = A {}; let b = B {}; }
            when { a.run(); b.run(); }
            then { assert a.total == 2 and b.total == 7; }
        }
    ";
    for solver in ["z3", "cvc5"] {
        assert_kind(&verify(source, solver), "distinct", "scene_pass");
        assert_kind(
            &verify(&source.replace("a.total == 2", "a.total == 7"), solver),
            "distinct",
            "scene_fail",
        );
        assert_kind(
            &verify(&source.replace("a.total == 2", "total == 2"), solver),
            "distinct",
            "verification_error",
        );
    }
}

#[test]
fn atomic_operational_iteration_threads_outer_locals() {
    let source = r"
        entity Cell { value: int = 1; frame: int = 41; }
        system S(cells: Store<Cell>) {
            total: int = 0;
            command count_values() when total == 0 = {
                var accumulated = 0;
                for c: Cell { accumulated = accumulated + c.value; }
                total' = accumulated;
            }
        }
        verify exact [depth: 2] {
            assume { store cells: Cell[2]; let s = S { cells: cells }; stutter; }
            assert always (total == 0 or total == 2);
            assert always all c: Cell in cells | c.value == 1 and c.frame == 41;
        }
        scene completed {
            given { store cells: Cell[2]; let s = S { cells: cells }; }
            when { s.count_values(); }
            then { assert total == 2; }
        }
    ";
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver);
        assert_kind(&report, "exact", "checked");
        assert_kind(&report, "completed", "scene_pass");
        let report = verify(&source.replace("total == 2", "total == 3"), solver);
        assert_kind(&report, "exact", "counterexample");
        assert_kind(&report, "completed", "scene_fail");
    }
}

#[test]
fn atomic_local_refinement_captures_shadowing_locals() {
    let source = include_str!("fixtures/atomic_prefix_fault.ab")
        .replace("1 / value", "value")
        .replace("command run()", "limit: int = 0; command run()")
        .replace(
            "c.bad(); c.blocked();",
            "var limit = 3; let n: int { $ > limit } = 2; c.blocked();",
        );
    for solver in ["z3", "cvc5"] {
        let report = verify(&source, solver);
        assert_kind(&report, "safe", "unprovable");
        assert_kind(&report, "attempt", "verification_error");
        assert_kind(
            &verify(&source.replace("} = 2;", "} = 4;"), solver),
            "safe",
            "checked",
        );
    }
}

#[test]
fn atomic_operational_values_cannot_hide_mutations() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("hidden.ab");
    for body in [
        "let n: int = if true { x = 9; 3 } else { 3 }; return n;",
        "var n = 2; let saved: int = if true { n = 9; 3 } else { 3 }; return n;",
        "var n = 2; return if true { x = 9; n } else { n };",
    ] {
        std::fs::write(
            &path,
            format!("system S {{ x: int = 0; command run() -> int = {{ {body} }} }}"),
        )
        .unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_abide"))
            .arg("elaborate")
            .arg(&path)
            .output()
            .unwrap();
        assert!(
            !output.status.success(),
            "hidden mutation accepted: {body} {output:?}"
        );
    }
}

#[test]
fn atomic_operational_fsm_without_return_uses_the_same_groups() {
    let source = include_str!("fixtures/atomic_operational_fsm.ab")
        .replace(" -> int", "")
        .replace("return n;", "");
    for solver in ["z3", "cvc5"] {
        let report = verify(&source, solver);
        assert_kind(&report, "exact", "checked");
        assert_kind(&report, "completed", "scene_pass");
    }
    // The field-only form has the same local/group semantics.
    let field_only = source
        .replace("choose m: Marker where true { m.set(n); }", "")
        .replace("assert m.value == 3;", "assert m.value == 0;");
    for solver in ["z3", "cvc5"] {
        let report = verify(&field_only, solver);
        assert_kind(&report, "exact", "checked");
        assert_kind(&report, "completed", "scene_pass");
    }
}

#[test]
fn atomic_local_refinements_are_reached_obligations() {
    let original = include_str!("fixtures/atomic_prefix_fault.ab").replace("1 / value", "value");
    for solver in ["z3", "cvc5"] {
        for binding in [
            "let n: int { $ > 0 } = 0;",
            "var n: int { $ > 0 } = 1; n = 0;",
        ] {
            let source =
                original.replace("c.bad(); c.blocked();", &format!("{binding} c.blocked();"));
            let report = verify(&source, solver);
            assert_kind(&report, "safe", "unprovable");
            assert_kind(&report, "attempt", "verification_error");
            let safe = source.replace("= 0; c.blocked();", "= 1; c.blocked();");
            assert_kind(&verify(&safe, solver), "safe", "checked");
            let unreachable =
                original.replace("c.bad(); c.blocked();", &format!("c.blocked(); {binding}"));
            assert_kind(&verify(&unreachable, solver), "safe", "checked");
        }
    }
}

#[test]
fn atomic_locals_retain_prefix_faults_before_disabled_calls() {
    let original = include_str!("fixtures/atomic_prefix_fault.ab");
    let source = original.replace(
        "c.bad(); c.blocked();",
        "let captured: int = 1 / c.value; c.blocked();",
    );
    for solver in ["z3", "cvc5"] {
        let report = verify(&source, solver);
        assert_kind(&report, "safe", "unprovable");
        assert_kind(&report, "attempt", "verification_error");
        for safe in [
            source.replace(
                "let captured: int = 1 / c.value; c.blocked();",
                "c.blocked(); let captured: int = 1 / c.value;",
            ),
            source.replace("1 / c.value", "1 / (c.value + 1)"),
        ] {
            let report = verify(&safe, solver);
            assert_kind(&report, "safe", "checked");
            assert_kind(&report, "attempt", "scene_fail");
        }
    }
}

#[test]
fn atomic_locals_compose_with_creation_choice_and_match() {
    let source = r"
        enum Outcome = Good | Bad;
        type Positive = int { $ > 0 };
        entity Cell { value: int = 0; frame: int = 41; action set(n: int) = { value' = n; } }
        system S(cells: Store<Cell>) {
            command run() = {
                let saved: Positive = 3;
                create Cell in cells { value = saved; }
                choose c: Cell where c.value == saved {
                    var n = c.value;
                    let outcome: Outcome = @Bad;
                    match outcome {
                        Good => { c.set(99); }
                        Bad => { n = n + 2; c.set(n); }
                    }
                }
            }
        }
        verify exact [depth: 2] {
            assume { store cells: Cell[0..2]; let s = S { cells: cells }; stutter; }
            assert always all c: Cell in cells | c.value == 5 and c.frame == 41;
        }
        scene allocated {
            given { store cells: Cell[0..2]; let s = S { cells: cells }; }
            when { s.run(); }
            then { assert some c: Cell in cells | c.value == 5 and c.frame == 41; }
        }
    ";
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver);
        assert_kind(&report, "exact", "checked");
        assert_kind(&report, "allocated", "scene_pass");
        let report = verify(&source.replace("c.value == 5", "c.value == 6"), solver);
        assert_kind(&report, "exact", "counterexample");
        assert_kind(&report, "allocated", "scene_fail");
        assert!(
            report["results"]
                .as_array()
                .unwrap()
                .iter()
                .any(|r| r["name"] == "exact" && r["replay"]["checked"] == true),
            "{report}"
        );
    }
}

#[test]
fn atomic_operational_fsm_checks_each_private_group() {
    let source = include_str!("fixtures/atomic_operational_fsm.ab");
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver);
        assert_kind(&report, "exact", "checked");
        assert_kind(&report, "completed", "scene_pass");
        // A valid endpoint cannot repair an illegal intermediate edge.
        let invalid = source.replace("phase' = @B", "phase' = @C");
        assert_kind(&verify(&invalid, solver), "completed", "scene_fail");
        assert_kind(
            &verify(&source.replace("m.value == 3", "m.value == 4"), solver),
            "completed",
            "scene_fail",
        );
    }
}

#[test]
fn atomic_operational_local_annotations_are_checked() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("types.ab");
    for binding in [
        "let n: bool = 3;",
        "var n: bool = 3;",
        "var n: int = 3; n = true;",
        "let n: int = if true { 3 } else { false };",
    ] {
        std::fs::write(
            &path,
            format!("system S {{ command run() -> int = {{ {binding} return n; }} }}"),
        )
        .unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_abide"))
            .arg("elaborate")
            .arg(&path)
            .output()
            .unwrap();
        assert!(
            !output.status.success(),
            "ill-typed local accepted: {binding} {output:?}"
        );
    }
}

#[test]
fn atomic_immutable_local_assignment_is_rejected() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("immutable.ab");
    std::fs::write(
        &path,
        "system S { command run() -> int = { let saved: int = 3; saved = 4; return saved; } }",
    )
    .unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("elaborate")
        .arg(path)
        .output()
        .unwrap();
    assert!(
        !output.status.success(),
        "immutable reassignment accepted: {output:?}"
    );
    assert!(
        String::from_utf8_lossy(&output.stderr).contains("immutable"),
        "{output:?}"
    );
}

#[test]
fn atomic_immutable_local_binding_reaches_its_call() {
    let source = r"
        entity Cell { value: int = 0; action set(n: int) = { value' = n; } }
        system S(cells: Store<Cell>) {
            command run() = { let saved: int = 3; choose c: Cell where true { c.set(saved); } }
        }
        scene saved_value {
            given { store cells: Cell[1]; let s = S { cells: cells }; let c = one Cell in cells; }
            when { s.run(); }
            then { assert c.value == 3; }
        }
    ";
    for solver in ["z3", "cvc5"] {
        assert_kind(&verify(source, solver), "saved_value", "scene_pass");
        assert_kind(
            &verify(&source.replace("c.value == 3", "c.value == 4"), solver),
            "saved_value",
            "scene_fail",
        );
    }
}

#[test]
fn atomic_operational_shadowing_keeps_outer_captures() {
    let source = r"
        entity Cell { value: int = 0; returned: int = 0;
            action set(n: int) = { value' = n; }
            action remember(n: int) = { returned' = n; }
        }
        system Runner(cells: Store<Cell>) {
            value: int = 1;
            command run() = {
                var n = 2;
                var value = 7;
                value' = value;
                choose c: Cell where true { var n = 5; c.set(n); }
                choose c: Cell where true { c.remember(n); }
            }
        }
        scene scoped {
            given { store cells: Cell[1]; let s = Runner { cells: cells }; let c = one Cell in cells; }
            when { s.run(); }
            then { assert c.value == 5 and c.returned == 2; }
        }
        verify fields [depth: 2] {
            assume { store cells: Cell[1]; let s = Runner { cells: cells }; stutter; }
            assert always (value == 1 or value == 7);
        }
    ";
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver);
        assert_kind(&report, "scoped", "scene_pass");
        assert_kind(&report, "fields", "checked");
        let report = verify(
            &source.replace("c.returned == 2", "c.returned == 5"),
            solver,
        );
        assert_kind(&report, "scoped", "scene_fail");
    }
}

#[test]
fn atomic_locals_cross_calls_selection_and_returns_exactly() {
    let source = include_str!("fixtures/atomic_operational_locals.ab");
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver);
        assert_kind(&report, "exact", "checked");
        assert_kind(&report, "completed", "scene_pass");
        let report = verify(
            &source.replace("c.returned == 8", "c.returned == 9"),
            solver,
        );
        assert_kind(&report, "exact", "counterexample");
        assert_kind(&report, "completed", "scene_fail");
        let result = report["results"]
            .as_array()
            .unwrap()
            .iter()
            .find(|r| r["name"] == "exact")
            .unwrap();
        assert_eq!(result["replay"]["checked"], true, "{report}");
    }
}

#[test]
fn atomic_git_branch_local_preserves_both_outcomes() {
    let source = r"
        system Repo {
          tip_oid: int = 0;
          code: int = 0;
          command publish(v: int) = {
            let candidate = v;
            if candidate > 0 { tip_oid' = candidate; code' = 1; }
            else { code' = 2; }
          }
        }
        scene published { given { let r = Repo {}; } when { r.publish(3); } then { assert r.tip_oid == 3 and r.code == 1; } }
        scene retained { given { let r = Repo {}; } when { r.publish(3); r.publish(0); } then { assert r.tip_oid == 3 and r.code == 2; } }
        scene lost { given { let r = Repo {}; } when { r.publish(3); r.publish(0); } then { assert r.tip_oid == 0; } }
    ";
    let inline = source
        .replace("let candidate = v;", "")
        .replace("candidate", "v");
    for solver in ["z3", "cvc5"] {
        for body in [inline.as_str(), source] {
            let report = verify(body, solver);
            assert_kind(&report, "published", "scene_pass");
            assert_kind(&report, "retained", "scene_pass");
            assert_kind(&report, "lost", "scene_fail");
        }
    }
}

#[test]
fn atomic_git_branch_capture_is_immutable_and_scoped() {
    let source = r"
        system Repo {
          x: int = 2; y: int = 7;
          command swap() = {
            x' = y; y' = x;
            let saved: int = x;
            if saved == 7 { var saved = y; x' = saved; } else { x' = 99; }
            y' = saved;
          }
        }
        scene final_pair { given { let r = Repo {}; } when { r.swap(); } then { assert r.x == 2 and r.y == 7; } }
    ";
    for solver in ["z3", "cvc5"] {
        assert_kind(&verify(source, solver), "final_pair", "scene_pass");
        assert_kind(
            &verify(&source.replace("r.y == 7", "r.y == 2"), solver),
            "final_pair",
            "scene_fail",
        );
    }
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("assignment.ab");
    std::fs::write(&path, source.replace("var saved = y;", "saved = y;")).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("elaborate")
        .arg(path)
        .output()
        .unwrap();
    assert!(!output.status.success());
    assert!(
        String::from_utf8_lossy(&output.stderr).contains("immutable"),
        "{output:?}"
    );
}

#[test]
fn atomic_delivery_skip_keeps_body_safety_and_replay() {
    let source = r"
        fn unrelated(): int ensures result == 2 { 1 }
        system S { x: int = 0; command run(n: int) = { if x == 0 { x' = 1; } } }
        verify safe [depth: 1] { assume { let s = S {}; } assert always (x == 0 or x == 1); }
        verify broken [depth: 1] { assume { let s = S {}; } assert always x == 0; }
    ";
    for solver in ["z3", "cvc5"] {
        let flags = &["--bounded-only", "--no-fn-verify"];
        let (report, _) = run_verify_options(source, solver, flags);
        assert_kind(&report, "safe", "checked");
        assert_kind(&report, "broken", "counterexample");
        let results = report["results"].as_array().unwrap();
        assert_eq!(results.len(), 3, "{report}");
        assert!(
            results.iter().any(|r| r["name"] == "broken"
                && r["replay"]["checked"] == true
                && r["replay"]["property_violated"] == true),
            "{report}"
        );
        for bad in [
            source.replace("x' = 1", "x' = 1 / n"),
            source.replace("if x", "let unused = 1 / n; if x"),
        ] {
            let (report, status) = run_verify_options(&bad, solver, flags);
            assert!(!status.success());
            assert_kind(&report, "safe", "unprovable");
            assert!(
                report["results"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|r| r["kind"] == "unprovable"
                        && r["hint"]
                            .as_str()
                            .is_some_and(|h| h.contains("division/modulo by zero"))),
                "{report}"
            );
        }
    }
}

#[test]
fn atomic_delivery_without_standalone_function_checks() {
    let source = include_str!("../../../examples/fairness/delivery.ab");
    for solver in ["z3", "cvc5"] {
        for (flags, kind) in [
            (&[][..], "proved"),
            (&["--bounded-only"][..], "checked"),
            (&["--no-fn-verify"][..], "proved"),
            (&["--bounded-only", "--no-fn-verify"][..], "checked"),
        ] {
            let (report, _) = run_verify_options(source, solver, flags);
            assert_kind(&report, "some_delivery", kind);
            assert_kind(&report, "second_is_delivered", "liveness_violation");
        }
    }
}

#[test]
fn process_positional_constructor_does_not_capture_function_calls() {
    let source = r"
        enum Answer = Got { value: int };
        fn Got(n: int): Answer { @Got { value: n + 1 } }
        system Counter {
            total: int = 0;
            command run() {
                let answer: Answer = Got(3);
                match answer { Got { value: saved } => { total' = saved; } }
                total' = total + 7;
            }
        }
        verify domain [depth: 6] {
            assume { let c = Counter {}; stutter; }
            assert always (total == 0 or total == 3 or total == 10);
        }
        verify wrong [depth: 6] {
            assume { let c = Counter {}; stutter; }
            assert always total == 0;
        }
        scene exact { given { let c = Counter {}; } when { c.run(); } then { assert c.total == 10; } }
    ";
    for solver in ["z3", "cvc5"] {
        let qualified = source.replace("= Got(3);", "= @Answer::Got(3);");
        let report = verify(&qualified, solver);
        assert_kind(&report, "exact", "scene_pass");
        assert_kind(&report, "domain", "checked");
        assert_kind(&report, "wrong", "counterexample");
        assert!(
            report["results"]
                .as_array()
                .unwrap()
                .iter()
                .any(|r| r["name"] == "wrong" && r["replay"]["property_violated"] == true),
            "{report}"
        );
        for (expr, diagnostic) in [
            ("Got(3)", "ambiguous"),
            ("@Got(3)", "ambiguous"),
            ("@Answer::Got(3, 7)", "expects 1"),
            ("@Answer::Got(true)", "expects `int`"),
        ] {
            let bad = source.replace("= Got(3);", &format!("= {expr};"));
            let (report, status) = raw_report(&bad, solver, &["--bounded-only"]);
            assert!(!status.success());
            assert_eq!(report["results"], serde_json::json!([]), "{report}");
            assert!(
                report["diagnostics"][0]["message"]
                    .as_str()
                    .unwrap()
                    .contains(diagnostic),
                "{report}"
            );
        }
    }
}

#[test]
fn private_system_action_calls_report_the_unsupported_operation() {
    for call in ["Bank::debit(10)", "debit(10)"] {
        for local in ["var amount = 10; b' = b + amount;", "b' = b + 10;"] {
            let source = format!("system Bank {{
                a: int = 100; b: int = 0;
                command transfer() when a >= 10 = {{ {call}; {local} }}
                action debit(n: int) = {{ a' = a - n; }}
            }}
            verify conserved [depth: 6] {{ assume {{ let k = Bank {{}}; stutter; }} assert always a + b == 100; }}
            scene moved {{ given {{ let k = Bank {{}}; }} when {{ k.transfer(); }} then {{ assert k.a == 90 and k.b == 10; }} }}");
            for solver in ["z3", "cvc5"] {
                let (report, status) = raw_report(&source, solver, &[]);
                assert!(!status.success());
                assert_eq!(report["results"], serde_json::json!([]), "{report}");
                let d = &report["diagnostics"][0];
                assert!(
                    d["message"]
                        .as_str()
                        .unwrap()
                        .contains("private system action `Bank::debit`"),
                    "{report}"
                );
                assert!(
                    !d["span"].is_null() && d["help"].as_str().unwrap().contains("command"),
                    "{report}"
                );
            }
        }
    }
}

#[test]
fn scalar_inequality_exact_loop_serves_scenes_and_system_checks() {
    let source = r"
        fn scan(n: int): int
          ensures result == (if n > 0 { n } else { 0 })
        {
          var i = 0;
          while i < n invariant i >= 0 and (i <= n or i == 0) decreases n - i {
            if i != n { i = i + 1; }
          }
          i
        }
        system Run { x: int = 3; command pick() = { x' = scan(x); } }
        verify stays [depth: 2] { assume { let r = Run {}; stutter; } assert always x == 3; }
        scene kept { given { let r = Run {}; } when { r.pick(); } then { assert r.x == 3; } }
        scene changed { given { let r = Run {}; } when { r.pick(); } then { assert r.x != 3; } }
    ";
    for solver in ["z3", "cvc5"] {
        for guard in ["not (i == n)", "i != n"] {
            let report = verify(&source.replace("i != n", guard), solver);
            assert_kind(&report, "scan", "fn_contract_proved");
            assert_kind(&report, "stays", "checked");
            assert_kind(&report, "kept", "scene_pass");
            assert_kind(&report, "changed", "scene_fail");
        }
        let bad = source.replace("n > 0 { n }", "n > 0 { n + 1 }");
        assert_kind(&verify(&bad, solver), "scan", "fn_contract_failed");
    }
}

#[test]
fn direct_atomic_system_branch_has_one_exact_transition() {
    let source = r"
        entity Marker { untouched: int = 41; }
        system Pair(markers: Store<Marker>) {
            x: int = 1;
            y: int = 0;
            command flip() when x == 1 = {
                if x == 1 { x' = 3; y' = x; } else { x' = 9; }
            }
        }
        verify exact [depth: 2] {
            assume { store markers: Marker[1]; let p = Pair { markers: markers }; stutter; }
            assert always ((x == 1 and y == 0) or (x == 3 and y == 1));
        }
    ";
    for solver in ["z3", "cvc5"] {
        assert_kind(&verify(source, solver), "exact", "checked");
        let report = verify(
            &source.replace("x == 3 and y == 1", "x == 4 and y == 1"),
            solver,
        );
        assert_kind(&report, "exact", "counterexample");
        let result = report["results"]
            .as_array()
            .unwrap()
            .iter()
            .find(|r| r["name"] == "exact")
            .unwrap();
        assert_eq!(result["replay"]["checked"], true, "{report}");
        let loop_body = source.replace("if x == 1 { x' = 3; y' = x; } else { x' = 9; }", "var n = 0; while n < 3 invariant n >= 0 and n <= 3 decreases 3 - n { n = n + 1; } x' = n; y' = x;");
        assert_kind(&verify(&loop_body, solver), "exact", "checked");
        let report = verify(
            &loop_body.replace("x == 3 and y == 1", "x == 4 and y == 1"),
            solver,
        );
        assert_kind(&report, "exact", "counterexample");
        let result = report["results"]
            .as_array()
            .unwrap()
            .iter()
            .find(|r| r["name"] == "exact")
            .unwrap();
        assert_eq!(result["replay"]["checked"], true, "{report}");
    }
}

#[test]
fn direct_atomic_system_controls_reject_redundant_terminators() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("terminator.ab");
    for control in [
        "if true { x' = 1; }",
        "while false invariant true decreases 0 { x' = 1; }",
    ] {
        std::fs::write(
            &path,
            format!("system S {{ x: int = 0; command run() = {{ {control}; }} }}"),
        )
        .unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_abide"))
            .arg("parse")
            .arg(&path)
            .output()
            .unwrap();
        assert!(
            !output.status.success(),
            "redundant control terminator was accepted: {control}"
        );
    }
}

#[test]
fn direct_atomic_bare_relations_are_not_discarded() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("constraint.ab");
    for body in ["false; x' = 1;", "var n = 0; x == 99; x' = n + 1;"] {
        std::fs::write(
            &path,
            format!("entity Cell {{ x: int = 0; action run() = {{ {body} }} }}"),
        )
        .unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_abide"))
            .arg("elaborate")
            .arg(&path)
            .output()
            .unwrap();
        assert!(
            !output.status.success(),
            "bare relation was discarded: {body}"
        );
    }
}

#[test]
fn direct_atomic_names_preserve_distinct_source_operations() {
    let source = r"
        entity A_B { x: int = 0; action c() = { if true { x' = 1; } } }
        entity A { x: int = 0; action B_c() = { if true { x' = 2; } } }
        system Runner(as_: Store<A>, abs: Store<A_B>) {
            command run() = { choose a: A where true { a.B_c(); } choose b: A_B where true { b.c(); } }
        }
        scene distinct {
            given { store aa: A[1]; store ab: A_B[1]; let s = Runner { as_: aa, abs: ab }; let a = one A in aa; let b = one A_B in ab; }
            when { s.run(); }
            then { assert a.x == 2 and b.x == 1; }
        }
    ";
    for solver in ["z3", "cvc5"] {
        assert_kind(&verify(source, solver), "distinct", "scene_pass");
        assert_kind(
            &verify(&source.replace("a.x == 2", "a.x == 3"), solver),
            "distinct",
            "scene_fail",
        );
        let noop = source
            .replace("if true", "if false")
            .replace("a.x == 2 and b.x == 1", "a.x == 0 and b.x == 0");
        assert_kind(&verify(&noop, solver), "distinct", "scene_pass");
    }
}

#[test]
fn direct_atomic_scheduler_reuses_the_original_scan() {
    let source = include_str!("fixtures/atomic_selection.ab");
    let start = source.find("  var best = -1;").unwrap();
    let end = source[start..].find("\n  best\n}").unwrap() + start;
    let computation = &source[start..end];
    let call_start = source.find("    chosen' = select(").unwrap();
    let call_end = source[call_start..].find("), 0, Set());").unwrap() + call_start;
    let queue = &source[call_start + "    chosen' = select(".len()..=call_end];
    let direct = format!("    var q = {queue};\n    var core = 0;\n    var completed: Set<int> = Set();\n{computation}\n    chosen' = best;");
    let source = source.replacen(
        &source[call_start..call_end + "), 0, Set());".len()],
        &direct,
        1,
    );
    let report = verify(&source, "z3");
    assert_kind(&report, "select", "fn_contract_proved");
    assert_kind(&report, "scheduler_choice", "checked");
    assert_kind(&report, "selected", "scene_pass");
    let report = verify(&source.replace("d.chosen == 0", "d.chosen == 1"), "z3");
    assert_kind(&report, "scheduler_choice", "counterexample");
    assert_kind(&report, "selected", "scene_fail");
}

#[test]
fn same_general_scheduler_selector_defines_atomic_transition_and_scene() {
    let source = include_str!("fixtures/atomic_selection.ab");
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver);
        assert_kind(&report, "select", "fn_contract_proved");
        assert_kind(&report, "scheduler_choice", "checked");
        assert_kind(&report, "selected", "scene_pass");
        let wrong = source.replace("d.chosen == 0", "d.chosen == 1");
        let report = verify(&wrong, solver);
        assert_kind(&report, "select", "fn_contract_proved");
        assert_kind(&report, "scheduler_choice", "counterexample");
        assert_kind(&report, "selected", "scene_fail");
        let replay = &report["results"]
            .as_array()
            .unwrap()
            .iter()
            .find(|row| row["name"] == "scheduler_choice")
            .unwrap()["replay"];
        assert_eq!(replay["checked"], true, "{replay}");
        assert_eq!(replay["property_violated"], true);
        assert_eq!(replay["steps"], 1);
    }
}

#[test]
fn collection_loop_computation_is_exact_on_both_solver_routes() {
    let source = r"
        fn score(q: Seq<int>, flag: bool): int
            ensures result == (if flag { #q } else { 2 * #q })
        {
            var answer = 0;
            var i = 0;
            while i < #q
                invariant i >= 0 and i <= #q
                invariant answer == (if flag { i } else { 2 * i })
                decreases #q - i
            {
                if flag { answer = answer + 1; } else { answer = answer + 2; }
                i = i + 1;
            }
            answer
        }
        entity Cell {
            value: int = 0;
            untouched: int = 41;
            action run(flag: bool) when value == 0 = {
                value' = score(Seq(value, value + 1, value + 2), flag);
            }
        }
        system Runner(cells: Store<Cell>) {
            command run_true() = { choose c: Cell where true { c.run(true); } }
            command run_false() = { choose c: Cell where true { c.run(false); } }
        }
        verify exact [depth: 2] {
            assume { store cells: Cell[1]; let runner = Runner { cells: cells }; stutter; }
            assert always all c: Cell in cells | (c.value == 0 or c.value == 3 or c.value == 6) and c.untouched == 41;
        }
        scene chosen {
            given { store cells: Cell[1]; let runner = Runner { cells: cells }; let c = one Cell in cells; }
            when { runner.run_false(); }
            then { assert c.value == 6 and c.untouched == 41; }
        }
    ";
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver);
        assert_kind(&report, "score", "fn_contract_proved");
        assert_kind(&report, "exact", "checked");
        assert_kind(&report, "chosen", "scene_pass");
        let wrong = source.replace("c.value == 6", "c.value == 9");
        let report = verify(&wrong, solver);
        assert_kind(&report, "exact", "counterexample");
        assert_kind(&report, "chosen", "scene_fail");
        let report = verify(&source.replace("answer + 2", "answer + 3"), solver);
        assert_kind(&report, "fn_score", "unprovable");
        assert!(
            report["results"][0]["hint"]
                .as_str()
                .unwrap()
                .contains("loop invariant is not preserved"),
            "{report}"
        );
        // The system targets are not checked against an unproved helper, and
        // each is reported as blocked rather than dropped.
        let results = report["results"].as_array().unwrap();
        assert_eq!(results.len(), 3, "{report}");
        for blocked in ["exact", "chosen"] {
            let result = results
                .iter()
                .find(|result| result["name"] == blocked)
                .unwrap_or_else(|| panic!("{blocked}: {report}"));
            assert_eq!(result["kind"], "unprovable", "{report}");
            let hint = result["hint"].as_str().unwrap();
            assert!(
                hint.contains("not checked") && hint.contains("`score`"),
                "{report}"
            );
        }
    }
}

#[test]
fn later_disabled_atomic_calls_cannot_hide_reached_faults() {
    let source = include_str!("fixtures/atomic_prefix_fault.ab");
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver);
        assert_kind(&report, "safe", "unprovable");
        assert_kind(&report, "attempt", "verification_error");
        assert!(
            report["results"][0].to_string().contains("division"),
            "{report}"
        );
        // A disabled earlier guard prevents reaching the fault. A defined
        // computation followed by a disabled guard has no completed outcome.
        for safe in [
            source.replace("c.bad(); c.blocked();", "c.blocked(); c.bad();"),
            source.replace("1 / value", "1 / (value + 1)"),
        ] {
            let report = verify(&safe, solver);
            assert_kind(&report, "safe", "checked");
            assert_kind(&report, "attempt", "scene_fail");
        }
        let invalid_call = format!(
            "fn require_positive(n: int): int requires n > 0 ensures result == n {{ n }}\n{}",
            source.replace("1 / value", "require_positive(value)")
        );
        let report = verify(&invalid_call, solver);
        assert_kind(&report, "require_positive", "fn_contract_proved");
        assert_kind(&report, "safe", "unprovable");
        assert_kind(&report, "attempt", "verification_error");
    }
}

#[test]
fn prefix_obligations_only_read_the_selected_receiver() {
    let source = include_str!("fixtures/atomic_selected_receiver.ab");
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver);
        assert_kind(&report, "safe", "checked");
        assert_kind(&report, "attempt", "scene_fail");
        let fault = source.replace("where c.value == 1", "where c.value == 0");
        let report = verify(&fault, solver);
        assert_kind(&report, "safe", "unprovable");
        assert_kind(&report, "attempt", "verification_error");
    }
}

#[test]
fn prefix_obligations_preserve_simultaneous_atomic_update_groups() {
    let source = include_str!("fixtures/atomic_simultaneous_group.ab");
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver);
        assert_kind(&report, "safe", "checked");
        let witness = source.replace(
            "(x == 1 and y == 0) or (x == 0 and y == 1)",
            "x == 1 and y == 0",
        );
        let report = verify(&witness, solver);
        assert_kind(&report, "safe", "counterexample");
        let result = &report["results"][0];
        assert_eq!(result["replay"]["checked"], true, "{report}");
        assert_eq!(result["replay"]["property_violated"], true, "{report}");
        let behavior = &result["evidence"]["payload"]["payload"]["payload"]["payload"]["behavior"];
        assert_eq!(
            behavior["transitions"].as_array().unwrap().len(),
            1,
            "{report}"
        );
        for (step, x, y) in [(0, 1, 0), (1, 0, 1)] {
            assert_eq!(
                behavior["states"][step]["system_fields"]["Pair"]["x"]["value"],
                x
            );
            assert_eq!(
                behavior["states"][step]["system_fields"]["Pair"]["y"]["value"],
                y
            );
            assert_eq!(
                behavior["states"][step]["entity_slots"][0]["state"]["fields"]["untouched"]
                    ["value"],
                41
            );
        }
        let fault = source.replace("1 / x", "1 / y");
        let report = verify(&fault, solver);
        assert_kind(&report, "safe", "unprovable");
    }
}

#[test]
fn unsupported_atomic_statements_do_not_claim_a_reachable_fault() {
    let source = include_str!("fixtures/atomic_prefix_fault.ab")
        .replace("c.bad(); c.blocked();", "c.value' = 1 / c.value; false;");
    for solver in ["z3", "cvc5"] {
        let report = verify(&source, solver);
        assert_kind(&report, "safe", "unprovable");
        let result = &report["results"][0];
        assert!(
            result.to_string().contains("assignment equality"),
            "{report}"
        );
        assert!(
            !result.to_string().contains("reachable division"),
            "{report}"
        );
    }
}

#[test]
fn discarded_command_returns_preserve_reached_definedness() {
    let source = include_str!("fixtures/atomic_return_fault.ab");
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver);
        assert_kind(&report, "safe", "unprovable");
        assert_kind(&report, "attempt", "verification_error");
        assert!(
            report["results"][0].to_string().contains("division"),
            "{report}"
        );
        for safe in [
            source.replace(
                "Calculator::compute(); Runner::blocked();",
                "Runner::blocked(); Calculator::compute();",
            ),
            source.replace("1 / divisor", "1 / (divisor + 1)"),
        ] {
            let report = verify(&safe, solver);
            assert_kind(&report, "safe", "checked");
            assert_kind(&report, "attempt", "scene_fail");
        }
    }
}

#[test]
fn scenes_and_verification_share_referenced_system_initial_values() {
    let source = include_str!("fixtures/atomic_return_initial.ab");
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver);
        assert_kind(&report, "safe", "checked");
        assert_kind(&report, "exact", "scene_pass");
        let report = verify(&source.replace("m.value == 1", "m.value == 2"), solver);
        assert_kind(&report, "safe", "counterexample");
        assert_kind(&report, "exact", "scene_fail");
        let report = verify(
            &source.replace("divisor: int = 0", "divisor: int = -1"),
            solver,
        );
        assert_kind(&report, "safe", "unprovable");
        assert_kind(&report, "exact", "verification_error");
    }
}

#[test]
fn direct_atomic_branch_preserves_exact_outcomes_and_frames() {
    let source = include_str!("fixtures/atomic_direct_body.ab");
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver);
        assert_kind(&report, "exact", "checked");
        assert_kind(&report, "chosen", "scene_pass");
        let wrong = source.replace("c.value == 6", "c.value == 9");
        let report = verify(&wrong, solver);
        assert_kind(&report, "exact", "counterexample");
        assert_kind(&report, "chosen", "scene_fail");
    }
}

#[test]
fn direct_atomic_value_expressions_cannot_mutate_shared_fields() {
    let source = include_str!("fixtures/atomic_direct_body.ab").replace(
        "value' = 3",
        "value' = if true { untouched = 0; 3 } else { 3 }",
    );
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("invalid.ab");
    std::fs::write(&path, source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("elaborate")
        .arg(path)
        .output()
        .unwrap();
    assert!(
        !output.status.success(),
        "hidden shared write accepted: {output:?}"
    );
}

#[test]
fn direct_atomic_loops_and_group_snapshots_are_exact() {
    let source = include_str!("fixtures/atomic_direct_groups.ab");
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver);
        assert_kind(&report, "exact", "checked");
        assert_kind(&report, "chosen", "scene_pass");
        let wrong = source.replace("c.x == 3", "c.x == 4");
        let report = verify(&wrong, solver);
        assert_kind(&report, "exact", "counterexample");
        assert_kind(&report, "chosen", "scene_fail");
        let counterexample = report["results"]
            .as_array()
            .unwrap()
            .iter()
            .find(|r| r["name"] == "exact")
            .unwrap();
        assert_eq!(counterexample["replay"]["checked"], true, "{report}");
        for bad in [
            source.replace("n = n + 1", "n = n"),
            source.replace("n <= 3", "n <= 2"),
        ] {
            let report = verify(&bad, solver);
            assert!(
                report["results"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|r| r["kind"] == "unprovable"),
                "{report}"
            );
            assert!(
                !report["results"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|r| r["kind"] == "checked" || r["kind"] == "scene_pass"),
                "{report}"
            );
        }
    }
}

#[test]
fn atomic_match_payload_scope_agrees_in_both_solvers_and_replay() {
    let source = r"
        enum Answer = Got { value: int };
        system Counter {
            total: int = 0;
            command run(saved: int) when saved == 7 = {
                let answer: Answer = @Got { value: 3 };
                match answer { Got { value: saved } => { total' = saved; } }
                total' = total + saved;
            }
        }
        verify no_clobber [depth: 2] {
            assume { let c = Counter {}; stutter; }
            assert always (total == 0 or total == 10);
        }
        verify wrong_claim [depth: 2] {
            assume { let c = Counter {}; stutter; }
            assert always (total == 0 or total == 6);
        }
        scene exact {
            given { let c = Counter {}; }
            when { c.run(7); }
            then { assert c.total == 10; }
        }
    ";
    let reports: Vec<_> = ["z3", "cvc5"]
        .into_iter()
        .map(|solver| (solver, verify(source, solver)))
        .collect();
    for (solver, report) in &reports {
        eprintln!("{solver}: {report}");
    }
    for (_, report) in reports {
        assert_kind(&report, "wrong_claim", "counterexample");
        assert_kind(&report, "no_clobber", "checked");
        assert_kind(&report, "exact", "scene_pass");
    }
}

#[test]
fn atomic_match_scope_false_claim_has_replayed_finite_counterexample() {
    let source = r"
        enum Answer = Got { value: bool };
        system Counter {
            total: bool = false; ran: bool = false;
            command invoke() = { Counter::run(true); }
            command run(saved: bool) when saved = {
                let answer: Answer = @Got { value: false };
                match answer { Got { value: saved } => { total' = saved; } }
                total' = saved; ran' = true;
            }
        }
        verify no_clobber [depth: 2] {
            assume { let c = Counter {}; stutter; }
            assert always (not ran or total);
        }
        verify wrong_claim [depth: 2] {
            assume { let c = Counter {}; stutter; }
            assert always not total;
        }
        scene exact {
            given { let c = Counter {}; }
            when { c.invoke(); }
            then { assert c.total and c.ran; }
        }
    ";
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver);
        assert_kind(&report, "wrong_claim", "counterexample");
        assert_kind(&report, "no_clobber", "checked");
        assert_kind(&report, "exact", "scene_pass");
        let result = report["results"]
            .as_array()
            .unwrap()
            .iter()
            .find(|r| r["name"] == "wrong_claim")
            .unwrap();
        assert_eq!(result["replay"]["checked"], true, "{report}");
        assert_eq!(result["replay"]["property_violated"], true, "{report}");
    }
}

#[test]
fn quantified_record_removal_preserves_each_surviving_job() {
    let source = include_str!("fixtures/record_removal.ab");
    // A wrong frame only at index 2 refutes any scheme checking just the
    // first two elements. Use integer elements for concrete model extraction.
    let wrong = source
        .split_once('\n')
        .unwrap()
        .1
        .replace("JobValue", "int")
        .replace("j >= 0", "j == 2")
        .replace("q[j+1]", "q[j]");
    for solver in ["z3", "cvc5"] {
        assert_kind(&verify(source, solver), "remove_at", "fn_contract_proved");
        assert_kind(&verify(&wrong, solver), "remove_at", "fn_contract_failed");
    }
}

#[test]
fn branch_list_removal_exposes_a_concrete_shift_error() {
    // An ordered branch list has to shift the suffix after deletion.
    let source = include_str!("fixtures/record_removal.ab")
        .replace("JobValue", "RefEntry")
        .replace(" id:", " ref_id:")
        .replace("priority:", "tip:")
        .replace("affinity:", "owners:")
        .replace("deps:", "reviewers:")
        .replace("remove_at", "remove_ref");
    for solver in ["z3", "cvc5"] {
        assert_kind(&verify(&source, solver), "remove_ref", "fn_contract_proved");
        let report = verify(&source.replace("q[j+1]", "q[j]"), solver);
        assert_kind(&report, "remove_ref", "fn_contract_failed");
        let inputs = &report["results"][0]["counterexample"];
        assert_eq!(inputs[0][0], "q");
        assert_eq!(inputs[1][0], "index");
        let index = inputs[1][1].as_str().unwrap().parse::<usize>().unwrap();
        let rendered = inputs[0][1].as_str().unwrap();
        assert!(!rendered.contains('?'), "{inputs}");
        let refs: Vec<_> = rendered
            .strip_prefix("[{owners: ")
            .unwrap()
            .strip_suffix("}]")
            .unwrap()
            .split("}, {owners: ")
            .collect();
        assert!(
            refs.iter().all(|row| row.starts_with('{')
                && row.contains("reviewers: {")
                && row.contains("ref_id: ")
                && row.contains("tip: ")),
            "{inputs}"
        );
        assert!(
            index < refs.len() && refs[index..].windows(2).any(|w| w[0] != w[1]),
            "{inputs}"
        );
    }
}

#[test]
fn git_deletion_observes_the_activated_repos_map() {
    let source = r#"
        entity Repo {
          refs: Map<string, int> = Map("master", 42, "feature", 42);
          action drop_ref(name: string) when refs[name] == refs["master"] = {
            refs' = refs[name := 0];
          }
        }
        system Git(repos: Store<Repo>) {
          command branch_delete(r: Repo) = { r.drop_ref("feature"); }
        }
        scene deleted {
          given { store repos: Repo[1]; activate {repo} in repos; let git = Git { repos: repos }; }
          when { git.branch_delete(repo); }
          then { assert repo.refs["master"] == 42; assert repo.refs["feature"] == 0; }
        }
    "#;
    for solver in ["z3", "cvc5"] {
        assert_kind(&verify(source, solver), "deleted", "scene_pass");
        let wrong = source.replace("== 0", "!= 0");
        assert_kind(&verify(&wrong, solver), "deleted", "scene_fail");
        let absent = source.replace(r#"repo.refs["feature"]"#, r#"repo.refs["missing"]"#);
        let report = verify(&absent, solver);
        assert_kind(&report, "deleted", "verification_error");
        assert!(
            report["results"][0]["reason"]
                .as_str()
                .unwrap()
                .contains("map key"),
            "{report}"
        );
    }
}

#[test]
fn impossible_initial_ancestry_is_disclosed_before_checking_deletion() {
    let git = include_str!("fixtures/recursive_guard.ab")
        .split_once("verify untouched")
        .unwrap()
        .0;
    let source = format!(
        r"{git}
verify second [depth: 1] {{
  assume {{ store repos: Repo[2]; activate {{first, second}} in repos; let git = Git {{ repos: repos }}; assume second.parent[4] == 2; stutter; }}
  assert always (first.deleted or not second.deleted);
}}"
    );
    for solver in ["z3", "cvc5"] {
        let (report, status) = run_verify(&source, solver);
        assert_kind(&report, "merged", "scene_pass");
        assert_kind(&report, "reaches", "fn_contract_proved");
        assert_kind(&report, "second", "verification_error");
        let row = report["results"]
            .as_array()
            .unwrap()
            .iter()
            .find(|r| r["name"] == "second")
            .unwrap();
        assert_eq!(row["category"], "invalid_input", "{row}");
        assert_eq!(row["phase"], "initial_state", "{row}");
        assert_eq!(row["backend"], solver);
        assert!(
            row["reason"].as_str().unwrap().contains("no initial state"),
            "{row}"
        );
        assert!(!status.success());
        let feasible = verify(&source.replace("parent[4] == 2", "parent[4] == 3"), solver);
        assert_kind(&feasible, "second", "counterexample");
        let row = feasible["results"]
            .as_array()
            .unwrap()
            .iter()
            .find(|r| r["name"] == "second")
            .unwrap();
        assert_eq!(row["replay"]["property_violated"], true);
        assert_eq!(row["replay"]["steps"], 1);
    }
}

#[test]
fn impossible_initial_scope_is_distinct_from_deadlock_and_depth_zero() {
    let source = r"
system Counter {
  n: int = 0;
  command tick() when n > 0 = { n' = n + 1; }
}
verify conflict [depth: 1] { assume { let c = Counter {}; assume c.n == 1; stutter; } assert always false; }
verify contradiction [depth: 1] { assume { let c = Counter {}; assume c.n == 0; assume c.n == 1; no stutter; } assert always false; }
verify stuck [depth: 1] { assume { let c = Counter {}; assume c.n == 0; no stutter; } assert always true; }
verify valid [depth: 1] { assume { let c = Counter {}; assume c.n == 0; stutter; } assert always n == 0; }
verify wrong [depth: 1] { assume { let c = Counter {}; assume c.n == 0; stutter; } assert always false; }
verify zero [depth: 0] { assume { let c = Counter {}; assume c.n == 1; no stutter; } assert always true; }
verify frontier [depth: 0] { assume { let c = Counter {}; assume c.n == 0; no stutter; } assert always true; }
";
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver);
        for name in ["contradiction", "conflict", "zero"] {
            assert_kind(&report, name, "verification_error");
            let row = report["results"]
                .as_array()
                .unwrap()
                .iter()
                .find(|r| r["name"] == name)
                .unwrap();
            assert_eq!(row["category"], "invalid_input", "{row}");
            assert_eq!(row["phase"], "initial_state", "{row}");
            assert!(row.get("evidence").is_none());
        }
        assert_kind(&report, "stuck", "deadlock");
        assert_kind(&report, "frontier", "checked");
        assert_kind(&report, "valid", "checked");
        assert_kind(&report, "wrong", "counterexample");
    }
}

#[test]
fn impossible_initial_predicate_without_a_system_is_reported() {
    let source = r"
verify empty [depth: 0] { assume { assume false; } assert true; }
verify valid [depth: 0] { assume { assume true; } assert true; }
verify wrong [depth: 0] { assume { assume true; } assert false; }
";
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver);
        assert_kind(&report, "empty", "verification_error");
        assert_eq!(report["results"][0]["phase"], "initial_state");
        assert_kind(&report, "valid", "checked");
        assert_kind(&report, "wrong", "counterexample");
    }
}

#[test]
fn initial_arithmetic_must_be_defined_before_using_the_predicate() {
    let source = r"
system S { n: int = 0; command tick() = { n' = n + 1; } }
verify division [depth: 1] { assume { let s = S {}; assume 1 / s.n == 0; stutter; } assert always true; }
verify remainder [depth: 0] { assume { let s = S {}; assume 1 % s.n != 1 % s.n; no stutter; } assert always true; }
verify guarded [depth: 1] { assume { let s = S {}; assume s.n != 0 implies 1 / s.n == 0; stutter; } assert always n >= 0; }
";
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver);
        for name in ["division", "remainder"] {
            assert_kind(&report, name, "unprovable");
            let row = report["results"]
                .as_array()
                .unwrap()
                .iter()
                .find(|r| r["name"] == name)
                .unwrap();
            assert!(
                row["hint"]
                    .as_str()
                    .unwrap()
                    .contains("division/modulo by zero"),
                "{row}"
            );
        }
        assert_kind(&report, "guarded", "checked");
    }
}

#[test]
fn verify_reads_the_activated_repository_through_deletion() {
    let source = include_str!("fixtures/recursive_guard.ab")
        .split_once("verify untouched")
        .unwrap()
        .0;
    let check = r"
verify ancestry [depth: 1] {
  assume { store repos: Repo[1]; activate {r} in repos; let git = Git { repos: repos }; stutter; }
  assert always r.parent[4] == 3;
}
";
    for solver in ["z3", "cvc5"] {
        let report = verify(&format!("{source}{check}"), solver);
        assert_kind(&report, "merged", "scene_pass");
        assert_kind(&report, "ancestry", "checked");
        for missing in [
            check.replace("parent[4] == 3", "parent[9] == 0"),
            check.replace("stutter;", "assume r.parent[9] == 0; stutter;"),
        ] {
            let report = verify(&format!("{source}{missing}"), solver);
            assert_kind(&report, "ancestry", "unprovable");
            assert!(
                report
                    .to_string()
                    .contains("map key can be absent for r.parent[9] at state 0"),
                "{report}"
            );
        }
    }
}

#[test]
fn empty_archive_does_not_exclude_an_active_repository_in_another_store() {
    let source = include_str!("fixtures/recursive_guard.ab")
        .split_once("verify untouched")
        .unwrap()
        .0;
    for solver in ["z3", "cvc5"] {
        for (activation, read) in [
            ("activate {second} in repos;", "second.parent[4] == 3"),
            ("", "(all x: Repo in repos | x.parent[4] == 3)"),
        ] {
            let case = format!(
                r"{source}
verify archive_present [depth: 1] {{
  assume {{ store archive: Repo[0..1]; store repos: Repo[1]; {activation} let git = Git {{ repos: repos }}; stutter; }}
  assert always ({read} and (exists a: Repo in archive | true));
}}"
            );
            let report = verify(&case, solver);
            assert_kind(&report, "archive_present", "counterexample");
            let result = report["results"]
                .as_array()
                .unwrap()
                .iter()
                .find(|r| r["name"] == "archive_present")
                .unwrap();
            assert_eq!(result["replay"]["property_violated"], true, "{result}");
            let slots = result
                .pointer("/evidence/payload/payload/payload/payload/behavior/states/0/entity_slots")
                .unwrap_or_else(|| panic!("{result}"))
                .as_array()
                .unwrap();
            for (slot, active) in [(0, false), (1, true)] {
                let repo = slots
                    .iter()
                    .find(|r| r["slot_ref"]["slot"] == slot)
                    .unwrap();
                assert_eq!(repo["state"]["active"], active, "{result}");
            }
        }
    }
}

#[test]
fn activated_repository_replay_preserves_slot_and_store_offsets() {
    let source = include_str!("fixtures/recursive_guard.ab")
        .split_once("verify untouched")
        .unwrap()
        .0;
    for solver in ["z3", "cvc5"] {
        for stores in [
            "store repos: Repo[2]; activate {first, second} in repos;",
            "store archive: Repo[1]; store repos: Repo[1]; activate {first} in archive; activate {second} in repos;",
        ] {
            for predicate in [
                "first.deleted or not second.deleted",
                "second.parent[4] == 3 and (first.deleted or not second.deleted)",
            ] {
                let case = format!(r"{source}
verify untouched [depth: 1] {{
  assume {{ {stores} let git = Git {{ repos: repos }}; assume second.parent[4] == 3; stutter; }}
  assert always ({predicate});
}}");
                let report = verify(&case, solver);
                assert_kind(&report, "untouched", "counterexample");
                let result = report["results"].as_array().unwrap().iter()
                    .find(|r| r["name"] == "untouched").unwrap();
                assert_eq!(result["replay"]["checked"], true, "{result}");
                assert_eq!(result["replay"]["property_violated"], true);
                assert_eq!(result["replay"]["steps"], 1);
                let slots = result.pointer("/evidence/payload/payload/payload/payload/behavior/states/1/entity_slots")
                    .unwrap_or_else(|| panic!("{result}")).as_array().unwrap();
                for (slot, deleted) in [(0, false), (1, true)] {
                    let repo = slots.iter().find(|r| r["slot_ref"]["slot"] == slot).unwrap();
                    assert_eq!(repo["state"]["fields"]["deleted"]["value"], deleted, "{result}");
                }
            }
        }
    }
}

#[test]
fn recursive_branch_deletion_guard_follows_exactly_the_requested_links() {
    let source = include_str!("fixtures/recursive_guard.ab");
    let updated = source.replace("Map(4, 3, 3, 2, 2, 1)", "Map(4, 3)[3 := 2][2 := 1]");
    for solver in ["z3", "cvc5"] {
        for source in [source, updated.as_str()] {
            for (target, fuel, verdict) in [
                (4, 0, "scene_pass"),
                (1, 3, "scene_pass"),
                (1, 2, "scene_fail"),
                (9, 4, "scene_fail"),
            ] {
                let case = source.replace("tip, 1, 3", &format!("tip, {target}, {fuel}"));
                let report = verify(&case, solver);
                assert_kind(&report, "reaches", "fn_contract_proved");
                assert_kind(&report, "merged", verdict);
                if verdict == "scene_pass" {
                    assert_kind(&report, "untouched", "counterexample");
                    let replay = &report["results"]
                        .as_array()
                        .unwrap()
                        .iter()
                        .find(|r| r["name"] == "untouched")
                        .unwrap()["replay"];
                    assert_eq!(replay["checked"], true, "{replay}");
                    assert_eq!(replay["property_violated"], true, "{replay}");
                    assert_eq!(replay["steps"], 1);
                } else {
                    assert_kind(&report, "untouched", "checked");
                }
            }
        }
        let updated = updated.split_once("verify untouched").unwrap().0;
        assert_kind(&verify(updated, solver), "merged", "scene_pass");
        let symbolic = updated.replace("tip, 1, 3", "tip, 1, tip");
        let report = verify(&symbolic, solver);
        assert_kind(&report, "merged", "verification_error");
        let rejected = report["results"]
            .as_array()
            .unwrap()
            .iter()
            .find(|r| r["name"] == "merged")
            .unwrap();
        assert_eq!(rejected["category"], "unsupported");
        assert!(
            rejected["reason"]
                .as_str()
                .unwrap()
                .contains("recursive or excessively deep"),
            "{rejected}"
        );
    }
}

//! One actual algorithm must serve proof and atomic-transition clients.
use serde_json::Value;
use std::process::Command;

fn verify(source: &str, solver: &str) -> Value {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("atomic.ab");
    std::fs::write(&path, source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("verify")
        .arg(path)
        .args([
            "--bounded-only",
            "--solver",
            solver,
            "--timeout",
            "15",
            "--report",
            "json",
        ])
        .arg(dir.path())
        .output()
        .unwrap();
    let text = std::fs::read_to_string(dir.path().join("atomic.report.json"))
        .unwrap_or_else(|error| panic!("{error}: {output:?}"));
    let report: Value = serde_json::from_str(&text).unwrap();
    assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
    report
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
    // This original quantified record/set selector currently proves on Z3.
    // CVC5 times out on the original contract alone, including on the frozen
    // pre-migration compiler; that proof-cost limitation is tracked separately.
    // The shared finite-computation bridge is exercised on both solvers below.
    let report = verify(source, "z3");
    assert_kind(&report, "select", "fn_contract_proved");
    assert_kind(&report, "scheduler_choice", "checked");
    assert_kind(&report, "selected", "scene_pass");
    let wrong = source.replace("d.chosen == 0", "d.chosen == 1");
    let report = verify(&wrong, "z3");
    assert_kind(&report, "scheduler_choice", "counterexample");
    assert_kind(&report, "selected", "scene_fail");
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
        assert_eq!(report["results"].as_array().unwrap().len(), 1, "{report}");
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

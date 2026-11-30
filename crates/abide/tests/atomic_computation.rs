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

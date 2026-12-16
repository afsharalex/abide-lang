//! Contract checking and proof reuse across functions and operations.
//!
//! A checked summary may be reused only under the domain, assumptions and
//! termination evidence that its own proof established. Mutated callees,
//! admitted prerequisites and invalid caller inputs must never authorize a
//! downstream proof.
use serde_json::Value;
use std::process::Command;

fn verify(source: &str, solver: &str) -> Value {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("contracts.ab");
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
    let text = std::fs::read_to_string(dir.path().join("contracts.report.json"))
        .unwrap_or_else(|error| panic!("{error}: {output:?}"));
    let report: Value = serde_json::from_str(&text).unwrap();
    assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
    report
}

fn result<'a>(report: &'a Value, name: &str) -> &'a Value {
    report["results"]
        .as_array()
        .unwrap()
        .iter()
        .find(|result| result["name"] == name || result["name"] == format!("fn_{name}"))
        .unwrap_or_else(|| panic!("missing {name}: {report}"))
}

fn assert_kind(report: &Value, name: &str, expected: &str) {
    assert_eq!(result(report, name)["kind"], expected, "{report}");
}

#[test]
fn initial_system_assumptions_constrain_only_the_first_state() {
    for solver in ["z3", "cvc5"] {
        for (ty, initial, zero) in [("int", "7", "0"), ("real", "1.0 / 3.0", "0.0")] {
            for read in ["x", "n.x"] {
                let source = format!("
                    system Numbers {{ x: {ty}; command step() = {{ x' = x; }} }}
                    verify preserved [depth: 1] {{ assume {{ let n = Numbers {{}}; assume {read} == {initial}; stutter; }}
                        assert always x == {initial}; }}
                    verify wrong [depth: 1] {{ assume {{ let n = Numbers {{}}; assume {read} == {initial}; stutter; }}
                        assert always x == {zero}; }}");
                let report = verify(&source, solver);
                assert_kind(&report, "preserved", "checked");
                let changed = verify(&source.replace("x' = x", &format!("x' = {zero}")), solver);
                for (report, name) in [(&report, "wrong"), (&changed, "preserved")] {
                    let hit = result(report, name);
                    assert_eq!(hit["kind"], "counterexample", "{source} {report}");
                    assert_eq!(hit["replay"]["checked"], true, "{report}");
                    assert_eq!(hit["replay"]["property_violated"], true);
                    // BMC returns the entire depth-one prefix even when the
                    // initial state already violates the assertion.
                    assert_eq!(hit["replay"]["steps"], 1);
                    let states = hit
                        .pointer("/evidence/payload/payload/payload/payload/behavior/states")
                        .unwrap();
                    let start = &states[0]["system_fields"]["Numbers"]["x"];
                    let end = &states[1]["system_fields"]["Numbers"]["x"];
                    assert_eq!(start["kind"], ty);
                    if ty == "int" {
                        assert_eq!(start["value"], 7);
                    } else {
                        assert!(
                            matches!(start["value"].as_str(), Some("(/ 1.0 3.0)" | "(/ 1 3)")),
                            "{start}"
                        );
                    }
                    if name == "wrong" {
                        assert_eq!(end, start);
                    } else if ty == "int" {
                        assert_eq!(end["value"], 0);
                    } else {
                        assert_eq!(end["value"], "0.0");
                    }
                }
            }
        }
    }
}

#[test]
fn initial_system_assumptions_distinguish_same_named_fields() {
    for solver in ["z3", "cvc5"] {
        let source = "
            system A { x: int; command keep() = { x' = x; } }
            system B { x: int; command keep() = { x' = x; } }
            verify v [depth: 1] { assume { let a = A {}; let b = B {}; assume a.x == 3; assume b.x == 7; stutter; }
                 assert always (a.x == 3 and b.x == 7); }";
        assert_kind(&verify(source, solver), "v", "checked");
        let swapped = verify(
            &source.replace("a.x == 3 and b.x == 7", "a.x == 7 and b.x == 3"),
            solver,
        );
        assert_kind(&swapped, "v", "counterexample");
        assert_eq!(
            result(&swapped, "v")["replay"]["checked"],
            true,
            "{swapped}"
        );
        let ambiguous = verify(&source.replace("assume a.x", "assume x"), solver);
        assert_kind(&ambiguous, "v", "unprovable");
        assert!(
            result(&ambiguous, "v")["hint"]
                .as_str()
                .unwrap()
                .contains("ambiguous system field"),
            "{ambiguous}"
        );
    }
}

#[test]
fn mixed_real_branches_prove_and_replay_at_the_common_sort() {
    for solver in ["z3", "cvc5"] {
        let functions = "
            fn mixed(flag: bool): real ensures result == (if flag { 0.5 } else { 1.25 }) {
                (if flag { 1 } else { 2.5 }) / 2
            }
            fn reversed(flag: bool): real ensures result == (if flag { 1.25 } else { 0.5 }) {
                let n = if flag { 2.5 } else { 1 } in n / 2
            }
            fn guarded(n: int): real ensures result == (if n == 1 { 0.5 } else { 1.25 }) {
                (match n { k if k == 1 => k
                    _ => 2.5 }) / 2
            }";
        let valid = verify(functions, solver);
        let invalid = verify(&functions.replace("0.5", "0.0"), solver);
        for name in ["mixed", "reversed", "guarded"] {
            assert_kind(&valid, name, "fn_contract_proved");
            assert_kind(&invalid, name, "fn_contract_failed");
        }
        let model = "
            system S { x: real = 0.0; command step() = { x' = (if x == 0.0 { 1 } else { 2.5 }) / 2; } }
            verify halves [depth: 2] { assume { let s = S {}; stutter; } assert always s.x <= 1.25; }
            verify wrong [depth: 2] { assume { let s = S {}; stutter; } assert always s.x <= 0.5; }
            scene half { given { let s = S {}; } when { s.step(); } then { assert s.x == 0.5; } }";
        let report = verify(model, solver);
        assert_kind(&report, "halves", "checked");
        assert_kind(&report, "half", "scene_pass");
        assert_kind(&report, "wrong", "counterexample");
        let replay = &result(&report, "wrong")["replay"];
        assert_eq!(replay["checked"], true, "{report}");
        assert_eq!(replay["property_violated"], true);
        assert_eq!(replay["steps"], 2);
    }
}

#[test]
fn mixed_real_branches_execute_exactly_in_simulation() {
    let model = "system S { x: real = 0.0; command step() = { x' = (if x == 0.0 { 1 } else { 2.5 }) / 2; } }
        verify halves [depth: 2] { assume { let s = S {}; } assert always x <= 1.25; }";
    let run = simulate(model, "S", "2").unwrap();
    assert!(run.contains("1.25") || run.contains("5/4"), "{run}");
}

#[test]
fn command_guards_resolve_receiver_queries_and_predicates() {
    for solver in ["z3", "cvc5"] {
        for (declaration, call) in [
            ("derived pos = x > 0", "pos"),
            ("query pos() = x > 0", "pos()"),
            ("pred pos() = x > 0", "pos()"),
            ("query pos(limit: int) = x > limit", "pos(0)"),
            ("pred pos(limit: int) = x > limit", "pos(0)"),
        ] {
            let model=format!("module Q;
                system S() {{ x: int = 0; {declaration};
                    command inc() when not {call} = {{ x' = x + 1; }} }}
                verify v [depth: 3] {{ assume {{ let s = S {{}}; }} assert always s.x <= 1; }}
                verify reaches [depth: 3] {{ assume {{ let s = S {{}}; }} assert always s.x <= 0; }}");
            let report = verify(&model, solver);
            assert_kind(&report, "v", "checked");
            assert_kind(&report, "reaches", "counterexample");
            let replay = &result(&report, "reaches")["replay"];
            assert_eq!(replay["checked"], true, "{report}");
            assert_eq!(replay["property_violated"], true);
        }
    }
}

#[test]
fn query_guard_cannot_capture_a_callers_parameter() {
    for solver in ["z3", "cvc5"] {
        for kind in ["query", "pred"] {
            for param in ["y", "x"] {
                let input = format!(
                    "module Q;
                    system S {{ x: int = 0; {kind} pos() = x > 0;
                        command inc({param}: int) when {param} == 7 and not pos() = {{ x' = 2; }} }}
                    verify v [depth: 3] {{ assume {{ let s = S {{}}; }} assert always s.x <= 1; }}"
                );
                let report = verify(&input, solver);
                assert_kind(&report, "v", "counterexample");
                let replay = &result(&report, "v")["replay"];
                assert_eq!(replay["checked"], true, "{report}");
                assert_eq!(replay["property_violated"], true);
                let disabled = verify(
                    &input
                        .replace("x: int = 0", "x: int = 1")
                        .replace("== 7", "== 0"),
                    solver,
                );
                assert_kind(&disabled, "v", "checked");
            }
        }
    }
}

#[test]
fn simulation_resolves_query_guard_and_same_owner_alias() {
    for kind in ["query", "pred"] {
        let source = format!(
            "system S {{ x: int = 0; {kind} pos() = x > 0;
            command inc() when not pos() = {{ x' = x + 1; }} }}
            verify v [depth: 2] {{ assume {{ let s = S {{}}; }} assert always s.x <= 1; }}"
        );
        let trace = simulate(&source, "S", "1").unwrap();
        assert!(trace.contains("inc"), "{trace}");
    }
}

#[test]
fn assignment_target_stays_a_field_when_argument_has_same_name() {
    for solver in ["z3", "cvc5"] {
        for param in ["y", "x"] {
            let input = format!(
                "system S {{ x: int = 0;
                command inc({param}: int) when {param} == 7 = {{ x' = 2; }} }}
                verify v [depth: 3] {{ assume {{ let s = S {{}}; }} assert always s.x <= 1; }}"
            );
            let report = verify(&input, solver);
            assert_kind(&report, "v", "counterexample");
            assert_eq!(
                result(&report, "v")["replay"]["property_violated"],
                true,
                "{report}"
            );
            assert_kind(
                &verify(&input.replace("x' = 2", "x' = 1"), solver),
                "v",
                "checked",
            );
        }
    }
}

#[test]
fn entity_guard_reads_module_constants_and_respects_shadowing() {
    for solver in ["z3", "cvc5"] {
        for (module, local, max) in [
            ("module Q;", "", 3),
            ("", "", 3),
            ("module Q;", "LIMIT: int = 2;", 2),
        ] {
            let input=format!("{module}
                const LIMIT = 3;
                entity C {{ identity id; n: int = 0; {local} action inc() when n < LIMIT = {{ n' = n + 1; }} }}
                system S(cs: Store<C>) {{ command inc(c: C) = {{ c.inc(); }} }}
                verify bounded [depth: 4] {{ assume {{ store cs: C[1]; let s = S {{ cs: cs }}; }} assert always all c: C | c.n <= {max}; }}
                verify reaches [depth: 4] {{ assume {{ store cs: C[1]; let s = S {{ cs: cs }}; }} assert always all c: C | c.n < {max}; }}");
            let report = verify(&input, solver);
            assert_kind(&report, "bounded", "checked");
            assert_kind(&report, "reaches", "counterexample");
            let replay = &result(&report, "reaches")["replay"];
            assert_eq!(replay["checked"], true, "{report}");
            assert_eq!(replay["property_violated"], true);
        }
    }
}

#[test]
fn primed_assertions_check_real_edges_and_last_state_separately() {
    let input = "
        system S { n: int = 0; command inc() = { n' = n + 1; } }
        verify monotone [depth: 3] { assume { let s = S {}; stutter; } assert always n' >= n; }
        verify strict [depth: 3] { assume { let s = S {}; stutter; } assert always n' > n; }
        verify last_edge [depth: 3] { assume { let s = S {}; stutter; } assert always n' <= 2; }
        verify last_state [depth: 3] { assume { let s = S {}; stutter; } assert always n' >= n; assert always n <= 2; }
        verify exact [depth: 3] { assume { let s = S {}; no stutter; } assert always n' == n + 1; }
        verify together [depth: 3] { assume { let s = S {}; no stutter; } assert always (n' > n and n < 3); }
        verify initial [depth: 0] { assume { let s = S {}; stutter; } assert always n' != n; }
        verify zero [depth: 0] { assume { let s = S {}; stutter; } assert always n' != n; assert always n != 0; }
        verify mixed [depth: 3] { assume { let s = S {}; stutter; } assert eventually n' > n; }";
    for solver in ["z3", "cvc5"] {
        let report = verify(input, solver);
        for name in ["monotone", "exact", "initial", "together"] {
            assert_kind(&report, name, "checked");
        }
        assert!(
            result(&report, "initial")["method"]
                .as_str()
                .is_some_and(|m| m.contains("no transitions")),
            "{report}"
        );
        for name in ["strict", "last_edge", "last_state", "zero"] {
            assert_kind(&report, name, "counterexample");
            let replay = &result(&report, name)["replay"];
            assert_eq!(replay["checked"], true, "{report}");
            assert_eq!(replay["property_violated"], true, "{report}");
        }
        assert_kind(&report, "mixed", "unprovable");
        assert!(result(&report, "mixed").to_string().contains("primed"));
    }
}

#[test]
fn primed_entity_fields_preserve_slots_and_partial_lookup() {
    let input = "module Q;
        entity C { identity id; n: int = 0; m: Map<int, int> = Map(); action inc() = { n' = n + 1; m' = m[1 := n + 1]; } }
        system S(cs: Store<C>) { command inc(c: C) = { c.inc(); } }
        verify monotone [depth: 3] { assume { store cs: C[1]; let s = S { cs: cs }; } assert always all c: C | c.n' >= c.n; }
        verify frozen [depth: 3] { assume { store cs: C[1]; let s = S { cs: cs }; } assert always all c: C | c.n' == c.n; }
        verify absent [depth: 3] { assume { store cs: C[1]; let s = S { cs: cs }; } assert always all c: C | c.m'[1] >= c.m[1]; }";
    for solver in ["z3", "cvc5"] {
        let report = verify(input, solver);
        assert_kind(&report, "monotone", "checked");
        assert_kind(&report, "frozen", "counterexample");
        assert_eq!(
            result(&report, "frozen")["replay"]["property_violated"],
            true,
            "{report}"
        );
        assert_kind(&report, "absent", "unprovable");
        assert!(
            result(&report, "absent").to_string().contains("map key"),
            "{report}"
        );
    }
}

#[test]
fn scheduler_planning_samples_the_actual_comprehension() {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples/task-scheduler/checks/planning.ab");
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("run")
        .arg(path)
        .args([
            "--steps",
            "4",
            "--slots",
            "2",
            "--system",
            "SchedulerPlanning::Planning",
            "--seed",
            "7",
        ])
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    let run = String::from_utf8(output.stdout).unwrap();
    assert!(
        run.contains("steps: 4/4") && run.contains("sampled assertions: no violations found"),
        "{run}"
    );
    for slot in 0..2 {
        for change in [
            "<absent> -> {1 -> 10, 2 -> 20}",
            "{1 -> 10, 2 -> 20} -> {1 -> 15, 2 -> 20}",
        ] {
            assert!(
                run.contains(&format!("QueuePolicy[{slot}].tenant_limits: {change}")),
                "{run}"
            );
        }
    }
}

#[test]
fn finite_comprehension_samples_match_bounded_verdicts() {
    for (expected, valid) in [("Set(6,4)", true), ("Set(6,2)", false)] {
        let model=format!("system S {{ n:int=0; command inc() = {{ n' = n+1; }} }}
            verify image [depth:2] {{ assume {{ let s = S {{}}; }} assert {{ x * 2 | x in Set(1,2,3) where x > 1 }} == {expected}; }}");
        for solver in ["z3", "cvc5"] {
            assert_kind(
                &verify(&model, solver),
                "image",
                if valid { "checked" } else { "counterexample" },
            );
        }
        let trace = simulate(&model, "S", "2").unwrap();
        if valid {
            assert!(
                trace.contains("sampled assertions: no violations found"),
                "{trace}"
            );
        } else {
            for step in 0..=2 {
                assert!(
                    trace.contains(&format!("image assert #1 failed at state {step}")),
                    "{trace}"
                );
            }
        }
    }
}

#[test]
fn sampled_sets_ignore_order_and_duplicates_and_check_membership() {
    let model = "system S { n:int=0; command inc() = { n' = n+1; } }
        verify sets [depth:2] { assume { let s = S {}; }
          assert Set(4,6) == Set(6,4);
          assert #Set(4,6,4) == 2;
          assert Set(4,6) != Set(6,3);
          assert 4 in Set(6,4);
          assert not (3 in Set(6,4)); }";
    for solver in ["z3", "cvc5"] {
        assert_kind(&verify(model, solver), "sets", "checked");
    }
    let trace = simulate(model, "S", "2").unwrap();
    assert!(
        trace.contains("sampled assertions: no violations found"),
        "{trace}"
    );
}

fn assert_not_proved(report: &Value, name: &str) {
    let kind = &result(report, name)["kind"];
    assert_ne!(kind, "fn_contract_proved", "{report}");
    assert_ne!(kind, "proved", "{report}");
}

fn simulate(source: &str, system: &str, steps: &str) -> Result<String, String> {
    simulate_with_slots(source, system, steps, "1")
}

fn simulate_with_slots(
    source: &str,
    system: &str,
    steps: &str,
    slots: &str,
) -> Result<String, String> {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("contracts.ab");
    let trace = dir.path().join("run.json");
    std::fs::write(&path, source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("run")
        .arg(path)
        .args([
            "--system",
            system,
            "--steps",
            steps,
            "--slots",
            slots,
            "--trace-artifact",
        ])
        .arg(&trace)
        .output()
        .unwrap();
    if output.status.success() {
        assert!(trace.exists());
        Ok(String::from_utf8(output.stdout).unwrap())
    } else {
        assert!(!trace.exists(), "failed simulation published a trace");
        assert!(output.stdout.is_empty(), "{output:?}");
        Err(String::from_utf8(output.stderr).unwrap())
    }
}

#[test]
fn simulation_ensures_checks_the_actual_transition_before_reporting_success() {
    let source = "system Counter { serial: int = 0;
        command tick() ensures serial' == 9 = { serial' = 8; }
    }
    verify v [depth: 1] { assume { let c = Counter {}; } assert always serial >= 0; }";
    let constant = source.replace("serial' == 9", "serial' == serial + 8");
    let valid = constant.replace("serial' = 8;", "serial' = serial + 8;");
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver);
        assert_kind(&report, "v", "unprovable");
        assert!(result(&report, "v")["hint"]
            .as_str()
            .unwrap()
            .contains("operation postcondition failed: Counter::tick"));
        assert_kind(&verify(&valid, solver), "v", "checked");
    }
    let error = simulate(source, "Counter", "1").unwrap_err();
    assert!(
        error.contains("operation postcondition failed: Counter::tick"),
        "{error}"
    );
    // A constant assignment satisfies the increment only on the first step.
    assert!(simulate(&constant, "Counter", "1")
        .unwrap()
        .contains("serial: 0 -> 8"));
    assert!(simulate(&constant, "Counter", "2")
        .unwrap_err()
        .contains("operation postcondition failed: Counter::tick"));
    let trace = simulate(&valid, "Counter", "2").unwrap();
    assert!(
        trace.contains("serial: 0 -> 8") && trace.contains("serial: 8 -> 16"),
        "{trace}"
    );
}

#[test]
fn simulation_ensures_delegated_calls_have_distinct_snapshots_and_results() {
    let source = "system Worker {
        serial: int = 2;
        command add(n: int) -> int when serial < 6
            ensures serial' == serial + n and result == serial'
        = { serial' = serial + n; return serial; }
    }
    system Caller {
        value: int = 0;
        command tick() ensures value' == 6 = {
            Worker::add(2);
            let got = Worker::add(2);
            value' = got;
        }
    }
    verify v [depth: 1] { assume { let c = Caller {}; } assert always (value == 0 or value == 6); }";
    let bad = source.replace("result == serial'", "result == serial' and result <= 5");
    for solver in ["z3", "cvc5"] {
        assert_kind(&verify(source, solver), "v", "checked");
        let report = verify(&bad, solver);
        assert_kind(&report, "v", "unprovable");
        assert!(result(&report, "v")["hint"]
            .as_str()
            .unwrap()
            .contains("operation postcondition failed: Worker::add"));
    }
    let trace = simulate(source, "Caller", "1").unwrap();
    assert!(
        trace.contains("serial: 2 -> 6") && trace.contains("value: 0 -> 6"),
        "{trace}"
    );
    let error = simulate(&bad, "Caller", "1").unwrap_err();
    assert!(
        error.contains("Caller::tick")
            && error.contains("operation postcondition failed: Worker::add"),
        "{error}"
    );
}

const TWO_CALLS: &str = "entity Cell {
        value: int = 0;
        action add(n: int) ensures value' == value + n and value' <= 4 = { value' = value + n; }
    }
    system Caller(cells: Store<Cell>) {
        ready: bool = false;
        command init() when not ready = { create Cell {} ready' = true; }
        command twice() when ready = { choose c: Cell where true { c.add(2); c.add(2); } }
    }";

#[test]
fn repeated_action_postconditions_use_each_private_completion() {
    let model = format!("{TWO_CALLS}
        verify v [depth: 2] {{ assume {{ store cells: Cell[0..1]; let c = Caller {{ cells: cells }}; }}
            assert always all x: Cell in cells | x.value == 0 or x.value == 4; }}");
    for solver in ["z3", "cvc5"] {
        assert_kind(&verify(&model, solver), "v", "checked");
        // The value 2 must be private, and the second write must really occur.
        let witness = verify(
            &model.replace("x.value == 0 or x.value == 4", "x.value <= 2"),
            solver,
        );
        let hit = result(&witness, "v");
        assert_eq!(hit["kind"], "counterexample", "{witness}");
        assert_eq!(hit["replay"]["steps"], 2);
        assert_eq!(hit["replay"]["checked"], true);
        assert_eq!(hit["replay"]["property_violated"], true);

        // Fail only the first or only the second call. Neither may filter the event.
        for constraint in ["value' != 2", "value' <= 3"] {
            let broken = model.replace("value' <= 4", constraint);
            assert_postcondition_violation(&verify(&broken, solver), "v", "Cell::add");
            let disabled = broken.replace("where true", "where false");
            assert_kind(&verify(&disabled, solver), "v", "checked");
        }
    }
}

#[test]
fn sampled_store_assertions_match_single_and_repeated_action_replay() {
    for (source, expected) in [
        (TWO_CALLS.replace("c.add(2); c.add(2);", "c.add(2);"), 2),
        (TWO_CALLS.to_owned(), 4),
    ] {
        let model = format!("{source}
            verify v [depth: 2] {{ assume {{ store cells: Cell[0..1]; let c = Caller {{ cells: cells }}; }}
                assert always all x: Cell in cells | x.value <= {expected}; }}");
        let trace = simulate(&model, "Caller", "2").unwrap();
        assert!(
            trace.contains(&format!("value: 0 -> {expected}")),
            "{trace}"
        );
        assert!(
            trace.contains("sampled assertions: no violations found"),
            "{trace}"
        );
        let bad = model.replace(&format!("x.value <= {expected}"), "x.value == 0");
        let trace = simulate(&bad, "Caller", "2").unwrap();
        assert!(trace.contains("v assert #1 failed at state 2"), "{trace}");
        assert_eq!(trace.matches("failed at state").count(), 1, "{trace}");
        for solver in ["z3", "cvc5"] {
            assert_kind(&verify(&model, solver), "v", "checked");
            let report = verify(&bad, solver);
            let hit = result(&report, "v");
            assert_eq!(hit["kind"], "counterexample", "{report}");
            assert_eq!(hit["replay"]["steps"], 2);
            assert_eq!(hit["replay"]["checked"], true);
            assert_eq!(hit["replay"]["property_violated"], true);
        }
    }
}

#[test]
fn sampled_store_assertions_reject_unrepresentable_slot_totals() {
    let source = format!(
        "{TWO_CALLS}
        verify huge {{ assume {{
            store cells: Cell[0..9223372036854775807];
            store extra: Cell[0..9223372036854775807];
            store overflow: Cell[0..2];
            let c = Caller {{ cells: cells }};
        }} assert always all x: Cell in cells | x.value >= 0; }}"
    );
    let error = simulate(&source, "Caller", "1").unwrap_err();
    assert!(
        error.contains("combined store capacity") && error.contains("Cell"),
        "{error}"
    );
    assert!(!error.contains("panicked"), "{error}");
}

#[test]
fn sampled_store_assertions_separate_same_type_stores_and_aliases() {
    let source = "entity Cell { value: int = 0; }
        system Caller(a: Store<Cell>, b: Store<Cell>) {
            n: int = 0;
            command next_cell() when n < 2 = { create Cell { value = n; } n' = n + 1; }
        }
        verify isolated [depth: 2] {
            assume { store left: Cell[0..1]; store right: Cell[0..1]; let c = Caller { a: left, b: right }; }
            assert always all x: Cell in left | x.value == 0;
            assert always all x: Cell in right | x.value == 1;
            assert always all x: Cell in right | x.value == 0;
        }";
    let trace = simulate_with_slots(source, "Caller", "2", "2").unwrap();
    assert_eq!(trace.matches("failed at state").count(), 1, "{trace}");
    assert!(
        trace.contains("isolated assert #3 failed at state 2"),
        "{trace}"
    );
    // An extra live simulated cell cannot silently fall outside both stores.
    let overflow = source.replace("n < 2", "n < 3");
    let error = simulate_with_slots(&overflow, "Caller", "3", "3").unwrap_err();
    assert!(
        error.contains("Cell") && error.contains("outside the declared stores"),
        "{error}"
    );
}

#[test]
fn simulation_ensures_checks_each_selected_entity_call() {
    let source = TWO_CALLS;
    let trace = simulate(source, "Caller", "2").unwrap();
    assert!(trace.contains("value: 0 -> 4"), "{trace}");
    let error = simulate(&source.replace("<= 4", "<= 3"), "Caller", "2").unwrap_err();
    assert!(
        error.contains("Caller::twice")
            && error.contains("operation postcondition failed: Cell::add"),
        "{error}"
    );

    // Independently check a single action and its negative contract on both solvers.
    let once = source.replace("c.add(2); c.add(2);", "c.add(2);");
    let claim =
        "verify v [depth: 2] { assume { store cells: Cell[0..1]; let c = Caller { cells: cells }; }
        assert always all x: Cell in cells | x.value <= 2; }";
    let model = format!("{once}\n{claim}");
    assert!(simulate(&once, "Caller", "2")
        .unwrap()
        .contains("value: 0 -> 2"));
    assert!(simulate(&once.replace("<= 4", "<= 1"), "Caller", "2")
        .unwrap_err()
        .contains("operation postcondition failed: Cell::add"));
    for solver in ["z3", "cvc5"] {
        assert_kind(&verify(&model, solver), "v", "checked");
        let witness = verify(&model.replace("x.value <= 2", "x.value == 0"), solver);
        let reached = result(&witness, "v");
        assert_eq!(reached["kind"], "counterexample");
        assert_eq!(reached["replay"]["steps"], 2);
        assert_eq!(reached["replay"]["checked"], true);
        assert_eq!(reached["replay"]["property_violated"], true);
        assert_postcondition_violation(
            &verify(&model.replace("<= 4", "<= 1"), solver),
            "v",
            "Cell::add",
        );
    }
}

#[test]
fn simulation_ensures_never_certifies_a_sampled_universal() {
    let source = "system S { n: int = 0;
        command go() ensures (all i: int | i != 1234567) = { n' = 1; } }";
    let error = simulate(source, "S", "1").unwrap_err();
    assert!(
        error.contains("postcondition") && error.contains("incomplete quantifier domain"),
        "{error}"
    );
    assert!(!error.contains("postcondition failed"), "{error}");
}

#[test]
fn simulation_ensures_distinguishes_partial_and_incomplete_evaluation_from_false() {
    for (claim, reason) in [
        ("1 / n == 0", "division by zero"),
        ("1 / (n' - 1) == 0", "division by zero"),
    ] {
        let source =
            format!("system S {{ n: int = 0; command go() ensures {claim} = {{ n' = 1; }} }}");
        let error = simulate(&source, "S", "1").unwrap_err();
        assert!(
            error.contains("postcondition") && error.contains(reason),
            "{error}"
        );
        assert!(!error.contains("postcondition failed"), "{error}");
    }
}

/// The original general priority/FIFO/eligibility scan, shared with the
/// atomic-transition regressions.
fn selector() -> &'static str {
    let source = include_str!("fixtures/atomic_selection.ab");
    &source[..source.find("entity Decision").unwrap()]
}

const TIED_CLIENT: &str = r"
fn tied_choice(): int
  ensures result == 1
{
  select(Seq(
    JobValue { id: 3, priority: 99, affinity: Set(0), deps: Set(8) },
    JobValue { id: 1, priority: 5, affinity: Set(0), deps: Set() },
    JobValue { id: 2, priority: 5, affinity: Set(0, 1), deps: Set() },
    JobValue { id: 4, priority: 100, affinity: Set(1), deps: Set() }
  ), 0, Set())
}
";

fn client_source() -> String {
    format!("{}{TIED_CLIENT}", selector())
}

#[test]
fn checked_selector_contract_composes_at_ordinary_call_sites() {
    let report = verify(&client_source(), "z3");
    assert_kind(&report, "select", "fn_contract_proved");
    assert_kind(&report, "tied_choice", "fn_contract_proved");
}

#[test]
fn selector_summary_cannot_prove_a_wrong_caller_claim() {
    let wrong = client_source().replace("ensures result == 1", "ensures result == 2");
    let report = verify(&wrong, "z3");
    assert_kind(&report, "select", "fn_contract_proved");
    // Every result admitted by the checked contract is 1, so the violation is
    // genuine rather than an artifact of the abstraction.
    assert_kind(&report, "tied_choice", "fn_contract_failed");
}

#[test]
fn mutated_selector_bodies_cannot_authorize_their_clients() {
    let source = client_source();
    let tie = source.replace(
        "q[i].priority > q[best].priority)",
        "q[i].priority >= q[best].priority)",
    );
    assert_ne!(tie, source);
    let affinity = source.replace(
        "if eligible(q[i], core, completed) and",
        "if q[i].deps <= completed and",
    );
    assert_ne!(affinity, source);
    for mutant in [tie, affinity] {
        let report = verify(&mutant, "z3");
        assert_not_proved(&report, "select");
        assert_not_proved(&report, "tied_choice");
    }
}

#[test]
fn unproved_termination_and_admissions_cannot_authorize_their_clients() {
    let source = client_source();
    let nonterminating = source.replace("    decreases #q - i\n", "");
    assert_ne!(nonterminating, source);
    let admitted = source.replace("  best\n}", "  assume best >= -1;\n  best\n}");
    assert_ne!(admitted, source);
    // Without a measure the callee's loop is checked for partial correctness
    // only; that verdict is pre-existing and is not a reusable total summary.
    let report = verify(&nonterminating, "z3");
    assert_not_proved(&report, "tied_choice");
    let report = verify(&admitted, "z3");
    assert_kind(&report, "select", "fn_contract_admitted");
    assert_not_proved(&report, "tied_choice");
}

#[test]
fn reused_contracts_still_check_caller_preconditions() {
    let source = r"
        fn first_positive(q: Seq<int>, start: int): int
          requires start >= 0
          ensures result >= -1 and result < #q
          ensures result >= 0 implies q[result] > 0
        {
          var found = -1;
          var i = start;
          while i < #q and found == -1
            invariant i >= start
            invariant found >= -1 and found < #q
            invariant found >= 0 implies q[found] > 0
            decreases #q - i + (if found == -1 { 1 } else { 0 })
          {
            if q[i] > 0 {
              found = i;
            } else {
              i = i + 1;
            }
          }
          found
        }
        fn valid_client(q: Seq<int>): int
          ensures result >= 0 implies q[result] > 0
        { first_positive(q, 0) }
        fn invalid_client(q: Seq<int>): int
          ensures result >= 0 implies q[result] > 0
        { first_positive(q, -1) }
    ";
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver);
        assert_kind(&report, "first_positive", "fn_contract_proved");
        assert_kind(&report, "valid_client", "fn_contract_proved");
        assert_not_proved(&report, "invalid_client");
        let invalid = result(&report, "invalid_client");
        assert!(
            invalid["hint"].as_str().unwrap().contains("precondition"),
            "{report}"
        );
    }
}

#[test]
fn nullary_checked_loops_compose_without_breaking_later_proofs() {
    let source = r"
        fn ten(): int
          ensures result == 10
        {
          var n = 0;
          while n < 10
            invariant n >= 0 and n <= 10
            decreases 10 - n
          {
            n = n + 1;
          }
          n
        }
        fn twenty(): int
          ensures result == 20
        { ten() + ten() }
        fn later(x: int): int
          ensures result == x + 1
        { x + 1 }
    ";
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver);
        assert_kind(&report, "ten", "fn_contract_proved");
        assert_kind(&report, "twenty", "fn_contract_proved");
        assert_kind(&report, "later", "fn_contract_proved");
    }
}

// ---------------------------------------------------------------------------
// Operation postconditions are checked, never assumed (abide-69cg.6.3/.6.1)
// ---------------------------------------------------------------------------

fn run_verify(source: &str, extra: &[&str]) -> (Value, String) {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("contracts.ab");
    std::fs::write(&path, source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("verify")
        .arg(path)
        .args(extra)
        .args(["--timeout", "15", "--report", "json"])
        .arg(dir.path())
        .output()
        .unwrap();
    let text = std::fs::read_to_string(dir.path().join("contracts.report.json"))
        .unwrap_or_else(|error| panic!("{error}: {output:?}"));
    let report: Value = serde_json::from_str(&text).unwrap();
    assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
    (report, format!("{output:?}"))
}

const STAGE: &str = r"
entity Stage {
  n: int = 0;
  action advance()
    when n < 5
    ensures n' < 4
  = {
    n' = n + 1;
  }
}
system Line(stages: Store<Stage>) {
  command step() = { choose s: Stage where true { s.advance(); } }
}
verify below_four [depth: 6] {
  assume { store stages: Stage[1]; let l = Line { stages: stages }; }
  assert always all s: Stage in stages | s.n < 4;
}
";

#[test]
fn false_postconditions_cannot_filter_reachable_transitions() {
    // Without the clause the same model has a depth-four counterexample.
    let control = STAGE.replace("    ensures n' < 4\n", "");
    for solver in ["z3", "cvc5"] {
        let (report, _) = run_verify(&control, &["--solver", solver]);
        assert_kind(&report, "below_four", "counterexample");
        for extra in [&[][..], &["--unbounded-only"][..]] {
            let mut args = vec!["--solver", solver];
            args.extend_from_slice(extra);
            let (report, _) = run_verify(STAGE, &args);
            let below = result(&report, "below_four");
            assert_ne!(below["kind"], "proved", "{report}");
            assert_ne!(below["kind"], "checked", "{report}");
            if below["kind"] == "unprovable" {
                let hint = below["hint"].as_str().unwrap();
                assert!(hint.contains("postcondition"), "{report}");
            }
        }
    }
}

#[test]
fn true_completion_postconditions_still_prove() {
    let source = STAGE
        .replace("    ensures n' < 4\n", "    ensures n' <= 5\n")
        .replace("s.n < 4;", "s.n <= 5;");
    for solver in ["z3", "cvc5"] {
        let (report, _) = run_verify(&source, &["--solver", solver]);
        assert_kind(&report, "below_four", "proved");
    }
}

#[test]
fn unchecked_postcondition_forms_are_reported_not_silently_ignored() {
    let source = r"
entity Account {
  balance: int = 10;
  action withdraw(amount: int)
    when balance >= amount and amount > 0
    ensures balance' == balance + amount
  = {
    balance' = balance - amount;
  }
}
system Bank(accounts: Store<Account>) {
  command withdraw(amount: int) = {
    choose a: Account where a.balance >= 0 { a.withdraw(amount); }
  }
}
verify safe [depth: 2] {
  assume { store accounts: Account[1]; let b = Bank { accounts: accounts }; }
  assert always all a: Account in accounts | a.balance <= 10;
}
";
    for solver in ["z3", "cvc5"] {
        let (report, _) = run_verify(source, &["--bounded-only", "--solver", solver]);
        let safe = result(&report, "safe");
        assert_eq!(safe["kind"], "unprovable", "{report}");
        assert!(
            safe["hint"].as_str().unwrap().contains("postcondition"),
            "{report}"
        );
    }
}

// ---------------------------------------------------------------------------
// Nested writes are effects of the calling root (abide-qhln)
// ---------------------------------------------------------------------------

const NESTED_WRITES: &str = r"
enum Outcome = Paid | Declined;
system Wallet {
  balance: int = 100;
  frozen: int = 7;
  command decline() = { balance' = balance - 1; }
  command quote(amount: int) -> Outcome = { return @Declined; }
}
system Client {
  hits: int = 0;
  declines: int = 0;
  command attempt(k: int) = { Wallet::decline(); }
  command ask(k: int) = {
    match Wallet::quote(500) {
      Paid => { }
      Declined => { declines' = declines + 1; }
    }
  }
  command tally(k: int) = { Client::bump(); }
  command bump() = { hits' = hits + 1; }
}
verify callee_write [depth: 3] {
  assume { let c = Client {}; }
  assert always balance == 100;
}
verify same_system_write [depth: 3] {
  assume { let c = Client {}; }
  assert always hits == 0;
}
verify arm_write [depth: 3] {
  assume { let c = Client {}; }
  assert always declines == 0;
}
verify untouched_callee_field [depth: 3] {
  assume { let c = Client {}; }
  assert always frozen == 7;
}
";

#[test]
fn nested_system_writes_are_not_framed_away_on_symbolic_routes() {
    for solver in ["z3", "cvc5"] {
        let (report, _) = run_verify(NESTED_WRITES, &["--bounded-only", "--solver", solver]);
        assert_kind(&report, "callee_write", "counterexample");
        assert_kind(&report, "same_system_write", "counterexample");
        assert_kind(&report, "arm_write", "counterexample");
        // Untouched callee fields keep their frame; the repair is no havoc.
        assert_kind(&report, "untouched_callee_field", "checked");
        let (report, _) = run_verify(NESTED_WRITES, &["--unbounded-only", "--solver", solver]);
        assert_not_proved(&report, "callee_write");
        assert_not_proved(&report, "same_system_write");
    }
}

// ---------------------------------------------------------------------------
// Caller obligations: domain, then requires, then when (abide-69cg.6 slice A)
// ---------------------------------------------------------------------------

const PAYMENTS: &str = r"
type Pos = int { $ > 0 };
enum Outcome = Paid | Declined;
system Wallet {
  balance: int = 100;
  open: bool = true;
  command pay(amount: int)
    requires amount > 0
    when open and balance >= amount
  = { balance' = balance - amount; }
  command try_pay(amount: int) -> Outcome
    requires amount > 0
    when amount <= balance
  = { balance' = balance - amount; return @Paid; }
  command try_pay(amount: int) -> Outcome
    requires amount > 0
    when amount > balance
  = { return @Declined; }
}
system Vault {
  open: bool = false;
  reserve: int = 100;
  command pay(amount: int)
    requires amount > 0
    when open and reserve >= amount
  = { reserve' = reserve - amount; }
}
system Shop {
  declines: int = 0;
  command buy(n: Pos) = { Wallet::pay(n); }
  command overspend() = { Wallet::pay(500); }
  command attempt(n: Pos) = {
    match Wallet::try_pay(n) {
      Paid => { }
      Declined => { declines' = declines + 1; }
    }
  }
}
system Refunds { command refund() = { Wallet::pay(-5); } }
system Teller { command refund() = { Vault::pay(-5); } }
system Ledger {
  total: int = 0;
  invariant non_negative { total >= 0 }
  command post(amount: Pos)
    requires total >= 0
    when total < 1000
  = { total' = total + amount; }
}
verify shop_safe [depth: 4] {
  assume { let s = Shop {}; }
  assert always balance >= 0;
}
verify declined_completes [depth: 3] {
  assume { let s = Shop {}; }
  assert always declines == 0;
}
verify refund_invalid [depth: 3] {
  assume { let r = Refunds {}; }
  assert always balance <= 100;
}
verify closed_refund_invalid [depth: 3] {
  assume { let t = Teller {}; }
  assert always reserve == 100;
}
verify ledger_root [depth: 4] {
  assume { let l = Ledger {}; }
  assert always total >= 0;
}
verify wallet_root_invalid [depth: 3] {
  assume { let w = Wallet {}; }
  assert always balance <= 100;
}
";

fn assert_precondition_violation(report: &Value, name: &str, callee: &str) {
    let result = result(report, name);
    assert_eq!(result["kind"], "unprovable", "{report}");
    let hint = result["hint"].as_str().unwrap();
    assert!(
        hint.contains("precondition") && hint.contains(callee),
        "{name}: {report}"
    );
}

#[test]
fn caller_obligations_are_proved_not_filtered_into_enabledness() {
    for solver in ["z3", "cvc5"] {
        let (bounded, _) = run_verify(PAYMENTS, &["--bounded-only", "--solver", solver]);
        // A valid wrapper and a positive insufficient-funds call (disabled).
        assert_kind(&bounded, "shop_safe", "checked");
        // A declared Declined outcome completes normally; it is not disabled.
        assert_kind(&bounded, "declined_completes", "counterexample");
        // Invalid nested amounts are violations; treating `requires` as a
        // guard would hide them and report these safety claims as checked.
        assert_precondition_violation(&bounded, "refund_invalid", "pay");
        // A false guard does not excuse a failed requirement.
        assert_precondition_violation(&bounded, "closed_refund_invalid", "pay");
        // Strict root invocations: the environment may pass any int.
        assert_precondition_violation(&bounded, "wallet_root_invalid", "pay");
        assert_kind(&bounded, "ledger_root", "checked");

        let (unbounded, _) = run_verify(PAYMENTS, &["--unbounded-only", "--solver", solver]);
        assert_kind(&unbounded, "ledger_root", "proved");
        for name in [
            "refund_invalid",
            "closed_refund_invalid",
            "wallet_root_invalid",
        ] {
            assert_precondition_violation(&unbounded, name, "pay");
        }
    }
}

#[test]
fn caller_obligations_cannot_be_authorized_by_unchecked_state() {
    // Root requirement depends on reachable state: a body that breaks the
    // maintained fact makes the next root call invalid, even when its guard
    // still admits it.
    let mutant = PAYMENTS.replace("total' = total + amount;", "total' = total - amount;");
    for solver in ["z3", "cvc5"] {
        let (report, _) = run_verify(&mutant, &["--bounded-only", "--solver", solver]);
        assert_precondition_violation(&report, "ledger_root", "post");
    }
}

const BANK: &str = r"
type Pos = int { $ > 0 };
entity Account {
  balance: int = 100;
  action debit(amount: int)
    requires amount > 0
    when balance >= amount
  = { balance' = balance - amount; }
  action credit(amount: Pos) = { balance' = balance + amount; }
}
system Bank(accounts: Store<Account>) {
  command buy(n: Pos)
    requires n > 0
  = { choose a: Account where true { a.debit(n); } }
}
system Refunds(accounts: Store<Account>) {
  command refund() = { choose a: Account where true { a.debit(-5); } }
}
system Gifts(accounts: Store<Account>) {
  command gift(n: int) = { choose a: Account where n < 0 { a.credit(n); } }
}
verify bank_safe [depth: 4] {
  assume { store accounts: Account[1]; let b = Bank { accounts: accounts }; }
  assert always all a: Account in accounts | a.balance >= 0;
}
verify refunds_invalid [depth: 3] {
  assume { store accounts: Account[1]; let r = Refunds { accounts: accounts }; }
  assert always all a: Account in accounts | a.balance <= 100;
}
verify gifts_invalid [depth: 3] {
  assume { store accounts: Account[1]; let g = Gifts { accounts: accounts }; }
  assert always all a: Account in accounts | a.balance <= 100;
}
";

#[test]
fn valid_entity_caller_obligations_prove_and_invalid_domains_cannot() {
    for solver in ["z3", "cvc5"] {
        for mode in ["--bounded-only", "--unbounded-only"] {
            let (report, _) = run_verify(BANK, &[mode, "--solver", solver]);
            // Root domain implies the root requirement; the nested call
            // establishes the entity action's requirement.
            if mode == "--bounded-only" {
                assert_kind(&report, "bank_safe", "checked");
            } else {
                assert_kind(&report, "bank_safe", "proved");
                let control = BANK
                    .replace("    requires n > 0\n", "")
                    .replace("    requires amount > 0\n", "");
                let (control, _) = run_verify(&control, &[mode, "--solver", solver]);
                assert_kind(&control, "bank_safe", "proved");
                assert_eq!(
                    result(&report, "bank_safe")["method"],
                    result(&control, "bank_safe")["method"]
                );
            }
            assert_precondition_violation(&report, "refunds_invalid", "Account::debit");
            // A nested call must establish the callee's declared domain; it is
            // not a guard that filters the call (the selection makes n < 0).
            let gifts = result(&report, "gifts_invalid");
            assert_eq!(gifts["kind"], "unprovable", "{report}");
            assert!(
                gifts["hint"]
                    .as_str()
                    .unwrap()
                    .contains("argument domain of Account::credit"),
                "{report}"
            );
        }
        // Strict root: without a domain the environment may pass any int.
        let root = BANK.replace("command buy(n: Pos)", "command buy(n: int)");
        let (report, _) = run_verify(&root, &["--unbounded-only", "--solver", solver]);
        assert_precondition_violation(&report, "bank_safe", "Bank::buy");
    }
}

// ---------------------------------------------------------------------------
// Two-state operation postconditions (abide-69cg.6 slice B)
// ---------------------------------------------------------------------------

const TWO_STATE: &str = r"
type Pos = int { $ > 0 };
entity Account {
  balance: int = 100;
  action withdraw(amount: int)
    requires amount > 0
    when balance >= amount
    ensures balance' == balance - amount
    ensures balance >= amount
    ensures balance' + amount == balance
  = { balance' = balance - amount; }
}
system Bank(accounts: Store<Account>) {
  command withdraw(n: Pos) = { choose a: Account where true { a.withdraw(n); } }
}
system Ledger {
  total: int = 0;
  command deposit(n: Pos)
    ensures total' == total + n
  = { total' = total + n; }
  command twice()
    ensures total' == total + 10
  = { Ledger::deposit(5); Ledger::deposit(5); }
}
verify bank [depth: 3] {
  assume { store accounts: Account[1]; let b = Bank { accounts: accounts }; }
  assert always all a: Account in accounts | a.balance >= 0;
}
verify ledger [depth: 3] {
  assume { let l = Ledger {}; }
  assert always total >= 0;
}
";

fn assert_postcondition_violation(report: &Value, name: &str, operation: &str) {
    let result = result(report, name);
    assert_eq!(result["kind"], "unprovable", "{report}");
    let hint = result["hint"].as_str().unwrap();
    assert!(
        hint.contains("postcondition") && hint.contains(operation),
        "{name}: {report}"
    );
}

#[test]
fn two_state_postconditions_check_admission_and_completion() {
    for solver in ["z3", "cvc5"] {
        let (report, _) = run_verify(TWO_STATE, &["--bounded-only", "--solver", solver]);
        // Bare fields read admission, primed fields completion, uniformly;
        // nested calls are admitted at their own (private) call state.
        assert_kind(&report, "bank", "checked");
        assert_kind(&report, "ledger", "checked");
    }
    let (report, _) = run_verify(TWO_STATE, &["--unbounded-only", "--solver", "z3"]);
    assert_kind(&report, "bank", "proved");
}

#[test]
fn two_state_postconditions_reject_wrong_snapshots_and_bodies() {
    let mutants = [
        // The body breaks the primed completion clause.
        (
            "bank",
            "Account::withdraw",
            TWO_STATE.replace(
                "= { balance' = balance - amount; }",
                "= { balance' = balance - amount - 1; }",
            ),
        ),
        // A bare clause reads admission; reading completion fails it.
        (
            "bank",
            "Account::withdraw",
            TWO_STATE.replace(
                "    ensures balance >= amount\n",
                "    ensures balance' >= amount\n",
            ),
        ),
        // The root contract relates the root's own admission and completion.
        (
            "ledger",
            "Ledger::twice",
            TWO_STATE.replace(
                "ensures total' == total + 10",
                "ensures total' == total + 5",
            ),
        ),
    ];
    for (name, operation, source) in &mutants {
        for solver in ["z3", "cvc5"] {
            let (report, _) = run_verify(source, &["--bounded-only", "--solver", solver]);
            assert_postcondition_violation(&report, name, operation);
        }
    }
}

#[test]
fn unsupported_primed_postcondition_forms_are_diagnosed() {
    let source = TWO_STATE.replace("ensures total' == total + n", "ensures n' == n");
    let (report, _) = run_verify(&source, &["--bounded-only", "--solver", "z3"]);
    let hint = report.to_string();
    assert!(hint.contains("unsupported primed form"), "{report}");
    assert!(
        !hint.contains("\"checked\"") && !hint.contains("\"proved\""),
        "{report}"
    );
}

#[test]
fn unmeasured_loop_reports_partial_correctness_on_both_backends() {
    let source = r"
fn forever(): int ensures result == 42 {
  var i = 0;
  while true invariant i == 0 { i = 0; }
  0
}
fn countdown(n: int): int requires n >= 0 ensures result == 0 {
  var i = n;
  while i > 0 invariant i >= 0 decreases i { i = i - 1; }
  i
}";
    for backend in ["z3", "cvc5"] {
        let report = verify(source, backend);
        assert_kind(&report, "countdown", "fn_contract_proved");
        assert_kind(&report, "forever", "unprovable");
        let hint = result(&report, "forever")["hint"].as_str().unwrap();
        assert!(
            hint.contains("partial correctness") && hint.contains("termination"),
            "{hint}"
        );
    }
}

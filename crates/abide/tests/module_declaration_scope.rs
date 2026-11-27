use serde_json::Value;
use std::process::Command;

fn verify(library: &str, main: &str, solver: &str) -> (Value, bool) {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(
        dir.path().join("library.ab"),
        format!("module Library\n{library}"),
    )
    .unwrap();
    let path = dir.path().join("main.ab");
    std::fs::write(
        &path,
        format!("module Application\ninclude \"library.ab\"\n{main}"),
    )
    .unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("verify")
        .arg(&path)
        .args(["--solver", solver, "--timeout", "5", "--report", "json"])
        .arg(dir.path())
        .output()
        .unwrap();
    let report = std::fs::read_to_string(dir.path().join("main.report.json"))
        .unwrap_or_else(|_| panic!("{output:?}"));
    (
        serde_json::from_str(&report).unwrap(),
        output.status.success(),
    )
}

fn assert_result(report: &Value, name: &str, expected: &str) {
    assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
    let result = report["results"]
        .as_array()
        .unwrap()
        .iter()
        .find(|r| r["name"] == name)
        .unwrap_or_else(|| panic!("{report}"));
    assert_eq!(result["kind"], expected, "{report}");
}

#[test]
fn imported_predicate_keeps_private_helper_scope() {
    for solver in ["z3", "cvc5"] {
        for (claim, expected) in [
            ("not result", "fn_contract_proved"),
            ("result", "fn_contract_failed"),
        ] {
            let (report, success) = verify(
                "fn limit(unused: int): int = 1\npred allowed(value: int) = value <= limit(0)",
                &format!("use Library::allowed\nfn limit(unused: int): int = 2\nfn check_scope(): bool ensures {claim} {{ allowed(2) }}"), solver);
            assert_result(&report, "check_scope", expected);
            assert_eq!(success, expected == "fn_contract_proved", "{report}");
        }
    }
}

#[test]
fn imported_entity_action_keeps_private_helper_scope() {
    for solver in ["z3", "cvc5"] {
        for (bound, expected) in [(1, "checked"), (0, "counterexample")] {
            let (report, success) = verify(
                "fn limit(unused: int): int = 1\nentity Cell { value: int = 0 action set() { value' = limit(0) } }",
                &format!("use Library::Cell\nfn limit(unused: int): int = 2\nsystem Runner(cells: Store<Cell>) {{ command set() {{ choose c: Cell where true {{ c.set() }} }} }}\nverify module_scope [depth: 1] {{ assume {{ store cells: Cell[1] let runner = Runner {{ cells: cells }} stutter }} assert always all c: Cell in cells | c.value <= {bound} }}"), solver);
            assert_result(&report, "module_scope", expected);
            assert_eq!(success, expected == "checked", "{report}");
        }
    }
}

#[test]
fn imported_system_query_keeps_private_helper_scope() {
    for solver in ["z3", "cvc5"] {
        for (bound, expected) in [(1, "checked"), (0, "counterexample")] {
            let (report, success) = verify(
                "fn limit(unused: int): int = 1\nentity Cell { value: int = 0 action set() { value' = 1 } }\nsystem Runner(cells: Store<Cell>) { query allowed(unused: int) = limit(0) == 1 command set() requires allowed(0) { choose c: Cell where true { c.set() } } }",
                &format!("use Library::Cell\nuse Library::Runner\nfn limit(unused: int): int = 2\nverify module_scope [depth: 1] {{ assume {{ store cells: Cell[1] let runner = Runner {{ cells: cells }} stutter }} assert always all c: Cell in cells | c.value <= {bound} }}"), solver);
            assert_result(&report, "module_scope", expected);
            assert_eq!(success, expected == "checked", "{report}");
        }
    }
}

#[test]
fn imported_nominal_types_keep_their_module_identity() {
    for solver in ["z3", "cvc5"] {
        for (definition, foreign_value, local_value) in [
            (
                "struct Token { value: int }",
                "Foreign { value: 1 }",
                "Token { value: 1 }",
            ),
            ("type Token(int)", "Foreign(1)", "Token(1)"),
            ("enum Token = Good | Bad", "@Foreign::Good", "@Token::Good"),
        ] {
            for (value, valid) in [(foreign_value, true), (local_value, false)] {
                let (report, success) = verify(definition,
                    &format!("use Library::Token as Foreign\n{definition}\nfn accept(value: Foreign): bool = true\nfn check_identity(): bool ensures result {{ accept({value}) }}"), solver);
                if valid {
                    assert_result(&report, "check_identity", "fn_contract_proved");
                    assert!(success, "{report}");
                } else {
                    assert!(!success, "distinct nominal types were accepted: {report}");
                    assert!(
                        report["diagnostics"].to_string().contains("type mismatch"),
                        "{report}"
                    );
                    assert!(report["results"].as_array().unwrap().is_empty(), "{report}");
                }
            }
        }
    }
}

#[test]
fn imported_entity_types_keep_their_module_identity() {
    // Entity parameters are admitted by the language, but general function
    // contract proofs over entity parameters are a separate unsupported route.
    // This test checks type admission/rejection, never treats admission as proof.
    for (parameter, valid) in [("Foreign", true), ("Token", false)] {
        let (report, success) = verify("entity Token { value: int = 0 }",
            &format!("use Library::Token as Foreign\nentity Token {{ value: int = 0 }}\nfn accept(value: Foreign): bool = true\nfn check_identity(value: {parameter}): bool {{ accept(value) }}"), "z3");
        assert_eq!(success, valid, "{report}");
        assert!(report["results"].as_array().unwrap().is_empty(), "{report}");
        if valid {
            assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
        } else {
            assert!(
                report["diagnostics"].to_string().contains("type mismatch"),
                "{report}"
            );
        }
    }
}

#[test]
fn imported_system_alias_selects_the_defining_system() {
    for solver in ["z3", "cvc5"] {
        for (system, expected_value) in [("Foreign", 1), ("Counter", 2)] {
            for value in [1, 2] {
                let (report, success) = verify(
                    "entity Cell { value: int = 0 action set(value: int) { value' = value } }\nsystem Counter(cells: Store<Cell>) { command set() { choose c: Cell where true { c.set(1) } } }",
                    &format!("use Library::Cell\nuse Library::Counter as Foreign\nsystem Counter(cells: Store<Cell>) {{ command set() {{ choose c: Cell where true {{ c.set(2) }} }} }}\nscene identity {{ given {{ store cells: Cell[1] let counter = {system} {{ cells: cells }} let c = one Cell in cells }} when {{ counter.set() }} then {{ assert c.value == {value} }} }}"), solver);
                assert_result(
                    &report,
                    "identity",
                    if value == expected_value {
                        "scene_pass"
                    } else {
                        "scene_fail"
                    },
                );
                assert_eq!(success, value == expected_value, "{report}");
            }
        }
    }
}

#[test]
fn imported_property_keeps_its_private_helper_scope() {
    for solver in ["z3", "cvc5"] {
        for (claim, expected) in [
            ("result", "fn_contract_proved"),
            ("not result", "fn_contract_failed"),
        ] {
            let (report, _) = verify("fn limit(x: int): int = 1\nprop correct = limit(0) == 1",
                &format!("use Library::correct\nfn limit(x: int): int = 2\nfn check_scope(): bool ensures {claim} {{ correct }}"), solver);
            assert_result(&report, "check_scope", expected);
        }
    }
}

#[test]
fn imported_external_and_interface_keep_identity_and_all_outcomes() {
    for solver in ["z3", "cvc5"] {
        for value in [1, 2, 3] {
            let (report, success) = verify(
                "interface Provider { command pick() -> int }\nextern Gateway implements Provider { command pick() -> int may pick { return 1 return 2 } }",
                &format!("use Library::Provider as ForeignProvider\nuse Library::Gateway as Foreign\ninterface Provider {{ command pick() -> bool }}\nextern Gateway {{ command pick() -> int may pick {{ return 3 }} }}\nentity Cell {{ value: int = 0 action set(x: int) {{ value' = x }} }}\nsystem Runner(cells: Store<Cell>) {{ dep Foreign command pick() {{ let result = Foreign::pick() choose c: Cell where true {{ c.set(result) }} }} }}\nscene identity {{ given {{ store cells: Cell[1] let runner = Runner {{ cells: cells }} let c = one Cell in cells }} when {{ runner.pick() }} then {{ assert c.value == {value} assert saw Foreign::pick() }} }}"), solver);
            assert_result(
                &report,
                "identity",
                if value < 3 {
                    "scene_pass"
                } else {
                    "scene_fail"
                },
            );
            assert_eq!(success, value < 3, "{report}");
        }
    }
}

#[test]
fn imported_generic_payloads_keep_identity_and_field_sorts() {
    for solver in ["z3", "cvc5"] {
        for (parameter, valid) in [("Foreign<int>", true), ("Token<int>", false)] {
            let (report, success) = verify("enum Token<T> = Value { payload: T }",
                &format!("use Library::Token as Foreign\nenum Token<T> = Value {{ payload: T }}\nfn take(value: Foreign<int>): int = match value {{ Value {{ payload: n }} => n }}\nfn check_identity(value: {parameter}): int ensures result == 1 {{ take(value) }}"), solver);
            if valid {
                // The payload is arbitrary, so claiming it is always one must fail.
                assert_result(&report, "check_identity", "fn_contract_failed");
                assert!(!success, "{report}");
            } else {
                assert!(!success, "{report}");
                assert!(
                    report["diagnostics"].to_string().contains("type mismatch"),
                    "{report}"
                );
                assert!(report["results"].as_array().unwrap().is_empty(), "{report}");
            }
        }
    }
}

#[test]
fn enum_comparison_cannot_coerce_a_different_module_identity() {
    for solver in ["z3", "cvc5"] {
        let (report, success) = verify("enum Token = Good | Bad",
            "use Library::Token as Foreign\nenum Token = Good | Bad\nfn invalid_compare(): bool ensures result { @Foreign::Good == @Token::Good }", solver);
        assert!(!success, "{report}");
        assert!(
            report["diagnostics"].to_string().contains("type mismatch"),
            "{report}"
        );
        assert!(report["results"].as_array().unwrap().is_empty(), "{report}");
    }
}

#[test]
fn generic_aliases_of_the_same_type_are_interchangeable() {
    for solver in ["z3", "cvc5"] {
        for (claim, expected) in [
            ("result", "fn_contract_proved"),
            ("not result", "fn_contract_failed"),
        ] {
            let (report, _) = verify("enum Token<T> = Value { payload: T }",
                &format!("use Library::Token as First\nuse Library::Token as Second\nfn take(value: First<int>): bool = true\nfn check_identity(value: Second<int>): bool ensures {claim} {{ take(value) }}"), solver);
            assert_result(&report, "check_identity", expected);
        }
    }
}

#[test]
fn aliases_of_one_payload_enum_do_not_make_its_constructor_ambiguous() {
    for solver in ["z3", "cvc5"] {
        for expected in [1, 2] {
            let (report, success) = verify("enum Token = Value { payload: int }",
                &format!("use Library::Token as First\nuse Library::Token as Second\nfn check_alias(): int ensures result == {expected} {{ let value = @Value {{ payload: 1 }} in match value {{ Value {{ payload: n }} => n }} }}"), solver);
            assert_result(
                &report,
                "check_alias",
                if expected == 1 {
                    "fn_contract_proved"
                } else {
                    "fn_contract_failed"
                },
            );
            assert_eq!(success, expected == 1, "{report}");
        }
    }
}

#[test]
fn imported_fsm_preserves_legal_transitions_and_counterexamples() {
    for solver in ["z3", "cvc5"] {
        let library = "enum State = Open | Done\nentity Cell { status: State = @Open fsm status { @Open -> @Done\n @Done -> } action finish() { status' = @Done } }\nsystem Machine { status: State = @Open fsm status { @Open -> @Done\n @Done -> } command finish() { status' = @Done } }";
        let (report, success) = verify(library,
            "use Library::*\nverify moves [depth: 1] { assume { let machine = Machine {} stutter } assert always status == @Open }", solver);
        assert_result(&report, "moves", "counterexample");
        assert!(!success, "{report}");
        for expected in ["Done", "Open"] {
            let (report, success) = verify(library,
                &format!("use Library::*\nsystem Runner(cells: Store<Cell>) {{ command finish() {{ choose c: Cell where true {{ c.finish() }} }} }}\nscene moves {{ given {{ store cells: Cell[1] let runner = Runner {{ cells: cells }} let c = one Cell in cells }} when {{ runner.finish() }} then {{ assert c.status == @{expected} }} }}"), solver);
            assert_result(
                &report,
                "moves",
                if expected == "Done" {
                    "scene_pass"
                } else {
                    "scene_fail"
                },
            );
            assert_eq!(success, expected == "Done", "{report}");
        }
    }
}

#[test]
fn imported_record_state_constructors_preserve_exact_scene_outcomes() {
    for solver in ["z3", "cvc5"] {
        for expected in [1, 2] {
            let (report, success) = verify("struct Reservation { units: int }",
                &format!("use Library::*\nentity Job {{ reservation: Reservation = Reservation {{ units: 1 }} action keep() {{ reservation' = reservation }} }}\nsystem Runner(jobs: Store<Job>) {{ command keep() {{ choose j: Job where true {{ j.keep() }} }} }}\nscene record_state {{ given {{ store jobs: Job[1] let runner = Runner {{ jobs: jobs }} let j = one Job in jobs }} when {{ runner.keep() }} then {{ assert j.reservation.units == {expected} }} }}"), solver);
            assert_result(
                &report,
                "record_state",
                if expected == 1 {
                    "scene_pass"
                } else {
                    "scene_fail"
                },
            );
            assert_eq!(success, expected == 1, "{report}");
        }
    }
}

#[test]
fn invalid_record_construction_reports_diagnostics_before_lowering() {
    let (report, success) = verify(
        "struct Record { value: int }",
        "use Library::Record\nentity Cell { value: Missing = Missing { value: 1 } }",
        "z3",
    );
    assert!(!success, "{report}");
    assert!(
        report["diagnostics"].to_string().contains("unknown type"),
        "{report}"
    );
    assert!(report["results"].as_array().unwrap().is_empty(), "{report}");
}

#[test]
fn imported_property_retains_target_system_identity_and_field_scope() {
    // Flat system fields currently use bounded fallback even without imports.
    // Require the same exact verdict for both forms; do not call it a proof.
    for solver in ["z3", "cvc5"] {
        for (bound, expected) in [(1, "checked"), (0, "counterexample")] {
            let (baseline, baseline_success) = verify(
                "",
                &format!("system Counter {{ value: int = 0 command up() {{ value' = 1 }} }}\nprop state_bound for Counter = always value <= {bound}"), solver);
            assert_result(&baseline, "prop_state_bound", expected);
            assert_eq!(baseline_success, bound == 1, "{baseline}");
            let (report, success) = verify(
                &format!("system Counter {{ value: int = 0 command up() {{ value' = 1 }} }}\nprop state_bound for Counter = always value <= {bound}"),
                "use Library::Counter as Foreign\nuse Library::state_bound\nsystem Counter { value: int = 0 command idle() { value' = 0 } }", solver);
            assert_result(&report, "prop_Library::state_bound", expected);
            assert_eq!(success, bound == 1, "{report}");
        }
    }
}

#[test]
fn multi_module_qa_keeps_colliding_entities_distinct() {
    let dir = tempfile::tempdir().unwrap();
    for (module, state) in [("Alpha", "Open"), ("Beta", "Closed")] {
        std::fs::write(dir.path().join(format!("{module}.ab")), format!(
            "module {module}\nenum Status = Open | Closed\nentity Cell {{ status: Status = @{state} action keep_open() requires status == @Open {{ status' = @Open }} action keep_closed() requires status == @Closed {{ status' = @Closed }} }}"
        )).unwrap();
    }
    let script = dir.path().join("check.qa");
    std::fs::write(&script, "load \"Alpha.ab\"\nload \"Beta.ab\"\nassert initial Alpha::Cell.status == { @Open }\nassert initial Beta::Cell.status == { @Closed }\n").unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("qa")
        .arg(&script)
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    std::fs::write(
        &script,
        "load \"Alpha.ab\"\nload \"Beta.ab\"\nassert initial Cell.status == { @Open }\n",
    )
    .unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("qa")
        .arg(&script)
        .output()
        .unwrap();
    assert!(!output.status.success(), "{output:?}");
    assert!(
        format!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )
        .contains("ambiguous"),
        "{output:?}"
    );
}

#[test]
fn imported_command_results_remain_local_in_nested_actions() {
    let library = "extern Gateway { command get() -> int may get { return 1 return 2 } }\nentity Cell { value: int = 0 action set(value: int) { value' = value } }\nsystem Client(cells: Store<Cell>) { dep Gateway command set() { let outcome = Gateway::get() choose c: Cell where true { c.set(outcome) } } }";
    for solver in ["z3", "cvc5"] {
        for expected in [1, 2, 3] {
            let (report, success) = verify(library,
                &format!("use Library::*\nscene result_scope {{ given {{ store cells: Cell[1] let client = Client {{ cells: cells }} let c = one Cell in cells }} when {{ client.set() }} then {{ assert c.value == {expected} }} }}"), solver);
            assert_result(
                &report,
                "result_scope",
                if expected <= 2 {
                    "scene_pass"
                } else {
                    "scene_fail"
                },
            );
            assert_eq!(success, expected <= 2, "{report}");
        }
    }
}

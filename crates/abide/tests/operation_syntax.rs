//! Acceptance controls for the clean-break operation syntax.
use serde_json::Value;
use std::process::Command;

fn verify(source: &str) -> (Value, bool) {
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("operation_syntax.ab");
    std::fs::write(&file, source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("verify")
        .arg(&file)
        .args(["--solver", "z3", "--timeout", "5", "--report", "json"])
        .arg(dir.path())
        .output()
        .unwrap();
    let report = std::fs::read_to_string(dir.path().join("operation_syntax.report.json"))
        .unwrap_or_else(|_| panic!("{output:?}"));
    (
        serde_json::from_str(&report).unwrap(),
        output.status.success(),
    )
}

#[test]
fn terminated_value_cannot_silently_satisfy_a_function_result_contract() {
    let (report, success) = verify("fn answer(): int ensures result == 7 { 7; }");
    assert!(
        !success,
        "discarded value was treated as a return: {report}"
    );
    assert!(
        !report["diagnostics"].as_array().unwrap().is_empty(),
        "{report}"
    );
    assert!(report["results"].as_array().unwrap().is_empty(), "{report}");
}

#[test]
fn process_body_is_never_accepted_as_an_atomic_definition() {
    // Verification runs interleavable bodies on the process route. The claim
    // holds at every atomic boundary, so only a collapsed reading checks it.
    let process = "system Runner { a: int = 0; b: int = 0; command tick() { a' = 1; b' = 1; } } verify paired [depth: 3] { assume { let r = Runner {}; stutter; } assert always a == b; }";
    let (report, success) = verify(process);
    assert!(!success, "process silently accepted as atomic: {report}");
    assert_eq!(report["results"][0]["kind"], "counterexample", "{report}");
    assert_eq!(
        report["results"][0]["replay"]["engine"], "process-interpreter",
        "{report}"
    );
    let (report, success) = verify(&process.replace("tick() {", "tick() = {"));
    assert!(success, "atomic control: {report}");
    assert_eq!(report["results"][0]["kind"], "proved", "{report}");
    // An atomic caller can never absorb a process callee into its own step.
    let (report, success) =
        verify("system Runner { command tick() { } command run() = { Runner::tick(); } }");
    assert!(!success, "{report}");
    assert!(
        report["diagnostics"]
            .to_string()
            .contains("cannot call the interleavable process"),
        "{report}"
    );
    assert!(report["results"].as_array().unwrap().is_empty(), "{report}");
}

#[test]
fn explicit_function_return_and_value_tail_have_checked_results() {
    for body in ["{ 7 }", "{ return 7; }"] {
        let (report, success) = verify(&format!("fn answer(): int ensures result == 7 {body}"));
        assert!(success, "{report}");
        assert_eq!(
            report["results"][0]["kind"], "fn_contract_proved",
            "{report}"
        );
        let (report, success) = verify(&format!("fn answer(): int ensures result == 8 {body}"));
        assert!(!success, "false postcondition: {report}");
        assert_eq!(
            report["results"][0]["kind"], "fn_contract_failed",
            "{report}"
        );
    }
}

#[test]
fn atomic_swap_preserves_its_common_prestate_and_negative_control() {
    let source = r"
        entity Cell {
            x: int = 1;
            y: int = 2;
            action swap() when x != y = { x' = y; y' = x; }
        }
        system Pair(cells: Store<Cell>) {
            command swap() = { choose c: Cell where true { c.swap(); } }
        }
        scene swapped {
            given { store cells: Cell[1]; let runner = Pair { cells: cells }; let p = one Cell in cells; }
            when { runner.swap(); }
            then { assert p.x == 2 and p.y == 1; }
        }
    ";
    let (report, success) = verify(source);
    assert!(success, "{report}");
    assert_eq!(report["results"][0]["kind"], "scene_pass", "{report}");
    let (report, success) = verify(&source.replace("p.y == 1", "p.y == 2"));
    assert!(
        !success,
        "sequential-update mutation was accepted: {report}"
    );
    assert_eq!(report["results"][0]["kind"], "scene_fail", "{report}");
    let (report, success) = verify(&source.replace("= { x'", "{ x'"));
    assert!(!success, "process collapsed into an atomic swap: {report}");
    assert!(
        report["diagnostics"].to_string().contains("process"),
        "{report}"
    );
    assert!(report["results"].as_array().unwrap().is_empty());
}

#[test]
fn operation_requires_never_silently_disables_a_bad_call() {
    // Verification checks the caller obligation; a scene reports the invalid
    // call as a contract fault, never as a disabled call or a pass.
    let (report, success) = verify("system S { done: bool = false; command go() requires false = { done' = true; } } verify never [depth: 2] { assume { let s = S {}; } assert always not done; } scene invocation { given { let s = S {}; } when { s.go(); } then { assert true; } }");
    assert!(!success, "{report}");
    let results = report["results"].as_array().unwrap();
    let never = results.iter().find(|r| r["name"] == "never").unwrap();
    assert_eq!(never["kind"], "unprovable", "{report}");
    assert!(
        never["hint"]
            .as_str()
            .unwrap()
            .contains("precondition of 'S::go'"),
        "{report}"
    );
    let scene = results.iter().find(|r| r["name"] == "invocation").unwrap();
    assert_eq!(scene["kind"], "scene_unknown", "{report}");
    assert_eq!(scene["category"], "contract_violation", "{report}");
    let reason = scene["reason"].as_str().unwrap();
    assert!(
        reason.contains("precondition") && reason.contains("S::go"),
        "{report}"
    );
}

#[test]
fn repeated_bodyless_command_cannot_erase_a_caller_contract() {
    let source = "entity Cell { done: bool = false; action finish() = { done' = true; } } system S(cells: Store<Cell>) { command go() = { choose c: Cell where true { c.finish(); } } command go() requires false; } scene invocation { given { store cells: Cell[1]; let s = S { cells: cells }; let c = one Cell in cells; } when { s.go(); } then { assert c.done; } }";
    let (report, success) = verify(source);
    assert!(
        !success,
        "caller contract disappeared during merging: {report}"
    );
    assert!(
        report["diagnostics"]
            .to_string()
            .contains("caller contracts"),
        "{report}"
    );
    assert!(report["results"].as_array().unwrap().is_empty(), "{report}");
    let (report, success) = verify(&source.replace(" command go() requires false;", ""));
    assert!(success, "{report}");
    assert_eq!(report["results"][0]["kind"], "scene_pass", "{report}");
}

#[test]
fn discarded_branch_results_preserve_assignments_and_checked_postconditions() {
    let source = r"
        fn choose_value(flag: bool): int
            ensures flag implies result == 1
            ensures (not flag) implies result == 0
        {
            var x = 0;
            if flag { x = 1; } else { 0 }
            x
        }
    ";
    let (report, success) = verify(source);
    assert!(
        success,
        "statement branches must discard values without losing effects: {report}"
    );
    assert_eq!(
        report["results"][0]["kind"], "fn_contract_proved",
        "{report}"
    );
    let (report, success) = verify(&source.replace("x = 1;", "x = 2;"));
    assert!(
        !success,
        "changed assignment must violate the contract: {report}"
    );
    assert_eq!(
        report["results"][0]["kind"], "fn_contract_failed",
        "{report}"
    );
}

#[test]
fn empty_and_statement_only_functions_cannot_fabricate_boolean_results() {
    for body in ["{}", "{ while false invariant true decreases 0 {} }"] {
        let (report, success) = verify(&format!(
            "fn fabricated(): bool ensures result == true {body}"
        ));
        assert!(
            !success,
            "statement-only body fabricated a result: {report}"
        );
        assert!(
            !report["diagnostics"].as_array().unwrap().is_empty(),
            "{report}"
        );
        assert!(report["results"].as_array().unwrap().is_empty(), "{report}");
    }
}

#[test]
fn command_return_enum_owner_preserves_scene_verdicts() {
    let bare = include_str!("fixtures/command_return_enum_owner.ab");
    let qualified = bare
        .replace(
            "-> First = { return @Same;",
            "-> First = { return @First::Same;",
        )
        .replace(
            "-> Second = { return @Same;",
            "-> Second = { return @Second::Same;",
        );
    for source in [bare, &qualified] {
        let (report, success) = verify(source);
        assert!(!success, "impossible scene accepted: {report}");
        assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
        let rows: Vec<_> = report["results"]
            .as_array()
            .unwrap()
            .iter()
            .map(|row| (row["name"].as_str().unwrap(), row["kind"].as_str().unwrap()))
            .collect();
        assert_eq!(
            rows,
            [
                ("changed", "counterexample"),
                ("both_return", "scene_pass"),
                ("impossible", "scene_fail")
            ]
        );
        assert_eq!(
            report["results"][0]["replay"],
            serde_json::json!({"checked":true,"engine":"explicit-state","property_violated":true,"steps":1})
        );
        let witness = &report["results"][1]["evidence"]["payload"]["payload"]["payload"];
        assert_eq!(witness["family"], "operational");
        let states = witness["payload"]["behavior"]["states"].as_array().unwrap();
        assert_eq!(states.len(), 2);
        for (field, owner, initial) in [("a", "First", "More"), ("b", "Second", "Other")] {
            for (state, variant) in states.iter().zip([initial, "Same"]) {
                assert_eq!(
                    state["system_fields"]["Consumer"][field]["value"],
                    serde_json::json!({"enum_name": owner, "variant": variant})
                );
            }
        }
    }
}

#[test]
fn migrated_withdrawal_keeps_two_account_trace_frames_and_enabledness() {
    // The pre-migration executable returns this same scene vector and trace.
    // Either slot can be chosen. Both balances and both frame values matter.
    let source = include_str!("fixtures/two_account_withdrawal.ab");
    let (report, success) = verify(source);
    assert!(!success);
    assert_eq!(report["diagnostics"], serde_json::json!([]));
    let rows = report["results"].as_array().unwrap();
    let verdicts: Vec<_> = rows
        .iter()
        .map(|r| (r["name"].as_str().unwrap(), r["kind"].as_str().unwrap()))
        .collect();
    assert_eq!(
        verdicts,
        [
            ("one_debit", "scene_pass"),
            ("impossible_double_debit", "scene_fail"),
            ("third_withdraw_disabled", "scene_fail")
        ]
    );
    let behavior = &rows[0]["evidence"]["payload"]["payload"]["payload"]["payload"]["behavior"];
    let states = behavior["states"].as_array().unwrap();
    assert_eq!(states.len(), 2);
    for (state, expected) in states.iter().zip([[10, 10], [9, 10]]) {
        let slots = state["entity_slots"].as_array().unwrap();
        let mut balances = Vec::new();
        for (index, slot) in slots.iter().enumerate() {
            assert_eq!(
                slot["slot_ref"],
                serde_json::json!({"entity":"Account","slot":index})
            );
            assert_eq!(slot["state"]["active"], true);
            let fields = &slot["state"]["fields"];
            assert_eq!(
                fields["marker"],
                serde_json::json!({"kind":"int","value":7})
            );
            balances.push(fields["balance"]["value"].as_i64().unwrap());
        }
        balances.sort_unstable();
        assert_eq!(balances, expected);
    }
    let transitions = behavior["transitions"].as_array().unwrap();
    assert_eq!(transitions.len(), 1);
    let steps = transitions[0]["atomic_steps"].as_array().unwrap();
    assert_eq!(steps.len(), 1);
    assert_eq!(steps[0]["system"], "Bank");
    assert_eq!(steps[0]["command"], "withdraw");
}

//! One system-level claim over declarative, atomic imperative, mixed and
//! interleavable definitions of the same public operation. Atomic bodies are
//! one transition; an interleavable body exposes its genuine intermediate
//! states to ordinary `verify` and scenes, and every reported behavior replays
//! through the process interpreter.
use abide::witness::op::WitnessValue;
use abide::{
    driver,
    verify::{execute_process_schedule, ProcessScheduleStep as Step},
};
use serde_json::Value;
use std::process::Command;

const STATE: &str = "system Bank {\n    a: int = 100;\n    b: int = 0;\n";

/// Identical claims, bounds, assumptions and scene for every definition.
const CLAIMS: &str = r"
verify conserved [depth: 6] {
    assume { let k = Bank {}; stutter; }
    assert always a + b == 100;
}
verify bounded_total [depth: 6] {
    assume { let k = Bank {}; stutter; }
    assert always a + b <= 100;
}
scene moved {
    given { let k = Bank {}; }
    when { k.transfer(); }
    then { assert k.a == 90 and k.b == 10; }
}
";

const DECLARATIVE: &str = "    command transfer() when a >= 10 = { a' = a - 10; b' = b + 10; }\n";
const IMPERATIVE: &str = "    command transfer() when a >= 10 = {
        var amount = 10;
        a' = a - amount;
        var credited = b + amount;
        b' = credited;
    }\n";
/// Imperative local computation feeding one simultaneous update group.
const MIXED: &str = "    command transfer() when a >= 10 = {
        var amount = 10;
        a' = a - amount;
        b' = b + amount;
    }\n";
/// The same writes as separately scheduled process boundaries.
const INTERLEAVED: &str = "    command transfer() when a >= 10 {
        a' = a - 10;
        b' = b + 10;
    }\n";

#[test]
fn verify_alias_retains_the_declared_receiver_through_replay() {
    for solver in ["z3", "cvc5"] {
        let original = "module Q;
            system S() { x: int = 0; command inc() = { x' = 1; } }
            verify v [depth: 3] { assume { let s = S {}; } assert always s.x <= 1; }";
        let report = verify(original, solver);
        assert_eq!(result(&report, "v")["kind"], "checked", "{report}");
        let both = "system S { x: int = 0; command inc() = { x' = 1; } }
            system Other { x: int = 7; command stay() = { x' = x; } }
            verify safe [depth: 3] { assume { let s = S {}; let o = Other {}; stutter; }
                assert always (s.x <= 1 and o.x == 7); }
            verify broken [depth: 3] { assume { let o = Other {}; let s = S {}; stutter; }
                assert always s.x == 0; }";
        let report = verify(both, solver);
        assert_eq!(result(&report, "safe")["kind"], "checked", "{report}");
        let bad = result(&report, "broken");
        assert_eq!(bad["kind"], "counterexample", "{report}");
        assert_eq!(bad["replay"]["checked"], true, "{report}");
        assert_eq!(bad["replay"]["property_violated"], true);
        assert_eq!(bad["replay"]["steps"], 1);
    }
}

#[test]
fn verify_alias_observes_atomic_and_intermediate_balances() {
    for solver in ["z3", "cvc5"] {
        for definition in [INTERLEAVED, DECLARATIVE] {
            let input = source(definition)
                .replace(
                    "a + b == 100",
                    "(if k.a == 100 { k.b == 0 } else { k.a + k.b == 100 })",
                )
                .replace("a + b <= 100", "k.a + k.b <= 100");
            let report = verify(&input, solver);
            let claim = result(&report, "conserved");
            if definition == INTERLEAVED {
                assert_eq!(claim["kind"], "counterexample", "{report}");
                assert_eq!(balances(behavior(claim)), vec![(100, 0), (100, 0), (90, 0)]);
                assert_eq!(claim["replay"]["checked"], true);
                assert_eq!(claim["replay"]["property_violated"], true);
            } else {
                assert_eq!(claim["kind"], "checked", "{report}");
            }
            assert_eq!(
                result(&report, "bounded_total")["kind"],
                "checked",
                "{report}"
            );
            assert_eq!(result(&report, "moved")["kind"], "scene_pass", "{report}");
        }
    }
}

fn source(definition: &str) -> String {
    format!("{STATE}{definition}}}\n{CLAIMS}")
}

fn verify(source: &str, solver: &str) -> Value {
    verify_with(source, solver, &["--bounded-only"])
}

/// Verify without `--bounded-only`: exhausted searches report `proved`.
fn verify_exhaustive(source: &str, solver: &str) -> Value {
    verify_with(source, solver, &[])
}

fn verify_with(source: &str, solver: &str, mode: &[&str]) -> Value {
    verify_with_deadline(source, solver, mode, "15")
}

fn verify_with_deadline(source: &str, solver: &str, mode: &[&str], seconds: &str) -> Value {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("bank.ab");
    std::fs::write(&path, source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("verify")
        .arg(&path)
        .args(mode)
        .args(["--solver", solver, "--timeout", seconds, "--report", "json"])
        .arg(dir.path())
        .output()
        .unwrap();
    let text = std::fs::read_to_string(dir.path().join("bank.report.json"))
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
        .find(|result| result["name"] == name)
        .unwrap_or_else(|| panic!("missing {name}: {report}"))
}

/// The reported behavior; deadlock and liveness witnesses wrap it.
fn behavior(result: &Value) -> &Value {
    let payload = &result["evidence"]["payload"]["payload"]["payload"]["payload"];
    if payload["behavior"].is_null() {
        &payload["witness"]["behavior"]
    } else {
        &payload["behavior"]
    }
}

/// `(a, b)` of every reported state.
fn balances(behavior: &Value) -> Vec<(i64, i64)> {
    behavior["states"]
        .as_array()
        .unwrap()
        .iter()
        .map(|state| {
            let bank = &state["system_fields"]["Bank"];
            (
                bank["a"]["value"].as_i64().unwrap(),
                bank["b"]["value"].as_i64().unwrap(),
            )
        })
        .collect()
}

fn observation(transition: &Value, name: &str) -> Option<i64> {
    transition["observations"]
        .as_array()?
        .iter()
        .find(|o| o["name"] == name)
        .and_then(|o| o["value"]["value"].as_i64())
}

/// `(step_name, invocation)` of every reported transition.
fn boundaries(behavior: &Value) -> Vec<(String, Option<i64>)> {
    behavior["transitions"]
        .as_array()
        .unwrap()
        .iter()
        .map(|transition| {
            let step = &transition["atomic_steps"][0];
            assert_eq!(step["system"], "Bank", "{transition}");
            assert_eq!(step["command"], "transfer", "{transition}");
            (
                step["step_name"].as_str().unwrap().to_owned(),
                observation(transition, "invocation"),
            )
        })
        .collect()
}

fn execution_ir(source: &str) -> abide::ir::types::IRProgram {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("bank.ab");
    std::fs::write(&path, source).unwrap();
    let lowered = driver::lower_files_for_execution(&[path]).unwrap();
    assert!(lowered.diagnostics.is_empty(), "{:?}", lowered.diagnostics);
    lowered.ir_program
}

fn trace_balances(trace: &abide::verify::ProcessTrace) -> Vec<(i64, i64)> {
    trace
        .states
        .iter()
        .map(|state| {
            let bank = &state.system_fields()["Bank"];
            let int = |name: &str| match &bank[name] {
                WitnessValue::Int(value) => *value,
                other => panic!("{other:?}"),
            };
            (int("a"), int("b"))
        })
        .collect()
}

/// The admission's arguments, read back from its reported parameters.
fn reported_args(step: &Value) -> Vec<WitnessValue> {
    step["params"]
        .as_array()
        .map(|params| {
            params
                .iter()
                .map(|param| serde_json::from_value(param["value"].clone()).unwrap())
                .collect()
        })
        .unwrap_or_default()
}

/// Rebuild the supplied schedule from reported transitions alone.
fn reported_schedule(behavior: &Value) -> Vec<Step> {
    behavior["transitions"]
        .as_array()
        .unwrap()
        .iter()
        .map(|transition| {
            let Some(step) = transition["atomic_steps"].get(0) else {
                return Step::Idle;
            };
            let alternative =
                usize::try_from(observation(transition, "alternative").unwrap()).unwrap();
            // A nested call's admission (or atomic call) is labelled like a
            // root's; only one of the root itself is an environment start.
            let starts = step["step_name"] == "admission" || step["step_name"] == "atomic";
            if starts && observation(transition, "invocation") == observation(transition, "root") {
                Step::Start {
                    system: step["system"].as_str().unwrap().into(),
                    command: step["command"].as_str().unwrap().into(),
                    args: reported_args(step),
                    alternative,
                }
            } else {
                Step::Resume {
                    invocation: usize::try_from(observation(transition, "root").unwrap()).unwrap(),
                    alternative,
                }
            }
        })
        .collect()
}

/// The distinguishing schedule, established without the verifier: admitted
/// and debited, the total is 90; the credit restores it at the next boundary.
#[test]
fn process_api_exposes_the_deficit_between_debit_and_credit() {
    let ir = execution_ir(&source(INTERLEAVED));
    let resume = || Step::Resume {
        invocation: 0,
        alternative: 0,
    };
    let start = Step::Start {
        system: "Bank".into(),
        command: "transfer".into(),
        args: vec![],
        alternative: 0,
    };
    let trace = execute_process_schedule(&ir, &[start, resume(), resume(), resume()]).unwrap();
    assert_eq!(
        trace_balances(&trace),
        vec![(100, 0), (100, 0), (90, 0), (90, 10), (90, 10)]
    );
    assert_eq!(trace.completed, vec![0]);
}

#[test]
fn atomic_transfer_definitions_conserve_the_total_and_complete() {
    for (label, definition) in [
        ("declarative", DECLARATIVE),
        ("imperative", IMPERATIVE),
        ("mixed", MIXED),
    ] {
        for solver in ["z3", "cvc5"] {
            let report = verify(&source(definition), solver);
            assert_eq!(result(&report, "conserved")["kind"], "checked", "{label}");
            assert_eq!(
                result(&report, "bounded_total")["kind"],
                "checked",
                "{label}"
            );
            assert_eq!(result(&report, "moved")["kind"], "scene_pass", "{label}");
            let unmoved =
                source(definition).replace("k.a == 90 and k.b == 10", "k.a == 90 and k.b == 0");
            let report = verify(&unmoved, solver);
            assert_eq!(result(&report, "moved")["kind"], "scene_fail", "{label}");
        }
    }
}

#[test]
fn interleaved_transfer_exposes_the_deficit_to_the_identical_claim() {
    for solver in ["z3", "cvc5"] {
        let report = verify(&source(INTERLEAVED), solver);
        let conserved = result(&report, "conserved");
        assert_eq!(conserved["kind"], "counterexample", "{report}");
        let cx = behavior(conserved);
        assert_eq!(balances(cx), vec![(100, 0), (100, 0), (90, 0)], "{report}");
        assert_eq!(
            boundaries(cx),
            vec![("admission".into(), Some(0)), ("step".into(), Some(0))],
            "{report}"
        );
        assert_eq!(conserved["replay"]["checked"], true, "{report}");
        assert_eq!(conserved["replay"]["property_violated"], true, "{report}");
        assert_eq!(
            conserved["replay"]["engine"], "process-interpreter",
            "{report}"
        );

        let stable = result(&report, "bounded_total");
        assert_eq!(stable["kind"], "checked", "{report}");
        assert_eq!(stable["depth"], 6, "{report}");

        let moved = result(&report, "moved");
        assert_eq!(moved["kind"], "scene_pass", "{report}");
        let witness = behavior(moved);
        assert_eq!(
            balances(witness),
            vec![(100, 0), (100, 0), (90, 0), (90, 10), (90, 10)],
            "{report}"
        );
        assert_eq!(
            boundaries(witness),
            vec![
                ("admission".into(), Some(0)),
                ("step".into(), Some(0)),
                ("step".into(), Some(0)),
                ("completion".into(), Some(0)),
            ],
            "{report}"
        );

        let unmoved =
            source(INTERLEAVED).replace("k.a == 90 and k.b == 10", "k.a == 90 and k.b == 0");
        let report = verify(&unmoved, solver);
        assert_eq!(result(&report, "moved")["kind"], "scene_fail", "{report}");
    }
}

#[test]
fn reported_counterexample_and_scene_replay_through_the_process_interpreter() {
    let source = source(INTERLEAVED);
    let ir = execution_ir(&source);
    let report = verify(&source, "z3");
    for name in ["conserved", "moved"] {
        let reported = behavior(result(&report, name));
        let trace = execute_process_schedule(&ir, &reported_schedule(reported))
            .unwrap_or_else(|error| panic!("{name}: {error:?}"));
        assert_eq!(trace_balances(&trace), balances(reported), "{name}");
    }
}

/// Two admitted transfers may both debit before either credits: the
/// interleaved total reaches 80, which no atomic definition can expose.
#[test]
fn concurrent_interleaved_transfers_race_while_atomic_ones_cannot() {
    let claim = "verify floor [depth: 6] {
    assume { let k = Bank {}; stutter; }
    assert always a + b >= 90;
}\n";
    for solver in ["z3", "cvc5"] {
        let interleaved = format!("{STATE}{INTERLEAVED}}}\n{claim}");
        let report = verify(&interleaved, solver);
        let floor = result(&report, "floor");
        assert_eq!(floor["kind"], "counterexample", "{report}");
        let cx = behavior(floor);
        assert_eq!(balances(cx).last(), Some(&(80, 0)), "{report}");
        let invocations: std::collections::BTreeSet<_> = boundaries(cx)
            .into_iter()
            .filter_map(|(_, id)| id)
            .collect();
        assert_eq!(invocations.len(), 2, "{report}");
        assert_eq!(floor["replay"]["property_violated"], true, "{report}");

        let atomic = format!("{STATE}{DECLARATIVE}}}\n{claim}");
        assert_eq!(result(&verify(&atomic, solver), "floor")["kind"], "checked");
    }
}

/// Claims the process route cannot yet decide are capability errors, never
/// a proof, a pass or an empty behavior.
#[test]
fn undecidable_process_claims_stay_unsupported() {
    let checks = [
        (
            "theorem total for Bank { show always a + b <= 100; }",
            "total",
        ),
        (
            "verify settles [depth: 6] { assume { let k = Bank {}; stutter; } assert eventually always b > 0; }",
            "settles",
        ),
    ];
    for (claim, name) in checks {
        let source = format!("{STATE}{INTERLEAVED}}}\n{claim}\n");
        let report = verify(&source, "z3");
        let outcome = result(&report, name);
        assert_eq!(outcome["kind"], "verification_error", "{name}: {report}");
        assert_eq!(outcome["category"], "unsupported", "{name}: {report}");
    }
    let parameterized = format!(
        "{STATE}    command transfer(n: int) when a >= n {{ a' = a - n; b' = b + n; }}\n}}\n{CLAIMS}"
    );
    let report = verify(&parameterized, "z3");
    let conserved = result(&report, "conserved");
    assert_eq!(conserved["kind"], "verification_error", "{report}");
    assert!(
        conserved["reason"]
            .as_str()
            .unwrap()
            .contains("not enumerable"),
        "{report}"
    );
}

/// A process step passing a value outside the callee's declared domain is a
/// caller fault on a legal schedule, never a call that silently blocks.
#[test]
fn an_invalid_callee_argument_is_a_fault_not_a_blocked_call() {
    let source = r"
system Ledger {
    posted: int = 0;
    command post(n: int { $ > 0 }) = { posted' = posted + n; }
}
system Bank {
    a: int = 100;
    b: int = 0;
    command transfer() when a >= 10 {
        a' = a - 10;
        Ledger::post(0);
        b' = b + 10;
    }
}
verify bounded_total [depth: 6] {
    assume { let k = Bank {}; stutter; }
    assert always a + b <= 100;
}
";
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver);
        let outcome = result(&report, "bounded_total");
        assert_eq!(outcome["kind"], "unprovable", "{report}");
        let hint = outcome["hint"].as_str().unwrap();
        assert!(
            hint.contains("argument `n` is outside its declared domain")
                && hint.contains("after 3 process boundaries"),
            "{report}"
        );
        let valid = verify(&source.replace("post(0)", "post(1)"), solver);
        assert_eq!(
            result(&valid, "bounded_total")["kind"],
            "checked",
            "{valid}"
        );
    }
}

// ── Slice 2: guard and contract roles, deadlock and scope disclosure ──

/// A two-system program: `Outer::go` is interleavable and calls `Inner::pass`.
fn nested(inner_header: &str, open: bool, claims: &str) -> String {
    format!(
        "system Inner {{\n    open: bool = {open};\n    command pass(){inner_header} = {{ }}\n}}\n\
         system Outer {{\n    started: bool = false;\n    done: bool = false;\n    \
         command go() when not started {{ started' = true; Inner::pass(); done' = true; }}\n}}\n{claims}"
    )
}

const NESTED_CLAIMS: &str = r"
verify never [depth: 5] { assume { let o = Outer {}; stutter; } assert always not done; }
scene went { given { let o = Outer {}; } when { o.go(); } then { assert o.done; } }
";

fn reason(result: &Value) -> String {
    result["reason"]
        .as_str()
        .or_else(|| result["hint"].as_str())
        .unwrap_or_else(|| panic!("no reason: {result}"))
        .to_owned()
}

#[test]
fn a_false_when_disables_while_invalid_calls_and_broken_ensures_are_faults() {
    for solver in ["z3", "cvc5"] {
        // Root guard false: the invocation is never admitted. Nothing is
        // faulted; the claim holds and the scene has no witness.
        let gate = |header: &str, open: bool| {
            format!(
                "system Gate {{\n    open: bool = {open};\n    done: bool = false;\n    \
                 command go(){header} {{ done' = true; }}\n}}\n\
                 verify never [depth: 4] {{ assume {{ let g = Gate {{}}; stutter; }} assert always not done; }}\n\
                 scene went {{ given {{ let g = Gate {{}}; }} when {{ g.go(); }} then {{ assert g.done; }} }}\n"
            )
        };
        let report = verify(&gate(" when open", false), solver);
        assert_eq!(result(&report, "never")["kind"], "checked", "{report}");
        let went = result(&report, "went");
        assert_eq!(went["kind"], "scene_fail", "{report}");
        assert!(reason(went).contains("never admitted"), "{report}");
        assert!(reason(went).contains("`when`"), "{report}");
        // Control: the same guard true admits and completes the invocation.
        let report = verify(&gate(" when open", true), solver);
        assert_eq!(
            result(&report, "never")["kind"],
            "counterexample",
            "{report}"
        );
        assert_eq!(result(&report, "went")["kind"], "scene_pass", "{report}");

        // Root `requires` false: an invalid call, never a disabled one.
        let report = verify(&gate(" requires open", false), solver);
        for name in ["never", "went"] {
            let invalid = result(&report, name);
            assert_ne!(invalid["kind"], "checked", "{report}");
            assert_ne!(invalid["kind"], "scene_fail", "{report}");
            assert!(reason(invalid).contains("precondition"), "{report}");
            assert!(reason(invalid).contains("Gate::go"), "{report}");
        }
        assert_eq!(
            result(&report, "went")["category"],
            "contract_violation",
            "{report}"
        );

        // A nested disabled call blocks the admitted process at the call.
        let report = verify(&nested(" when open", false, NESTED_CLAIMS), solver);
        assert_eq!(result(&report, "never")["kind"], "checked", "{report}");
        let went = result(&report, "went");
        assert_eq!(went["kind"], "scene_fail", "{report}");
        assert!(reason(went).contains("blocks"), "{report}");
        assert!(reason(went).contains("Inner::pass"), "{report}");
        assert!(!reason(went).contains("never admitted"), "{report}");
        let report = verify(&nested(" when open", true, NESTED_CLAIMS), solver);
        assert_eq!(result(&report, "went")["kind"], "scene_pass", "{report}");

        // A nested invalid call is a fault of the admitted process.
        let report = verify(&nested(" requires open", false, NESTED_CLAIMS), solver);
        for name in ["never", "went"] {
            let invalid = result(&report, name);
            assert!(reason(invalid).contains("precondition"), "{report}");
            assert!(reason(invalid).contains("Inner::pass"), "{report}");
        }

        // `ensures` relates admission to completion and is checked there.
        let broken = source(INTERLEAVED).replace(
            "transfer() when a >= 10 {",
            "transfer() when a >= 10 ensures a' + b' == a + b + 1 {",
        );
        let report = verify(&broken, solver);
        // `conserved` already fails at the deficit, before any completion.
        for name in ["bounded_total", "moved"] {
            let fault = result(&report, name);
            assert!(reason(fault).contains("postcondition"), "{report}");
            assert!(reason(fault).contains("Bank::transfer"), "{report}");
        }
        // Relating the whole total to admission fails under interference: a
        // concurrent debit lands between this invocation's admission and
        // completion. The fault is genuine, not a broken checker.
        let interfered = source(INTERLEAVED).replace(
            "transfer() when a >= 10 {",
            "transfer() when a >= 10 ensures a' + b' == a + b {",
        );
        let report = verify(&interfered, solver);
        assert!(
            reason(result(&report, "bounded_total")).contains("postcondition"),
            "{report}"
        );
        // Its own credit is never undone by interference.
        let kept = source(INTERLEAVED).replace(
            "transfer() when a >= 10 {",
            "transfer() when a >= 10 ensures b' >= b + 10 {",
        );
        let report = verify(&kept, solver);
        assert_eq!(
            result(&report, "bounded_total")["kind"],
            "checked",
            "{report}"
        );
        assert_eq!(result(&report, "moved")["kind"], "scene_pass", "{report}");
    }
}

const DEADLOCK_CLAIM: &str = r"
verify progress [depth: 8] { assume { let o = Outer {}; no stutter; } assert always true; }
";

#[test]
fn without_stutter_a_blocked_invocation_is_a_replayable_deadlock() {
    for solver in ["z3", "cvc5"] {
        let report = verify(&nested(" when open", false, DEADLOCK_CLAIM), solver);
        let blocked = result(&report, "progress");
        assert_eq!(blocked["kind"], "deadlock", "{report}");
        assert!(reason(blocked).contains("Inner::pass"), "{report}");
        assert!(reason(blocked).contains("replayed"), "{report}");
        let diagnostics = blocked["event_diagnostics"].to_string();
        assert!(diagnostics.contains("blocked"), "{report}");
        // The deadlock state still holds the unfinished invocation.
        let cx = behavior(blocked);
        let last = cx["states"].as_array().unwrap().last().unwrap().clone();
        assert_eq!(
            last["system_fields"]["Outer"]["done"]["value"], false,
            "{report}"
        );
        assert_eq!(
            last["system_fields"]["Outer"]["started"]["value"], true,
            "{report}"
        );
        let kinds: Vec<_> = cx["transitions"]
            .as_array()
            .unwrap()
            .iter()
            .map(|t| {
                t["atomic_steps"][0]["step_name"]
                    .as_str()
                    .unwrap()
                    .to_owned()
            })
            .collect();
        assert!(!kinds.contains(&"completion".to_owned()), "{report}");
        // Rebuilt from the reported transitions alone, the schedule re-executes
        // to the same blocked state, and the frame still cannot move.
        let ir = execution_ir(&nested(" when open", false, DEADLOCK_CLAIM));
        let schedule = reported_schedule(cx);
        let trace = execute_process_schedule(&ir, &schedule).unwrap();
        assert_eq!(trace.completed, Vec::<usize>::new(), "{report}");
        let mut extended = schedule.clone();
        extended.push(Step::Resume {
            invocation: 0,
            alternative: 0,
        });
        assert!(
            execute_process_schedule(&ir, &extended).is_err(),
            "the blocked frame moved: {report}"
        );

        // Control: the open call completes; the system then ends, which is the
        // established finite-trace deadlock, reached only after completion.
        let report = verify(&nested(" when open", true, DEADLOCK_CLAIM), solver);
        let ended = result(&report, "progress");
        assert_eq!(ended["kind"], "deadlock", "{report}");
        let cx = behavior(ended);
        let last = cx["states"].as_array().unwrap().last().unwrap().clone();
        assert_eq!(
            last["system_fields"]["Outer"]["done"]["value"], true,
            "{report}"
        );
        // Control: with stuttering the same blocked program has no deadlock.
        let stutter = nested(
            " when open",
            false,
            &DEADLOCK_CLAIM.replace("no stutter", "stutter"),
        );
        assert_eq!(
            result(&verify(&stutter, solver), "progress")["kind"],
            "checked"
        );
    }
}

#[test]
fn process_results_disclose_scope_separately_from_assumptions() {
    let report = verify(&source(INTERLEAVED), "z3");
    for name in ["conserved", "bounded_total"] {
        let assumptions = result(&report, name)["assumptions"]
            .as_array()
            .unwrap()
            .clone();
        let scope = assumptions
            .iter()
            .find(|a| a["kind"] == "process_scope")
            .unwrap_or_else(|| panic!("{name} lacks a process scope: {report}"));
        assert_eq!(scope["transition_depth"], 6, "{report}");
        assert_eq!(scope["live_roots"], 6, "{report}");
        assert_eq!(scope["call_depth"], 6, "{report}");
        assert_eq!(
            scope["roots"],
            serde_json::json!(["Bank::transfer"]),
            "{report}"
        );
        assert!(
            scope["root_arguments"].as_str().unwrap().contains("bool"),
            "{report}"
        );
        assert!(scope["entity_slots"].is_u64(), "{report}");
        assert!(
            assumptions.iter().any(|a| a["kind"] == "stutter"),
            "{report}"
        );
    }
}

// ── Slice 3: liveness with explicit process fairness targets ──

/// One job: admitted while not started; its first boundary marks it
/// started, its second finishes it. `{middle}` is spliced between them.
fn job(middle: &str, assumptions: &str) -> String {
    format!(
        "system Gate {{\n    open: bool = true;\n    command pass() when open = {{ }}\n}}\n\
         system Job {{\n    started: bool = false;\n    done: bool = false;\n    \
         command run() when not started {{ started' = true; {middle}done' = true; }}\n}}\n\
         verify finishes [depth: 10] {{ assume {{ let j = Job {{}}; stutter; {assumptions} }} assert eventually done; }}\n"
    )
}

fn lasso_states(result: &Value) -> (Vec<(bool, bool)>, usize) {
    let states = behavior(result)["states"]
        .as_array()
        .unwrap()
        .iter()
        .map(|state| {
            let job = &state["system_fields"]["Job"];
            (
                job["started"]["value"].as_bool().unwrap(),
                job["done"]["value"].as_bool().unwrap(),
            )
        })
        .collect();
    (
        states,
        usize::try_from(result["loop_start"].as_u64().unwrap()).unwrap(),
    )
}

#[test]
/// `eventually done` observes a shared flag, not the return of an
/// invocation; `a_flag_claim_is_not_evidence_of_return` keeps that visible.
///
/// Before the 2026-12-02 decision, continuation-only fairness (then `fair
/// continue Job::run`) let the job never start; that verdict is kept in the
/// historical receipts. `fair* Job::run` now includes start fairness.
fn starred_fairness_reaches_the_done_flag_that_start_fairness_alone_starves() {
    for solver in ["z3", "cvc5"] {
        // One annotation covers starting and stepping the job.
        let star = verify(&job("", "fair* Job::run;"), solver);
        let finishes = result(&star, "finishes");
        assert_eq!(finishes["kind"], "checked", "{star}");
        let components = fairness_assumptions(finishes);
        assert_eq!(
            components,
            [
                ("Job::run".to_owned(), "start".to_owned(), false),
                ("Job::run".to_owned(), "step".to_owned(), false)
            ],
            "{star}"
        );
        // Writing the start component again is redundant.
        let both = verify(&job("", "fair Job::run; fair* Job::run;"), solver);
        let finishes = result(&both, "finishes");
        assert_eq!(finishes["kind"], "checked", "{both}");
        assert_eq!(fairness_assumptions(finishes), components, "{both}");

        // Start fairness alone: the started invocation idles forever.
        let report = verify(&job("", "fair Job::run;"), solver);
        let starved = result(&report, "finishes");
        assert_eq!(starved["kind"], "liveness_violation", "{report}");
        let (states, loop_start) = lasso_states(starved);
        assert_eq!(states[loop_start], (true, false), "{report}");
        assert!(states[loop_start..].iter().all(|s| !s.1), "{report}");

        // No fairness at all: stuttering violates it.
        let report = verify(&job("", ""), solver);
        assert_eq!(
            result(&report, "finishes")["kind"],
            "liveness_violation",
            "{report}"
        );

        // A step blocked at a disabled call is not enabled, so neither
        // strength makes the invocation return.
        for fairness in ["fair* Job::run;", "strong fair* Job::run;"] {
            let blocked =
                job("Gate::pass(); ", fairness).replace("open: bool = true", "open: bool = false");
            let report = verify(&blocked, solver);
            let stuck = result(&report, "finishes");
            assert_eq!(stuck["kind"], "liveness_violation", "{fairness}: {report}");
            let (states, loop_start) = lasso_states(stuck);
            assert_eq!(states[loop_start], (true, false), "{report}");
            // The same call open completes under the same fairness.
            let open = job("Gate::pass(); ", fairness);
            assert_eq!(
                result(&verify(&open, solver), "finishes")["kind"],
                "checked"
            );
        }
    }
}

#[test]
fn the_reported_lasso_replays_through_the_process_interpreter() {
    let source = job("", "fair Job::run;");
    let report = verify(&source, "z3");
    let starved = result(&report, "finishes");
    let schedule = reported_schedule(behavior(starved));
    let ir = execution_ir(&source);
    let trace = execute_process_schedule(&ir, &schedule).unwrap();
    let (states, loop_start) = lasso_states(starved);
    assert_eq!(trace.states.len(), states.len(), "{report}");
    // The cycle closes: its last state is its first.
    assert_eq!(states.last(), Some(&states[loop_start]), "{report}");
    assert!(
        trace.completed.is_empty(),
        "the starved invocation completed: {report}"
    );
}

#[test]
fn fairness_targets_are_named_and_atomic_starred_fairness_is_start_fairness() {
    // `fair X` on an interleavable operation is start fairness: the job
    // starts, and may then be starved (no step fairness).
    for solver in ["z3", "cvc5"] {
        let report = verify(&job("", "fair Job::run;"), solver);
        let starved = result(&report, "finishes");
        assert_eq!(starved["kind"], "liveness_violation", "{report}");
        let (states, loop_start) = lasso_states(starved);
        assert_eq!(states[loop_start], (true, false), "{report}");
        assert_eq!(
            fairness_assumptions(starved),
            [("Job::run".to_owned(), "start".to_owned(), false)],
            "{report}"
        );
    }
    // The retired selectors are rejected, and no result is produced.
    // `fair admit X` maps exactly to `fair X`; continuation-only fairness
    // has no exact replacement, and the suggestion discloses that `fair* X`
    // also adds start fairness.
    for (retired, expected) in [
        (
            "fair admit Job::run;",
            &["has been replaced by `fair X`"][..],
        ),
        (
            "strong fair admit Job::run;",
            &["has been replaced by `fair X`"][..],
        ),
        (
            "fair continue Job::run;",
            &["has no exact replacement", "`fair* X`", "start fairness"][..],
        ),
        (
            "strong fair continue Job::run;",
            &["has no exact replacement", "`fair* X`", "start fairness"][..],
        ),
    ] {
        let (report, diagnostics) = verify_with_diagnostics(&job("", retired));
        for text in expected {
            assert!(diagnostics.contains(text), "{retired}: {report}");
        }
        assert!(report["results"].as_array().unwrap().is_empty(), "{report}");
    }
    // On an atomic operation `fair* X` is accepted and is `fair X`.
    let atomic = |assumption: &str| {
        job("", assumption).replace(
            "command run() when not started {",
            "command run() when not started = {",
        )
    };
    for solver in ["z3", "cvc5"] {
        for (plain, star) in [
            ("fair Job::run;", "fair* Job::run;"),
            ("strong fair Job::run;", "strong fair* Job::run;"),
        ] {
            let plain_report = verify(&atomic(plain), solver);
            let star_report = verify(&atomic(star), solver);
            let (plain_result, star_result) = (
                result(&plain_report, "finishes"),
                result(&star_report, "finishes"),
            );
            assert_ne!(plain_result["kind"], "liveness_violation", "{plain_report}");
            assert_eq!(plain_result["kind"], star_result["kind"], "{star_report}");
            assert_eq!(
                plain_result["method"], star_result["method"],
                "{star_report}"
            );
            assert_eq!(
                fairness_assumptions(plain_result),
                fairness_assumptions(star_result),
                "{star_report}"
            );
            assert!(
                !star_report.to_string().contains("\"step\""),
                "{star_report}"
            );
        }
    }
}

fn verify_with_diagnostics(source: &str) -> (Value, String) {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("bank.ab");
    std::fs::write(&path, source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("verify")
        .arg(&path)
        .args(["--bounded-only", "--solver", "z3", "--report", "json"])
        .arg(dir.path())
        .output()
        .unwrap();
    assert!(!output.status.success(), "{output:?}");
    let text = std::fs::read_to_string(dir.path().join("bank.report.json"))
        .unwrap_or_else(|error| panic!("{error}: {output:?}"));
    let report: Value = serde_json::from_str(&text).unwrap();
    let diagnostics = report["diagnostics"].to_string();
    (report, diagnostics)
}

// ── Slice 4: scene arguments, system queries and several process events ──

fn scene_source(body: &str, initial_a: i64, scenes: &str) -> String {
    format!(
        "system Bank {{\n    a: int = {initial_a};\n    b: int = 0;\n    \
         command transfer() when a >= 10 {body} a' = a - 10; b' = b + 10; }}\n    \
         command pay(full: bool) when a >= 10 {body} a' = a - 10; b' = b + 10; }}\n    \
         query total() = a + b;\n}}\n{scenes}"
    )
}

#[test]
fn scenes_take_boolean_literal_arguments_and_system_queries_on_both_routes() {
    let scenes = r"
scene paid { given { let k = Bank {}; } when { k.pay(true); } then { assert k.a == 90; } }
scene queried { given { let k = Bank {}; } when { k.transfer(); } then { assert k.total() == 100; } }
scene misqueried { given { let k = Bank {}; } when { k.transfer(); } then { assert k.total() == 90; } }
scene bare { given { let k = Bank {}; } when { k.transfer(); } then { assert a == 90 and b == 10; } }
";
    for solver in ["z3", "cvc5"] {
        for body in ["{", "= {"] {
            let report = verify(&scene_source(body, 100, scenes), solver);
            for name in ["paid", "queried", "bare"] {
                assert_eq!(
                    result(&report, name)["kind"],
                    "scene_pass",
                    "{body} {name}: {report}"
                );
            }
            assert_eq!(
                result(&report, "misqueried")["kind"],
                "scene_fail",
                "{body}: {report}"
            );
        }
    }
}

#[test]
fn process_scenes_sequence_or_interleave_several_invocations() {
    let scenes = r"
scene in_turn { given { let k = Bank {}; } when { let x = k.transfer(); let y = k.transfer(); assume x -> y; } then { assert k.a == -10; } }
scene together { given { let k = Bank {}; } when { let x = k.transfer(); let y = k.transfer(); assume x || y; } then { assert k.a == -10 and k.b == 20; } }
scene textual { given { let k = Bank {}; } when { k.transfer(); k.transfer(); } then { assert k.a == -10; } }
";
    for solver in ["z3", "cvc5"] {
        // With 10 in the account, both transfers complete only when the second
        // is admitted before the first debits: that needs overlap.
        let report = verify(&scene_source("{", 10, scenes), solver);
        let together = result(&report, "together");
        assert_eq!(together["kind"], "scene_pass", "{report}");
        let steps = boundaries_any(behavior(together));
        let completion0 = steps
            .iter()
            .position(|s| *s == ("completion".into(), Some(0)))
            .unwrap();
        let admission1 = steps
            .iter()
            .position(|s| *s == ("admission".into(), Some(1)))
            .unwrap();
        assert!(
            admission1 < completion0,
            "the second admission overlaps the first: {report}"
        );
        // In sequence the second transfer is never admitted.
        for name in ["in_turn", "textual"] {
            let fail = result(&report, name);
            assert_eq!(fail["kind"], "scene_fail", "{name}: {report}");
            assert!(reason(fail).contains("never admitted"), "{name}: {report}");
        }
        // Atomic definitions cannot overlap: the second is disabled.
        let report = verify(&scene_source("= {", 10, scenes), solver);
        assert_eq!(
            result(&report, "together")["kind"],
            "scene_fail",
            "{report}"
        );
        // In sequence with enough money, the second admission follows the first
        // completion and the witness replays.
        let report = verify(
            &scene_source("{", 100, &scenes.replace("-10", "80")),
            solver,
        );
        let in_turn = result(&report, "in_turn");
        assert_eq!(in_turn["kind"], "scene_pass", "{report}");
        let steps = boundaries_any(behavior(in_turn));
        let completion0 = steps
            .iter()
            .position(|s| *s == ("completion".into(), Some(0)))
            .unwrap();
        let admission1 = steps
            .iter()
            .position(|s| *s == ("admission".into(), Some(1)))
            .unwrap();
        assert!(completion0 < admission1, "{report}");
        let ir = execution_ir(&scene_source("{", 100, ""));
        let trace = execute_process_schedule(&ir, &reported_schedule(behavior(in_turn))).unwrap();
        assert_eq!(trace.completed, vec![0, 1], "{report}");
    }
}

#[test]
fn unsupported_process_scene_forms_stay_unknown() {
    let scenes = r"
scene same { given { let k = Bank {}; } when { let x = k.transfer(); let y = k.transfer(); assume x & y; } then { assert true; } }
scene maybe { given { let k = Bank {}; } when { let x = k.transfer(){lone}; } then { assert true; } }
";
    let report = verify(&scene_source("{", 100, scenes), "z3");
    for name in ["same", "maybe"] {
        let unknown = result(&report, name);
        assert_eq!(unknown["kind"], "scene_unknown", "{name}: {report}");
        assert_eq!(unknown["category"], "unsupported", "{name}: {report}");
    }
}

/// `(step_name, invocation)` of every transition, for any operation.
fn boundaries_any(behavior: &Value) -> Vec<(String, Option<i64>)> {
    behavior["transitions"]
        .as_array()
        .unwrap()
        .iter()
        .map(|transition| {
            (
                transition["atomic_steps"][0]["step_name"]
                    .as_str()
                    .unwrap_or_default()
                    .to_owned(),
                observation(transition, "invocation"),
            )
        })
        .collect()
}

// ── Slice 5: QA over interleavable operations ──

fn qa(model: &str, script: &str) -> (bool, String) {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("model.ab"), model).unwrap();
    let path = dir.path().join("check.qa");
    std::fs::write(&path, format!("load \"model.ab\"\n{script}")).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("qa")
        .arg(&path)
        .output()
        .unwrap();
    (
        output.status.success(),
        format!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        ),
    )
}

/// The interleavable body writes Started then Done at separate boundaries;
/// the atomic one moves from Queued to Done in one step.
fn status_job(body: &str) -> String {
    let writes = if body == "{" {
        "status' = @Started; status' = @Done;"
    } else {
        "status' = @Done;"
    };
    format!(
        "enum Status = Queued | Started | Done;\n\
         system Job {{\n    status: Status = @Queued;\n    \
         command run() when status == @Queued {body} {writes} }}\n}}\n\
         entity Cell {{\n    status: Status = @Queued;\n    \
         action advance() when status == @Queued {body} {writes} }}\n}}\n"
    )
}

#[test]
fn qa_shows_each_boundary_of_an_interleavable_operation() {
    let script = "ask transitions from Job.status == @Queued\n\
                  explain path Job.status @Queued -> @Done\n\
                  assert reachable Job.status -> @Started\n\
                  assert reachable Cell.status -> @Done\n\
                  assert reachable Cell.status -> @Started\n";
    let (success, output) = qa(&status_job("{"), script);
    assert!(success, "{output}");
    assert!(!output.contains("E006"), "{output}");
    // One call is two boundary edges, never one atomic Queued -> Done edge.
    assert!(
        output.contains("@Queued -> run (interleavable, boundary 1/2) -> @Started"),
        "{output}"
    );
    assert!(!output.contains("@Queued -> run -> @Done"), "{output}");
    assert!(
        output.contains("run (interleavable, boundary 2/2) -> @Done"),
        "{output}"
    );
    assert!(output.contains("structural summary"), "{output}");
    // The atomic definitions never expose Started.
    let (success, output) = qa(
        &status_job("= {"),
        "assert reachable Job.status -> @Started\n",
    );
    assert!(!success, "{output}");
    let (success, output) = qa(
        &status_job("= {"),
        "assert reachable Cell.status -> @Started\n",
    );
    assert!(!success, "{output}");
    let (_, output) = qa(
        &status_job("= {"),
        "explain path Job.status @Queued -> @Done\n",
    );
    assert!(
        output.contains("@Queued -> run -> @Done") || output.contains("run -> @Done"),
        "{output}"
    );
    assert!(!output.contains("structural summary"), "{output}");
}

// ── Slice 6: guard and contract roles in scenes over atomic definitions ──

/// `closed` is disabled by its guard, `pay` has a caller contract, `bad`
/// breaks its postcondition and `deposit` has no contract at all. The
/// operations of `{mixed}` are atomic; the rest use `{body}`.
fn roles(body: &str, mixed: &str) -> String {
    let of = |name: &str| if mixed.contains(name) { "= {" } else { body };
    format!(
        "system Bank {{\n    a: int = 100;\n    b: int = 0;\n    \
         command closed() when a > 1000 {} a' = a - 10; }}\n    \
         command pay(full: bool) requires full when a >= 10 {} a' = a - 10; b' = b + 10; }}\n    \
         command bad() ensures a' == a {} a' = a - 1; }}\n    \
         command deposit() {} a' = a + 1; }}\n}}\n\
         scene disabled {{ given {{ let k = Bank {{}}; }} when {{ k.closed(); }} then {{ assert true; }} }}\n\
         scene invalid {{ given {{ let k = Bank {{}}; }} when {{ k.pay(false); }} then {{ assert true; }} }}\n\
         scene broken {{ given {{ let k = Bank {{}}; }} when {{ k.bad(); }} then {{ assert true; }} }}\n\
         scene paid {{ given {{ let k = Bank {{}}; }} when {{ k.pay(true); }} then {{ assert k.a == 90 and k.b == 10; }} }}\n\
         scene deposited {{ given {{ let k = Bank {{}}; }} when {{ k.deposit(); }} then {{ assert k.a == 101; }} }}\n",
        of("closed"),
        of("pay"),
        of("bad"),
        of("deposit"),
    )
}

#[test]
fn scenes_distinguish_guard_and_contract_roles_for_every_definition() {
    for solver in ["z3", "cvc5"] {
        for (body, mixed) in [("= {", ""), ("{", ""), ("{", "pay deposit")] {
            let report = verify(&roles(body, mixed), solver);
            let case = format!("{solver} body `{body}` atomic [{mixed}]");
            // A disabled call has no witness and is never a contract fault.
            // `disabled` reaches no contract, so atomic definitions check it
            // on the symbolic route (abide-69cg.7.5), whose reason does not
            // name the guard; the process route names it.
            let disabled = result(&report, "disabled");
            assert_eq!(disabled["kind"], "scene_fail", "{case}: {report}");
            assert_ne!(
                disabled["category"], "contract_violation",
                "{case}: {report}"
            );
            if body == "{" {
                assert!(
                    reason(disabled).contains("never admitted"),
                    "{case}: {report}"
                );
                assert!(reason(disabled).contains("`when`"), "{case}: {report}");
            }
            for (name, contract, operation) in [
                ("invalid", "precondition", "Bank::pay"),
                ("broken", "postcondition", "Bank::bad"),
            ] {
                let fault = result(&report, name);
                assert_eq!(fault["kind"], "scene_unknown", "{case} {name}: {report}");
                assert_eq!(
                    fault["category"], "contract_violation",
                    "{case} {name}: {report}"
                );
                assert!(reason(fault).contains(contract), "{case} {name}: {report}");
                assert!(reason(fault).contains(operation), "{case} {name}: {report}");
            }
            // A contract elsewhere in the program never hides a witness.
            for name in ["paid", "deposited"] {
                assert_eq!(
                    result(&report, name)["kind"],
                    "scene_pass",
                    "{case} {name}: {report}"
                );
            }
        }
    }
}

// ── abide-69cg.7.1: helper preconditions in process properties ──

/// `positive` is defined only for positive arguments; `wrap` calls it
/// without a contract of its own. `step` drops `n` to zero once.
fn partial(initial: i64, body: &str, claims: &str) -> String {
    format!(
        "fn positive(n: int): int requires n > 0 {{ 1 }}\n\
         fn wrap(m: int): int {{ positive(m) }}\n\
         system Job {{\n    n: int = {initial};\n    done: bool = false;\n    \
         command step() when n == 2 {body} n' = 0; }}\n    \
         command finish() when not done {body} done' = true; }}\n}}\n{}",
        claims.replace(
            "FAIR",
            if body == "{" {
                "fair Job::finish; fair* Job::finish;"
            } else {
                "fair Job::finish;"
            },
        )
    )
}

const PARTIAL_CLAIMS: &str = r"
verify direct [depth: 8] { assume { let j = Job {}; stutter; } assert always positive(n) == 1; }
verify nested [depth: 8] { assume { let j = Job {}; stutter; } assert always wrap(n) == 1; }
verify guarded_if [depth: 8] { assume { let j = Job {}; stutter; } assert always (if n > 0 { positive(n) == 1 } else { true }); }
verify guarded_implies [depth: 8] { assume { let j = Job {}; stutter; } assert always (n > 0 implies positive(n) == 1); }
verify guarded_and [depth: 8] { assume { let j = Job {}; stutter; } assert always (not (n > 0) or positive(n) == 1); }
verify in_trigger [depth: 8] { assume { let j = Job {}; stutter; FAIR } assert always (positive(n) == 1 implies eventually done); }
verify in_response [depth: 8] { assume { let j = Job {}; stutter; FAIR } assert always (not done implies eventually positive(n) == 1); }
";

#[test]
fn process_conditional_calls_check_only_reached_domains_and_replay() {
    let claims = "
        verify safe [depth: 4] { assume { let j = Job {}; stutter; } assert always (if n > 0 { wrap(n) == 1 } else { true }); }
        verify wrong [depth: 4] { assume { let j = Job {}; stutter; } assert always (if n == 0 { positive(1) == 0 } else { true }); }
        verify invalid [depth: 4] { assume { let j = Job {}; stutter; } assert always (if n > 0 { true } else { positive(n) == 1 }); }";
    let source = partial(2, "{", claims);
    for solver in ["z3", "cvc5"] {
        let report = verify(&source, solver);
        assert_eq!(result(&report, "safe")["kind"], "checked", "{report}");
        let wrong = result(&report, "wrong");
        assert_eq!(wrong["kind"], "counterexample", "{report}");
        let schedule = reported_schedule(behavior(wrong));
        assert!(!schedule.is_empty());
        execute_process_schedule(&execution_ir(&source), &schedule).unwrap();
        let invalid = result(&report, "invalid");
        assert_eq!(invalid["kind"], "unprovable", "{report}");
        assert!(
            reason(invalid).contains("precondition of 'positive'"),
            "{report}"
        );
    }
}

#[test]
fn helper_preconditions_are_obligations_of_process_properties() {
    for solver in ["z3", "cvc5"] {
        // Initially invalid, and invalid after `step` from 2: both reached.
        for initial in [0, 2] {
            let report = verify(&partial(initial, "{", PARTIAL_CLAIMS), solver);
            for name in ["direct", "nested", "in_trigger", "in_response"] {
                let invalid = result(&report, name);
                assert_eq!(
                    invalid["kind"], "unprovable",
                    "{solver} n={initial} {name}: {report}"
                );
                let hint = reason(invalid);
                assert!(
                    hint.contains("precondition of 'positive'"),
                    "{solver} n={initial} {name}: {report}"
                );
                // Both selectors share the process interpreter; say so.
                assert!(
                    hint.contains("process interpreter"),
                    "{solver} {name}: {report}"
                );
            }
            // A call guarded on its precondition is never invalid.
            for name in ["guarded_implies", "guarded_and"] {
                assert_eq!(
                    result(&report, name)["kind"],
                    "checked",
                    "{solver} n={initial} {name}: {report}"
                );
            }
            assert_eq!(result(&report, "guarded_if")["kind"], "checked", "{report}");
        }
        // Valid throughout (no step from 3): the claims keep their bounded
        // strength (this helper runs `--bounded-only`; exhaustive proof is
        // covered by `helper_preconditions_keep_exhaustive_proofs`).
        let report = verify(&partial(3, "{", PARTIAL_CLAIMS), solver);
        for name in ["direct", "nested", "guarded_implies", "guarded_and"] {
            assert_eq!(
                result(&report, name)["kind"],
                "checked",
                "{solver} {name}: {report}"
            );
        }
        assert_eq!(result(&report, "guarded_if")["kind"], "checked", "{report}");
        for name in ["in_trigger", "in_response"] {
            let valid = result(&report, name);
            assert_ne!(valid["kind"], "unprovable", "{solver} {name}: {report}");
            assert!(
                !valid.to_string().contains("precondition"),
                "{solver} {name}: {report}"
            );
        }
        // The atomic control rejects the same call.
        let report = verify(&partial(0, "= {", PARTIAL_CLAIMS), solver);
        assert!(
            reason(result(&report, "direct")).contains("precondition of 'positive'"),
            "{solver}: {report}"
        );
    }
}

/// The reviewed fixture: the only operation is never enabled, so the search
/// closes and an exhausted search may prove.
fn closed_partial(initial: i64) -> String {
    format!(
        "fn positive(n: int): int requires n > 0 {{ 1 }}\n\
         fn wrap(m: int): int {{ positive(m) }}\n\
         system Job {{\n    n: int = {initial};\n    \
         command wait_here() when false {{ n' = 0; }}\n}}\n\
         verify direct [depth: 3] {{ assume {{ let j = Job {{}}; stutter; }} assert always positive(n) == 1; }}\n\
         verify nested [depth: 3] {{ assume {{ let j = Job {{}}; stutter; }} assert always wrap(n) == 1; }}\n\
         verify guarded [depth: 3] {{ assume {{ let j = Job {{}}; stutter; }} assert always (n > 0 implies positive(n) == 1); }}\n"
    )
}

#[test]
fn helper_preconditions_keep_exhaustive_proofs() {
    for solver in ["z3", "cvc5"] {
        // The reviewed defect: an exhausted search proved a claim that calls
        // `positive` outside its domain.
        let report = verify_exhaustive(&closed_partial(0), solver);
        for name in ["direct", "nested"] {
            let invalid = result(&report, name);
            assert_eq!(invalid["kind"], "unprovable", "{solver} {name}: {report}");
            assert!(
                reason(invalid).contains("precondition of 'positive'"),
                "{solver} {name}: {report}"
            );
        }
        assert_eq!(
            result(&report, "guarded")["kind"],
            "proved",
            "{solver}: {report}"
        );
        // Valid: still proved.
        let report = verify_exhaustive(&closed_partial(2), solver);
        for name in ["direct", "nested", "guarded"] {
            assert_eq!(
                result(&report, name)["kind"],
                "proved",
                "{solver} {name}: {report}"
            );
        }
    }
}

// ── abide-69cg.7.2: continuation fairness of nested invocations ──

/// `child` writes phase 1 then 2; `outer` runs it nested. With `blocked`, the
/// child calls a disabled operation between its writes.
fn nested_fair(assumptions: &str, blocked: bool) -> String {
    let (gate, call) = if blocked {
        ("    command gate() when false = { }\n", " Bank::gate();")
    } else {
        ("", "")
    };
    format!(
        "system Bank {{\n    phase: int = 0;\n{gate}    \
         command child() when phase == 0 {{ phase' = 1;{call} phase' = 2; }}\n    \
         command outer() when phase == 0 {{ Bank::child(); }}\n}}\n\
         verify child_finishes [depth: 6] {{ assume {{ let k = Bank {{}}; stutter; {assumptions} }} \
         assert always ((phase == 1) implies eventually (phase == 2)); }}\n"
    )
}

fn phases(result: &Value) -> (Vec<i64>, usize) {
    let states = behavior(result)["states"]
        .as_array()
        .unwrap()
        .iter()
        .map(|state| {
            state["system_fields"]["Bank"]["phase"]["value"]
                .as_i64()
                .unwrap()
        })
        .collect();
    (
        states,
        usize::try_from(result["loop_start"].as_u64().unwrap()).unwrap(),
    )
}

/// The reported lasso executes through the process interpreter and closes.
fn lasso_replays(source: &str, violation: &Value, report: &Value) {
    let trace = execute_process_schedule(
        &execution_ir(source),
        &reported_schedule(behavior(violation)),
    )
    .unwrap();
    let (states, loop_start) = phases(violation);
    assert_eq!(trace.states.len(), states.len(), "{report}");
    assert_eq!(states.last(), Some(&states[loop_start]), "{report}");
}

fn fairness_status<'a>(violation: &'a Value, event: &str) -> &'a str {
    violation["fairness_analysis"]
        .as_array()
        .unwrap()
        .iter()
        .find(|entry| entry["event"] == event)
        .unwrap_or_else(|| panic!("no fairness entry {event}: {violation}"))["status"]
        .as_str()
        .unwrap()
}

#[test]
fn continuation_fairness_follows_the_frame_whose_boundary_executes() {
    for solver in ["z3", "cvc5"] {
        // A nested child is a live invocation of `child`: weak or strong
        // continuation fairness makes it take its second write.
        for fairness in ["fair* Bank::child;", "strong fair* Bank::child;"] {
            let report = verify(&nested_fair(fairness, false), solver);
            assert_eq!(
                result(&report, "child_finishes")["kind"],
                "checked",
                "{solver} {fairness}: {report}"
            );
        }
        // Without fairness the child may starve; the lasso executes.
        let source = nested_fair("", false);
        let report = verify(&source, solver);
        let starved = result(&report, "child_finishes");
        assert_eq!(starved["kind"], "liveness_violation", "{solver}: {report}");
        lasso_replays(&source, starved, &report);
        // Fairness on the suspended parent does not cover the child's
        // boundaries: the parent is not enabled while its callee runs.
        let source = nested_fair("strong fair* Bank::outer;", false);
        let report = verify(&source, solver);
        let starved = result(&report, "child_finishes");
        assert_eq!(starved["kind"], "liveness_violation", "{solver}: {report}");
        lasso_replays(&source, starved, &report);
        assert_ne!(
            fairness_status(starved, "outer (step)"),
            "enabled_but_starved",
            "a strongly fair parent was starved on the reported cycle: {report}"
        );
        // Direct roots, and two overlapping invocations of `child` (both
        // admitted while phase is 0): continuation fairness lets each take
        // its next write; without it they starve.
        let direct = |assumptions: &str| {
            nested_fair(assumptions, false).replace(
                "    command outer() when phase == 0 { Bank::child(); }\n",
                "",
            )
        };
        for fairness in ["fair* Bank::child;", "strong fair* Bank::child;"] {
            let report = verify(&direct(fairness), solver);
            assert_eq!(
                result(&report, "child_finishes")["kind"],
                "checked",
                "{solver} {fairness}: {report}"
            );
        }
        let source = direct("fair Bank::child;");
        let report = verify(&source, solver);
        let starved = result(&report, "child_finishes");
        assert_eq!(starved["kind"], "liveness_violation", "{solver}: {report}");
        lasso_replays(&source, starved, &report);
        // A child blocked at a disabled call is never enabled, so fairness
        // cannot make it finish.
        let source = nested_fair("strong fair* Bank::child;", true);
        let report = verify(&source, solver);
        let blocked = result(&report, "child_finishes");
        assert_eq!(blocked["kind"], "liveness_violation", "{solver}: {report}");
        lasso_replays(&source, blocked, &report);
        assert_eq!(
            fairness_status(blocked, "child (step)"),
            "never_enabled",
            "{report}"
        );
    }
}

// ── abide-69cg.7.3: a state flag is not the return of an invocation ──

#[test]
fn a_flag_claim_is_not_evidence_of_return() {
    // The flag is written, then the same invocation blocks forever at a
    // disabled call: the flag claim holds on every fair run while the
    // admitted invocation never returns.
    let source = r"system Gate { open: bool = false; command pass() when open = { } }
system Job {
    started: bool = false;
    done: bool = false;
    command run() when not started { started' = true; done' = true; Gate::pass(); }
}
verify finishes [depth: 10] { assume { let j = Job {}; stutter; fair Job::run; fair* Job::run; } assert eventually done; }
scene admitted { given { let j = Job {}; } when { j.run(); } then { assert j.started; } }
";
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver);
        // The flag claim is bounded CHECKED, never a proof of return.
        let finishes = result(&report, "finishes");
        assert_eq!(finishes["kind"], "checked", "{solver}: {report}");
        assert!(
            finishes["method"].as_str().unwrap().contains("no proof"),
            "{solver}: {report}"
        );
        // The admission is reachable, and the admitted invocation blocks
        // before returning.
        let admitted = result(&report, "admitted");
        assert_eq!(admitted["kind"], "scene_fail", "{solver}: {report}");
        assert!(
            reason(admitted).contains("blocks before completing"),
            "{solver}: {report}"
        );
        assert!(
            reason(admitted).contains("Gate::pass"),
            "{solver}: {report}"
        );
    }
}

// ── abide-69cg.7.4: structural QA keeps conditional system writes ──

/// A conditional write: `run` moves Queued to Started or Done depending on
/// `flag`. `{body}` is `{` (interleavable) or `= {` (atomic).
fn branch_model(body: &str) -> String {
    format!(
        "enum Status = Queued | Started | Done;\n\
         system Job {{\n    status: Status = @Queued;\n    flag: bool = true;\n    \
         command run() when status == @Queued {body} status' = if flag {{ @Started }} else {{ @Done }}; }}\n}}\n\
         entity Cell {{\n    status: Status = @Queued;\n    flag: bool = true;\n    \
         action advance() when status == @Queued {body} status' = if flag {{ @Started }} else {{ @Done }}; }}\n}}\n\
         scene actual {{ given {{ let j = Job {{}}; }} when {{ j.run(); }} then {{ assert j.status == @Started; }} }}\n"
    )
}

#[test]
fn structural_qa_keeps_both_alternatives_of_a_conditional_write() {
    for body in ["{", "= {"] {
        let model = branch_model(body);
        // The scene replays a run reaching Started.
        let report = verify(&model, "z3");
        assert_eq!(
            result(&report, "actual")["kind"],
            "scene_pass",
            "{body}: {report}"
        );
        for owner in ["Job", "Cell"] {
            let script = format!(
                "ask transitions from {owner}.status == @Queued\n\
                 explain path {owner}.status @Queued -> @Started\n\
                 explain path {owner}.status @Queued -> @Done\n\
                 assert reachable {owner}.status -> @Started\n\
                 assert reachable {owner}.status -> @Done\n"
            );
            let (success, output) = qa(&model, &script);
            assert!(success, "{body} {owner}: {output}");
            assert!(!output.contains("(no path)"), "{body} {owner}: {output}");
            assert!(
                output.contains("@Started") && output.contains("@Done"),
                "{body} {owner}: {output}"
            );
            // Neither alternative may be claimed absent.
            for state in ["@Started", "@Done"] {
                let (success, output) = qa(
                    &model,
                    &format!("assert not reachable {owner}.status -> {state}\n"),
                );
                assert!(!success, "{body} {owner} {state}: {output}");
            }
        }
    }
}

// ── abide-69cg.7.5: scenes route by the operations they reach ──

#[test]
fn scenes_route_by_their_reachable_operations() {
    let maybe = "system First { bit: bool = false; command ping() = { bit' = true; } }\n\
                 scene maybe { given { let j = First {}; } when { let x = j.ping(){lone}; } then { assert j.bit; } }\n";
    // A wholly unrelated contract does not change the scene's route.
    let other = format!("{maybe}system Other {{ command unrelated() requires true = {{ }} }}\n");
    // The root has no contract; its callee's `requires` is reachable.
    let chain = |valid: bool| {
        format!(
            "system Inner {{ n: int = 0; command pay(full: bool) requires full = {{ n' = n + 1; }} }}\n\
             system Outer {{ command go() = {{ Inner::pay({valid}); }} }}\n\
             scene called {{ given {{ let o = Outer {{}}; let i = Inner {{}}; }} when {{ o.go(); }} then {{ assert i.n == 1; }} }}\n"
        )
    };
    for solver in ["z3", "cvc5"] {
        for source in [maybe.to_owned(), other.clone()] {
            let report = verify(&source, solver);
            let passed = result(&report, "maybe");
            assert_eq!(passed["kind"], "scene_pass", "{solver}: {report}");
            assert!(
                !behavior(passed)["transitions"]
                    .as_array()
                    .unwrap()
                    .is_empty(),
                "{solver}: {report}"
            );
        }
        let report = verify(&chain(false), solver);
        let invalid = result(&report, "called");
        assert_eq!(invalid["kind"], "scene_unknown", "{solver}: {report}");
        assert_eq!(
            invalid["category"], "contract_violation",
            "{solver}: {report}"
        );
        assert!(reason(invalid).contains("Inner::pay"), "{solver}: {report}");
        let report = verify(&chain(true), solver);
        assert_eq!(
            result(&report, "called")["kind"],
            "scene_pass",
            "{solver}: {report}"
        );
    }
}

// ── abide-69cg.7.6: failures report the effective scope ──

fn human(source: &str) -> String {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("bank.ab");
    std::fs::write(&path, source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("verify")
        .arg(&path)
        .args(["--solver", "z3", "--timeout", "15"])
        .current_dir(dir.path())
        .output()
        .unwrap();
    format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

#[test]
fn process_faults_report_the_effective_stutter_policy_and_scope() {
    let source = |policy: &str| {
        format!(
            "system Job {{ flag: bool = false; command run() requires false {{ flag' = true; }} }}\n\
             verify safe_state [depth: 4] {{ assume {{ let j = Job {{}}; {policy}; }} assert always (flag == false); }}\n"
        )
    };
    for (policy, idle) in [("no stutter", false), ("stutter", true)] {
        let report = verify(&source(policy), "z3");
        let fault = result(&report, "safe_state");
        // The cause and operation stay identifiable.
        assert_eq!(fault["kind"], "unprovable", "{policy}: {report}");
        let hint = reason(fault);
        assert!(
            hint.contains("precondition failed: Job::run"),
            "{policy}: {report}"
        );
        assert_eq!(
            hint.contains("idle steps permitted"),
            idle,
            "{policy}: {report}"
        );
        assert_eq!(hint.contains("no idle steps"), !idle, "{policy}: {report}");
        // Structured: the process scope and the stutter policy.
        let assumptions = fault["assumptions"]
            .as_array()
            .unwrap_or_else(|| panic!("{policy}: {report}"));
        let scope = assumptions
            .iter()
            .find(|a| a["kind"] == "process_scope")
            .unwrap_or_else(|| panic!("{policy}: {report}"));
        assert_eq!(scope["transition_depth"], 4, "{policy}: {report}");
        assert_eq!(
            assumptions.iter().any(|a| a["kind"] == "stutter"),
            idle,
            "{policy}: {report}"
        );
        // Human-readable output says the same.
        let text = human(&source(policy));
        assert!(text.contains("Job::run"), "{policy}: {text}");
        assert_eq!(
            text.contains("idle steps permitted"),
            idle,
            "{policy}: {text}"
        );
        assert_eq!(text.contains("no idle steps"), !idle, "{policy}: {text}");
    }
}

// ── abide-69cg.7.7: constant Boolean negation in scene arguments ──

#[test]
fn constant_negation_is_the_same_scene_argument_as_its_literal() {
    let source = r"system Job { ready: bool = false; command set(v: bool) { ready' = v; } }
scene neg { given { let j = Job {}; } when { j.set(not false); } then { assert j.ready; } }
scene lit { given { let j = Job {}; } when { j.set(true); } then { assert j.ready; } }
scene twice { given { let j = Job {}; } when { j.set(not not true); } then { assert j.ready; } }
scene opposite { given { let j = Job {}; } when { j.set(not true); } then { assert j.ready; } }
scene opposite_holds { given { let j = Job {}; } when { j.set(not true); } then { assert not j.ready; } }
scene state { given { let j = Job {}; } when { j.set(not j.ready); } then { assert j.ready; } }
";
    let ir = execution_ir(source);
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver);
        // Same value, outcome and replay as the literal.
        let mut schedules = Vec::new();
        for name in ["neg", "lit", "twice"] {
            let passed = result(&report, name);
            assert_eq!(passed["kind"], "scene_pass", "{solver} {name}: {report}");
            let schedule = reported_schedule(behavior(passed));
            let trace = execute_process_schedule(&ir, &schedule).unwrap();
            assert_eq!(trace.completed, vec![0], "{solver} {name}: {report}");
            schedules.push(format!("{schedule:?}"));
        }
        assert!(
            schedules.iter().all(|s| *s == schedules[0]),
            "{solver}: {schedules:?}"
        );
        assert!(
            schedules[0].contains("Bool(true)"),
            "{solver}: {schedules:?}"
        );
        // The opposite value: an evaluator that always yields true fails here.
        assert_eq!(
            result(&report, "opposite")["kind"],
            "scene_fail",
            "{solver}: {report}"
        );
        assert_eq!(
            result(&report, "opposite_holds")["kind"],
            "scene_pass",
            "{solver}: {report}"
        );
        // A state-dependent argument is not a constant: still unsupported.
        let state = result(&report, "state");
        assert_eq!(state["kind"], "scene_unknown", "{solver}: {report}");
        assert_eq!(state["category"], "unsupported", "{solver}: {report}");
    }
}

// ── abide-69cg.7.9: fairness targets `fair X` (start) and `fair* X` (step) ──

/// Each model's expected verdicts are the frozen baseline's verdicts for the
/// same model with `fair* X` written as the retired conjunction
/// `fair admit X; fair continue X;` (and `fair X` for an atomic `X`).
/// `(model, source, expected (result, kind) pairs)`.
type FairnessModel = (
    &'static str,
    &'static str,
    &'static [(&'static str, &'static str)],
);

const FAIRNESS_TARGET_MODELS: &[FairnessModel] = &[
    (
        "payments",
        r"system Payments {
    pending: int = 1;
    settled: int = 0;
    command processNext() when pending > 0 {
        pending' = pending - 1;
        settled' = settled + 1;
    }
}

verify no_fairness [depth: 8] { assume { let p = Payments {}; stutter; } assert eventually settled == 1; }
verify start_only [depth: 8] { assume { let p = Payments {}; stutter; fair Payments::processNext; } assert eventually settled == 1; }
verify star [depth: 8] { assume { let p = Payments {}; stutter; fair* Payments::processNext; } assert eventually settled == 1; }
verify redundant [depth: 8] { assume { let p = Payments {}; stutter; fair Payments::processNext; fair* Payments::processNext; } assert eventually settled == 1; }
verify strong_star [depth: 8] { assume { let p = Payments {}; stutter; strong fair* Payments::processNext; } assert eventually settled == 1; }
",
        &[
            ("no_fairness", "liveness_violation"),
            ("start_only", "liveness_violation"),
            ("star", "checked"),
            ("redundant", "checked"),
            ("strong_star", "checked"),
        ],
    ),
    (
        "payments-blocked",
        r"system Bank { up: bool = false; command confirm() when up = { } }
system Payments {
    pending: int = 1;
    settled: int = 0;
    command processNext() when pending > 0 {
        pending' = pending - 1;
        Bank::confirm();
        settled' = settled + 1;
    }
}
verify weak_blocked [depth: 8] { assume { let p = Payments {}; let b = Bank {}; stutter; fair* Payments::processNext; } assert eventually settled == 1; }
verify strong_blocked [depth: 8] { assume { let p = Payments {}; let b = Bank {}; stutter; strong fair* Payments::processNext; } assert eventually settled == 1; }
",
        &[
            ("weak_blocked", "liveness_violation"),
            ("strong_blocked", "liveness_violation"),
        ],
    ),
    (
        "start-strength",
        r"system Job {
    open: bool = false;
    started: bool = false;
    done: bool = false;
    command toggle() = { open' = not open; }
    command run() when open and not started { started' = true; done' = true; }
}
verify weak_start [depth: 8] { assume { let j = Job {}; stutter; fair Job::toggle; fair* Job::run; } assert eventually started; }
verify strong_start [depth: 8] { assume { let j = Job {}; stutter; fair Job::toggle; strong fair* Job::run; } assert eventually done; }
verify strong_start_only [depth: 8] { assume { let j = Job {}; stutter; fair Job::toggle; strong fair Job::run; } assert eventually done; }
",
        &[
            ("weak_start", "liveness_violation"),
            ("strong_start", "checked"),
            ("strong_start_only", "liveness_violation"),
        ],
    ),
    (
        "step-strength",
        r"system Gate {
    open: bool = false;
    command toggle() = { open' = not open; }
    command pass() when open = { }
}
system Job {
    started: bool = false;
    done: bool = false;
    command run() when not started { started' = true; Gate::pass(); done' = true; }
}
verify weak_step [depth: 8] { assume { let j = Job {}; let g = Gate {}; stutter; fair Gate::toggle; fair* Job::run; } assert eventually done; }
verify strong_step [depth: 8] { assume { let j = Job {}; let g = Gate {}; stutter; fair Gate::toggle; strong fair* Job::run; } assert eventually done; }
verify strong_start_weak_step [depth: 8] { assume { let j = Job {}; let g = Gate {}; stutter; fair Gate::toggle; fair* Job::run; strong fair Job::run; } assert eventually done; }
",
        &[
            ("weak_step", "liveness_violation"),
            ("strong_step", "checked"),
            ("strong_start_weak_step", "liveness_violation"),
        ],
    ),
    (
        "job",
        r"system Job {
    started: bool = false;
    done: bool = false;
    command run() when not started { started' = true; done' = true; }
}

verify starts [depth: 10] { assume { let j = Job {}; stutter; fair* Job::run; } assert eventually started; }
verify finishes [depth: 10] { assume { let j = Job {}; stutter; fair* Job::run; } assert eventually done; }
verify start_only [depth: 10] { assume { let j = Job {}; stutter; fair Job::run; } assert eventually done; }
",
        &[
            ("starts", "checked"),
            ("finishes", "checked"),
            ("start_only", "liveness_violation"),
        ],
    ),
    (
        "overlap",
        r"system Bank {
    a: int = 100;
    b: int = 0;
    moving: int = 0;
    command transfer() when moving < 2 { moving' = moving + 1; a' = a - 10; b' = b + 10; moving' = moving - 1; }
}
verify settles [depth: 10] { assume { let k = Bank {}; stutter; fair* Bank::transfer; } assert always (moving > 0 implies eventually moving == 0); }
verify start_only [depth: 10] { assume { let k = Bank {}; stutter; fair Bank::transfer; } assert always (moving > 0 implies eventually moving == 0); }
",
        &[("settles", "checked"), ("start_only", "liveness_violation")],
    ),
    (
        "nested",
        r"system Bank {
    phase: int = 0;
    command child() when phase == 0 { phase' = 1; phase' = 2; }
    command outer() when phase == 0 { Bank::child(); }
}
verify child_fair [depth: 6] { assume { let k = Bank {}; stutter; fair* Bank::child; } assert always ((phase == 1) implies eventually (phase == 2)); }
verify parent_only [depth: 6] { assume { let k = Bank {}; stutter; strong fair* Bank::outer; } assert always ((phase == 1) implies eventually (phase == 2)); }
",
        &[
            ("child_fair", "checked"),
            ("parent_only", "liveness_violation"),
        ],
    ),
    (
        "handoff",
        r"system Mailbox {
    posted: int = 0;
    done: int = 0;
    command barrier() when posted >= 2 = { }
    command exchange() when posted < 2 { posted' = posted + 1; Mailbox::barrier(); done' = done + 1; }
}
verify open_arrivals [depth: 10] { assume { let m = Mailbox {}; stutter; fair* Mailbox::exchange; } assert always (posted >= 1 implies eventually done >= 1); }
",
        &[("open_arrivals", "checked")],
    ),
    (
        "handoff-fixed",
        r"system Mailbox {
    clients: int = 1;
    posted: int = 0;
    done: int = 0;
    command barrier() when posted >= 2 = { }
    command exchange() when clients > 0 { clients' = clients - 1; posted' = posted + 1; Mailbox::barrier(); done' = done + 1; }
}
verify last_client [depth: 10] { assume { let m = Mailbox {}; stutter; fair* Mailbox::exchange; } assert always (posted >= 1 implies eventually done >= 1); }
",
        &[("last_client", "liveness_violation")],
    ),
    (
        "atomic",
        r"system Tick { n: int = 0; command tick() when n < 3 = { n' = n + 1; } }
verify weak_plain [depth: 6] { assume { let t = Tick {}; stutter; fair Tick::tick; } assert eventually n == 3; }
verify weak_star [depth: 6] { assume { let t = Tick {}; stutter; fair* Tick::tick; } assert eventually n == 3; }
verify strong_plain [depth: 6] { assume { let t = Tick {}; stutter; strong fair Tick::tick; } assert eventually n == 3; }
verify strong_star [depth: 6] { assume { let t = Tick {}; stutter; strong fair* Tick::tick; } assert eventually n == 3; }
",
        &[
            ("weak_plain", "proved"),
            ("weak_star", "proved"),
            ("strong_plain", "proved"),
            ("strong_star", "proved"),
        ],
    ),
];

fn model(name: &str) -> &'static str {
    FAIRNESS_TARGET_MODELS
        .iter()
        .find(|(model, _, _)| *model == name)
        .unwrap_or_else(|| panic!("no model {name}"))
        .1
}

/// The effective fairness assumptions of one result, as `(kind, target,
/// strong)` with `target` empty for atomic fairness, sorted.
fn fairness_assumptions(result: &Value) -> Vec<(String, String, bool)> {
    let mut out: Vec<_> = result["assumptions"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|a| {
            let kind = a["kind"].as_str()?;
            match kind {
                "process_fairness" => Some((
                    format!("{}::{}", a["system"].as_str()?, a["command"].as_str()?),
                    a["target"].as_str()?.to_owned(),
                    a["strong"].as_bool()?,
                )),
                "weak_fairness" | "strong_fairness" => Some((
                    format!("{}::{}", a["system"].as_str()?, a["command"].as_str()?),
                    String::new(),
                    kind == "strong_fairness",
                )),
                _ => None,
            }
        })
        .collect();
    out.sort();
    out
}

fn payment_states(result: &Value) -> (Vec<(i64, i64)>, usize) {
    let states = behavior(result)["states"]
        .as_array()
        .unwrap()
        .iter()
        .map(|state| {
            let p = &state["system_fields"]["Payments"];
            (
                p["pending"]["value"].as_i64().unwrap(),
                p["settled"]["value"].as_i64().unwrap(),
            )
        })
        .collect();
    (
        states,
        usize::try_from(result["loop_start"].as_u64().unwrap()).unwrap(),
    )
}

#[test]
fn starred_fairness_is_start_and_step_fairness_with_independent_strengths() {
    let p = |name: &str| (name.to_owned(), String::new(), false);
    let target = |op: &str, target: &str, strong: bool| (op.to_owned(), target.to_owned(), strong);
    for solver in ["z3", "cvc5"] {
        // The oracle ran without `--bounded-only`.
        for (model, source, expected) in FAIRNESS_TARGET_MODELS {
            let report = verify_exhaustive(source, solver);
            for (name, kind) in *expected {
                assert_eq!(
                    result(&report, name)["kind"],
                    *kind,
                    "{solver} {model} {name}: {report}"
                );
            }
        }

        // One submitted payment. Start fairness alone: the payment is
        // claimed (no further start is eligible) and the running invocation
        // never settles it.
        let report = verify(model("payments"), solver);
        let starved = result(&report, "start_only");
        let (states, loop_start) = payment_states(starved);
        assert!(
            states[loop_start..].iter().all(|s| *s == (0, 0)),
            "{report}"
        );
        assert_eq!(
            fairness_status(starved, "processNext (start)"),
            "never_enabled",
            "{report}"
        );
        let op = "Payments::processNext";
        assert_eq!(
            fairness_assumptions(starved),
            [target(op, "start", false)],
            "{report}"
        );
        // `fair* X` alone carries both components; writing `fair X` as well
        // changes nothing.
        let star = fairness_assumptions(result(&report, "star"));
        assert_eq!(
            star,
            [target(op, "start", false), target(op, "step", false)],
            "{report}"
        );
        assert_eq!(fairness_assumptions(result(&report, "redundant")), star);
        assert_eq!(
            fairness_assumptions(result(&report, "strong_star")),
            [target(op, "start", true), target(op, "step", true)],
            "{report}"
        );
        // A permanently blocked settlement is a counterexample under both
        // strengths, waiting after the claim.
        let report = verify(model("payments-blocked"), solver);
        for name in ["weak_blocked", "strong_blocked"] {
            let (states, loop_start) = payment_states(result(&report, name));
            assert!(
                states[loop_start..].iter().all(|s| *s == (0, 0)),
                "{report}"
            );
        }

        // Intermittent eligibility at the start target: weak start fairness
        // lets the flickering start be skipped; strong does not.
        let report = verify(model("start-strength"), solver);
        let weak = result(&report, "weak_start");
        assert_eq!(
            fairness_status(weak, "run (start)"),
            "enabled_but_starved",
            "{report}"
        );
        // Strong start alone still lets the started run starve.
        let starved = result(&report, "strong_start_only");
        assert_eq!(
            fairness_assumptions(starved),
            [target("Job::run", "start", true), p("Job::toggle")],
            "{report}"
        );
        // Intermittent eligibility at the step target: the step waiting at
        // the flickering gate is starved under weak step fairness, also with
        // strong start fairness; strong step fairness rules that out.
        let report = verify(model("step-strength"), solver);
        let weak = result(&report, "weak_step");
        assert_eq!(
            fairness_status(weak, "run (step)"),
            "enabled_but_starved",
            "{report}"
        );
        let mixed = result(&report, "strong_start_weak_step");
        assert_eq!(
            fairness_status(mixed, "run (step)"),
            "enabled_but_starved",
            "{report}"
        );
        assert_eq!(
            fairness_assumptions(mixed),
            [
                p("Gate::toggle"),
                target("Job::run", "start", true),
                target("Job::run", "step", false)
            ],
            "{report}"
        );
    }
}

#[test]
fn starred_fairness_on_atomic_operations_and_fixed_workloads() {
    for solver in ["z3", "cvc5"] {
        // Atomic X: `fair* X` is `fair X` in verdict and effective assumptions.
        let report = verify(model("atomic"), solver);
        for (plain, star) in [("weak_plain", "weak_star"), ("strong_plain", "strong_star")] {
            let (plain, star) = (result(&report, plain), result(&report, star));
            assert_eq!(plain["kind"], star["kind"], "{report}");
            assert_eq!(plain["method"], star["method"], "{report}");
            assert_eq!(
                fairness_assumptions(plain),
                fairness_assumptions(star),
                "{report}"
            );
        }
        assert_eq!(
            fairness_assumptions(result(&report, "strong_star")),
            [(String::from("Tick::tick"), String::new(), true)],
            "{report}"
        );

        // Public API limitation: with arrivals open, start fairness supplies
        // the second caller the first one waits for; with a fixed workload of
        // one client, the first caller blocks.
        let report = verify(model("handoff-fixed"), solver);
        let blocked = result(&report, "last_client");
        let states = behavior(blocked)["states"].as_array().unwrap();
        let loop_start = usize::try_from(blocked["loop_start"].as_u64().unwrap()).unwrap();
        for state in &states[loop_start..] {
            let m = &state["system_fields"]["Mailbox"];
            assert_eq!(
                (m["posted"]["value"].as_i64(), m["done"]["value"].as_i64()),
                (Some(1), Some(0)),
                "{report}"
            );
        }
    }
}

// ── abide-69cg.7.3: `assert returns X;` ──

/// Two overlapping identical calls; the gate admits one of them.
const RETURNS_OVERLAP: &str = r"system Gate { slots: int = 1; command enter() when slots > 0 = { slots' = slots - 1; } }
system Job {
    started: int = 0;
    command run() when started < 2 { started' = started + 1; Gate::enter(); }
}
verify jobs_finish [depth: 8] {
    assume { let j = Job {}; stutter; fair* Job::run; }
    assert returns Job::run;
}
scene one_returns { given { let j = Job {}; } when { j.run(); } then { assert j.started == 1; } }
";

/// Sets its business flag, then waits at a call that never becomes enabled.
const RETURNS_BLOCKED: &str = r"system Gate { open: bool = false; command pass() when open = { } }
system Job {
    started: bool = false;
    done: bool = false;
    command run() when not started { started' = true; done' = true; Gate::pass(); }
}
verify finishes [depth: 10] {
    assume { let j = Job {}; stutter; fair* Job::run; }
    assert eventually done;
}
verify jobs_finish [depth: 10] {
    assume { let j = Job {}; stutter; fair* Job::run; }
    assert returns Job::run;
}
verify jobs_finish_strong [depth: 10] {
    assume { let j = Job {}; stutter; strong fair* Job::run; }
    assert returns Job::run;
}
";

const RETURNS_SUCCESS: &str = r"system Job {
    started: bool = false;
    done: bool = false;
    command run() when not started { started' = true; done' = true; }
}
verify jobs_finish [depth: 10] {
    assume { let j = Job {}; stutter; fair* Job::run; }
    assert returns Job::run;
}
verify jobs_starve [depth: 10] {
    assume { let j = Job {}; stutter; }
    assert returns Job::run;
}
scene admitted { given { let j = Job {}; } when { j.run(); } then { assert j.done; } }
";

/// A child of the same system (root and nested invocations), and a callee
/// of an unbound system (nested invocations only).
const RETURNS_NESTED: &str = r"system Gate { open: bool = false; command pass() when open = { } }
system Worker {
    phase: int = 0;
    command stuck() { phase' = 3; Gate::pass(); }
}
system Bank {
    phase: int = 0;
    command child() when phase == 0 { phase' = 1; phase' = 2; }
    command outer() when phase == 0 { Bank::child(); }
}
system Job {
    started: bool = false;
    command outer_stuck() when not started { started' = true; Worker::stuck(); }
}
verify nested_returns [depth: 8] {
    assume { let k = Bank {}; stutter; fair* Bank::child; fair* Bank::outer; }
    assert returns Bank::child;
}
verify nested_blocks [depth: 12] {
    assume { let j = Job {}; stutter; fair* Job::outer_stuck; }
    assert returns Worker::stuck;
}
scene reaches_child { given { let k = Bank {}; } when { k.outer(); } then { assert k.phase == 2; } }
";

fn pending(result: &Value) -> (usize, String) {
    let pending = &result["pending_invocation"];
    (
        usize::try_from(pending["invocation"].as_u64().unwrap()).unwrap(),
        format!(
            "{}::{}",
            pending["system"].as_str().unwrap(),
            pending["command"].as_str().unwrap()
        ),
    )
}

/// The reported lasso replays; the pending invocation is admitted in the
/// stem and never completes, and the cycle closes on its entry state.
fn pending_replays(source: &str, result: &Value) -> abide::verify::ProcessTrace {
    let schedule = reported_schedule(behavior(result));
    let loop_start = usize::try_from(result["loop_start"].as_u64().unwrap()).unwrap();
    let ir = execution_ir(source);
    let (id, operation) = pending(result);
    let stem = execute_process_schedule(&ir, &schedule[..loop_start]).unwrap();
    let admitted = stem
        .invocations
        .get(id)
        .unwrap_or_else(|| panic!("#{id} is not admitted in the stem: {result}"));
    assert_eq!(
        format!("{}::{}", admitted.system, admitted.command),
        operation
    );
    assert!(admitted.completed_at.is_none(), "{result}");
    let trace = execute_process_schedule(&ir, &schedule).unwrap();
    assert!(trace.invocations[id].completed_at.is_none(), "{result}");
    let states = behavior(result)["states"].as_array().unwrap();
    assert_eq!(states.last(), states.get(loop_start), "{result}");
    trace
}

#[test]
fn a_return_claim_names_the_invocation_that_never_completes() {
    for solver in ["z3", "cvc5"] {
        let report = verify(RETURNS_OVERLAP, solver);
        let violated = result(&report, "jobs_finish");
        assert_eq!(violated["kind"], "liveness_violation", "{report}");
        let (id, operation) = pending(violated);
        assert_eq!(operation, "Job::run", "{report}");
        let trace = pending_replays(RETURNS_OVERLAP, violated);
        // Both calls are admitted and the sibling returned: another
        // invocation's return does not discharge the pending one.
        let runs: Vec<_> = trace
            .invocations
            .iter()
            .filter(|i| i.system == "Job" && i.command == "run")
            .collect();
        assert_eq!(runs.len(), 2, "{report}");
        assert!(
            runs.iter().any(|i| i.id != id && i.completed_at.is_some()),
            "{report}"
        );
        // An admission witness, independent of the claim.
        assert_eq!(
            result(&report, "one_returns")["kind"],
            "scene_pass",
            "{report}"
        );
    }
    let text = verify_text(RETURNS_OVERLAP);
    assert!(
        text.contains("of Job::run is admitted and never completes"),
        "{text}"
    );
}

#[test]
fn a_return_claim_is_not_a_state_flag_and_fairness_does_not_unblock_a_call() {
    for solver in ["z3", "cvc5"] {
        let report = verify(RETURNS_BLOCKED, solver);
        // The flag is set before the blocked call: the state claim holds.
        assert_eq!(result(&report, "finishes")["kind"], "checked", "{report}");
        for name in ["jobs_finish", "jobs_finish_strong"] {
            let violated = result(&report, name);
            assert_eq!(violated["kind"], "liveness_violation", "{name}: {report}");
            assert_eq!(pending(violated).1, "Job::run");
            pending_replays(RETURNS_BLOCKED, violated);
        }

        let report = verify(RETURNS_SUCCESS, solver);
        let finish = result(&report, "jobs_finish");
        assert_eq!(finish["kind"], "checked", "{report}");
        assert!(
            finish["method"]
                .as_str()
                .unwrap()
                .contains("no fair cycle keeps an admitted invocation of Job::run from completing"),
            "{report}"
        );
        // Without fairness the started call may starve.
        let starved = result(&report, "jobs_starve");
        assert_eq!(starved["kind"], "liveness_violation", "{report}");
        pending_replays(RETURNS_SUCCESS, starved);
        assert_eq!(
            result(&report, "admitted")["kind"],
            "scene_pass",
            "{report}"
        );
    }
}

#[test]
fn a_return_claim_covers_nested_invocations() {
    for solver in ["z3", "cvc5"] {
        let report = verify(RETURNS_NESTED, solver);
        assert_eq!(
            result(&report, "nested_returns")["kind"],
            "checked",
            "{report}"
        );
        assert_eq!(
            result(&report, "reaches_child")["kind"],
            "scene_pass",
            "{report}"
        );
        let violated = result(&report, "nested_blocks");
        assert_eq!(violated["kind"], "liveness_violation", "{report}");
        let (id, operation) = pending(violated);
        assert_eq!(operation, "Worker::stuck", "{report}");
        let trace = pending_replays(RETURNS_NESTED, violated);
        assert!(trace.invocations[id].parent.is_some(), "{report}");
    }
}

#[test]
fn a_pending_invocation_at_the_depth_limit_is_not_a_violation_or_a_proof() {
    // At depth 2 the started call cannot finish within the scope.
    let shallow = RETURNS_SUCCESS.replace("jobs_finish [depth: 10]", "jobs_finish [depth: 2]");
    for solver in ["z3", "cvc5"] {
        let bounded = result(&verify(&shallow, solver), "jobs_finish").clone();
        assert_eq!(bounded["kind"], "checked", "{bounded}");
        assert!(
            bounded["method"].as_str().unwrap().contains("no proof"),
            "{bounded}"
        );
        let exhaustive = result(&verify_exhaustive(&shallow, solver), "jobs_finish").clone();
        assert_eq!(exhaustive["kind"], "checked", "{exhaustive}");
        // An interleavable `run` may be admitted again before its first
        // step sets `started`, so live roots reach the scope limit and the
        // search cannot close. An atomic `run` returns at its admission:
        // the claim is proved by closure in exhaustive mode only.
        let atomic = RETURNS_SUCCESS.replace(
            "command run() when not started {",
            "command run() when not started = {",
        );
        let closed = result(&verify_exhaustive(&atomic, solver), "jobs_finish").clone();
        assert_eq!(closed["kind"], "proved", "{closed}");
        let bounded = result(&verify(&atomic, solver), "jobs_finish").clone();
        assert_eq!(bounded["kind"], "checked", "{bounded}");
    }
}

#[test]
fn return_claims_stand_alone_and_name_an_operation() {
    let mixed = RETURNS_SUCCESS.replace(
        "    assert returns Job::run;\n}\nverify jobs_starve",
        "    assert returns Job::run;\n    assert always true;\n}\nverify jobs_starve",
    );
    let (report, diagnostics) = verify_with_diagnostics(&mixed);
    assert!(
        diagnostics.contains("holds only that one claim"),
        "{report}"
    );
    let unknown = RETURNS_SUCCESS.replace(
        "assert returns Job::run;\n}\nverify jobs_starve",
        "assert returns Job::walk;\n}\nverify jobs_starve",
    );
    let (report, diagnostics) = verify_with_diagnostics(&unknown);
    assert!(
        diagnostics.contains("must name a system operation"),
        "{report}"
    );
    assert!(diagnostics.contains("Job::walk"), "{report}");
    // `returns` stays an ordinary field name.
    let field = r"system Job { returns: int = 0; command bump() = { returns' = returns + 1; } }
verify uses_field [depth: 3] { assume { let j = Job {}; stutter; } assert always returns >= 0; }
";
    for solver in ["z3", "cvc5"] {
        assert_eq!(
            result(&verify(field, solver), "uses_field")["kind"],
            "checked"
        );
    }
}

fn verify_text(source: &str) -> String {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("bank.ab");
    std::fs::write(&path, source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("verify")
        .arg(&path)
        .args(["--bounded-only", "--solver", "z3"])
        .output()
        .unwrap();
    // Collapse the renderer's line wrapping and gutters.
    format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
    .replace('│', " ")
    .split_whitespace()
    .collect::<Vec<_>>()
    .join(" ")
}

/// Identical calls keep starting and finishing while one of them has an
/// enabled step: step fairness for the watched call is its own obligation.
#[test]
fn identical_siblings_do_not_discharge_the_watched_call_step() {
    let source = r"system Job {
    live: int = 0;
    command run() when live < 2 { live' = live + 1; live' = live - 1; }
}
verify jobs_finish [depth: 8] {
    assume { let j = Job {}; stutter; fair* Job::run; }
    assert returns Job::run;
}
verify start_only [depth: 8] {
    assume { let j = Job {}; stutter; fair Job::run; }
    assert returns Job::run;
}
";
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver);
        assert_eq!(
            result(&report, "jobs_finish")["kind"],
            "checked",
            "{report}"
        );
        let starved = result(&report, "start_only");
        assert_eq!(starved["kind"], "liveness_violation", "{report}");
        pending_replays(source, starved);
    }
}

// ── abide-69cg.7 review gap tests ──

/// A helper obligation the explicit search cannot evaluate (a quantifier
/// over `int`) is inconclusive in both modes, never a proof.
#[test]
fn an_unevaluable_helper_obligation_is_never_a_proof() {
    let source = r"fn bounded_above(x: int): bool requires all n: int | n > x implies n > 0 { x >= 0 }
system Bank {
    a: int = 10;
    command take() when a >= 10 { a' = a - 10; }
}
verify unevaluable [depth: 4] { assume { let k = Bank {}; stutter; } assert always bounded_above(a); }
";
    for solver in ["z3", "cvc5"] {
        for report in [verify(source, solver), verify_exhaustive(source, solver)] {
            let found = result(&report, "unevaluable");
            assert_eq!(found["kind"], "verification_error", "{report}");
            assert_eq!(found["category"], "unsupported", "{report}");
            assert!(
                found["reason"]
                    .as_str()
                    .unwrap()
                    .contains("could not be evaluated"),
                "{report}"
            );
        }
    }
}

/// Nested helper `requires`: the failing helper is named, and a valid chain
/// is checked.
#[test]
fn nested_helper_preconditions_name_the_helper_that_fails() {
    let source = r"fn inner(x: int): int requires x > 0 { x }
fn outer(x: int): int requires x >= 0 { inner(x) }
system Bank {
    a: int = 0;
    command take() when a < 2 { a' = a + 1; }
}
verify invalid_outer [depth: 4] { assume { let k = Bank {}; stutter; } assert always outer(a - 1) >= 0; }
verify invalid_inner [depth: 4] { assume { let k = Bank {}; stutter; } assert always outer(a) >= 0; }
verify valid_chain [depth: 4] { assume { let k = Bank {}; stutter; } assert always outer(a + 1) >= 1; }
";
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver);
        for (name, helper) in [("invalid_outer", "'outer'"), ("invalid_inner", "'inner'")] {
            let found = result(&report, name);
            assert_eq!(found["kind"], "unprovable", "{report}");
            let hint = found["hint"].as_str().unwrap();
            assert!(
                hint.contains(&format!("precondition of {helper} does not hold")),
                "{name}: {report}"
            );
        }
        assert_eq!(
            result(&report, "valid_chain")["kind"],
            "checked",
            "{report}"
        );
    }
}

/// A scene through an operation with `ensures` and no `requires`: a broken
/// postcondition is a contract fault; a satisfied one passes; a broken
/// contract of an unreached operation does not affect the scene.
#[test]
fn a_scene_through_an_ensures_only_operation_reports_its_contract() {
    let source = r"system Bank {
    a: int = 10;
    command broken() ensures a' == 0 { a' = a - 10; a' = a - 5; }
    command good() ensures a' == 0 { a' = a - 10; }
    command unrelated() ensures a' == 99 { a' = a + 1; }
}
scene broken_post { given { let k = Bank {}; } when { k.broken(); } then { assert true; } }
scene good_post { given { let k = Bank {}; } when { k.good(); } then { assert k.a == 0; } }
";
    // The same contracts on atomic operations, which choose their scene
    // engine by the contracts their events can reach.
    let atomic = r"system Bank {
    a: int = 10;
    command broken() ensures a' == 0 = { a' = a - 15; }
    command good() ensures a' == 0 = { a' = a - 10; }
    command unrelated() ensures a' == 99 = { a' = a + 1; }
}
scene broken_post { given { let k = Bank {}; } when { k.broken(); } then { assert true; } }
scene good_post { given { let k = Bank {}; } when { k.good(); } then { assert k.a == 0; } }
";
    for solver in ["z3", "cvc5"] {
        for source in [source, atomic] {
            let report = verify(source, solver);
            let broken = result(&report, "broken_post");
            assert_eq!(broken["kind"], "scene_unknown", "{report}");
            assert_eq!(broken["category"], "contract_violation", "{report}");
            assert!(
                broken["reason"]
                    .as_str()
                    .unwrap()
                    .contains("postcondition failed: Bank::broken"),
                "{report}"
            );
            assert_eq!(
                result(&report, "good_post")["kind"],
                "scene_pass",
                "{report}"
            );
        }
    }
}

/// `let Decoy = Job {};` binds an instance whose name is also a system type.
/// `Decoy.run` is the instance's operation, `Job::run`; `Decoy::run` is the
/// operation declared on the `Decoy` system.
const COLLIDING_RETURN: &str = r"system Decoy { n: int = 0; command run() when false = { n' = 0; } }
system Job {
  started: bool = false;
  command run() when not started { started' = true; }
}
verify colliding [depth: 4] { assume { let Decoy = Job {}; stutter; } assert returns Decoy.run; }
verify renamed [depth: 4] { assume { let j = Job {}; stutter; } assert returns j.run; }
verify qualified [depth: 4] { assume { let Decoy = Job {}; stutter; } assert returns Job::run; }
";

/// `Worker.run` is the bound `Fast` instance's atomic operation;
/// `Worker::run` is the stalling interleavable operation of `Worker`.
const COLLIDING_WITNESS: &str = r"system Worker {
 started: bool = false;
 command run() when not started { started' = true; }
}
system Fast { done: bool = false; command run() when not done = { done' = true; } }
verify colliding [depth: 4] { assume { let Worker = Fast {}; let w = Worker {}; stutter; } assert returns Worker.run; }
verify renamed [depth: 4] { assume { let f = Fast {}; let w = Worker {}; stutter; } assert returns f.run; }
verify worker [depth: 4] { assume { let f = Fast {}; let w = Worker {}; stutter; } assert returns Worker::run; }
verify both [depth: 4] { assume { let Worker = Fast {}; let w = Worker {}; stutter; } assert returns Worker::run; }
";

fn colliding_fairness(form: &str) -> String {
    format!(
        r"system Worker {{ ticks: int = 0; command run() when false = {{ ticks' = 1; }} }}
system Fast {{
 ended: bool = false;
 command run() when not ended = {{ ended' = true; }}
 command dormant() when false {{ ended' = false; }}
}}
verify colliding [depth: 4] {{ assume {{ let Worker = Fast {{}}; let w = Worker {{}}; stutter; {form} Worker.run; }} assert eventually ended; }}
verify renamed [depth: 4] {{ assume {{ let f = Fast {{}}; let w = Worker {{}}; stutter; {form} f.run; }} assert eventually ended; }}
verify typed [depth: 4] {{ assume {{ let Worker = Fast {{}}; let w = Worker {{}}; stutter; {form} Fast::run; }} assert eventually ended; }}
verify worker [depth: 4] {{ assume {{ let Worker = Fast {{}}; let w = Worker {{}}; stutter; {form} Worker::run; }} assert eventually ended; }}
"
    )
}

/// A dotted target names the bound instance's operation, a qualified target
/// the system type's, in the same scope and whatever the instance is called.
#[test]
fn dotted_and_qualified_return_targets_keep_their_meaning() {
    for solver in ["z3", "cvc5"] {
        let report = verify_exhaustive(COLLIDING_RETURN, solver);
        for name in ["colliding", "renamed", "qualified"] {
            let violated = result(&report, name);
            assert_eq!(violated["kind"], "liveness_violation", "{name}: {report}");
            assert_eq!(pending(violated), (0, "Job::run".to_owned()), "{name}");
            pending_replays(COLLIDING_RETURN, violated);
        }
        let report = verify_exhaustive(COLLIDING_WITNESS, solver);
        let renamed = result(&report, "renamed");
        let colliding = result(&report, "colliding");
        assert_eq!(colliding["kind"], renamed["kind"], "{report}");
        assert_eq!(colliding["kind"], "checked", "{report}");
        assert!(colliding["pending_invocation"].is_null(), "{report}");
        for name in ["worker", "both"] {
            let violated = result(&report, name);
            assert_eq!(violated["kind"], "liveness_violation", "{name}: {report}");
            assert_eq!(pending(violated), (0, "Worker::run".to_owned()), "{name}");
            pending_replays(COLLIDING_WITNESS, violated);
        }
    }
}

#[test]
fn dotted_and_qualified_fairness_targets_keep_their_meaning() {
    for (form, strong) in [
        ("fair", false),
        ("fair*", false),
        ("strong fair", true),
        ("strong fair*", true),
    ] {
        let source = colliding_fairness(form);
        for solver in ["z3", "cvc5"] {
            let report = verify_exhaustive(&source, solver);
            // Atomic `fair*` is start fairness: one target, `Fast::run`.
            let fast = vec![("Fast::run".to_owned(), String::new(), strong)];
            for name in ["colliding", "renamed", "typed"] {
                let proved = result(&report, name);
                assert_eq!(proved["kind"], "proved", "{form} {name}: {report}");
                assert_eq!(fairness_assumptions(proved), fast, "{form} {name}");
            }
            let worker = result(&report, "worker");
            assert_eq!(worker["kind"], "liveness_violation", "{form}: {report}");
            assert_eq!(
                fairness_assumptions(worker),
                vec![("Worker::run".to_owned(), String::new(), strong)],
                "{form}"
            );
        }
    }
}

/// `Job::change` returns successfully while breaking the declared invariant.
/// `{dormant}` adds a never-enabled interleavable command, which moves every
/// claim to the process route; `{update}` is the new value of `n`.
fn invariant_job(update: i64, dormant: bool) -> String {
    let dormant = if dormant {
        " command dormant() when false { n' = 0; }\n"
    } else {
        ""
    };
    format!(
        r"system Other {{ k: int = 0; invariant never_zero {{ k == 1 }} command set() = {{ k' = 1; }} }}
system Job {{
 n: int = 0;
 invariant stays_zero {{ n == 0 }}
 command change() when n == 0 = {{ n' = {update}; }}
{dormant}}}
verify ordinary [depth: 4] {{ assume {{ let j = Job {{}}; stutter; }} assert always n >= 0; }}
verify explicit_inv [depth: 4] {{ assume {{ let j = Job {{}}; stutter; }} assert always n == 0; }}
verify temporal [depth: 4] {{ assume {{ let j = Job {{}}; stutter; fair Job::change; }} assert eventually n >= 0; }}
verify returned [depth: 4] {{ assume {{ let j = Job {{}}; stutter; }} assert returns Job::change; }}
verify other_bound [depth: 4] {{ assume {{ let j = Job {{}}; let o = Other {{}}; stutter; }} assert always true; }}
"
    )
}

fn job_n(state: &Value) -> i64 {
    state["system_fields"]["Job"]["n"]["value"]
        .as_i64()
        .unwrap()
}

/// Declared invariants of the selected systems and their entities are
/// obligations of every claim, on every route: the user never restates one.
#[test]
fn implicit_invariants_are_checked_on_every_route_and_claim() {
    for solver in ["z3", "cvc5"] {
        for dormant in [false, true] {
            let broken = invariant_job(1, dormant);
            let report = verify_exhaustive(&broken, solver);
            for name in ["ordinary", "explicit_inv", "temporal", "returned"] {
                // The command returned: the witness is a safety
                // counterexample reaching `n == 1`, not a pending call.
                let failed = result(&report, name);
                assert_eq!(
                    failed["kind"], "counterexample",
                    "{dormant} {name}: {report}"
                );
                assert!(failed["pending_invocation"].is_null(), "{report}");
                let states = behavior(failed)["states"].as_array().unwrap();
                assert_eq!(job_n(&states[0]), 0, "{report}");
                assert_eq!(job_n(states.last().unwrap()), 1, "{name}: {report}");
                assert_eq!(failed["replay"]["checked"], true, "{report}");
                assert_eq!(failed["replay"]["property_violated"], true, "{report}");
            }
            // Binding `Other` selects its invariant, false initially; it does
            // not leak into the claims that leave `Other` unbound.
            assert_eq!(
                result(&report, "other_bound")["kind"],
                "counterexample",
                "{report}"
            );
            let preserved = invariant_job(0, dormant);
            let report = verify_exhaustive(&preserved, solver);
            for name in ["ordinary", "explicit_inv", "temporal", "returned"] {
                assert_eq!(
                    result(&report, name)["kind"],
                    "proved",
                    "{dormant} {name}: {report}"
                );
            }
        }
    }
}

#[test]
fn process_invariants_keep_their_owner_when_fields_collide() {
    for solver in ["z3", "cvc5"] {
        for other in ["unrelated", "n"] {
            for broken in [false, true] {
                let invariant = "invariant zero { n == 0 }";
                let (left, right, l_inv, r_inv) = if broken {
                    (other, "n", "", invariant)
                } else {
                    ("n", other, invariant, "")
                };
                let source = format!("
                    system Left {{ {left}: int = 0; {l_inv} command idle() when false {{ {left}' = 0; }} }}
                    system Right {{ {right}: int = 0; {r_inv}
                        command change() when {right} == 0 = {{ {right}' = 1; }} }}
                    verify safe [depth: 4] {{ assume {{ let l = Left {{}}; let r = Right {{}}; stutter; }}
                        assert returns Right::change; }}");
                let report = verify_exhaustive(&source, solver);
                let claim = result(&report, "safe");
                if broken {
                    assert_eq!(claim["kind"], "counterexample", "{report}");
                    assert!(claim["pending_invocation"].is_null());
                    assert_eq!(claim["replay"]["checked"], true);
                    assert_eq!(claim["replay"]["property_violated"], true);
                    assert_eq!(claim["replay"]["steps"], 1);
                } else {
                    assert_eq!(claim["kind"], "proved", "{report}");
                }
            }
        }
    }
}

/// An entity's invariant travels with the entity into the claims of the
/// system that creates it, on both routes.
#[test]
fn entity_invariants_are_checked_on_the_process_route() {
    let model = |dormant: &str, value: i64| {
        format!(
            r"entity Cell {{
  v: int = 0;
  invariant zero {{ v == 0 }}
  action bump() = {{ v' = {value}; }}
}}
system Pool(cells: Store<Cell>) {{
  ticks: int = 0;
  command add() = {{ create Cell in cells {{ v = 0; }} }}
  command poke() = {{ choose c: Cell where true {{ c.bump(); }} }}
{dormant}}}
verify ordinary [depth: 4] {{ assume {{ let p = Pool {{}}; stutter; }} assert always ticks >= 0; }}
"
        )
    };
    for solver in ["z3", "cvc5"] {
        for dormant in ["", "  command dormant() when false { ticks' = 0; }\n"] {
            let report = verify(&model(dormant, 1), solver);
            let failed = result(&report, "ordinary");
            assert_eq!(failed["kind"], "counterexample", "{dormant}: {report}");
            assert_eq!(failed["replay"]["property_violated"], true, "{report}");
            let last = behavior(failed)["states"]
                .as_array()
                .unwrap()
                .last()
                .unwrap();
            assert!(
                last["entity_slots"].as_array().unwrap().iter().any(|slot| {
                    slot["state"]["active"] == true && slot["state"]["fields"]["v"]["value"] == 1
                }),
                "{report}"
            );
            let report = verify(&model(dormant, 0), solver);
            assert_eq!(
                result(&report, "ordinary")["kind"],
                "checked",
                "{dormant}: {report}"
            );
        }
    }
}

/// A helper called by an invariant is evaluated only within its domain.
#[test]
fn invariant_helpers_keep_their_preconditions_on_the_process_route() {
    let model = |dormant: &str| {
        format!(
            r"fn valid(x: int): int requires x == 0 {{ x }}
system Job {{
 n: int = 0;
 invariant guarded {{ valid(n) == 0 }}
 command change() when n == 0 = {{ n' = 1; }}
{dormant}}}
verify ordinary [depth: 4] {{ assume {{ let j = Job {{}}; stutter; }} assert always n >= 0; }}
"
        )
    };
    for solver in ["z3", "cvc5"] {
        for dormant in ["", " command dormant() when false { n' = 0; }\n"] {
            let report = verify_exhaustive(&model(dormant), solver);
            let failed = result(&report, "ordinary");
            assert_eq!(failed["kind"], "unprovable", "{dormant}: {report}");
            assert!(reason(failed).contains("valid"), "{report}");
        }
    }
}

// ── abide-69cg.7.1: helper domains at the state a response uses them ──

/// `n` steps 0 → 1 → 2 (`fair`), so every claim's response can be reached.
/// `valid` requires `x == 0`, `from_one` requires `x >= 1`, `total` `x >= 0`.
const RESPONSE_DOMAINS: &str = r"fn valid(x: int): int requires x == 0 { x }
fn from_one(x: int): int requires x >= 1 { x }
fn total(x: int): int requires x >= 0 { x }
system Job {
  n: int = 0;
  command change() when n < 2 = { n' = n + 1; }
  command dormant() when false { n' = 0; }
}
verify pending [depth: 6] {
  assume { let j = Job {}; stutter; fair Job::change; }
  assert always ((n == 0) implies eventually (valid(n) == 1));
}
verify unguarded [depth: 6] {
  assume { let j = Job {}; stutter; fair Job::change; }
  assert eventually (valid(n) == 1);
}
verify good [depth: 6] {
  assume { let j = Job {}; stutter; fair Job::change; }
  assert always ((n == 0) implies eventually (total(n) == 1));
}
verify valid_when_used [depth: 6] {
  assume { let j = Job {}; stutter; fair Job::change; }
  assert always ((n == 1) implies eventually (from_one(n) == 2));
}
verify local_guard [depth: 6] {
  assume { let j = Job {}; stutter; fair Job::change; }
  assert always ((n == 0) implies eventually (n == 0 and valid(n) == 7));
}
verify same_state [depth: 6] {
  assume { let j = Job {}; stutter; fair Job::change; }
  assert always ((n == 0) implies valid(n) == 0);
}
verify unguarded_safety [depth: 6] {
  assume { let j = Job {}; stutter; fair Job::change; }
  assert always (from_one(n) >= 1);
}
";

#[test]
fn conditional_process_response_observes_the_current_branch() {
    let source = RESPONSE_DOMAINS.replace(
        "n == 0 and valid(n) == 7",
        "if n == 0 { valid(n) == 7 } else { false }",
    );
    for solver in ["z3", "cvc5"] {
        let report = verify_exhaustive(&source, solver);
        assert_eq!(
            result(&report, "local_guard")["kind"],
            "liveness_violation",
            "{report}"
        );
    }
}

/// A trigger in an earlier state cannot discharge a precondition of a
/// helper the response calls in a later state.
#[test]
fn response_helpers_are_checked_in_the_state_that_evaluates_them() {
    for solver in ["z3", "cvc5"] {
        let report = verify_exhaustive(RESPONSE_DOMAINS, solver);
        // `valid(n) == 1` can only hold at n = 1, outside `valid`'s domain.
        for name in ["pending", "unguarded"] {
            let invalid = result(&report, name);
            assert_eq!(invalid["kind"], "unprovable", "{solver} {name}: {report}");
            let hint = reason(invalid);
            assert!(hint.contains("precondition of 'valid'"), "{name}: {report}");
            assert!(
                hint.contains("replayed through the process interpreter"),
                "{report}"
            );
            assert!(
                hint.contains("after 1 process boundaries"),
                "{name}: {hint}"
            );
        }
        // Valid wherever the response is evaluated: n = 0 is reached but
        // never evaluates `from_one`.
        for name in ["good", "valid_when_used", "same_state"] {
            assert_eq!(
                result(&report, name)["kind"],
                "proved",
                "{solver} {name}: {report}"
            );
        }
        // The response's own guard keeps `valid` in its domain; the response
        // never holds, a genuine liveness violation.
        let local = result(&report, "local_guard");
        assert_eq!(local["kind"], "liveness_violation", "{solver}: {report}");
        // A state property is evaluated at every state, n = 0 included.
        let safety = result(&report, "unguarded_safety");
        assert_eq!(safety["kind"], "unprovable", "{solver}: {report}");
        assert!(
            reason(safety).contains("precondition of 'from_one'"),
            "{report}"
        );
    }
}

#[test]
fn qualified_fairness_never_falls_back_to_a_local_instance() {
    let source = "system Worker { command run() when false = {} }
system Fast { ended: bool = false; command run() = { ended' = true; } }
verify collision { assume { let Worker = Fast {}; stutter; fair* Worker::run; } assert eventually ended; }";
    let (report, _) = verify_with_diagnostics(source);
    assert!(report["results"].as_array().unwrap().is_empty(), "{report}");
    assert!(
        report["diagnostics"].to_string().contains("Worker"),
        "{report}"
    );
}

#[test]
fn temporal_definitions_preserve_response_call_domains_on_both_routes() {
    for dormant in ["", "command dormant() when false { n' = 0; }"] {
        let source = format!(
            r"fn valid(x: int): int requires x == 0 {{ x }}
fn total(x: int): int requires x >= 0 {{ x }}
fn unavailable(): int requires false {{ 1 }}
system Job {{
 n: int = 0; command change() when n == 0 = {{ n' = 1; }} {dormant}
}}
pred reaches(x: int) = eventually (valid(x) == 1);
prop finishes for Job = always ((n == 0) implies reaches(n));
prop finishes_ok for Job = always ((n == 0) implies eventually (total(n) == 1));
verify inline [depth: 5] {{ assume {{ let j = Job {{}}; stutter; fair Job::change; }} assert eventually (valid(n) == 1); }}
verify zero [depth: 5] {{ assume {{ let j = Job {{}}; stutter; }} assert eventually unavailable() == 1; }}
verify named [depth: 5] {{ assume {{ let j = Job {{}}; stutter; fair Job::change; }} assert finishes; }}
verify good [depth: 5] {{ assume {{ let j = Job {{}}; stutter; fair Job::change; }} assert finishes_ok; }}"
        );
        for solver in ["z3", "cvc5"] {
            let report = verify_exhaustive(&source, solver);
            for (name, helper) in [
                ("named", "valid"),
                ("inline", "valid"),
                ("zero", "unavailable"),
            ] {
                let found = result(&report, name);
                assert_eq!(found["kind"], "unprovable", "{name}: {report}");
                assert!(reason(found).contains(helper), "{name}: {found}");
            }
            assert_eq!(result(&report, "good")["kind"], "proved", "{report}");
        }
    }
}

#[test]
fn payment_replicas_keep_local_state_and_replay_charges_to_shared_provider() {
    let source = include_str!("fixtures/payment_replicas.ab");
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver);
        for name in [
            "east_only",
            "west_only",
            "repeat_east",
            "concurrent_collectors",
        ] {
            assert_eq!(result(&report, name)["kind"], "scene_pass", "{name}");
        }
        assert_eq!(result(&report, "false_shared_local")["kind"], "scene_fail");
        assert_eq!(result(&report, "false_shared_east")["kind"], "scene_fail");
        let witness = behavior(result(&report, "concurrent_collectors"));
        let ir = execution_ir(source);
        let scene = ir
            .scenes
            .iter()
            .find(|scene| scene.name == "concurrent_collectors")
            .unwrap();
        let layout = abide::verify::ProcessInstances::for_scene(scene).unwrap();
        let machine = layout.execution_ir(&ir).unwrap();
        let schedule = reported_schedule(witness);
        let trace = execute_process_schedule(&machine, &schedule).unwrap();
        assert_eq!(
            serde_json::to_value(&trace.states).unwrap(),
            witness["states"]
        );
        // Swapping the two root receivers preserves the final totals, but
        // changes the private-state prefix and the origin of both charges.
        let mut swapped = schedule.clone();
        for step in &mut swapped {
            if let Step::Start { system, .. } = step {
                *system = match system.as_str() {
                    "Payments[east]" => "Payments[west]".into(),
                    "Payments[west]" => "Payments[east]".into(),
                    other => panic!("unexpected payment root {other}"),
                };
            }
        }
        let swapped_trace = execute_process_schedule(&machine, &swapped).unwrap();
        assert_eq!(swapped_trace.states.last(), trace.states.last());
        let mismatch =
            abide::verify::replay_process_schedule(&machine, &swapped, &trace).unwrap_err();
        assert_eq!(mismatch.kind, abide::verify::ProcessErrorKind::Input);
        let transitions = witness["transitions"].as_array().unwrap();
        let mut admissions = std::collections::BTreeMap::new();
        let mut charged = Vec::new();
        for transition in transitions {
            let step = &transition["atomic_steps"][0];
            if step["step_name"] == "admission" {
                admissions.insert(
                    observation(transition, "invocation").unwrap(),
                    &step["system"],
                );
            } else if step["command"] == "charge" {
                assert_eq!(step["system"], "Provider");
                let root = observation(transition, "root").unwrap();
                charged.push(admissions[&root].as_str().unwrap());
            }
        }
        charged.sort_unstable();
        assert_eq!(charged, ["Payments[east]", "Payments[west]"]);
        let race = result(&report, "no_double_before_mark");
        assert_eq!(race["kind"], "counterexample", "{race}");
        let block = ir
            .verifies
            .iter()
            .find(|v| v.name == "no_double_before_mark")
            .unwrap();
        let race_layout = abide::verify::ProcessInstances::for_verify(block).unwrap();
        let race_ir = race_layout.execution_ir(&ir).unwrap();
        let reported_race = behavior(race);
        let replayed =
            execute_process_schedule(&race_ir, &reported_schedule(reported_race)).unwrap();
        assert_eq!(
            serde_json::to_value(&replayed.states).unwrap(),
            reported_race["states"]
        );
        let fields = replayed.states.last().unwrap().system_fields();
        assert_eq!(fields["Payments[east]"]["calls"], WitnessValue::Int(1));
        assert_eq!(fields["Payments[west]"]["calls"], WitnessValue::Int(1));
        assert_eq!(fields["Provider"]["debits"], WitnessValue::Int(2));
        assert_eq!(fields["Bills"]["paid"], WitnessValue::Bool(false));
        let cx = result(&report, "charge_before_mark");
        assert_eq!(cx["kind"], "counterexample");
        assert_eq!(cx["replay"]["checked"], true);
        let scope = cx["assumptions"]
            .as_array()
            .unwrap()
            .iter()
            .find(|a| a["kind"] == "process_scope")
            .unwrap();
        assert_eq!(
            scope["roots"],
            serde_json::json!(["Payments[east]::pay", "Payments[west]::pay"])
        );
    }
}

#[test]
fn atomic_payment_replicas_retain_private_fields_and_shared_transactions() {
    let source = include_str!("fixtures/payment_replicas.ab")
        .replace("command pay() {", "command pay() = {");
    for solver in ["z3", "cvc5"] {
        let report = verify(&source, solver);
        for name in [
            "east_only",
            "west_only",
            "repeat_east",
            "concurrent_collectors",
        ] {
            assert_eq!(result(&report, name)["kind"], "scene_pass", "{name}");
        }
        for name in ["false_shared_local", "false_shared_east"] {
            assert_eq!(result(&report, name)["kind"], "scene_fail", "{name}");
        }
        assert_eq!(result(&report, "no_double_before_mark")["kind"], "checked");
        let claim = result(&report, "charge_before_mark");
        assert_eq!(claim["kind"], "checked");
        let scope = claim["assumptions"]
            .as_array()
            .unwrap()
            .iter()
            .find(|a| a["kind"] == "process_scope")
            .unwrap();
        assert_eq!(
            scope["roots"],
            serde_json::json!(["Payments[east]::pay", "Payments[west]::pay"])
        );
    }
}

#[test]
fn payment_workers_charge_one_account_before_either_marks_the_shared_bill() {
    let source = include_str!("fixtures/payment_workers.ab");
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver);
        let scene = result(&report, "two_workers_one_bill");
        assert_eq!(scene["kind"], "scene_pass", "{scene}");
        let behavior = behavior(scene);
        let ir = execution_ir(source);
        let schedule = reported_schedule(behavior);
        let run = |decisions: &[Step]| {
            abide::verify::execute_process_schedule_in_scene(&ir, &ir.scenes[0], decisions).unwrap()
        };
        let replay = run(&schedule);
        assert_eq!(
            serde_json::to_value(&replay.states).unwrap(),
            behavior["states"]
        );
        // Replace just west with east. The shared account still sees two
        // charges, but the observed worker-state history must change.
        let mut altered = schedule.clone();
        for step in &mut altered {
            if let Step::Start { args, .. } = step {
                args[0] = WitnessValue::SlotRef(abide::witness::op::EntitySlotRef::new(
                    "PaymentWorker",
                    0,
                ));
            }
        }
        assert_ne!(run(&altered).states.last(), replay.states.last());
        let transitions = behavior["transitions"].as_array().unwrap();
        let mut workers = std::collections::BTreeMap::new();
        let mut charged = Vec::new();
        let mut marks = 0;
        for (index, transition) in transitions.iter().enumerate() {
            let step = &transition["atomic_steps"][0];
            let root = observation(transition, "root").unwrap();
            let receiver = || {
                &transition["observations"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .find(|o| o["name"] == "receiver")
                    .unwrap()["value"]["value"]
            };
            if step["step_name"] == "admission" && step["command"] == "pay" {
                let args = &step["params"];
                assert_eq!(args[0]["value"]["value"]["entity"], "PaymentWorker");
                assert_eq!(
                    args[1]["value"]["value"],
                    serde_json::json!({"entity":"Bill","slot":0})
                );
                assert_eq!(
                    args[2]["value"]["value"],
                    serde_json::json!({"entity":"ProviderAccount","slot":0})
                );
                workers.insert(root, args[0]["value"]["value"]["slot"].as_u64().unwrap());
            } else if step["command"] == "charge" {
                assert_eq!(marks, 0);
                assert_eq!(
                    receiver(),
                    &serde_json::json!({"entity":"ProviderAccount","slot":0})
                );
                charged.push(workers[&root]);
                let slot = |entity| abide::witness::op::EntitySlotRef::new(entity, 0);
                let state = replay.states[index + 1].entity_slots();
                assert_eq!(
                    state[&slot("Bill")].fields()["paid"],
                    WitnessValue::Bool(false)
                );
                assert_eq!(
                    state[&slot("ProviderAccount")].fields()["debits"],
                    WitnessValue::Int(i64::try_from(charged.len()).unwrap())
                );
            } else if step["command"] == "mark_paid" {
                assert_eq!(charged.len(), 2);
                assert_eq!(receiver(), &serde_json::json!({"entity":"Bill","slot":0}));
                marks += 1;
            }
        }
        charged.sort_unstable();
        assert_eq!(charged, [0, 1]);
        assert_eq!(marks, 2);
        for negative in [
            source.replace("assume x || y", "assume x -> y"),
            source.replace("p.pay(west,", "p.pay(east,"),
            source.replace(
                "account: ProviderAccount) {",
                "account: ProviderAccount) = {",
            ),
        ] {
            let report = verify(&negative, solver);
            assert_eq!(
                result(&report, "two_workers_one_bill")["kind"],
                "scene_fail"
            );
        }
    }
}

#[test]
fn ambiguous_payment_scene_stores_cannot_produce_a_witness_or_refutation() {
    let source = include_str!("fixtures/payment_workers.ab");
    for (uncertain, reason) in [
        (
            source.replace("workers: PaymentWorker[2]", "workers: PaymentWorker[0..3]"),
            "occupancy",
        ),
        (
            source.replace("in bills;", "in bills where b.paid;"),
            "singleton store",
        ),
        (
            source.replace("paid: bool = false;", "paid: bool;"),
            "concrete initial value",
        ),
    ] {
        let report = verify(&uncertain, "z3");
        let scene = result(&report, "two_workers_one_bill");
        assert_eq!(scene["kind"], "scene_unknown", "{scene}");
        assert_eq!(scene["category"], "unsupported");
        assert!(
            scene["reason"].as_str().unwrap().contains(reason),
            "{scene}"
        );
    }
}

#[test]
fn payment_charge_evidence_names_the_explicit_worker_reference_and_amount() {
    let source = include_str!("fixtures/payment_workers.ab")
        .replace(
            "charge() = { debits' = debits + 1",
            "charge[agent: PaymentWorker](amount: int) = { debits' = debits + amount",
        )
        .replace("account.charge();", "account.charge[worker](1);");
    for solver in ["z3", "cvc5"] {
        let report = verify(&source, solver);
        let scene = result(&report, "two_workers_one_bill");
        assert_eq!(scene["kind"], "scene_pass", "{scene}");
        let mut roots = std::collections::BTreeMap::new();
        let mut charged = Vec::new();
        for t in behavior(scene)["transitions"].as_array().unwrap() {
            let step = &t["atomic_steps"][0];
            let root = observation(t, "root").unwrap();
            if step["step_name"] == "admission" && step["command"] == "pay" {
                roots.insert(root, step["params"][0]["value"].clone());
            }
            if step["command"] == "charge" {
                assert_eq!(step["params"][0]["name"], "agent");
                assert_eq!(step["params"][0]["value"], roots[&root]);
                assert_eq!(step["params"][1]["name"], "amount");
                assert_eq!(step["params"][1]["value"]["value"], 1);
                charged.push(roots[&root]["value"]["slot"].as_u64().unwrap());
            }
        }
        charged.sort_unstable();
        assert_eq!(charged, [0, 1]);
    }
}

#[test]
fn payment_replica_fairness_and_returns_follow_the_selected_receiver() {
    let source = include_str!("fixtures/payment_replica_contracts.ab");
    let ir = execution_ir(source);
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver);
        for name in ["east_returns", "west_returns"] {
            assert_eq!(
                result(&report, name)["kind"],
                "checked",
                "{name}: {}",
                result(&report, name)
            );
        }
        for (name, owner) in [
            ("west_can_starve", "Payments[west]"),
            ("east_can_starve", "Payments[east]"),
            ("east_start_only", "Payments[east]"),
        ] {
            let found = result(&report, name);
            assert_eq!(found["kind"], "liveness_violation", "{found}");
            let (id, target) = pending(found);
            assert_eq!(target, format!("{owner}::pay"));
            let block = ir.verifies.iter().find(|v| v.name == name).unwrap();
            let layout = abide::verify::ProcessInstances::for_verify(block).unwrap();
            let machine = layout.execution_ir(&ir).unwrap();
            let witness = behavior(found);
            let trace = execute_process_schedule(&machine, &reported_schedule(witness)).unwrap();
            assert_eq!(
                serde_json::to_value(&trace.states).unwrap(),
                witness["states"]
            );
            let watched = trace.invocations.iter().find(|i| i.id == id).unwrap();
            assert_eq!(watched.system, owner);
            assert!(watched.completed_at.is_none());
        }
        assert_eq!(
            result(&report, "type_is_ambiguous")["category"],
            "unsupported"
        );
    }
}

const REPLICA_OBSERVATIONS: &str = r"
system Payments {
    paid: bool = false;
    command pay() when not paid { paid' = true; }
}
verify east_only [depth: 4] {
    assume { let east = Payments {}; let west = Payments {}; stutter; }
    assert always not (saw east.pay());
}
verify after_write [depth: 4] {
    assume { let east = Payments {}; let west = Payments {}; stutter; }
    assert always (east.paid implies saw east.pay());
}
verify separate [depth: 4] {
    assume { let east = Payments {}; let west = Payments {}; stutter; }
    assert always ((saw east.pay()) implies west.paid);
}
verify remembered [depth: 5] {
    assume { let east = Payments {}; let west = Payments {}; stutter; fair* east.pay; }
    assert eventually saw east.pay();
}
";

#[test]
fn payment_observations_record_only_the_bound_replicas_successful_completion() {
    for solver in ["z3", "cvc5"] {
        let report = verify(REPLICA_OBSERVATIONS, solver);
        assert_eq!(result(&report, "remembered")["kind"], "checked");
        for (name, last) in [
            ("east_only", "completion"),
            ("separate", "completion"),
            ("after_write", "step"),
        ] {
            let found = result(&report, name);
            assert_eq!(found["kind"], "counterexample", "{found}");
            let witness = behavior(found);
            let transitions = witness["transitions"].as_array().unwrap();
            let step = &transitions.last().unwrap()["atomic_steps"][0];
            assert_eq!(step["system"], "Payments[east]");
            assert_eq!(step["step_name"], last, "{found}");
            let ir = execution_ir(REPLICA_OBSERVATIONS);
            let block = ir.verifies.iter().find(|b| b.name == name).unwrap();
            let layout = abide::verify::ProcessInstances::for_verify(block).unwrap();
            let replay = execute_process_schedule(
                &layout.execution_ir(&ir).unwrap(),
                &reported_schedule(witness),
            )
            .unwrap();
            assert_eq!(
                serde_json::to_value(replay.states).unwrap(),
                witness["states"]
            );
        }
    }
}

#[test]
fn stateless_atomic_payment_observation_and_fairness_keep_replica_identity() {
    let source = r"system Pay { command charge(retry: bool) = {} command tick() = {} }
    verify seen [depth: 3] { assume { let east = Pay {}; let west = Pay {}; }
        assert always not (saw west.charge(true)); }
    verify fair_tick [depth: 4] { assume { let east = Pay {}; let west = Pay {}; fair* east.tick; }
        assert eventually saw east.tick(); }
    verify other_tick [depth: 4] { assume { let east = Pay {}; let west = Pay {}; fair* east.tick; }
        assert eventually saw west.tick(); }
    verify ambiguous [depth: 4] { assume { let east = Pay {}; let west = Pay {}; fair Pay::tick; }
        assert eventually saw east.tick(); }";
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver);
        let seen = result(&report, "seen");
        assert_eq!(seen["kind"], "counterexample", "{seen}");
        let step = &behavior(seen)["transitions"][0]["atomic_steps"][0];
        assert_eq!(step["system"], "Pay[west]");
        assert_eq!(step["step_name"], "atomic");
        assert_eq!(reported_args(step), [WitnessValue::Bool(true)]);
        assert_eq!(result(&report, "fair_tick")["kind"], "checked");
        let unfair = result(&report, "other_tick");
        assert_eq!(unfair["kind"], "liveness_violation", "{unfair}");
        let ir = execution_ir(source);
        let block = ir.verifies.iter().find(|v| v.name == "other_tick").unwrap();
        let machine = abide::verify::ProcessInstances::for_verify(block)
            .unwrap()
            .execution_ir(&ir)
            .unwrap();
        let witness = behavior(unfair);
        let trace = execute_process_schedule(&machine, &reported_schedule(witness)).unwrap();
        assert_eq!(
            serde_json::to_value(&trace.states).unwrap(),
            witness["states"]
        );
        let cycle = usize::try_from(unfair["loop_start"].as_u64().unwrap()).unwrap();
        assert_eq!(trace.states.last(), trace.states.get(cycle));
        assert!(trace
            .invocations
            .iter()
            .all(|i| i.system != "Pay[west]" || i.command != "tick"));
        assert!(witness["transitions"].as_array().unwrap()[cycle..]
            .iter()
            .any(|t| t["atomic_steps"][0]["system"] == "Pay[east]"
                && t["atomic_steps"][0]["command"] == "tick"));
        assert_eq!(result(&report, "ambiguous")["category"], "unsupported");
    }
}

#[test]
fn bound_observations_reject_invalid_receivers_and_arguments() {
    let base =
        "system Pay { retries: int = 0; command charge(flag: bool) = {} command batch() = { Pay::charge(true); } }";
    for (claim, text) in [
        ("saw lost.charge(true)", "receiver"),
        ("saw east.missing()", "unknown observed command"),
        ("saw east.charge()", "expects 1"),
        ("saw east.charge(7)", "argument"),
        ("saw east.charge(west.retries)", "argument"),
        ("saw east.charge(west.missing)", "argument"),
    ] {
        let source = format!("{base} verify v [depth: 3] {{ assume {{ let east = Pay {{}}; let west = Pay {{}}; }} assert always not ({claim}); }}");
        let (report, diagnostics) = verify_with_diagnostics(&source);
        assert!(diagnostics.contains(text), "{claim}: {report}");
        assert!(report["results"].as_array().unwrap().is_empty());
    }
}

#[test]
fn replica_observer_records_a_nested_atomic_charge_only_on_commit() {
    let source = r"system Pay {
        open: bool = false;
        command charge(flag: bool) when open = {}
        command batch() = { open' = true; Pay::charge(true); open' = false; }
    }
    verify east_batch [depth: 2] { assume { let east = Pay {}; let west = Pay {}; }
        assert always not (saw east.charge(true)); }
    verify different_argument [depth: 2] { assume { let east = Pay {}; let west = Pay {}; }
        assert always not (saw east.charge(false)); }";
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver);
        let found = result(&report, "east_batch");
        assert_eq!(found["kind"], "counterexample", "{found}");
        let step = &behavior(found)["transitions"][0]["atomic_steps"][0];
        assert_eq!(step["system"], "Pay[east]");
        assert_eq!(step["command"], "batch");
        assert_eq!(found["replay"]["checked"], true);
        assert_eq!(result(&report, "different_argument")["kind"], "checked");
    }
}

#[test]
fn payment_observations_compare_past_arguments_to_current_values() {
    let source = r"system Pay {
  flag: bool = false;
  command charge(value: bool) when value = { }
  command toggle() = { flag' = not flag; }
}
verify current [depth: 4] { assume { let east = Pay {}; let west = Pay {}; }
  assert always ((saw east.charge(west.flag)) == ((saw east.charge(true)) and west.flag));
}
verify observed [depth: 4] { assume { let east = Pay {}; let west = Pay {}; }
  assert always not (saw east.charge(west.flag)); }
";
    let report = verify(source, "z3");
    assert_eq!(result(&report, "current")["kind"], "checked", "{report}");
    let reached = result(&report, "observed");
    assert_eq!(reached["kind"], "counterexample", "{reached}");
    let witness = behavior(reached);
    let calls: Vec<_> = witness["transitions"]
        .as_array()
        .unwrap()
        .iter()
        .map(|t| {
            let step = &t["atomic_steps"][0];
            (
                step["system"].as_str().unwrap(),
                step["command"].as_str().unwrap(),
            )
        })
        .collect();
    assert!(
        calls.contains(&("Pay[east]", "charge")) && calls.contains(&("Pay[west]", "toggle")),
        "{calls:?}"
    );
    let singleton = source
        .replace(" let west = Pay {};", "")
        .replace("west.flag", "east.flag");
    let single = verify(&singleton, "z3");
    assert_eq!(result(&single, "current")["kind"], "checked", "{single}");
    let seen = result(&single, "observed");
    assert_eq!(seen["kind"], "counterexample", "{seen}");
    assert_eq!(seen["replay"]["property_violated"], true);
}

#[test]
fn a_repeated_payment_binding_cannot_select_a_replica_by_declaration_order() {
    let definitions = "system A { command run() = {} } system B { command run() = {} }";
    for (first, second) in [("A", "B"), ("B", "A"), ("A", "A")] {
        let source = format!("{definitions} verify ambiguous [depth: 3] {{ assume {{ let k = {first} {{}}; let k = {second} {{}}; fair* k.run; }} assert eventually saw k.run(); }}");
        let (report, diagnostics) = verify_with_diagnostics(&source);
        assert!(
            diagnostics.contains("duplicate system instance binding `k`"),
            "{report}"
        );
        assert!(report["results"].as_array().unwrap().is_empty());
    }
}

#[test]
fn nested_step_fairness_covers_only_reachable_invocations_without_adding_roots() {
    let source = include_str!("fixtures/nested_process_fairness.ab");
    let report = verify_with_deadline(source, "z3", &["--bounded-only"], "90");
    assert_eq!(
        result(&report, "nested_returns")["kind"],
        "checked",
        "{report}"
    );
    let blocked = result(&report, "nested_blocks");
    assert_eq!(blocked["kind"], "liveness_violation", "{blocked}");
    let (id, operation) = pending(blocked);
    assert_eq!(operation, "Worker::stuck");
    let trace = pending_replays(source, blocked);
    assert!(trace.invocations[id].parent.is_some());
    assert!(trace
        .invocations
        .iter()
        .filter(|inv| inv.parent.is_none())
        .all(|inv| inv.system == "Job"));
    assert_eq!(result(&report, "reaches_ok")["kind"], "scene_pass");
}

#[test]
fn canonical_process_roots_stabilize_scope_and_the_first_replayed_violation() {
    let blocked = include_str!("fixtures/payments-blocked.ab");
    let tie = r"system Zebra { n:int=0; command change() { n' = 1; } }
system Alpha { m:int=0; command change() { m' = 1; } }
verify stable [depth: 3] {
  assume { let z = Zebra {}; let a = Alpha {}; stutter; }
  assert always n+m == 0;
}";
    let mut reference = None;
    for solver in ["z3", "cvc5"] {
        for _ in 0..3 {
            let report = verify_exhaustive(blocked, solver);
            let mut evidence = Vec::new();
            for claim in ["weak_blocked", "strong_blocked"] {
                let row = result(&report, claim);
                assert_eq!(row["kind"], "liveness_violation", "{row}");
                let scope = row["assumptions"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .find(|x| x["kind"] == "process_scope")
                    .unwrap();
                assert_eq!(
                    scope["roots"],
                    serde_json::json!(["Bank::confirm", "Payments::processNext"])
                );
                assert_eq!(row["loop_start"], 2);
                evidence.push(row["evidence"].clone());
            }
            let report = verify(tie, solver);
            let row = result(&report, "stable");
            assert_eq!(row["kind"], "counterexample", "{row}");
            assert_eq!(row["replay"]["checked"], true);
            assert_eq!(row["replay"]["property_violated"], true);
            assert_eq!(
                behavior(row)["transitions"][0]["atomic_steps"][0]["system"],
                "Alpha"
            );
            evidence.push(row["evidence"].clone());
            assert_eq!(&evidence, reference.get_or_insert_with(|| evidence.clone()));
        }
    }
}

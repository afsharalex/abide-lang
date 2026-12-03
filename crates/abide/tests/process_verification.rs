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
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("bank.ab");
    std::fs::write(&path, source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("verify")
        .arg(&path)
        .args(mode)
        .args(["--solver", solver, "--timeout", "15", "--report", "json"])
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
                .map(|param| match param["value"]["kind"].as_str() {
                    Some("bool") => WitnessValue::Bool(param["value"]["value"].as_bool().unwrap()),
                    Some("int") => WitnessValue::Int(param["value"]["value"].as_i64().unwrap()),
                    other => panic!("unexpected reported argument kind {other:?}: {param}"),
                })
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
            if step["step_name"] == "admission" || step["step_name"] == "atomic" {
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
fn fair_admission_and_continuation_reach_the_done_flag_that_unfair_schedules_starve() {
    for solver in ["z3", "cvc5"] {
        // Both targets fair: every fair run admits the job and finishes it.
        let both = verify(
            &job("", "fair admit Job::run; fair continue Job::run;"),
            solver,
        );
        let finishes = result(&both, "finishes");
        assert_eq!(finishes["kind"], "checked", "{both}");
        let assumptions = finishes["assumptions"].to_string();
        assert!(assumptions.contains("process_fairness"), "{both}");
        assert!(assumptions.contains("continue"), "{both}");
        assert!(assumptions.contains("admit"), "{both}");

        // Admission alone: a reachable pending invocation idles forever.
        let report = verify(&job("", "fair admit Job::run;"), solver);
        let starved = result(&report, "finishes");
        assert_eq!(starved["kind"], "liveness_violation", "{report}");
        let (states, loop_start) = lasso_states(starved);
        assert_eq!(states[loop_start], (true, false), "{report}");
        assert!(states[loop_start..].iter().all(|s| !s.1), "{report}");
        let analysis = starved["fairness_analysis"].to_string();
        assert!(
            analysis.contains("never_enabled") || analysis.contains("enabled_and_fired"),
            "{report}"
        );

        // Continuation alone: the job is never admitted.
        let report = verify(&job("", "fair continue Job::run;"), solver);
        let unstarted = result(&report, "finishes");
        assert_eq!(unstarted["kind"], "liveness_violation", "{report}");
        let (states, loop_start) = lasso_states(unstarted);
        assert_eq!(states[loop_start], (false, false), "{report}");

        // No fairness at all: stuttering from the start violates it.
        let report = verify(&job("", ""), solver);
        assert_eq!(
            result(&report, "finishes")["kind"],
            "liveness_violation",
            "{report}"
        );

        // A continuation blocked at a disabled call is not enabled, so
        // fairness cannot make it return.
        let blocked = job(
            "Gate::pass(); ",
            "fair admit Job::run; fair continue Job::run;",
        )
        .replace("open: bool = true", "open: bool = false");
        let report = verify(&blocked, solver);
        let stuck = result(&report, "finishes");
        assert_eq!(stuck["kind"], "liveness_violation", "{report}");
        let (states, loop_start) = lasso_states(stuck);
        assert_eq!(states[loop_start], (true, false), "{report}");
        // The same call open completes under the same fairness.
        let open = job(
            "Gate::pass(); ",
            "fair admit Job::run; fair continue Job::run;",
        );
        assert_eq!(
            result(&verify(&open, solver), "finishes")["kind"],
            "checked"
        );
    }
}

#[test]
fn the_reported_lasso_replays_through_the_process_interpreter() {
    let source = job("", "fair admit Job::run;");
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
fn process_fairness_targets_are_explicit_and_match_the_operation_category() {
    // A bare fairness assumption on an interleavable operation is ambiguous.
    let source = job("", "fair Job::run;");
    let (report, diagnostics) = verify_with_diagnostics(&source);
    assert!(
        diagnostics.contains("fair admit") && diagnostics.contains("fair continue"),
        "{report}"
    );
    assert!(report["results"].as_array().unwrap().is_empty(), "{report}");
    // An atomic operation has no separate admission or continuation.
    let atomic = job("", "fair continue Job::run;").replace(
        "command run() when not started {",
        "command run() when not started = {",
    );
    let (report, diagnostics) = verify_with_diagnostics(&atomic);
    assert!(diagnostics.contains("atomic"), "{report}");
    assert!(report["results"].as_array().unwrap().is_empty(), "{report}");
    // Its own spelling stays `fair`, checked on the atomic route.
    let atomic = job("", "fair Job::run;").replace(
        "command run() when not started {",
        "command run() when not started = {",
    );
    let report = verify(&atomic, "z3");
    assert_ne!(
        result(&report, "finishes")["kind"],
        "liveness_violation",
        "{report}"
    );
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
                "fair admit Job::finish; fair continue Job::finish;"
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

/// A helper call in an `if` branch: checked when the branch is never taken.
/// When it is taken the process route does not yet expand the call and says
/// so; it is never a pass on an unevaluated call.
fn if_branch_is_never_a_wrong_pass(report: &Value, never_taken: bool, solver: &str) {
    let guarded = result(report, "guarded_if");
    if never_taken {
        assert_eq!(guarded["kind"], "checked", "{solver}: {report}");
    } else {
        assert_eq!(guarded["kind"], "verification_error", "{solver}: {report}");
        assert_eq!(guarded["category"], "unsupported", "{solver}: {report}");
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
            if_branch_is_never_a_wrong_pass(&report, initial == 0, solver);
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
        if_branch_is_never_a_wrong_pass(&report, false, solver);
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
        for fairness in [
            "fair continue Bank::child;",
            "strong fair continue Bank::child;",
        ] {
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
        let source = nested_fair("strong fair continue Bank::outer;", false);
        let report = verify(&source, solver);
        let starved = result(&report, "child_finishes");
        assert_eq!(starved["kind"], "liveness_violation", "{solver}: {report}");
        lasso_replays(&source, starved, &report);
        assert_ne!(
            fairness_status(starved, "outer (continue)"),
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
        for fairness in [
            "fair continue Bank::child;",
            "strong fair continue Bank::child;",
        ] {
            let report = verify(&direct(fairness), solver);
            assert_eq!(
                result(&report, "child_finishes")["kind"],
                "checked",
                "{solver} {fairness}: {report}"
            );
        }
        let source = direct("fair admit Bank::child;");
        let report = verify(&source, solver);
        let starved = result(&report, "child_finishes");
        assert_eq!(starved["kind"], "liveness_violation", "{solver}: {report}");
        lasso_replays(&source, starved, &report);
        // A child blocked at a disabled call is never enabled, so fairness
        // cannot make it finish.
        let source = nested_fair("strong fair continue Bank::child;", true);
        let report = verify(&source, solver);
        let blocked = result(&report, "child_finishes");
        assert_eq!(blocked["kind"], "liveness_violation", "{solver}: {report}");
        lasso_replays(&source, blocked, &report);
        assert_eq!(
            fairness_status(blocked, "child (continue)"),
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
verify finishes [depth: 10] { assume { let j = Job {}; stutter; fair admit Job::run; fair continue Job::run; } assert eventually done; }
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

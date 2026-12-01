//! Trust in both answers of `check_process_contracts`: exhaustion means every
//! schedule in the stated scope satisfies the contracts, and a violation is a
//! legal in-scope schedule that replays through the supplied-schedule
//! executor with the same typed fault and committed prefix.
use abide::witness::op::WitnessValue;
use abide::{
    driver,
    verify::{
        check_process_contracts, execute_process_schedule_with_config, ContractFault, NoTransition,
        ProcessContractOutcome as Outcome, ProcessContractScope, ProcessErrorKind as Kind,
        ProcessExecutionConfig, ProcessExecutionError, ProcessRoot, ProcessScheduleStep as Step,
        ProcessScopeLimit, ProcessTrace,
    },
};
use std::collections::BTreeSet;

fn program(source: &str) -> abide::ir::types::IRProgram {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("process.ab");
    std::fs::write(&path, source).unwrap();
    let lowered = driver::lower_files_for_execution(&[path]).unwrap();
    assert!(lowered.diagnostics.is_empty(), "{:?}", lowered.diagnostics);
    lowered.ir_program
}

#[derive(Clone, Copy)]
struct Bounds {
    live: usize,
    depth: usize,
    cap: usize,
}

const ONE: Bounds = Bounds {
    live: 1,
    depth: 4,
    cap: 1,
};

fn root_with(command: &str, args: Vec<WitnessValue>) -> ProcessRoot {
    ProcessRoot {
        system: "Counter".into(),
        command: command.into(),
        args,
    }
}

fn scope_of(roots: Vec<ProcessRoot>, bounds: Bounds) -> ProcessContractScope {
    ProcessContractScope {
        roots,
        max_boundaries: 24,
        max_live_roots: bounds.live,
        max_call_depth: bounds.depth,
        slots_per_entity: 1,
        max_alternatives: bounds.cap,
    }
}

fn scope(roots: &[&str], bounds: Bounds) -> ProcessContractScope {
    scope_of(roots.iter().map(|r| root_with(r, vec![])).collect(), bounds)
}

fn config(scope: &ProcessContractScope) -> ProcessExecutionConfig {
    ProcessExecutionConfig {
        slots_per_entity: scope.slots_per_entity,
        max_boundaries: scope.max_boundaries,
        max_live_roots: scope.max_live_roots,
        max_call_depth: scope.max_call_depth,
    }
}

fn check(ir: &abide::ir::types::IRProgram, scope: &ProcessContractScope) -> Outcome {
    check_process_contracts(ir, scope).unwrap_or_else(|error| panic!("{error:?}"))
}

fn start(command: &str, alternative: usize) -> Step {
    Step::Start {
        system: "Counter".into(),
        command: command.into(),
        args: vec![],
        alternative,
    }
}

fn resume(alternative: usize) -> Step {
    Step::Resume {
        invocation: 0,
        alternative,
    }
}

fn limits(items: &[ProcessScopeLimit]) -> BTreeSet<ProcessScopeLimit> {
    items.iter().copied().collect()
}

/// A violation: its typed fault, and the executor reproduces the same kind,
/// diagnostic, committed prefix and failing decision for the same schedule.
fn violation(
    ir: &abide::ir::types::IRProgram,
    scope: &ProcessContractScope,
    outcome: Outcome,
    fault: ContractFault,
) -> (Vec<Step>, ProcessExecutionError) {
    let Outcome::Violation { schedule, error } = outcome else {
        panic!("expected a {fault:?} violation: {outcome:?}");
    };
    assert_eq!(error.kind, Kind::Fault(fault), "{error:?}");
    let replay = execute_process_schedule_with_config(ir, &schedule, &config(scope)).unwrap_err();
    assert_eq!(replay.kind, error.kind);
    assert_eq!(replay.message, error.message);
    assert_eq!(replay.prefix, error.prefix, "committed prefix replays");
    assert_eq!(
        format!("{:?}", replay.decision),
        format!("{:?}", error.decision)
    );
    assert_eq!(
        format!("{:?}", error.decision.as_ref()),
        format!("{:?}", schedule.last()),
        "the failing decision is the last scheduled one"
    );
    (schedule, error)
}

fn field(trace: &ProcessTrace, state: usize, name: &str) -> WitnessValue {
    trace.states[state].system_fields()["Counter"][name].clone()
}

fn last_field(trace: &ProcessTrace, name: &str) -> WitnessValue {
    field(trace, trace.states.len() - 1, name)
}

// ---------------------------------------------------------------------------
// abide-69cg.6.6: a search budget never redefines the language's choices
// ---------------------------------------------------------------------------

const CHOICES: &str = r"enum Decision = Yes | No;
system Counter {
  total: int = 0;
  command run() ensures total' == 1 = {
    let decision: Decision = @Yes;
    match decision { _ => { total' = 1; } _ => { total' = 2; } }
  }
  command safe() when total == 0 ensures total' >= 1 = {
    let decision: Decision = @Yes;
    match decision { _ => { total' = 1; } _ => { total' = 2; } }
  }
  command single() when total == 0 ensures total' == 1 = {
    let decision: Decision = @Yes;
    match decision { _ => { total' = 1; } }
  }
  command pick() ensures total' == 1 {
    let decision: Decision = @Yes;
    match decision { _ => { total' = 1; } _ => { total' = 2; } }
  }
  command pick_safe() when total == 0 ensures total' >= 1 {
    let decision: Decision = @Yes;
    match decision { _ => { total' = 1; } _ => { total' = 2; } }
  }
}";

#[test]
fn a_genuinely_singleton_choice_closes_at_cap_one() {
    let ir = program(CHOICES);
    let outcome = check(&ir, &scope(&["single"], ONE));
    assert!(
        matches!(&outcome, Outcome::Exhausted { scope_limits, .. } if scope_limits.is_empty()),
        "{outcome:?}"
    );
}

#[test]
fn all_safe_atomic_and_process_choices_close_only_once_every_outcome_is_explored() {
    let ir = program(CHOICES);
    // A second process start at one live root is a disclosed scope limit.
    for (command, decision, disclosed) in [
        ("safe", start("safe", 1), limits(&[])),
        (
            "pick_safe",
            resume(1),
            limits(&[ProcessScopeLimit::LiveRoots]),
        ),
    ] {
        let outcome = check(&ir, &scope(&[command], ONE));
        let Outcome::Incomplete {
            unexplored,
            scope_limits,
            ..
        } = &outcome
        else {
            panic!("{command}: the second outcome is beyond the cap: {outcome:?}");
        };
        assert_eq!(*scope_limits, disclosed, "{command}");
        assert_eq!(
            format!("{:?}", unexplored.last()),
            format!("{:?}", Some(decision)),
            "{command}"
        );
        for cap in [2, 3] {
            let outcome = check(&ir, &scope(&[command], Bounds { cap, ..ONE }));
            assert!(
                matches!(&outcome, Outcome::Exhausted { scope_limits, .. } if *scope_limits == disclosed),
                "{command} cap {cap}: {outcome:?}"
            );
        }
    }
}

#[test]
fn an_atomic_bad_outcome_beyond_the_cap_is_incomplete_then_a_replayable_violation() {
    let ir = program(CHOICES);
    let outcome = check(&ir, &scope(&["run"], ONE));
    let Outcome::Incomplete { unexplored, .. } = &outcome else {
        panic!("truncated alternatives are not exhaustion: {outcome:?}");
    };
    assert_eq!(
        format!("{unexplored:?}"),
        format!("{:?}", vec![start("run", 1)])
    );
    let wide = scope(&["run"], Bounds { cap: 2, ..ONE });
    let (schedule, error) = violation(&ir, &wide, check(&ir, &wide), ContractFault::Postcondition);
    assert_eq!(
        format!("{schedule:?}"),
        format!("{:?}", vec![start("run", 1)])
    );
    assert!(error.message.contains("Counter::run"), "{error}");
    // An atomic fault publishes nothing: the prefix is the initial state.
    let prefix = error.prefix.unwrap();
    assert_eq!(prefix.states.len(), 1);
    assert_eq!(last_field(&prefix, "total"), WitnessValue::Int(0));
    assert!(prefix.completed.is_empty());
}

#[test]
fn a_process_resume_choice_beyond_the_cap_is_incomplete_then_a_replayable_violation() {
    let ir = program(CHOICES);
    let outcome = check(&ir, &scope(&["pick"], ONE));
    let Outcome::Incomplete { unexplored, .. } = &outcome else {
        panic!("truncated match arms are not exhaustion: {outcome:?}");
    };
    // Admission, the local, then the match selection beyond the cap.
    assert_eq!(
        format!("{unexplored:?}"),
        format!("{:?}", vec![start("pick", 0), resume(0), resume(1)])
    );
    let wide = scope(&["pick"], Bounds { cap: 2, ..ONE });
    let (schedule, error) = violation(&ir, &wide, check(&ir, &wide), ContractFault::Postcondition);
    assert_eq!(
        format!("{schedule:?}"),
        format!(
            "{:?}",
            vec![start("pick", 0), resume(0), resume(1), resume(0), resume(0)]
        ),
        "the selected alternative is the second arm; the fault is at completion"
    );
    // A process fault keeps its committed writes and is not a completion.
    let prefix = error.prefix.unwrap();
    assert_eq!(last_field(&prefix, "total"), WitnessValue::Int(2));
    assert_eq!(prefix.invocations[0].completed_at, None);
    assert!(prefix.completed.is_empty());
}

#[test]
fn a_zero_alternative_budget_is_an_input_error_before_exploration() {
    let ir = program(CHOICES);
    let error =
        check_process_contracts(&ir, &scope(&["single"], Bounds { cap: 0, ..ONE })).unwrap_err();
    assert_eq!(error.kind, Kind::Input, "{error:?}");
    assert!(error.prefix.is_none());
}

// ---------------------------------------------------------------------------
// abide-69cg.6.7: contracts are checked only on in-scope scheduling decisions
// ---------------------------------------------------------------------------

const SCOPE: &str = r"system Counter {
  busy: bool = false;
  command run() requires not busy {
    busy' = true;
    busy' = false;
  }
  command guarded() requires not busy when not busy {
    busy' = true;
    busy' = false;
  }
  command claim() ensures busy' == false {
    busy' = true;
    busy' = false;
  }
  command poke() when not busy = { busy' = true; }
}";

#[test]
fn an_occupied_live_slot_discloses_the_scope_and_evaluates_no_contract() {
    let ir = program(SCOPE);
    let narrow = scope(&["run"], ONE);
    let outcome = check(&ir, &narrow);
    assert!(
        matches!(&outcome, Outcome::Exhausted { scope_limits, .. }
            if *scope_limits == limits(&[ProcessScopeLimit::LiveRoots])),
        "{outcome:?}"
    );
    // The executor applies the same eligibility first, so replay cannot
    // endorse the out-of-scope witness either.
    let witness = [start("run", 0), resume(0), start("run", 0)];
    let error = execute_process_schedule_with_config(&ir, &witness, &config(&narrow)).unwrap_err();
    assert_eq!(
        error.kind,
        Kind::ScopeLimit(ProcessScopeLimit::LiveRoots),
        "{error:?}"
    );
}

#[test]
fn a_second_eligible_start_refutes_requires_and_replays() {
    let ir = program(SCOPE);
    for command in ["run", "guarded"] {
        let two = scope(&[command], Bounds { live: 2, ..ONE });
        let (schedule, error) = violation(&ir, &two, check(&ir, &two), ContractFault::Precondition);
        assert_eq!(
            format!("{schedule:?}"),
            format!(
                "{:?}",
                vec![start(command, 0), resume(0), start(command, 0)]
            ),
            "{command}: a false `when` does not hide a failed `requires`"
        );
        let prefix = error.prefix.unwrap();
        assert_eq!(last_field(&prefix, "busy"), WitnessValue::Bool(true));
        assert_eq!(
            prefix.invocations.len(),
            1,
            "the failed start is not recorded"
        );
    }
}

#[test]
fn atomic_interference_continues_while_the_process_slot_is_occupied() {
    let ir = program(SCOPE);
    let narrow = scope(&["claim", "poke"], ONE);
    let (schedule, error) = violation(
        &ir,
        &narrow,
        check(&ir, &narrow),
        ContractFault::Postcondition,
    );
    assert!(
        schedule
            .iter()
            .any(|step| matches!(step, Step::Start { command, .. } if command == "poke")),
        "{schedule:?}"
    );
    assert!(error.message.contains("Counter::claim"), "{error}");
}

const NESTED: &str = r"system Counter {
  busy: bool = false;
  command inner() requires not busy when not busy { busy' = false; }
  command outer() { busy' = true; Counter::inner(); }
}";

#[test]
fn nested_process_call_depth_is_eligibility_on_both_sides_of_the_boundary() {
    let ir = program(NESTED);
    let shallow = scope(&["outer"], Bounds { depth: 1, ..ONE });
    let outcome = check(&ir, &shallow);
    // The second root start is also blocked by the single live slot.
    assert!(
        matches!(&outcome, Outcome::Exhausted { scope_limits, .. }
            if *scope_limits == limits(&[ProcessScopeLimit::LiveRoots, ProcessScopeLimit::CallDepth])),
        "{outcome:?}"
    );
    let witness = [start("outer", 0), resume(0), resume(0)];
    let error = execute_process_schedule_with_config(&ir, &witness, &config(&shallow)).unwrap_err();
    assert_eq!(error.kind, Kind::ScopeLimit(ProcessScopeLimit::CallDepth));

    let deep = scope(&["outer"], Bounds { depth: 2, ..ONE });
    let (schedule, error) = violation(&ir, &deep, check(&ir, &deep), ContractFault::Precondition);
    assert_eq!(format!("{schedule:?}"), format!("{:?}", witness.to_vec()));
    assert!(error.message.contains("Counter::inner"), "{error}");
}

// ---------------------------------------------------------------------------
// abide-69cg.6.8: verdicts carry a typed cause, independent of spelling
// ---------------------------------------------------------------------------

const ERRORS: &str = r"system Counter {
  total: int = 0;
  command bad() ensures total' == 4 = { total' = 3; }
  command unsupported_payment() ensures total' == 4 = { total' = 3; }
  command off() when false = { total' = 9; }
  command take(n: int) when total == 0 = { total' = n; }
}";

#[test]
fn a_postcondition_fault_is_the_same_verdict_whatever_the_operation_is_called() {
    let ir = program(ERRORS);
    let mut shapes = Vec::new();
    for command in ["bad", "unsupported_payment"] {
        let narrow = scope(&[command], ONE);
        let (schedule, error) = violation(
            &ir,
            &narrow,
            check(&ir, &narrow),
            ContractFault::Postcondition,
        );
        assert_eq!(
            format!("{schedule:?}"),
            format!("{:?}", vec![start(command, 0)])
        );
        shapes.push((error.prefix.unwrap().states.len(), schedule.len()));
    }
    assert_eq!(shapes[0], shapes[1]);
}

#[test]
fn unknown_and_malformed_roots_are_input_errors_before_exploration() {
    let ir = program(CHOICES);
    // Even when another configured root would refute a contract.
    for roots in [vec!["unknown_root"], vec!["run", "unknown_root"]] {
        let error =
            check_process_contracts(&ir, &scope(&roots, Bounds { cap: 2, ..ONE })).unwrap_err();
        assert_eq!(error.kind, Kind::Input, "{roots:?}: {error:?}");
        assert!(error.prefix.is_none(), "no exploration happened");
    }
    let ir = program(ERRORS);
    for args in [
        vec![],
        vec![WitnessValue::Bool(true)],
        vec![WitnessValue::Int(1), WitnessValue::Int(2)],
    ] {
        let error =
            check_process_contracts(&ir, &scope_of(vec![root_with("take", args.clone())], ONE))
                .unwrap_err();
        assert_eq!(error.kind, Kind::Input, "{args:?}: {error:?}");
    }
    let well_formed = scope_of(vec![root_with("take", vec![WitnessValue::Int(4)])], ONE);
    assert!(matches!(
        check(&ir, &well_formed),
        Outcome::Exhausted { .. }
    ));
    // The executor types a malformed request the same way.
    let error = execute_process_schedule_with_config(
        &ir,
        &[start("unknown_root", 0)],
        &ProcessExecutionConfig::default(),
    )
    .unwrap_err();
    assert_eq!(error.kind, Kind::Input);
}

#[test]
fn disabled_guards_and_absent_alternatives_are_not_transitions() {
    let ir = program(ERRORS);
    let outcome = check(&ir, &scope(&["off"], ONE));
    assert!(matches!(outcome, Outcome::Exhausted { .. }), "{outcome:?}");
    let run = |step: Step| {
        execute_process_schedule_with_config(&ir, &[step], &ProcessExecutionConfig::default())
            .unwrap_err()
            .kind
    };
    assert_eq!(
        run(start("off", 0)),
        Kind::NoTransition(NoTransition::Disabled)
    );
    let ir = program(CHOICES);
    let run = |step: Step| {
        execute_process_schedule_with_config(&ir, &[step], &ProcessExecutionConfig::default())
            .unwrap_err()
            .kind
    };
    assert_eq!(
        run(start("single", 1)),
        Kind::NoTransition(NoTransition::AlternativeAbsent)
    );
    assert_eq!(run(resume(0)), Kind::NoTransition(NoTransition::NotLive));
}

#[test]
fn a_genuinely_unsupported_expression_is_unsupported_whatever_the_operation_is_called() {
    for name in ["plain", "postcondition_failed_violation"] {
        let source = format!(
            "system Counter {{
  total: int = 0;
  command {name}() ensures all x: int | x == x = {{ total' = 1; }}
}}"
        );
        let ir = program(&source);
        let error = check_process_contracts(&ir, &scope(&[name], ONE)).unwrap_err();
        assert_eq!(error.kind, Kind::Unsupported, "{name}: {error:?}");
        assert!(error.prefix.is_some(), "reached during exploration");
    }
}

// ---------------------------------------------------------------------------
// abide-69cg.6.9: pure helpers in command postconditions
// ---------------------------------------------------------------------------

const HELPERS: &str = r"fn add_one(x: int): int = x + 1;
fn dec(x: int): int requires x > 0 { x - 1 }
system Counter {
  total: int = 5;
  command header() when total == 5 requires add_one(0) == 1 ensures total' == total = { total' = total; }
  command constant() when total == 5 ensures total' == add_one(4) + 1 = { total' = 6; }
  command bump() when total < 7 ensures total' == add_one(total) = { total' = total + 1; }
  command bump_p() when total < 7 ensures total' == add_one(total) { total' = total + 1; }
  command floor_p() when total < 7 ensures total' >= add_one(total) { total' = total + 1; }
  command nudge() when total < 7 = { total' = total + 1; }
  command set(n: int) when total == 5 ensures total' == add_one(n) = { total' = n + 1; }
  command next() -> int when total == 5 ensures result == add_one(total) = { return total + 1; }
  command drop() when total >= 0 ensures total' == dec(total) = { total' = total - 1; }
}";

fn helper_outcome(
    source: &str,
    roots: Vec<ProcessRoot>,
) -> (abide::ir::types::IRProgram, ProcessContractScope, Outcome) {
    let ir = program(source);
    let scope = scope_of(roots, ONE);
    let outcome = check(&ir, &scope);
    (ir, scope, outcome)
}

fn roots(names: &[&str]) -> Vec<ProcessRoot> {
    names.iter().map(|n| root_with(n, vec![])).collect()
}

#[test]
fn helper_postconditions_hold_for_atomic_commands_parameters_and_results() {
    for root in [
        root_with("header", vec![]),
        root_with("constant", vec![]),
        root_with("bump", vec![]),
        root_with("set", vec![WitnessValue::Int(3)]),
        root_with("next", vec![]),
    ] {
        let name = root.command.clone();
        let (_, _, outcome) = helper_outcome(HELPERS, vec![root]);
        assert!(
            matches!(&outcome, Outcome::Exhausted { scope_limits, .. } if scope_limits.is_empty()),
            "{name}: {outcome:?}"
        );
    }
}

#[test]
fn helper_postconditions_refute_mutated_bodies_and_expectations() {
    for (from, to, root) in [
        (
            "{ total' = total + 1; }\n  command bump_p",
            "{ total' = total + 2; }\n  command bump_p",
            root_with("bump", vec![]),
        ),
        (
            "ensures total' == add_one(total) = {",
            "ensures total' == add_one(add_one(total)) = {",
            root_with("bump", vec![]),
        ),
        (
            "{ total' = n + 1; }",
            "{ total' = n; }",
            root_with("set", vec![WitnessValue::Int(3)]),
        ),
        (
            "{ return total + 1; }",
            "{ return total; }",
            root_with("next", vec![]),
        ),
    ] {
        let mutated = HELPERS.replacen(from, to, 1);
        assert_ne!(mutated, HELPERS, "{from}");
        let name = root.command.clone();
        let (ir, scope, outcome) = helper_outcome(&mutated, vec![root]);
        let (_, error) = violation(&ir, &scope, outcome, ContractFault::Postcondition);
        assert!(
            error.message.contains(&format!("Counter::{name}")),
            "{error}"
        );
    }
}

#[test]
fn helper_postconditions_relate_the_admission_snapshot_to_the_actual_completion() {
    // Alone, the interleavable bump satisfies `total' == add_one(total)`.
    let (_, _, outcome) = helper_outcome(HELPERS, roots(&["bump_p"]));
    assert!(matches!(outcome, Outcome::Exhausted { .. }), "{outcome:?}");
    // Interference between its write and its completion refutes it: the bare
    // `total` is the admission value 5, the primed one the completion 7.
    let (ir, scope, outcome) = helper_outcome(HELPERS, roots(&["bump_p", "nudge"]));
    let (_, error) = violation(&ir, &scope, outcome, ContractFault::Postcondition);
    let prefix = error.prefix.unwrap();
    let invocation = prefix
        .invocations
        .iter()
        .find(|i| i.command == "bump_p")
        .unwrap();
    assert_eq!(
        field(&prefix, invocation.entry_state, "total"),
        WitnessValue::Int(5)
    );
    assert_eq!(last_field(&prefix, "total"), WitnessValue::Int(7));
    // The stable form holds under the same interference only if the bare name
    // reads admission (7 >= add_one(7) would be false).
    let (_, _, outcome) = helper_outcome(HELPERS, roots(&["floor_p", "nudge"]));
    assert!(matches!(outcome, Outcome::Exhausted { .. }), "{outcome:?}");
}

#[test]
fn a_helper_whose_precondition_fails_never_authorizes_exhaustion() {
    // From 5 the helper precondition holds until the state reaches 0, where
    // `dec(0)` cannot be established; that is never a proof.
    let ir = program(HELPERS);
    let result = check_process_contracts(&ir, &scope(&["drop"], ONE));
    assert!(
        matches!(&result, Err(error) if error.kind == Kind::Unsupported),
        "{result:?}"
    );
}

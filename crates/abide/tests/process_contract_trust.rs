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

// ---------------------------------------------------------------------------
// Second review: which execution failed
// ---------------------------------------------------------------------------

fn run_schedule(
    ir: &abide::ir::types::IRProgram,
    schedule: &[Step],
    scope: &ProcessContractScope,
) -> Result<ProcessTrace, ProcessExecutionError> {
    execute_process_schedule_with_config(ir, schedule, &config(scope))
}

fn start_with(command: &str, args: Vec<WitnessValue>, alternative: usize) -> Step {
    Step::Start {
        system: "Counter".into(),
        command: command.into(),
        args,
        alternative,
    }
}

/// The independently expected failure of one supplied decision: its kind,
/// that it is the last decision, and the committed prefix length.
fn fails_at(
    result: Result<ProcessTrace, ProcessExecutionError>,
    kind: Kind,
    schedule: &[Step],
    committed_states: usize,
) -> ProcessExecutionError {
    let error = result.expect_err("the decision must fail");
    assert_eq!(error.kind, kind, "{error:?}");
    assert_eq!(
        format!("{:?}", error.decision.as_ref()),
        format!("{:?}", schedule.last()),
        "reported at the failing decision"
    );
    let prefix = error.prefix.as_ref().expect("a committed prefix");
    assert_eq!(prefix.states.len(), committed_states, "{error:?}");
    error
}

// abide-69cg.6.6: a nested atomic fault belongs to the alternative that made
// the call; a sibling arm's fault never escapes before selection.
const SIBLINGS: &str = r"enum Decision = Yes | No;
system Counter {
  total: int = 0;
  marks: int = 0;
  command expect_positive(i: int) requires i > 0 = { total' = i; }
  command run() = {
    let decision: Decision = @Yes;
    match decision {
      _ => { Counter::expect_positive(1); }
      _ => { Counter::expect_positive(0); }
    }
  }
  command run_safe() = {
    let decision: Decision = @Yes;
    match decision {
      _ => { Counter::expect_positive(1); }
      _ => { Counter::expect_positive(2); }
    }
  }
  command drive() { marks' = 7; Counter::run(); }
  command drive_safe() { marks' = 7; Counter::run_safe(); }
}";

#[test]
fn a_nested_atomic_fault_belongs_only_to_the_alternative_that_made_the_call() {
    let ir = program(SIBLINGS);
    let wide = scope(&["run"], Bounds { cap: 2, ..ONE });
    // Alternative 0 calls expect_positive(1): a completion setting total to 1.
    let trace = run_schedule(&ir, &[start("run", 0)], &wide).unwrap();
    assert_eq!(trace.completed, vec![0]);
    assert_eq!(last_field(&trace, "total"), WitnessValue::Int(1));
    // Alternative 1 calls expect_positive(0): its precondition fails, and
    // the atomic invocation publishes neither a state change nor a completion.
    let schedule = [start("run", 1)];
    let error = fails_at(
        run_schedule(&ir, &schedule, &wide),
        Kind::Fault(ContractFault::Precondition),
        &schedule,
        1,
    );
    assert!(
        error.message.contains("Counter::expect_positive"),
        "{error}"
    );
    let prefix = error.prefix.unwrap();
    assert_eq!(last_field(&prefix, "total"), WitnessValue::Int(0));
    assert!(prefix.completed.is_empty() && prefix.invocations.is_empty());
    // There is no third alternative.
    let schedule = [start("run", 2)];
    fails_at(
        run_schedule(&ir, &schedule, &wide),
        Kind::NoTransition(NoTransition::AlternativeAbsent),
        &schedule,
        1,
    );
    // The explorer attributes the fault to alternative 1, never to arm 0.
    let outcome = check(&ir, &scope(&["run"], ONE));
    let Outcome::Incomplete { unexplored, .. } = &outcome else {
        panic!("alternative 1 is beyond the cap: {outcome:?}");
    };
    assert_eq!(
        format!("{unexplored:?}"),
        format!("{:?}", vec![start("run", 1)])
    );
    let (schedule, error) = violation(&ir, &wide, check(&ir, &wide), ContractFault::Precondition);
    assert_eq!(
        format!("{schedule:?}"),
        format!("{:?}", vec![start("run", 1)])
    );
    assert!(error.prefix.unwrap().completed.is_empty());
}

#[test]
fn an_all_safe_nested_atomic_choice_completes_each_arm_with_its_own_update() {
    let ir = program(SIBLINGS);
    let wide = scope(&["run_safe"], Bounds { cap: 2, ..ONE });
    for (alternative, total) in [(0, 1), (1, 2)] {
        let trace = run_schedule(&ir, &[start("run_safe", alternative)], &wide).unwrap();
        assert_eq!(trace.completed, vec![0], "alternative {alternative}");
        assert_eq!(last_field(&trace, "total"), WitnessValue::Int(total));
    }
    let schedule = [start("run_safe", 2)];
    fails_at(
        run_schedule(&ir, &schedule, &wide),
        Kind::NoTransition(NoTransition::AlternativeAbsent),
        &schedule,
        1,
    );
    let outcome = check(&ir, &scope(&["run_safe"], ONE));
    let Outcome::Incomplete { unexplored, .. } = &outcome else {
        panic!("{outcome:?}");
    };
    assert_eq!(
        format!("{unexplored:?}"),
        format!("{:?}", vec![start("run_safe", 1)])
    );
    let outcome = check(&ir, &wide);
    assert!(
        matches!(&outcome, Outcome::Exhausted { scope_limits, .. } if scope_limits.is_empty()),
        "{outcome:?}"
    );
}

#[test]
fn a_process_resume_selects_the_nested_atomic_alternative_and_keeps_earlier_writes() {
    let ir = program(SIBLINGS);
    let wide = scope(&["drive"], Bounds { cap: 2, ..ONE });
    // Admission, `marks' = 7`, then the atomic call with the selected arm.
    let call = |alternative| vec![start("drive", 0), resume(0), resume(alternative)];
    let trace = run_schedule(&ir, &call(0), &wide).unwrap();
    assert_eq!(last_field(&trace, "total"), WitnessValue::Int(1));
    assert_eq!(last_field(&trace, "marks"), WitnessValue::Int(7));
    assert!(trace.invocations.iter().any(|i| i.command == "run"));
    let schedule = call(1);
    let error = fails_at(
        run_schedule(&ir, &schedule, &wide),
        Kind::Fault(ContractFault::Precondition),
        &schedule,
        3,
    );
    assert!(
        error.message.contains("Counter::expect_positive"),
        "{error}"
    );
    let prefix = error.prefix.unwrap();
    assert_eq!(last_field(&prefix, "marks"), WitnessValue::Int(7));
    assert_eq!(last_field(&prefix, "total"), WitnessValue::Int(0));
    assert!(
        prefix.invocations.iter().all(|i| i.command == "drive"),
        "the failing atomic call publishes nothing"
    );
    let schedule = call(2);
    fails_at(
        run_schedule(&ir, &schedule, &wide),
        Kind::NoTransition(NoTransition::AlternativeAbsent),
        &schedule,
        3,
    );
    let outcome = check(&ir, &scope(&["drive"], ONE));
    let Outcome::Incomplete { unexplored, .. } = &outcome else {
        panic!("{outcome:?}");
    };
    assert_eq!(format!("{unexplored:?}"), format!("{:?}", call(1)));
    let (schedule, _) = violation(&ir, &wide, check(&ir, &wide), ContractFault::Precondition);
    assert_eq!(format!("{schedule:?}"), format!("{:?}", call(1)));
    let safe = scope(&["drive_safe"], Bounds { cap: 2, ..ONE });
    let outcome = check(&ir, &safe);
    assert!(
        matches!(&outcome, Outcome::Exhausted { scope_limits, .. }
            if *scope_limits == limits(&[ProcessScopeLimit::LiveRoots])),
        "{outcome:?}"
    );
}

// abide-69cg.6.7: call-depth eligibility precedes entity-call arguments.
const DEPTH: &str = r"fn positive(n: int): int requires n > 0 { n }
entity Cell { value: int = 0; action take(n: int) { value' = n; } }
system Counter(cells: Store<Cell>) {
  command run() {
    create Cell in cells { value = 0; }
    choose c: Cell where true { c.take(positive(0)); }
  }
  command run_ok() {
    create Cell in cells { value = 0; }
    choose c: Cell where true { c.take(positive(5)); }
  }
  command sys_run() {
    create Cell in cells { value = 0; }
    choose c: Cell where true { Counter::inner(positive(0)); }
  }
  command inner(n: int) { let seen = n; }
}";

fn cell(trace: &ProcessTrace, state: usize) -> (bool, WitnessValue) {
    let slot =
        &trace.states[state].entity_slots()[&abide::witness::op::EntitySlotRef::new("Cell", 0)];
    (slot.active(), slot.fields()["value"].clone())
}

#[test]
fn a_depth_blocked_entity_call_discloses_call_depth_before_its_argument() {
    let ir = program(DEPTH);
    for command in ["run", "sys_run"] {
        let shallow = scope(&[command], Bounds { depth: 1, ..ONE });
        let outcome = check(&ir, &shallow);
        assert!(
            matches!(&outcome, Outcome::Exhausted { scope_limits, .. }
                if scope_limits.contains(&ProcessScopeLimit::CallDepth)),
            "{command}: {outcome:?}"
        );
        // Admission, create, selection, then the blocked call.
        let schedule = [start(command, 0), resume(0), resume(0), resume(0)];
        let error = fails_at(
            run_schedule(&ir, &schedule, &shallow),
            Kind::ScopeLimit(ProcessScopeLimit::CallDepth),
            &schedule,
            4,
        );
        let prefix = error.prefix.unwrap();
        assert_eq!(cell(&prefix, 3), (true, WitnessValue::Int(0)), "{command}");
    }
}

#[test]
fn an_eligible_entity_call_evaluates_its_argument_at_admission() {
    let ir = program(DEPTH);
    let deep = scope(&["run"], Bounds { depth: 2, ..ONE });
    // The call is eligible: the helper precondition is reached, unsupported.
    let error = check_process_contracts(&ir, &deep).unwrap_err();
    assert_eq!(error.kind, Kind::Unsupported, "{error:?}");
    let schedule = [start("run", 0), resume(0), resume(0), resume(0)];
    assert_eq!(
        format!("{:?}", error.decision.as_ref()),
        format!("{:?}", schedule.last())
    );
    fails_at(
        run_schedule(&ir, &schedule, &deep),
        Kind::Unsupported,
        &schedule,
        4,
    );
    // A valid argument completes and updates the selected receiver.
    let deep = scope(&["run_ok"], Bounds { depth: 2, ..ONE });
    let outcome = check(&ir, &deep);
    assert!(matches!(outcome, Outcome::Exhausted { .. }), "{outcome:?}");
    let schedule = [
        start("run_ok", 0),
        resume(0),
        resume(0),
        resume(0),
        resume(0),
        resume(0),
        resume(0),
    ];
    let trace = run_schedule(&ir, &schedule, &deep).unwrap();
    assert_eq!(trace.completed, vec![0]);
    assert_eq!(
        cell(&trace, trace.states.len() - 1),
        (true, WitnessValue::Int(5))
    );
    let take = trace
        .invocations
        .iter()
        .find(|i| i.command == "take")
        .unwrap();
    assert_eq!(
        take.receiver,
        Some(abide::witness::op::EntitySlotRef::new("Cell", 0))
    );
}

// abide-69cg.6.8: root references are validated against modeled capacity.
const REFERENCES: &str = r"entity Cell { value: int = 0; }
entity Other { value: int = 0; }
system Counter(cells: Store<Cell>) {
  command run(c: Cell) = { }
  command pair(p: (Cell, int)) = { }
  command open() = { create Cell in cells { value = 1; } }
  command bad() ensures false = { }
}";

fn slot(entity: &str, slot: usize) -> WitnessValue {
    WitnessValue::SlotRef(abide::witness::op::EntitySlotRef::new(entity, slot))
}

#[test]
fn an_out_of_capacity_root_reference_is_an_input_error_at_the_root() {
    let ir = program(REFERENCES);
    let malformed = [
        root_with("run", vec![slot("Cell", 1)]),
        root_with(
            "pair",
            vec![WitnessValue::Tuple(vec![
                slot("Cell", 1),
                WitnessValue::Int(0),
            ])],
        ),
        root_with("run", vec![slot("Other", 0)]),
        root_with("run", vec![WitnessValue::Int(0)]),
    ];
    for root in malformed {
        // Even when an earlier configured root would yield a violation.
        for roots in [
            vec![root.clone()],
            vec![root_with("bad", vec![]), root.clone()],
        ] {
            let error = check_process_contracts(&ir, &scope_of(roots, ONE)).unwrap_err();
            assert_eq!(error.kind, Kind::Input, "{root:?}: {error:?}");
            assert!(error.prefix.is_none(), "rejected before exploration");
        }
        let schedule = [start_with(&root.command, root.args.clone(), 0)];
        let error = fails_at(
            run_schedule(&ir, &schedule, &scope_of(vec![], ONE)),
            Kind::Input,
            &schedule,
            1,
        );
        assert!(error.prefix.unwrap().invocations.is_empty());
    }
}

#[test]
fn an_in_range_reference_is_checked_for_activity_at_admission() {
    let ir = program(REFERENCES);
    let narrow = scope_of(vec![root_with("run", vec![slot("Cell", 0)])], ONE);
    let (schedule, _) = violation(
        &ir,
        &narrow,
        check(&ir, &narrow),
        ContractFault::InactiveReference,
    );
    assert_eq!(
        format!("{schedule:?}"),
        format!("{:?}", vec![start_with("run", vec![slot("Cell", 0)], 0)])
    );
    let trace = run_schedule(
        &ir,
        &[
            start("open", 0),
            start_with("run", vec![slot("Cell", 0)], 0),
        ],
        &narrow,
    )
    .unwrap();
    assert_eq!(trace.completed, vec![0, 1]);
    // An active reference nested in a composite argument is admitted: the
    // invocation completes with that argument and the cell keeps its state.
    // (Activity of inactive nested references is not yet decided.)
    let pair = WitnessValue::Tuple(vec![slot("Cell", 0), WitnessValue::Int(3)]);
    let result = run_schedule(
        &ir,
        &[start("open", 0), start_with("pair", vec![pair.clone()], 0)],
        &narrow,
    );
    completes(&result, "pair", std::slice::from_ref(&pair)).unwrap();
    let trace = result.unwrap();
    assert_eq!(
        cell(&trace, trace.states.len() - 1),
        (true, WitnessValue::Int(1))
    );
    // The same assertion rejects a fault in place of the completion.
    let fault = run_schedule(&ir, &[start_with("run", vec![slot("Cell", 0)], 0)], &narrow);
    assert!(completes(&fault, "run", &[slot("Cell", 0)]).is_err());
}

/// The named invocation completed with exactly `args`.
fn completes(
    result: &Result<ProcessTrace, ProcessExecutionError>,
    command: &str,
    args: &[WitnessValue],
) -> Result<(), String> {
    let trace = result.as_ref().map_err(|error| format!("{error:?}"))?;
    let invocation = trace
        .invocations
        .iter()
        .find(|i| i.command == command)
        .ok_or_else(|| format!("no {command} invocation"))?;
    if invocation.args != args {
        return Err(format!("{command} args {:?}", invocation.args));
    }
    if invocation.completed_at.is_none() || !trace.completed.contains(&invocation.id) {
        return Err(format!("{command} did not complete"));
    }
    Ok(())
}

// abide-69cg.6.6 (pre-milestone review): an atomic admission failure happens
// before the body branches, so it is exactly one alternative: index 0.
const ADMISSION: &str = r"entity Cell {
  value: int = 0;
  action poke() requires false = { value' = 1; }
  action fine() requires true = { value' = 1; }
}
system Counter(cells: Store<Cell>) {
  total: int = 0;
  marks: int = 0;
  command refuse() requires false = { total' = 1; }
  command accept() requires true = { total' = 1; }
  command refuse_off() requires false when false = { total' = 1; }
  command accept_off() requires true when false = { total' = 1; }
  command call_refuse() { marks' = 7; Counter::refuse(); }
  command call_accept() { marks' = 7; Counter::accept(); }
  command touch() {
    create Cell in cells { value = 0; }
    choose c: Cell where true { c.poke(); }
  }
  command touch_fine() {
    create Cell in cells { value = 0; }
    choose c: Cell where true { c.fine(); }
  }
}";

#[test]
fn a_root_atomic_admission_fault_is_alternative_zero_only() {
    let ir = program(ADMISSION);
    let narrow = scope(&["refuse"], ONE);
    let schedule = [start("refuse", 0)];
    let error = fails_at(
        run_schedule(&ir, &schedule, &narrow),
        Kind::Fault(ContractFault::Precondition),
        &schedule,
        1,
    );
    assert!(error.message.contains("Counter::refuse"), "{error}");
    let prefix = error.prefix.unwrap();
    assert_eq!(last_field(&prefix, "total"), WitnessValue::Int(0));
    assert!(prefix.invocations.is_empty() && prefix.completed.is_empty());
    for alternative in [1, 2] {
        let schedule = [start("refuse", alternative)];
        fails_at(
            run_schedule(&ir, &schedule, &narrow),
            Kind::NoTransition(NoTransition::AlternativeAbsent),
            &schedule,
            1,
        );
    }
    // The same deterministic body with a satisfied contract completes once.
    let trace = run_schedule(&ir, &[start("accept", 0)], &narrow).unwrap();
    assert_eq!(trace.completed, vec![0]);
    assert_eq!(last_field(&trace, "total"), WitnessValue::Int(1));
    for alternative in [1, 2] {
        let schedule = [start("accept", alternative)];
        fails_at(
            run_schedule(&ir, &schedule, &narrow),
            Kind::NoTransition(NoTransition::AlternativeAbsent),
            &schedule,
            1,
        );
    }
    // A failed `requires` is a fault even when `when` is false; a satisfied
    // contract with a false guard is disabled.
    let schedule = [start("refuse_off", 0)];
    fails_at(
        run_schedule(&ir, &schedule, &narrow),
        Kind::Fault(ContractFault::Precondition),
        &schedule,
        1,
    );
    let schedule = [start("refuse_off", 1)];
    fails_at(
        run_schedule(&ir, &schedule, &narrow),
        Kind::NoTransition(NoTransition::AlternativeAbsent),
        &schedule,
        1,
    );
    let schedule = [start("accept_off", 0)];
    fails_at(
        run_schedule(&ir, &schedule, &narrow),
        Kind::NoTransition(NoTransition::Disabled),
        &schedule,
        1,
    );
    // The explorer finds the fault at index 0 and closes the safe command.
    let (schedule, _) = violation(
        &ir,
        &narrow,
        check(&ir, &narrow),
        ContractFault::Precondition,
    );
    assert_eq!(
        format!("{schedule:?}"),
        format!("{:?}", vec![start("refuse", 0)])
    );
    let outcome = check(&ir, &scope(&["accept"], ONE));
    assert!(
        matches!(&outcome, Outcome::Exhausted { scope_limits, .. } if scope_limits.is_empty()),
        "{outcome:?}"
    );
}

#[test]
fn a_called_atomic_admission_fault_is_alternative_zero_only_and_keeps_earlier_writes() {
    let ir = program(ADMISSION);
    let narrow = scope(&["call_refuse"], ONE);
    let call = |command: &str, alternative| vec![start(command, 0), resume(0), resume(alternative)];
    let schedule = call("call_refuse", 0);
    let error = fails_at(
        run_schedule(&ir, &schedule, &narrow),
        Kind::Fault(ContractFault::Precondition),
        &schedule,
        3,
    );
    assert!(error.message.contains("Counter::refuse"), "{error}");
    let prefix = error.prefix.unwrap();
    assert_eq!(last_field(&prefix, "marks"), WitnessValue::Int(7));
    assert_eq!(last_field(&prefix, "total"), WitnessValue::Int(0));
    assert!(
        prefix
            .invocations
            .iter()
            .all(|i| i.command == "call_refuse"),
        "no fabricated callee invocation"
    );
    for alternative in [1, 2] {
        let schedule = call("call_refuse", alternative);
        let error = fails_at(
            run_schedule(&ir, &schedule, &narrow),
            Kind::NoTransition(NoTransition::AlternativeAbsent),
            &schedule,
            3,
        );
        assert_eq!(
            last_field(&error.prefix.unwrap(), "marks"),
            WitnessValue::Int(7)
        );
    }
    let trace = run_schedule(&ir, &call("call_accept", 0), &narrow).unwrap();
    assert_eq!(last_field(&trace, "total"), WitnessValue::Int(1));
    assert_eq!(last_field(&trace, "marks"), WitnessValue::Int(7));
    let schedule = call("call_accept", 1);
    fails_at(
        run_schedule(&ir, &schedule, &narrow),
        Kind::NoTransition(NoTransition::AlternativeAbsent),
        &schedule,
        3,
    );
    let (schedule, _) = violation(
        &ir,
        &narrow,
        check(&ir, &narrow),
        ContractFault::Precondition,
    );
    assert_eq!(
        format!("{schedule:?}"),
        format!("{:?}", call("call_refuse", 0))
    );
}

#[test]
fn a_receiver_atomic_admission_fault_is_alternative_zero_only() {
    let ir = program(ADMISSION);
    let narrow = scope(&["touch"], ONE);
    // Admission, create, selection, then the atomic action on the receiver.
    let call = |command: &str, alternative| {
        vec![start(command, 0), resume(0), resume(0), resume(alternative)]
    };
    let schedule = call("touch", 0);
    let error = fails_at(
        run_schedule(&ir, &schedule, &narrow),
        Kind::Fault(ContractFault::Precondition),
        &schedule,
        4,
    );
    assert!(error.message.contains("poke"), "{error}");
    let prefix = error.prefix.unwrap();
    assert_eq!(cell(&prefix, 3), (true, WitnessValue::Int(0)));
    assert!(prefix.invocations.iter().all(|i| i.command == "touch"));
    for alternative in [1, 2] {
        let schedule = call("touch", alternative);
        fails_at(
            run_schedule(&ir, &schedule, &narrow),
            Kind::NoTransition(NoTransition::AlternativeAbsent),
            &schedule,
            4,
        );
    }
    let trace = run_schedule(&ir, &call("touch_fine", 0), &narrow).unwrap();
    assert_eq!(
        cell(&trace, trace.states.len() - 1),
        (true, WitnessValue::Int(1))
    );
    let schedule = call("touch_fine", 1);
    fails_at(
        run_schedule(&ir, &schedule, &narrow),
        Kind::NoTransition(NoTransition::AlternativeAbsent),
        &schedule,
        4,
    );
    let (schedule, _) = violation(
        &ir,
        &narrow,
        check(&ir, &narrow),
        ContractFault::Precondition,
    );
    assert_eq!(format!("{schedule:?}"), format!("{:?}", call("touch", 0)));
}

// abide-69cg.6.6 (third review): an unresolved branch hides how many
// alternatives it contributes. Every index at or after it is unsupported;
// independently known earlier indices stay selectable. The `_ok` twins
// replace only the unevaluable tautology with `requires true`, giving an
// independent oracle for the ordering.
const UNKNOWN: &str = r"enum Decision = Yes | No;
system Counter {
  total: int = 0;
  marks: int = 0;
  command pick() requires (all x: int | x == x) = {
    let d: Decision = @Yes;
    match d { _ => { total' = 1; } _ => { total' = 2; } }
  }
  command pick_ok() requires true = {
    let d: Decision = @Yes;
    match d { _ => { total' = 1; } _ => { total' = 2; } }
  }
  command fail() requires false = { total' = 3; }
  command run() = {
    let d: Decision = @Yes;
    match d { _ => { Counter::pick(); } _ => { Counter::fail(); } }
  }
  command run_ok() = {
    let d: Decision = @Yes;
    match d { _ => { Counter::pick_ok(); } _ => { Counter::fail(); } }
  }
  command known() = {
    let d: Decision = @Yes;
    match d { _ => { total' = 5; } _ => { Counter::pick(); } _ => { Counter::fail(); } }
  }
  command known_ok() = {
    let d: Decision = @Yes;
    match d { _ => { total' = 5; } _ => { Counter::pick_ok(); } _ => { Counter::fail(); } }
  }
  command drive() { marks' = 7; Counter::known(); }
  command drive_ok() { marks' = 7; Counter::known_ok(); }
}";

fn wide(command: &str, cap: usize) -> ProcessContractScope {
    scope(&[command], Bounds { cap, ..ONE })
}

/// A root start completes with `total` set, publishing one completion.
fn completes_root(ir: &abide::ir::types::IRProgram, command: &str, alternative: usize, total: i64) {
    let trace = run_schedule(ir, &[start(command, alternative)], &wide(command, 1))
        .unwrap_or_else(|error| panic!("{command} {alternative}: {error:?}"));
    assert_eq!(trace.completed, vec![0], "{command} {alternative}");
    assert_eq!(
        last_field(&trace, "total"),
        WitnessValue::Int(total),
        "{command} {alternative}"
    );
}

/// A root start is unsupported at that decision and publishes nothing.
fn unsupported_root(ir: &abide::ir::types::IRProgram, command: &str, alternative: usize) {
    let schedule = [start(command, alternative)];
    let error = fails_at(
        run_schedule(ir, &schedule, &wide(command, 1)),
        Kind::Unsupported,
        &schedule,
        1,
    );
    let prefix = error.prefix.unwrap();
    assert!(
        prefix.invocations.is_empty() && prefix.completed.is_empty(),
        "{command} {alternative}"
    );
    assert_eq!(last_field(&prefix, "total"), WitnessValue::Int(0));
}

#[test]
fn an_unresolved_admission_leaves_every_atomic_index_unsupported() {
    let ir = program(UNKNOWN);
    for alternative in [0, 1, 2] {
        unsupported_root(&ir, "pick", alternative);
    }
    // Independent oracle: the same body with a satisfied contract.
    completes_root(&ir, "pick_ok", 0, 1);
    completes_root(&ir, "pick_ok", 1, 2);
    let schedule = [start("pick_ok", 2)];
    fails_at(
        run_schedule(&ir, &schedule, &wide("pick_ok", 1)),
        Kind::NoTransition(NoTransition::AlternativeAbsent),
        &schedule,
        1,
    );
    // The explorer makes no claim, whatever the budget.
    for cap in [1, 2, 3] {
        let error = check_process_contracts(&ir, &wide("pick", cap)).unwrap_err();
        assert_eq!(error.kind, Kind::Unsupported, "cap {cap}: {error:?}");
        assert_eq!(
            format!("{:?}", error.decision),
            format!("{:?}", Some(start("pick", 0)))
        );
    }
    let outcome = check(&ir, &wide("pick_ok", 2));
    assert!(matches!(outcome, Outcome::Exhausted { .. }), "{outcome:?}");
}

#[test]
fn an_unresolved_nested_branch_never_lends_its_index_to_a_later_sibling_fault() {
    let ir = program(UNKNOWN);
    for alternative in [0, 1, 2] {
        unsupported_root(&ir, "run", alternative);
    }
    // Oracle: pick_ok's two outcomes, then fail()'s fault at index 2.
    completes_root(&ir, "run_ok", 0, 1);
    completes_root(&ir, "run_ok", 1, 2);
    let schedule = [start("run_ok", 2)];
    let error = fails_at(
        run_schedule(&ir, &schedule, &wide("run_ok", 3)),
        Kind::Fault(ContractFault::Precondition),
        &schedule,
        1,
    );
    assert!(error.message.contains("Counter::fail"), "{error}");
    let schedule = [start("run_ok", 3)];
    fails_at(
        run_schedule(&ir, &schedule, &wide("run_ok", 3)),
        Kind::NoTransition(NoTransition::AlternativeAbsent),
        &schedule,
        1,
    );
    for cap in [1, 2, 3] {
        let error = check_process_contracts(&ir, &wide("run", cap)).unwrap_err();
        assert_eq!(error.kind, Kind::Unsupported, "cap {cap}: {error:?}");
    }
    let outcome = check(&ir, &wide("run_ok", 2));
    let Outcome::Incomplete { unexplored, .. } = &outcome else {
        panic!("{outcome:?}");
    };
    assert_eq!(
        format!("{unexplored:?}"),
        format!("{:?}", vec![start("run_ok", 2)])
    );
    let deep = wide("run_ok", 3);
    let (schedule, _) = violation(&ir, &deep, check(&ir, &deep), ContractFault::Precondition);
    assert_eq!(
        format!("{schedule:?}"),
        format!("{:?}", vec![start("run_ok", 2)])
    );
}

#[test]
fn a_known_alternative_before_an_unresolved_branch_stays_selectable() {
    let ir = program(UNKNOWN);
    // Index 0 is independently known; every later index depends on the
    // unresolved count of `pick()`.
    completes_root(&ir, "known", 0, 5);
    for alternative in [1, 2, 3] {
        unsupported_root(&ir, "known", alternative);
    }
    completes_root(&ir, "known_ok", 0, 5);
    completes_root(&ir, "known_ok", 1, 1);
    completes_root(&ir, "known_ok", 2, 2);
    let schedule = [start("known_ok", 3)];
    fails_at(
        run_schedule(&ir, &schedule, &wide("known_ok", 4)),
        Kind::Fault(ContractFault::Precondition),
        &schedule,
        1,
    );
    // The explorer explores index 0, then stops at the unresolved index 1.
    let error = check_process_contracts(&ir, &wide("known", 4)).unwrap_err();
    assert_eq!(error.kind, Kind::Unsupported, "{error:?}");
    assert_eq!(
        format!("{:?}", error.decision),
        format!("{:?}", Some(start("known", 1)))
    );
}

#[test]
fn a_process_resume_keeps_the_known_prefix_and_its_writes_before_an_unresolved_branch() {
    let ir = program(UNKNOWN);
    let narrow = wide("drive", 1);
    let call = |command: &str, alternative| vec![start(command, 0), resume(0), resume(alternative)];
    let trace = run_schedule(&ir, &call("drive", 0), &narrow).unwrap();
    assert_eq!(last_field(&trace, "total"), WitnessValue::Int(5));
    assert_eq!(last_field(&trace, "marks"), WitnessValue::Int(7));
    assert!(trace.invocations.iter().any(|i| i.command == "known"));
    for alternative in [1, 2, 3] {
        let schedule = call("drive", alternative);
        let error = fails_at(
            run_schedule(&ir, &schedule, &narrow),
            Kind::Unsupported,
            &schedule,
            3,
        );
        let prefix = error.prefix.unwrap();
        assert_eq!(last_field(&prefix, "marks"), WitnessValue::Int(7));
        assert_eq!(last_field(&prefix, "total"), WitnessValue::Int(0));
        assert!(
            prefix.invocations.iter().all(|i| i.command == "drive"),
            "no callee completion is published"
        );
    }
    let trace = run_schedule(&ir, &call("drive_ok", 1), &wide("drive_ok", 1)).unwrap();
    assert_eq!(last_field(&trace, "total"), WitnessValue::Int(1));
    assert_eq!(last_field(&trace, "marks"), WitnessValue::Int(7));
}

// ---------------------------------------------------------------------------
// abide-69cg.6.10: an atomic entity application checks the selected action's
// declared domains, then `requires`, then `when`, on the selected receiver.
// ---------------------------------------------------------------------------

const ENTITY: &str = r"entity Cell {
  value: int = 0;
  action set(n: int) requires n > 0 = { value' = n; }
  action set_pos(n: int { $ > 0 }) requires 10 / n > 0 = { value' = n; }
  action set_off(n: int) requires n > 0 when false = { value' = n; }
  action bump() requires value > 1 = { value' = value + 10; }
  action vague() requires (all x: int | x == x) = { value' = 3; }
}
system Counter(cells: Store<Cell>) {
  command bad() = {
    create Cell in cells { value = 1; }
    choose c: Cell where true { c.set(0); }
  }
  command good() = {
    create Cell in cells { value = 1; }
    choose c: Cell where true { c.set(2); }
  }
  command domain() = {
    create Cell in cells { value = 1; }
    choose c: Cell where true { c.set_pos(0); }
  }
  command domain_good() = {
    create Cell in cells { value = 1; }
    choose c: Cell where true { c.set_pos(5); }
  }
  command off_bad() = {
    create Cell in cells { value = 1; }
    choose c: Cell where true { c.set_off(0); }
  }
  command off_good() = {
    create Cell in cells { value = 1; }
    choose c: Cell where true { c.set_off(2); }
  }
  command bad_proc() {
    create Cell in cells { value = 1; }
    choose c: Cell where true { c.set(0); }
  }
  command domain_proc() {
    create Cell in cells { value = 1; }
    choose c: Cell where true { c.set_pos(0); }
  }
  command pair() = {
    create Cell in cells { value = 5; }
    create Cell in cells { value = 1; }
    choose c: Cell where true { c.bump(); }
  }
  command pair_vague() = {
    create Cell in cells { value = 5; }
    create Cell in cells { value = 1; }
    choose c: Cell where true { c.vague(); }
  }
}";

fn cell_at(trace: &ProcessTrace, state: usize, slot: usize) -> (bool, WitnessValue) {
    let slot =
        &trace.states[state].entity_slots()[&abide::witness::op::EntitySlotRef::new("Cell", slot)];
    (slot.active(), slot.fields()["value"].clone())
}

fn entity_scope(command: &str, slots: usize, cap: usize) -> ProcessContractScope {
    ProcessContractScope {
        slots_per_entity: slots,
        ..scope(&[command], Bounds { cap, ..ONE })
    }
}

/// An atomic command whose nested entity call faults: the explorer refutes it
/// at `Start(command, 0)` at every budget, the supplied execution fails with
/// the same typed fault, and the whole command rolls back, including the cell
/// it created first.
fn atomic_entity_fault(
    ir: &abide::ir::types::IRProgram,
    command: &str,
    fault: ContractFault,
) -> ProcessExecutionError {
    for cap in [1, 2] {
        let narrow = entity_scope(command, 1, cap);
        let (schedule, _) = violation(ir, &narrow, check(ir, &narrow), fault);
        assert_eq!(
            format!("{schedule:?}"),
            format!("{:?}", vec![start(command, 0)]),
            "{command} cap {cap}"
        );
    }
    let narrow = entity_scope(command, 1, 1);
    let schedule = [start(command, 0)];
    let error = fails_at(
        run_schedule(ir, &schedule, &narrow),
        Kind::Fault(fault),
        &schedule,
        1,
    );
    let prefix = error.prefix.clone().unwrap();
    assert_eq!(
        cell_at(&prefix, 0, 0),
        (false, WitnessValue::Int(0)),
        "{command}: the created cell is rolled back"
    );
    assert!(prefix.invocations.is_empty() && prefix.completed.is_empty());
    for alternative in [1, 2] {
        let schedule = [start(command, alternative)];
        fails_at(
            run_schedule(ir, &schedule, &narrow),
            Kind::NoTransition(NoTransition::AlternativeAbsent),
            &schedule,
            1,
        );
    }
    error
}

/// A legal atomic command completes once with the selected cell active and
/// holding `value`; the explorer closes it.
fn atomic_entity_completes(ir: &abide::ir::types::IRProgram, command: &str, value: i64) {
    let narrow = entity_scope(command, 1, 2);
    let outcome = check(ir, &narrow);
    assert!(
        matches!(&outcome, Outcome::Exhausted { scope_limits, .. } if scope_limits.is_empty()),
        "{command}: {outcome:?}"
    );
    let result = run_schedule(ir, &[start(command, 0)], &narrow);
    completes(&result, command, &[]).unwrap();
    let trace = result.unwrap();
    assert_eq!(trace.completed, vec![0]);
    assert_eq!(
        cell_at(&trace, trace.states.len() - 1, 0),
        (true, WitnessValue::Int(value)),
        "{command}"
    );
    let schedule = [start(command, 1)];
    fails_at(
        run_schedule(ir, &schedule, &narrow),
        Kind::NoTransition(NoTransition::AlternativeAbsent),
        &schedule,
        1,
    );
}

#[test]
fn an_atomic_entity_call_that_breaks_requires_is_a_precondition_fault() {
    let ir = program(ENTITY);
    let error = atomic_entity_fault(&ir, "bad", ContractFault::Precondition);
    assert!(error.message.contains("Cell::set"), "{error}");
    atomic_entity_completes(&ir, "good", 2);
}

#[test]
fn an_atomic_entity_call_outside_the_declared_domain_is_a_domain_fault_before_requires() {
    let ir = program(ENTITY);
    // `requires 10 / n > 0` is partial at `n = 0`: only a domain-first check
    // yields a typed verdict.
    let error = atomic_entity_fault(&ir, "domain", ContractFault::ArgumentDomain);
    assert!(error.message.contains("`n`"), "{error}");
    atomic_entity_completes(&ir, "domain_good", 5);
}

#[test]
fn a_false_when_never_hides_a_failed_entity_precondition() {
    let ir = program(ENTITY);
    let error = atomic_entity_fault(&ir, "off_bad", ContractFault::Precondition);
    assert!(error.message.contains("Cell::set_off"), "{error}");
    // A satisfied contract with a false guard leaves the call disabled: the
    // command has no outcome, publishes nothing and is not a refutation.
    let narrow = entity_scope("off_good", 1, 2);
    let outcome = check(&ir, &narrow);
    assert!(
        matches!(&outcome, Outcome::Exhausted { configurations: 1, scope_limits } if scope_limits.is_empty()),
        "{outcome:?}"
    );
    for alternative in [0, 1] {
        let schedule = [start("off_good", alternative)];
        let error = fails_at(
            run_schedule(&ir, &schedule, &narrow),
            Kind::NoTransition(NoTransition::AlternativeAbsent),
            &schedule,
            1,
        );
        assert_eq!(
            cell_at(&error.prefix.unwrap(), 0, 0),
            (false, WitnessValue::Int(0))
        );
    }
}

#[test]
fn a_process_caller_keeps_its_typed_entity_faults_and_committed_creation() {
    let ir = program(ENTITY);
    for (command, fault, operation) in [
        ("bad_proc", ContractFault::Precondition, "Cell::set"),
        ("domain_proc", ContractFault::ArgumentDomain, "`n`"),
    ] {
        let narrow = entity_scope(command, 1, 1);
        let (schedule, error) = violation(&ir, &narrow, check(&ir, &narrow), fault);
        // Admission, create, selection, then the refused call.
        let expected = [start(command, 0), resume(0), resume(0), resume(0)];
        assert_eq!(format!("{schedule:?}"), format!("{expected:?}"));
        assert!(error.message.contains(operation), "{error}");
        let error = fails_at(
            run_schedule(&ir, &expected, &narrow),
            Kind::Fault(fault),
            &expected,
            4,
        );
        let prefix = error.prefix.unwrap();
        assert_eq!(
            cell_at(&prefix, 3, 0),
            (true, WitnessValue::Int(1)),
            "{command}: the completed creation is kept"
        );
    }
}

#[test]
fn each_receiver_choice_is_checked_against_its_own_fields() {
    let ir = program(ENTITY);
    let both = entity_scope("pair", 2, 2);
    // Each create may take either free slot, so the cell holding 5 is `Cell#0`
    // (indices 0, 1) or `Cell#1` (indices 2, 3); the choice then selects a
    // receiver. Only the receiver holding 5 satisfies `requires value > 1`,
    // and it alone is updated.
    for (alternative, updated) in [(0, [15, 1]), (3, [1, 15])] {
        let trace = run_schedule(&ir, &[start("pair", alternative)], &both).unwrap();
        assert_eq!(trace.completed, vec![0]);
        let last = trace.states.len() - 1;
        for (slot, value) in updated.into_iter().enumerate() {
            assert_eq!(
                cell_at(&trace, last, slot),
                (true, WitnessValue::Int(value)),
                "index {alternative}, Cell#{slot}"
            );
        }
    }
    // Selecting the receiver holding 1 is a fault that rolls back both creates.
    for alternative in [1, 2] {
        let schedule = [start("pair", alternative)];
        let error = fails_at(
            run_schedule(&ir, &schedule, &both),
            Kind::Fault(ContractFault::Precondition),
            &schedule,
            1,
        );
        assert!(error.message.contains("Cell::bump"), "{error}");
        let prefix = error.prefix.unwrap();
        assert_eq!(cell_at(&prefix, 0, 0), (false, WitnessValue::Int(0)));
        assert_eq!(cell_at(&prefix, 0, 1), (false, WitnessValue::Int(0)));
    }
    let schedule = [start("pair", 4)];
    fails_at(
        run_schedule(&ir, &schedule, &both),
        Kind::NoTransition(NoTransition::AlternativeAbsent),
        &schedule,
        1,
    );
    // The failing receiver beyond the budget is unexplored, never exhaustion.
    let narrow = entity_scope("pair", 2, 1);
    let outcome = check(&ir, &narrow);
    let Outcome::Incomplete { unexplored, .. } = &outcome else {
        panic!("a truncated receiver choice is not exhaustion: {outcome:?}");
    };
    assert_eq!(
        format!("{unexplored:?}"),
        format!("{:?}", vec![start("pair", 1)])
    );
    let (schedule, _) = violation(&ir, &both, check(&ir, &both), ContractFault::Precondition);
    assert_eq!(
        format!("{schedule:?}"),
        format!("{:?}", vec![start("pair", 1)])
    );
}

#[test]
fn an_unresolved_entity_requirement_leaves_every_receiver_index_unsupported() {
    let ir = program(ENTITY);
    let both = entity_scope("pair_vague", 2, 2);
    // The first receiver's `requires` cannot be established, so the count and
    // identity of every index from 0 on are unknown.
    for alternative in [0, 1, 2, 3, 4] {
        let schedule = [start("pair_vague", alternative)];
        fails_at(
            run_schedule(&ir, &schedule, &both),
            Kind::Unsupported,
            &schedule,
            1,
        );
    }
    let error = check_process_contracts(&ir, &both).unwrap_err();
    assert_eq!(error.kind, Kind::Unsupported, "{error:?}");
    assert_eq!(
        format!("{:?}", error.decision),
        format!("{:?}", Some(start("pair_vague", 0)))
    );
}

// abide-69cg.6.10 (review of the repair): the caller determines the values it
// passes. Renaming a callee formal preserves the verdict, selected receiver,
// state changes and fault boundary.
const SCOPES: &str = r"entity Source { value: int = 5; }
entity Cell {
  value: int = 0;
  action copy[other: Source](n: int) requires n > 0 = { value' = n; }
  action copy_renamed[witness: Source](n: int) requires n > 0 = { value' = n; }
  action take[other: Source]() requires other.value > 0 = { value' = other.value; }
  action take_renamed[witness: Source]() requires witness.value > 0 = { value' = witness.value; }
}
system Counter(cells: Store<Cell>, sources: Store<Source>) {
  command bad() = {
    create Cell in cells { value = 0; }
    create Source in sources { value = 5; }
    choose other: Cell where true { choose s: Source where true { other.copy[s](other.value); } }
  }
  command bad_renamed() = {
    create Cell in cells { value = 0; }
    create Source in sources { value = 5; }
    choose other: Cell where true { choose s: Source where true { other.copy_renamed[s](other.value); } }
  }
  command good() = {
    create Cell in cells { value = 7; }
    create Source in sources { value = 0; }
    choose other: Cell where true { choose s: Source where true { other.copy[s](other.value); } }
  }
  command good_renamed() = {
    create Cell in cells { value = 7; }
    create Source in sources { value = 0; }
    choose other: Cell where true { choose s: Source where true { other.copy_renamed[s](other.value); } }
  }
  command bad_proc() {
    create Cell in cells { value = 0; }
    create Source in sources { value = 5; }
    choose other: Cell where true { choose s: Source where true { other.copy[s](other.value); } }
  }
  command take_good() = {
    create Cell in cells { value = 0; }
    create Source in sources { value = 5; }
    choose other: Cell where true { choose s: Source where true { other.take[s](); } }
  }
  command take_good_renamed() = {
    create Cell in cells { value = 0; }
    create Source in sources { value = 5; }
    choose other: Cell where true { choose s: Source where true { other.take_renamed[s](); } }
  }
  command take_bad() = {
    create Cell in cells { value = 7; }
    create Source in sources { value = 0; }
    choose other: Cell where true { choose s: Source where true { other.take[s](); } }
  }
  command take_bad_renamed() = {
    create Cell in cells { value = 7; }
    create Source in sources { value = 0; }
    choose other: Cell where true { choose s: Source where true { other.take_renamed[s](); } }
  }
}";

/// `(active, value)` of `entity#0` in one state.
fn slot0(trace: &ProcessTrace, state: usize, entity: &str) -> (bool, WitnessValue) {
    let slot =
        &trace.states[state].entity_slots()[&abide::witness::op::EntitySlotRef::new(entity, 0)];
    (slot.active(), slot.fields()["value"].clone())
}

/// The atomic call faults at `Start(command, 0)` on both routes, naming
/// `operation`; nothing is published, both creates roll back.
fn scoped_fault(ir: &abide::ir::types::IRProgram, command: &str, operation: &str) {
    for cap in [1, 2] {
        let narrow = scope(&[command], Bounds { cap, ..ONE });
        let (schedule, error) =
            violation(ir, &narrow, check(ir, &narrow), ContractFault::Precondition);
        assert_eq!(
            format!("{schedule:?}"),
            format!("{:?}", vec![start(command, 0)]),
            "{command} cap {cap}"
        );
        assert!(error.message.contains(operation), "{command}: {error}");
    }
    let narrow = scope(&[command], ONE);
    let schedule = [start(command, 0)];
    let error = fails_at(
        run_schedule(ir, &schedule, &narrow),
        Kind::Fault(ContractFault::Precondition),
        &schedule,
        1,
    );
    let prefix = error.prefix.unwrap();
    assert_eq!(
        slot0(&prefix, 0, "Cell"),
        (false, WitnessValue::Int(0)),
        "{command}"
    );
    assert_eq!(
        slot0(&prefix, 0, "Source"),
        (false, WitnessValue::Int(0)),
        "{command}"
    );
    assert!(
        prefix.invocations.is_empty() && prefix.completed.is_empty(),
        "{command}"
    );
}

/// The atomic call completes once: the receiver `Cell#0` holds `cell`, the
/// source holds `source`, and the explorer closes the command.
fn scoped_completion(ir: &abide::ir::types::IRProgram, command: &str, cell: i64, source: i64) {
    let narrow = scope(&[command], Bounds { cap: 2, ..ONE });
    let outcome = check(ir, &narrow);
    assert!(
        matches!(&outcome, Outcome::Exhausted { scope_limits, .. } if scope_limits.is_empty()),
        "{command}: {outcome:?}"
    );
    let result = run_schedule(ir, &[start(command, 0)], &narrow);
    completes(&result, command, &[]).unwrap();
    let trace = result.unwrap();
    let last = trace.states.len() - 1;
    assert_eq!(
        slot0(&trace, last, "Cell"),
        (true, WitnessValue::Int(cell)),
        "{command}"
    );
    assert_eq!(
        slot0(&trace, last, "Source"),
        (true, WitnessValue::Int(source)),
        "{command}"
    );
    let schedule = [start(command, 1)];
    fails_at(
        run_schedule(ir, &schedule, &narrow),
        Kind::NoTransition(NoTransition::AlternativeAbsent),
        &schedule,
        1,
    );
}

#[test]
fn an_invalid_caller_argument_faults_whatever_the_callee_formal_is_called() {
    let ir = program(SCOPES);
    // The caller passes its own `other.value` (the Cell's 0): a fault, with or
    // without a callee reference formal of the same name.
    scoped_fault(&ir, "bad", "Cell::copy");
    scoped_fault(&ir, "bad_renamed", "Cell::copy_renamed");
}

#[test]
fn a_valid_caller_argument_completes_whatever_the_callee_formal_is_called() {
    let ir = program(SCOPES);
    // The Cell's 7 is valid even though the passed Source holds 0.
    scoped_completion(&ir, "good", 7, 0);
    scoped_completion(&ir, "good_renamed", 7, 0);
}

#[test]
fn a_process_caller_passes_its_own_binding_and_keeps_its_committed_creates() {
    let ir = program(SCOPES);
    let narrow = scope(&["bad_proc"], ONE);
    let (schedule, error) = violation(
        &ir,
        &narrow,
        check(&ir, &narrow),
        ContractFault::Precondition,
    );
    // Admission, two creates, two selections, then the refused call.
    let expected = [
        start("bad_proc", 0),
        resume(0),
        resume(0),
        resume(0),
        resume(0),
        resume(0),
    ];
    assert_eq!(format!("{schedule:?}"), format!("{expected:?}"));
    assert!(error.message.contains("Cell::copy"), "{error}");
    let error = fails_at(
        run_schedule(&ir, &expected, &narrow),
        Kind::Fault(ContractFault::Precondition),
        &expected,
        6,
    );
    let prefix = error.prefix.unwrap();
    assert_eq!(slot0(&prefix, 5, "Cell"), (true, WitnessValue::Int(0)));
    assert_eq!(slot0(&prefix, 5, "Source"), (true, WitnessValue::Int(5)));
}

#[test]
fn a_callee_reads_its_own_reference_formal() {
    let ir = program(SCOPES);
    // `requires other.value > 0` and `value' = other.value` read the passed
    // Source, never the caller's Cell named `other`.
    scoped_completion(&ir, "take_good", 5, 5);
    scoped_completion(&ir, "take_good_renamed", 5, 5);
    scoped_fault(&ir, "take_bad", "Cell::take");
    scoped_fault(&ir, "take_bad_renamed", "Cell::take_renamed");
}

/// Both reference formals receive Source#0. An unused caller integer named
/// like a formal must not change the identity comparison in the action.
fn alias_contract_program(comparison: &str, caller_parameter: &str) -> abide::ir::types::IRProgram {
    program(&format!(
        r"
entity Source {{ value: int = 5; }}
entity Cell {{
  value: int = 0;
  action mark[peer: Source, second: Source]() requires peer {comparison} second = {{ value' = 9; }}
}}
system Counter(cells: Store<Cell>, sources: Store<Source>) {{
  command outer({caller_parameter}: int) = {{
    create Cell in cells {{ value = 0; }}
    create Source in sources {{ value = 5; }}
    choose c: Cell where true {{ choose s: Source where true {{ c.mark[s, s](); }} }}
  }}
  command run() = {{ Counter::outer(7); }}
}}"
    ))
}

#[test]
fn aliased_entity_refs_cannot_satisfy_distinctness_via_a_caller_value() {
    for name in ["unused", "peer"] {
        scoped_fault(&alias_contract_program("!=", name), "run", "Cell::mark");
    }
}

#[test]
fn aliased_entity_refs_keep_their_identity_under_a_caller_value_rename() {
    for name in ["unused", "peer"] {
        scoped_completion(&alias_contract_program("==", name), "run", 9, 5);
    }
}

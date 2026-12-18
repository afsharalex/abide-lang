//! `verify` blocks and scenes of programs with interleavable operations.
//!
//! Every operation runs with the exact process semantics (atomic bodies stay
//! one transition), over the reachable configurations of the process
//! interpreter: shared state plus live invocation frames. Results disclose
//! their scope; a counterexample or scene witness is replayed through the
//! supplied-schedule executor before it is reported. Unsupported forms are
//! capability errors, never proofs, refutations or impossible scenes.
use super::super::WitnessKind;
use super::liveness::{
    check_process_liveness, FairTarget, LivenessMonitor, ProcessFairness, ProcessLivenessOutcome,
    ProcessLivenessScope,
};
use super::*;
use crate::ir::types::{IRScene, IRUnOp, IRVerify, LitVal};
use crate::verify::transition::TransitionVerifyObligation;
use crate::verify::{
    build_assumptions_for_system_scope, CounterexampleReplayReport, DeadlockEventDiag,
    TrustedAssumption, VerificationErrorCategory, VerificationPhase, VerificationResult,
    VerifyConfig,
};

/// The environment's root argument domain on this route.
const ROOT_ARGUMENTS: &str =
    "root arguments: every unrefined `bool` parameter over {false, true}; other parameter types are unsupported";

pub(crate) const ENGINE: &str = "process-interpreter";
/// Alternatives explored per decision. A larger choice is reported
/// incomplete, never assumed absent.
const MAX_ALTERNATIVES: usize = 64;
/// Boundaries of one scene run before it is reported as cut by scope.
const SCENE_BOUNDARIES: usize = 4096;

fn capability(
    name: &str,
    reason: impl Into<String>,
    span: Option<crate::span::Span>,
    file: Option<String>,
) -> VerificationResult {
    VerificationResult::VerificationError {
        name: name.to_owned(),
        category: VerificationErrorCategory::Unsupported,
        phase: VerificationPhase::Verification,
        backend: ENGINE.to_owned(),
        reason: format!(
            "{} (programs with interleavable process bodies are checked by the process route)",
            reason.into()
        ),
        completed_results: vec![],
        span,
        file,
    }
}

/// Root arguments the environment may pass. Only finite parameter domains
/// are enumerated; others are a capability gap, never a sampled subset.
fn root_arguments(
    params: &[IRTransParam],
    operation: &str,
) -> Result<Vec<Vec<op::WitnessValue>>, String> {
    let mut combinations = vec![Vec::new()];
    for param in params {
        let values = match &param.ty {
            IRType::Bool => vec![op::WitnessValue::Bool(false), op::WitnessValue::Bool(true)],
            _ => {
                return Err(format!(
                    "root arguments are enumerated only over unrefined `bool` parameters; parameter `{}` of {operation} is not enumerable",
                    param.name
                ))
            }
        };
        combinations = combinations
            .into_iter()
            .flat_map(|prefix: Vec<op::WitnessValue>| {
                values.iter().map(move |value| {
                    let mut next = prefix.clone();
                    next.push(value.clone());
                    next
                })
            })
            .collect();
    }
    Ok(combinations)
}

fn describe_roots(roots: &[ProcessRoot]) -> String {
    let mut names: Vec<String> = roots
        .iter()
        .map(|root| format!("{}::{}", root.system, root.command))
        .collect();
    names.dedup();
    names.join(", ")
}

/// The scope every result of a verify block states, derived from the
/// effective configuration (`no_idle`: the check opted out of stuttering).
fn describe_scope(depth: usize, slots: usize, roots: &[ProcessRoot], no_idle: bool) -> String {
    format!(
        "transition depth {depth} (admission, each statement boundary and completion count), live roots ≤ {depth}, call depth ≤ {depth}, entity slots {slots}, roots {}, {}",
        describe_roots(roots),
        if no_idle {
            "no idle steps (deadlock-sensitive)"
        } else {
            "idle steps permitted"
        }
    )
}

fn describe_limits(limits: &BTreeSet<ProcessScopeLimit>) -> String {
    if limits.is_empty() {
        String::new()
    } else {
        let names: Vec<String> = limits.iter().map(|limit| format!("{limit:?}")).collect();
        format!("; scope limits reached: {}", names.join(", "))
    }
}

/// Parameter names of an operation, for witness bindings.
fn param_names(ir: &IRProgram, system: &str, command: &str) -> Result<Vec<String>, String> {
    let unknown = || format!("process evidence names unknown operation {system}::{command}");
    if let Some(entity) = system.strip_prefix("$entity::") {
        let action = ir
            .entities
            .iter()
            .find(|e| e.name == entity)
            .and_then(|e| e.transitions.iter().find(|t| t.name == command))
            .ok_or_else(unknown)?;
        return Ok(action
            .refs
            .iter()
            .map(|reference| reference.name.clone())
            .chain(action.params.iter().map(|param| param.name.clone()))
            .collect());
    }
    let action = ir
        .systems
        .iter()
        .find(|s| s.name == system)
        .and_then(|s| s.actions.iter().find(|a| a.name == command))
        .ok_or_else(unknown)?;
    Ok(action
        .params
        .iter()
        .map(|param| param.name.clone())
        .collect())
}

fn decision_alternative(decision: &ProcessScheduleStep) -> usize {
    match decision {
        ProcessScheduleStep::Start { alternative, .. }
        | ProcessScheduleStep::Resume { alternative, .. } => *alternative,
        ProcessScheduleStep::Idle => 0,
    }
}

/// One witness transition per boundary. The step names the invocation's
/// operation; observations carry the invocation identity, its root handle,
/// the selected alternative and the boundary kind, so admission, internal
/// steps and completion of one call remain distinct.
fn process_behavior(
    ir: &IRProgram,
    schedule: &[ProcessScheduleStep],
    trace: &ProcessTrace,
) -> Result<op::Behavior, String> {
    if trace.events.len() != schedule.len() || trace.states.len() != schedule.len() + 1 {
        return Err("process trace does not align with its schedule".into());
    }
    let int = |value: usize| op::WitnessValue::Int(value as i64);
    let observation = |name: &str, value: op::WitnessValue| {
        op::TransitionObservation::new(name, value).map_err(|error| error.to_string())
    };
    let mut transitions = Vec::with_capacity(schedule.len());
    for (index, (event, decision)) in trace.events.iter().zip(schedule).enumerate() {
        let Some(id) = event.invocation else {
            transitions.push(
                op::Transition::builder()
                    .build()
                    .map_err(|error| error.to_string())?,
            );
            continue;
        };
        let invocation = trace
            .invocations
            .get(id)
            .ok_or("process event names an unknown invocation")?;
        let mut root = invocation;
        while let Some(parent) = root.parent {
            root = trace
                .invocations
                .get(parent)
                .ok_or("process invocation names an unknown parent")?;
        }
        let step_name = match event.kind {
            ProcessEventKind::Admission => "admission",
            ProcessEventKind::Statement => "step",
            ProcessEventKind::Completion => "completion",
            ProcessEventKind::Atomic => "atomic",
            ProcessEventKind::Idle => "idle",
        };
        let step_id = op::AtomicStepId::new(format!(
            "{}::{}@{}#{index}",
            invocation.system, invocation.command, invocation.id
        ))
        .map_err(|error| error.to_string())?;
        let mut step = op::AtomicStep::builder(step_id, &invocation.system, &invocation.command)
            .step_name(step_name);
        let names = param_names(ir, &invocation.system, &invocation.command)?;
        if names.len() != invocation.args.len() {
            return Err(format!(
                "process evidence for {}::{} has {} arguments for {} parameters",
                invocation.system,
                invocation.command,
                invocation.args.len(),
                names.len()
            ));
        }
        for (name, value) in names.into_iter().zip(&invocation.args) {
            step = step.param(op::Binding::new(name, value.clone()).map_err(|e| e.to_string())?);
        }
        if event.kind == ProcessEventKind::Completion || event.kind == ProcessEventKind::Atomic {
            if let Some(result) = &invocation.result {
                step = step.result(result.clone());
            }
        }
        let mut transition = op::Transition::builder()
            .atomic_step(step.build().map_err(|error| error.to_string())?)
            .observation(observation("invocation", int(invocation.id))?)
            .observation(observation("root", int(root.id))?)
            .observation(observation(
                "alternative",
                int(decision_alternative(decision)),
            )?)
            .observation(observation("boundary", int(event.boundary))?);
        if let Some(receiver) = &invocation.receiver {
            transition = transition.observation(observation(
                "receiver",
                op::WitnessValue::SlotRef(receiver.clone()),
            )?);
        }
        if let Some(parent) = invocation.parent {
            transition = transition.observation(observation("parent", int(parent))?);
        }
        transitions.push(transition.build().map_err(|error| error.to_string())?);
    }
    op::Behavior::from_parts(trace.states.clone(), transitions).map_err(|error| error.to_string())
}

fn evidence(
    ir: &IRProgram,
    schedule: &[ProcessScheduleStep],
    trace: &ProcessTrace,
) -> Result<EvidenceEnvelope, String> {
    evidence_of(ir, schedule, trace, WitnessKind::Counterexample)
}

fn evidence_of(
    ir: &IRProgram,
    schedule: &[ProcessScheduleStep],
    trace: &ProcessTrace,
    kind: WitnessKind,
) -> Result<EvidenceEnvelope, String> {
    let behavior = process_behavior(ir, schedule, trace)?;
    super::super::operational_evidence_from_behavior(behavior, kind)
}

/// Fairness assumptions of a process check. Explicit targets are taken as
/// written; a plain `fair X` on an atomic operation constrains its
/// admission, which is its occurrence. Per-argument fairness is not yet
/// supported here.
fn process_fairness(
    ir: &IRProgram,
    set: &crate::ir::types::IRAssumptionSet,
) -> Result<Vec<ProcessFairness>, String> {
    let parameterized = |system: &str, command: &str| {
        ir.systems
            .iter()
            .find(|s| s.name == system)
            .and_then(|s| s.actions.iter().find(|a| a.name == command))
            .is_some_and(|a| !a.params.is_empty())
    };
    let mut out = Vec::new();
    for (events, strong) in [(&set.weak_fair, false), (&set.strong_fair, true)] {
        for event in events {
            out.push(ProcessFairness {
                system: event.system.clone(),
                command: event.command.clone(),
                target: FairTarget::Start,
                strong,
            });
        }
    }
    for fair in &set.process_fair {
        out.push(ProcessFairness {
            system: fair.system.clone(),
            command: fair.command.clone(),
            target: fair.target,
            strong: fair.strong,
        });
    }
    if let Some(fair) = out.iter().find(|f| parameterized(&f.system, &f.command)) {
        return Err(format!(
            "fairness of the parameterized operation {}::{} is per argument tuple, which is not yet supported on the process route",
            fair.system, fair.command
        ));
    }
    Ok(out)
}

/// Check one `verify` block of a program with interleavable operations.
pub(crate) fn check_verify_block(
    ir: &IRProgram,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    block: &IRVerify,
    config: &VerifyConfig,
) -> VerificationResult {
    let unsupported =
        |reason: String| capability(&block.name, reason, block.span, block.file.clone());
    if block.asserts.iter().any(IRExpr::contains_prime) {
        return unsupported("primed assertions are not supported across process boundaries".into());
    }
    let layout = match ProcessInstances::for_verify(block) {
        Ok(layout) => layout,
        Err(reason) => return unsupported(reason),
    };
    let mut scoped = block.clone();
    if !layout.is_empty() {
        for system in &mut scoped.systems {
            system.name = match layout.owner(&system.name, system.instance.as_deref()) {
                Ok(owner) => owner,
                Err(reason) => return unsupported(reason),
            };
        }
        // A type-level event is not the name of one of its runtime receivers.
        let set = &mut scoped.assumption_set;
        for target in scoped
            .returns
            .iter_mut()
            .chain(&mut set.weak_fair)
            .chain(&mut set.strong_fair)
            .chain(&mut set.per_tuple)
        {
            target.system = match layout.owner(&target.system, target.instance.as_deref()) {
                Ok(owner) => owner,
                Err(reason) => return unsupported(reason),
            };
        }
        for fair in &mut set.process_fair {
            fair.system = match layout.owner(&fair.system, fair.instance.as_deref()) {
                Ok(owner) => owner,
                Err(reason) => return unsupported(reason),
            };
        }
        if block
            .asserts
            .iter()
            .any(|expr| observes_replica(&crate::verify::expand_through_defs(expr, defs), &layout))
        {
            return unsupported(
                "operation observation of a replicated system needs a specific receiver".into(),
            );
        }
    }
    // Verify reads are resolved under their original binders. Rewriting
    // matching names here would also capture shadowing locals.
    if layout.is_empty() {
        return check_scoped_verify(ir, vctx, defs, &scoped, config);
    }
    let model = match layout.execution_ir(ir) {
        Ok(model) => model,
        Err(reason) => return unsupported(reason),
    };
    let context = match VerifyContext::try_from_ir(&model) {
        Ok(context) => context,
        Err(reason) => return unsupported(reason),
    };
    check_scoped_verify(
        &model,
        &context,
        &defenv::DefEnv::from_ir(&model),
        &scoped,
        config,
    )
}

fn observes_replica(expr: &IRExpr, layout: &ProcessInstances) -> bool {
    if let IRExpr::Saw {
        instance: None,
        system_name,
        ..
    } = expr
    {
        if layout.replicated(system_name) {
            return true;
        }
    }
    let mut found = false;
    expr.for_each_child(&mut |child| found |= observes_replica(child, layout));
    found
}

fn check_scoped_verify(
    ir: &IRProgram,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    block: &IRVerify,
    config: &VerifyConfig,
) -> VerificationResult {
    // The declared invariants in scope are obligations of every claim,
    // checked as safety properties alongside it, also for a return claim.
    let with_invariants = crate::verify::with_scope_invariants(
        ir,
        defs,
        block,
        crate::verify::collect_process_invariants,
    );
    let block: &IRVerify = &with_invariants;
    let name = block.name.as_str();
    let unsupported = |reason: String| capability(name, reason, block.span, block.file.clone());
    let Some(obligation) = TransitionVerifyObligation::for_verify(ir, vctx, block, defs) else {
        return unsupported("the verify block has no system scope".into());
    };
    let system = obligation.system();
    if !system.store_ranges().is_empty()
        || !system.activations().is_empty()
        || !system.initial_constraints().is_empty()
    {
        return unsupported(
            "store ranges, activations and initial constraints are not yet supported on the process route".into(),
        );
    }
    let mut capacities: Vec<usize> = system.slots_per_entity().values().copied().collect();
    capacities.sort_unstable();
    capacities.dedup();
    let slots = match capacities.as_slice() {
        [] => 1,
        [slots] => *slots,
        _ => {
            return unsupported(
                "entity stores of different sizes are not yet supported on the process route"
                    .into(),
            )
        }
    };
    let mut roots = Vec::new();
    // As on the atomic routes, the environment invokes the selected systems'
    // commands; called systems run only through their callers.
    for ir_system in &ir.systems {
        if !system.selected_system_names().contains(&ir_system.name) {
            continue;
        }
        for command in &ir_system.commands {
            let Some(action) = ir_system.actions.iter().find(|a| a.name == command.name) else {
                continue;
            };
            let operation = format!("{}::{}", ir_system.name, command.name);
            match root_arguments(&action.params, &operation) {
                Ok(arguments) => roots.extend(arguments.into_iter().map(|args| ProcessRoot {
                    system: ir_system.name.clone(),
                    command: command.name.clone(),
                    args,
                })),
                Err(reason) => return unsupported(reason),
            }
        }
    }
    // Lowering may visit systems in hash order. Canonicalize before
    // exploration and replay, preserving each command's argument order.
    roots.sort_by(|a, b| (&a.system, &a.command).cmp(&(&b.system, &b.command)));
    let depth = system.bound();
    let process_config = ProcessExecutionConfig {
        slots_per_entity: slots,
        max_boundaries: depth,
        // Each admission is a boundary: these never cut within `depth`.
        max_live_roots: depth.max(1),
        max_call_depth: depth.max(1),
    };
    let mut properties = obligation.safety().step_properties().to_vec();
    let mut assumptions =
        build_assumptions_for_system_scope(ir, system.system_names(), &block.assumption_set, &[]);
    let mut root_names: Vec<String> = roots
        .iter()
        .map(|root| format!("{}::{}", root.system, root.command))
        .collect();
    root_names.dedup();
    assumptions.push(TrustedAssumption::ProcessScope {
        transition_depth: depth,
        live_roots: process_config.max_live_roots,
        call_depth: process_config.max_call_depth,
        entity_slots: slots,
        roots: root_names,
        root_arguments: ROOT_ARGUMENTS.to_owned(),
    });
    let deadlock = !system.assumptions().stutter();
    let replay_roots = roots.clone();
    let scope = describe_scope(depth, slots, &roots, deadlock);
    let fairness = match process_fairness(ir, &block.assumption_set) {
        Ok(fairness) => fairness,
        Err(reason) => return unsupported(reason),
    };
    // A helper's `requires` is an obligation of every reached call site in
    // the claim, checked before the claim itself: expanding the helper body
    // alone would evaluate it outside its domain.
    // On the liveness route a response helper is checked where its monitor
    // evaluates the response, not in every state.
    let monitored = block.returns.is_empty() && obligation.has_liveness();
    let collected = if monitored {
        super::obligations::state_call_obligations(&block.asserts, defs)
    } else {
        super::obligations::property_call_obligations(&block.asserts, defs)
    };
    let call_obligations = match collected {
        Ok(obligations) => obligations,
        Err(reason) => return unsupported(reason),
    };
    if let Some(result) = check_call_obligations(
        ir,
        defs,
        block,
        &call_obligations,
        &ClaimScope {
            roots: &roots,
            config: &process_config,
            text: &scope,
            assumptions: &assumptions,
        },
    ) {
        return result;
    }
    // The shared normalizer deliberately retains calls in conditional arms.
    // Finish executable expansion only after collecting their guarded domains.
    if !monitored {
        for expr in &mut properties {
            if let Err(reason) = super::super::expand_entity_state_expr(expr, defs) {
                return unsupported(reason);
            }
        }
    }
    let started = std::time::Instant::now();
    // `assert returns X;`: every admitted invocation of `X` eventually
    // reaches its own completion. The block holds only that claim.
    let returns = block
        .returns
        .first()
        .map(|target| (target.system.clone(), target.command.clone()));
    if returns.is_some() || obligation.has_liveness() {
        let claim = match &returns {
            Some((system, command)) => {
                format!("keeps an admitted invocation of {system}::{command} from completing")
            }
            None => "avoids the response".to_owned(),
        };
        let mut monitors = Vec::new();
        // A return claim stands alone in its block, so its only state
        // properties are the implicit invariants.
        let mut safety = if returns.is_some() {
            properties.clone()
        } else {
            Vec::new()
        };
        if returns.is_none() {
            let Some(liveness) = obligation.liveness() else {
                return unsupported(
                    "this temporal assertion shape is not supported on the process route".into(),
                );
            };
            let true_lit = IRExpr::Lit {
                ty: IRType::Bool,
                value: LitVal::Bool { value: true },
                span: None,
            };
            for recipe in liveness.recipes() {
                if recipe.is_quantified() || recipe.is_persistence() {
                    return unsupported(
                    "quantified and persistence (`eventually always`) liveness patterns are not yet supported on the process route".into(),
                );
                }
                let obligations = match obligation.verify().compiled_asserts()
                    [recipe.assert_index()]
                .response_domains()
                {
                    Ok(obligations) => obligations.to_vec(),
                    Err(reason) => return unsupported(reason.to_owned()),
                };
                monitors.push(LivenessMonitor {
                    trigger: recipe.trigger(&true_lit).clone(),
                    response: recipe.response().clone(),
                    oneshot: recipe.is_oneshot(),
                    obligations,
                });
            }
            // The block's step properties include the liveness formulas; only
            // its safety obligations are state properties here.
            // As on the explicit atomic route: an invariant `always P` checks P
            // at every configuration; other temporal forms reach the evaluator
            // and are rejected there.
            safety.extend(liveness.safety_obligations().iter().map(|expr| match expr {
                IRExpr::Always { body, .. } => body.as_ref().clone(),
                other => other.clone(),
            }));
        }
        for expr in safety
            .iter_mut()
            .chain(monitors.iter_mut().flat_map(|monitor| {
                [&mut monitor.trigger, &mut monitor.response]
                    .into_iter()
                    .chain(monitor.obligations.iter_mut().map(|(_, expr)| expr))
            }))
        {
            if let Err(reason) = super::super::expand_entity_state_expr(expr, defs) {
                return unsupported(reason);
            }
        }
        let outcome = check_process_liveness(
            ir,
            &ProcessLivenessScope {
                roots,
                config: process_config.clone(),
                max_alternatives: MAX_ALTERNATIVES,
                properties: &safety,
                monitors: &monitors,
                fairness: &fairness,
                stutter: !deadlock,
                returns,
            },
        );
        let execution = |error: ProcessExecutionError| match error.kind {
            ProcessErrorKind::Input => VerificationResult::VerificationError {
                name: name.to_owned(),
                category: VerificationErrorCategory::InvalidInput,
                phase: VerificationPhase::Verification,
                backend: ENGINE.to_owned(),
                reason: error.message,
                completed_results: vec![],
                span: block.span,
                file: block.file.clone(),
            },
            _ => unsupported(error.message),
        };
        return match outcome {
            Err(error) => execution(error),
            Ok(ProcessLivenessOutcome::SafetyViolated { schedule, trace }) => violated_result(
                ir,
                block,
                &schedule,
                &trace,
                &process_config,
                &safety,
                assumptions,
            ),
            Ok(ProcessLivenessOutcome::Deadlocked {
                schedule,
                trace,
                blocked,
            }) => deadlock_result(
                ir,
                block,
                &schedule,
                &trace,
                blocked,
                &process_config,
                &replay_roots,
                assumptions,
            ),
            Ok(ProcessLivenessOutcome::Violated {
                schedule,
                trace,
                loop_start,
                fairness,
                watched,
            }) => {
                let pending_invocation = watched.and_then(|id| {
                    trace.invocations.get(id).map(|record| crate::verify::PendingInvocation {
                        invocation: id,
                        system: record.system.clone(),
                        command: record.command.clone(),
                    })
                });
                let (evidence, evidence_extraction_error) =
                    match evidence_of(ir, &schedule, &trace, WitnessKind::Liveness { loop_start }) {
                        Ok(evidence) => (Some(evidence), None),
                        Err(error) => (None, Some(error)),
                    };
                VerificationResult::LivenessViolation {
                    name: name.to_owned(),
                    evidence,
                    evidence_extraction_error,
                    loop_start,
                    fairness_analysis: fairness
                        .into_iter()
                        .map(|cycle| crate::verify::FairnessEventAnalysis {
                            system: cycle.fairness.system,
                            event: format!(
                                "{} ({})",
                                cycle.fairness.command,
                                cycle.fairness.target.noun()
                            ),
                            kind: if cycle.fairness.strong {
                                crate::verify::FairnessKind::Strong
                            } else {
                                crate::verify::FairnessKind::Weak
                            },
                            status: if cycle.taken {
                                crate::verify::FairnessStatus::EnabledAndFired
                            } else if cycle.enabled {
                                crate::verify::FairnessStatus::EnabledButStarved
                            } else {
                                crate::verify::FairnessStatus::NeverEnabled
                            },
                        })
                        .collect(),
                    pending_invocation,
                    assumptions,
                    span: block.span,
                    file: block.file.clone(),
                }
            }
            Ok(ProcessLivenessOutcome::OutsideDomain {
                schedule,
                trace,
                monitor,
                obligation,
            }) => {
                let Some((helper, expr)) = monitors
                    .get(monitor)
                    .and_then(|m| m.obligations.get(obligation))
                else {
                    return internal(name, block, "the liveness search named a missing call-site obligation".into());
                };
                match replay_with_properties(ir, &schedule, &process_config, std::slice::from_ref(expr)) {
                    Ok((actual, false)) if same_process_trace(&trace, &actual).is_ok() => {
                        VerificationResult::Unprovable {
                            assumptions,
                            name: name.to_owned(),
                            hint: format!(
                                "precondition of '{helper}' does not hold at a call site in the property: the response that calls it is evaluated after {} process boundaries, replayed through the process interpreter (both solver selections use it) ({scope}); the claim is not evaluated outside the helper's domain",
                                schedule.len()
                            ),
                            span: block.span,
                            file: block.file.clone(),
                        }
                    }
                    _ => internal(
                        name,
                        block,
                        format!("the call-site obligation of '{helper}' reported by the liveness search does not replay"),
                    ),
                }
            }
            Ok(ProcessLivenessOutcome::Fault { schedule, error }) => VerificationResult::Unprovable {
                assumptions,
                name: name.to_owned(),
                hint: format!(
                    "{} after {} process boundaries ({scope}); the contract is violated on a legal schedule and the schedule is not discarded",
                    error.message,
                    schedule.len()
                ),
                span: block.span,
                file: block.file.clone(),
            },
            Ok(ProcessLivenessOutcome::Incomplete { configurations }) => {
                VerificationResult::Unprovable {
                assumptions,
                    name: name.to_owned(),
                    hint: format!(
                        "a decision has more than {MAX_ALTERNATIVES} alternatives; the liveness search makes no claim ({configurations} configurations, {scope})"
                    ),
                    span: block.span,
                    file: block.file.clone(),
                }
            }
            Ok(ProcessLivenessOutcome::Exhausted { configurations }) if !config.bounded_only => {
                VerificationResult::Proved {
                    name: name.to_owned(),
                    method: format!(
                        "process liveness exhaustive search: no fair cycle {claim} among {configurations} configurations, {scope}"
                    ),
                    time_ms: started.elapsed().as_millis() as u64,
                    assumptions,
                    span: block.span,
                    file: block.file.clone(),
                }
                .with_finite_entity_scope(system.slots_per_entity())
            }
            Ok(ProcessLivenessOutcome::Exhausted { configurations }) => {
                VerificationResult::Checked {
                    name: name.to_owned(),
                    depth,
                    method: Some(format!(
                        "process liveness search: no fair cycle {claim} among {configurations} configurations (closed), {scope}"
                    )),
                    time_ms: started.elapsed().as_millis() as u64,
                    assumptions,
                    backend_diagnostics: vec![],
                    span: block.span,
                    file: block.file.clone(),
                }
            }
            Ok(ProcessLivenessOutcome::Checked {
                configurations,
                unexpanded,
                scope_limits,
            }) => VerificationResult::Checked {
                name: name.to_owned(),
                depth,
                method: Some(format!(
                    "process liveness bounded search: no fair cycle {claim} among {configurations} configurations; {unexpanded} configurations at the depth or cut by a scope are excluded from cycles, so this is no proof; {scope}{}",
                    describe_limits(&scope_limits)
                )),
                time_ms: started.elapsed().as_millis() as u64,
                assumptions,
                backend_diagnostics: vec![],
                span: block.span,
                file: block.file.clone(),
            },
        };
    }
    let outcome = check_process_safety(
        ir,
        &ProcessSafetyScope {
            roots,
            config: process_config.clone(),
            max_alternatives: MAX_ALTERNATIVES,
            properties: &properties,
            deadlock,
        },
    );
    match outcome {
        Err(error) => match error.kind {
            ProcessErrorKind::Input => VerificationResult::VerificationError {
                name: name.to_owned(),
                category: VerificationErrorCategory::InvalidInput,
                phase: VerificationPhase::Verification,
                backend: ENGINE.to_owned(),
                reason: error.message,
                completed_results: vec![],
                span: block.span,
                file: block.file.clone(),
            },
            _ => unsupported(error.message),
        },
        Ok(ProcessSafetyOutcome::Violated { schedule, trace }) => violated_result(
            ir,
            block,
            &schedule,
            &trace,
            &process_config,
            &properties,
            assumptions,
        ),
        Ok(ProcessSafetyOutcome::Deadlocked {
            schedule,
            trace,
            blocked,
        }) => deadlock_result(
            ir,
            block,
            &schedule,
            &trace,
            blocked,
            &process_config,
            &replay_roots,
            assumptions,
        ),
        Ok(ProcessSafetyOutcome::Fault { schedule, error }) => VerificationResult::Unprovable {
            assumptions,
            name: name.to_owned(),
            hint: format!(
                "{} after {} process boundaries ({scope}); the contract is violated on a legal schedule and the schedule is not discarded",
                error.message,
                schedule.len()
            ),
            span: block.span,
            file: block.file.clone(),
        },
        Ok(ProcessSafetyOutcome::Incomplete {
            configurations,
            unexplored,
            scope_limits,
        }) => VerificationResult::Unprovable {
            assumptions,
            name: name.to_owned(),
            hint: format!(
                "a decision reached after {} boundaries has more than {MAX_ALTERNATIVES} alternatives; the process search makes no claim ({configurations} configurations, {scope}{})",
                unexplored.len().saturating_sub(1),
                describe_limits(&scope_limits)
            ),
            span: block.span,
            file: block.file.clone(),
        },
        Ok(ProcessSafetyOutcome::Exhausted {
            configurations,
            scope_limits,
        }) if scope_limits.is_empty() && !config.bounded_only => VerificationResult::Proved {
            name: name.to_owned(),
            method: format!(
                "process interleaving exhaustive search: {configurations} configurations, {scope}"
            ),
            time_ms: started.elapsed().as_millis() as u64,
            assumptions,
            span: block.span,
            file: block.file.clone(),
        }
        .with_finite_entity_scope(system.slots_per_entity()),
        Ok(
            ProcessSafetyOutcome::Exhausted {
                configurations,
                scope_limits,
            }
            | ProcessSafetyOutcome::Checked {
                configurations,
                scope_limits,
            },
        ) => VerificationResult::Checked {
            name: name.to_owned(),
            depth,
            method: Some(format!(
                "process interleaving bounded search: {configurations} configurations, {scope}{}",
                describe_limits(&scope_limits)
            )),
            time_ms: started.elapsed().as_millis() as u64,
            assumptions,
            backend_diagnostics: vec![],
            span: block.span,
            file: block.file.clone(),
        },
    }
}

fn internal(name: &str, block: &IRVerify, reason: String) -> VerificationResult {
    VerificationResult::VerificationError {
        name: name.to_owned(),
        category: VerificationErrorCategory::Internal,
        phase: VerificationPhase::Verification,
        backend: ENGINE.to_owned(),
        reason,
        completed_results: vec![],
        span: block.span,
        file: block.file.clone(),
    }
}

/// A state-property violation, reported only after its schedule replays
/// through the executor to the same trace with the property false.
/// Search the claim's scope for a reachable state where a helper's call-site
/// obligation fails. `None` when every obligation holds wherever the search
/// reached (the claim is then checked as usual); otherwise the result naming
/// the helper, after independently replaying the schedule.
/// The scope a verify block is checked in, as its results state it.
struct ClaimScope<'a> {
    roots: &'a [ProcessRoot],
    config: &'a ProcessExecutionConfig,
    text: &'a str,
    assumptions: &'a [TrustedAssumption],
}

fn check_call_obligations(
    ir: &IRProgram,
    defs: &defenv::DefEnv,
    block: &IRVerify,
    obligations: &[super::obligations::CallObligation],
    claim: &ClaimScope<'_>,
) -> Option<VerificationResult> {
    let ClaimScope {
        roots,
        config: process_config,
        text: scope,
        assumptions,
    } = *claim;
    if obligations.is_empty() {
        return None;
    }
    let name = block.name.as_str();
    let mut expanded: Vec<IRExpr> = obligations
        .iter()
        .map(|obligation| crate::verify::expand_through_defs(&obligation.expr, defs))
        .collect();
    for expr in &mut expanded {
        if let Err(reason) = super::super::expand_entity_state_expr(expr, defs) {
            return Some(capability(name, reason, block.span, block.file.clone()));
        }
    }
    let outcome = check_process_safety(
        ir,
        &ProcessSafetyScope {
            roots: roots.to_vec(),
            config: process_config.clone(),
            max_alternatives: MAX_ALTERNATIVES,
            properties: &expanded,
            deadlock: false,
        },
    );
    let (schedule, trace) = match outcome {
        Ok(ProcessSafetyOutcome::Violated { schedule, trace }) => (schedule, trace),
        // An obligation the interpreter cannot evaluate cannot be certified.
        Err(error) if error.kind != ProcessErrorKind::Input => {
            return Some(capability(
                name,
                format!(
                    "a helper call-site obligation could not be evaluated: {}",
                    error.message
                ),
                block.span,
                block.file.clone(),
            ))
        }
        // Faults, deadlocks, input errors and incomplete searches are
        // reported by the claim's own search over the same scope.
        _ => return None,
    };
    // Name the failing obligation by replaying the schedule against each.
    for (obligation, expr) in obligations.iter().zip(&expanded) {
        match replay_with_properties(ir, &schedule, process_config, std::slice::from_ref(expr)) {
            Ok((actual, false)) if same_process_trace(&trace, &actual).is_ok() => {
                return Some(VerificationResult::Unprovable {
                    assumptions: assumptions.to_vec(),
                    name: name.to_owned(),
                    hint: format!(
                        "precondition of '{}' does not hold at a call site in the property: reached after {} process boundaries and replayed through the process interpreter (both solver selections use it) ({scope}); the claim is not evaluated outside the helper's domain",
                        obligation.helper,
                        schedule.len()
                    ),
                    span: block.span,
                    file: block.file.clone(),
                });
            }
            _ => {}
        }
    }
    Some(VerificationResult::VerificationError {
        name: name.to_owned(),
        category: VerificationErrorCategory::Internal,
        phase: VerificationPhase::Verification,
        backend: ENGINE.to_owned(),
        reason: "a helper call-site violation did not replay".into(),
        completed_results: vec![],
        span: block.span,
        file: block.file.clone(),
    })
}

fn violated_result(
    ir: &IRProgram,
    block: &IRVerify,
    schedule: &[ProcessScheduleStep],
    trace: &ProcessTrace,
    process_config: &ProcessExecutionConfig,
    properties: &[IRExpr],
    assumptions: Vec<TrustedAssumption>,
) -> VerificationResult {
    let name = block.name.as_str();

    let replay = match replay_with_properties(ir, schedule, process_config, properties) {
        Ok((actual, holds)) => match same_process_trace(trace, &actual) {
            Ok(()) => CounterexampleReplayReport {
                checked: true,
                steps: schedule.len(),
                property_violated: !holds,
                engine: ENGINE.to_owned(),
                error: None,
            },
            Err(error) => CounterexampleReplayReport {
                checked: false,
                steps: schedule.len(),
                property_violated: false,
                engine: ENGINE.to_owned(),
                error: Some(error),
            },
        },
        Err(error) => CounterexampleReplayReport {
            checked: false,
            steps: schedule.len(),
            property_violated: false,
            engine: ENGINE.to_owned(),
            error: Some(error.message),
        },
    };
    if !replay.checked || !replay.property_violated {
        return VerificationResult::VerificationError {
            name: name.to_owned(),
            category: VerificationErrorCategory::Internal,
            phase: VerificationPhase::Verification,
            backend: ENGINE.to_owned(),
            reason: format!(
                "a process counterexample did not replay: {}",
                replay
                    .error
                    .unwrap_or_else(|| "property holds on replay".into())
            ),
            completed_results: vec![],
            span: block.span,
            file: block.file.clone(),
        };
    }
    let (evidence, evidence_extraction_error) = match evidence(ir, schedule, trace) {
        Ok(evidence) => (Some(evidence), None),
        Err(error) => (None, Some(error)),
    };
    VerificationResult::Counterexample {
        name: name.to_owned(),
        evidence,
        replay: Some(replay),
        evidence_extraction_error,
        assumptions,
        span: block.span,
        file: block.file.clone(),
    }
}

/// A no-stutter deadlock, reported only after its schedule replays to a
/// configuration with the same blocked sites.
#[allow(clippy::too_many_arguments)]
fn deadlock_result(
    ir: &IRProgram,
    block: &IRVerify,
    schedule: &[ProcessScheduleStep],
    trace: &ProcessTrace,
    blocked: Vec<BlockedSite>,
    process_config: &ProcessExecutionConfig,
    roots: &[ProcessRoot],
    assumptions: Vec<TrustedAssumption>,
) -> VerificationResult {
    let name = block.name.as_str();

    let replayed = replay_deadlock(ir, schedule, process_config, roots)
        .map_err(|error| error.message)
        .and_then(|(actual, sites)| {
            same_process_trace(trace, &actual)?;
            if sites == blocked {
                Ok(())
            } else {
                Err("the replayed configuration is blocked differently".into())
            }
        });
    if let Err(error) = replayed {
        return VerificationResult::VerificationError {
            name: name.to_owned(),
            category: VerificationErrorCategory::Internal,
            phase: VerificationPhase::Verification,
            backend: ENGINE.to_owned(),
            reason: format!("a process deadlock did not replay: {error}"),
            completed_results: vec![],
            span: block.span,
            file: block.file.clone(),
        };
    }
    let (evidence, evidence_extraction_error) =
        match evidence_of(ir, schedule, trace, WitnessKind::Deadlock) {
            Ok(evidence) => (Some(evidence), None),
            Err(error) => (None, Some(error)),
        };
    let reasons: Vec<String> = blocked.iter().map(|site| site.reason.clone()).collect();
    VerificationResult::Deadlock {
                name: name.to_owned(),
                evidence,
                evidence_extraction_error,
                step: schedule.len(),
                reason: format!(
                    "no operation can move after {} process boundaries without stuttering: {} (replayed through the process interpreter)",
                    schedule.len(),
                    reasons.join("; ")
                ),
                event_diagnostics: blocked
                    .into_iter()
                    .map(|site| DeadlockEventDiag {
                        system: site.system,
                        event: site.command,
                        reason: site.reason,
                    })
                    .collect(),
                assumptions,
                span: block.span,
                file: block.file.clone(),
            }
}

/// Predecessor sets of a scene's events from its ordering: `a -> b` admits
/// every event of `b` only after every event of `a` has completed; `a || b`
/// leaves them free to interleave. Same-step `&` and the unordered and
/// exclusive choices are not defined for processes here.
fn scene_order(scene: &IRScene) -> Result<Vec<Vec<usize>>, String> {
    fn events_of(
        expr: &IRExpr,
        vars: &BTreeMap<&str, usize>,
        after: &mut Vec<Vec<usize>>,
    ) -> Result<Vec<usize>, String> {
        match expr {
            IRExpr::Var { name, .. } => vars
                .get(name.as_str())
                .map(|index| vec![*index])
                .ok_or_else(|| format!("scene ordering names `{name}`, which is not an event")),
            IRExpr::BinOp {
                op, left, right, ..
            } if op == "OpSeq" || op == "OpConc" => {
                let first = events_of(left, vars, after)?;
                let second = events_of(right, vars, after)?;
                if op == "OpSeq" {
                    for event in &second {
                        after[*event].extend(first.iter().copied());
                    }
                }
                Ok(first.into_iter().chain(second).collect())
            }
            IRExpr::BinOp { op, .. } => Err(format!(
                "scene ordering `{op}` is not yet supported on the process route (only `->` and `||`)"
            )),
            _ => Err("scene ordering other than `->` and `||` over events is not yet supported on the process route".into()),
        }
    }
    let vars: BTreeMap<&str, usize> = scene
        .events
        .iter()
        .enumerate()
        .map(|(index, event)| (event.var.as_str(), index))
        .collect();
    let mut after = vec![Vec::new(); scene.events.len()];
    match scene.ordering.as_slice() {
        [] => {}
        [ordering] => {
            let mut mentioned = events_of(ordering, &vars, &mut after)?;
            mentioned.sort_unstable();
            if mentioned != (0..scene.events.len()).collect::<Vec<_>>() {
                return Err(
                    "a process scene ordering must mention every event exactly once".into(),
                );
            }
        }
        _ => {
            return Err(
                "several scene ordering constraints are not yet supported on the process route"
                    .into(),
            )
        }
    }
    Ok(after)
}

/// `alias.field` of a scene system alias denotes that system's field.
fn resolve_scene_aliases(expr: &IRExpr, aliases: &BTreeMap<String, String>) -> IRExpr {
    let mut expr = expr.clone();
    rewrite_alias_fields(&mut expr, aliases);
    expr
}

fn rewrite_alias_fields(expr: &mut IRExpr, aliases: &BTreeMap<String, String>) {
    if let IRExpr::Field {
        expr: target,
        field,
        ty,
        span,
    } = expr
    {
        if let IRExpr::Var { name, .. } = target.as_ref() {
            if let Some(system) = aliases.get(name) {
                *expr = IRExpr::Var {
                    name: qualified_system_field_name(system, field),
                    ty: ty.clone(),
                    span: *span,
                };
                return;
            }
        }
    }
    match expr {
        IRExpr::BinOp { left, right, .. } => {
            rewrite_alias_fields(left, aliases);
            rewrite_alias_fields(right, aliases);
        }
        IRExpr::Saw { args, .. } => {
            for arg in args.iter_mut().flatten() {
                rewrite_alias_fields(arg, aliases);
            }
        }
        IRExpr::UnOp { operand, .. } => rewrite_alias_fields(operand, aliases),
        IRExpr::Field { expr, .. }
        | IRExpr::Always { body: expr, .. }
        | IRExpr::Eventually { body: expr, .. } => rewrite_alias_fields(expr, aliases),
        _ => {}
    }
}

/// A constant scene argument: an integer or Boolean literal, or Boolean
/// negation / integer negation applied to one. Anything else, including a
/// state read or an overflowing negation, is not a constant.
fn literal_argument(expr: &IRExpr) -> Option<op::WitnessValue> {
    match expr {
        IRExpr::Lit {
            value: LitVal::Int { value },
            ..
        } => Some(op::WitnessValue::Int(*value)),
        IRExpr::Lit {
            value: LitVal::Bool { value },
            ..
        } => Some(op::WitnessValue::Bool(*value)),
        IRExpr::UnOp { op, operand, .. } => {
            match (
                IRUnOp::try_from(op.as_str()).ok()?,
                literal_argument(operand)?,
            ) {
                (IRUnOp::OpNot, op::WitnessValue::Bool(value)) => {
                    Some(op::WitnessValue::Bool(!value))
                }
                (IRUnOp::OpNeg, op::WitnessValue::Int(value)) => {
                    value.checked_neg().map(op::WitnessValue::Int)
                }
                _ => None,
            }
        }
        _ => None,
    }
}

pub(super) fn scene_config(scene: &IRScene) -> ProcessExecutionConfig {
    ProcessExecutionConfig {
        slots_per_entity: 1,
        max_boundaries: SCENE_BOUNDARIES,
        max_live_roots: scene.events.len(),
        max_call_depth: SCENE_BOUNDARIES,
    }
}

/// Check one scene of a program with interleavable operations. A bare call
/// denotes its completion: the run replays the invocation's admission, every
/// intervening boundary and its completion before the final assertions.
pub(crate) fn check_scene(ir: &IRProgram, scene: &IRScene) -> VerificationResult {
    let name = scene.name.as_str();
    let unsupported = |reason: String| VerificationResult::SceneUnknown {
        name: name.to_owned(),
        category: VerificationErrorCategory::Unsupported,
        phase: VerificationPhase::Verification,
        backend: ENGINE.to_owned(),
        reason: format!(
            "{reason} (programs with interleavable process bodies are checked by the process route)"
        ),
        span: scene.span,
        file: scene.file.clone(),
    };
    if crate::verify::scene::calls_workflow(ir, scene) {
        return unsupported("program proc completion is unavailable on the process route".into());
    }
    let layout = match ProcessInstances::for_scene(scene) {
        Ok(layout) => layout,
        Err(reason) => return unsupported(reason),
    };
    let stores = match SceneStores::new(ir, scene) {
        Ok(stores) => stores,
        Err(reason) => return unsupported(reason),
    };
    let scene_ir = match crate::verify::scene::process_scene_ir(ir, scene) {
        Ok(scoped) => scoped,
        Err(result) => return *result,
    };
    let scoped_ir = match layout.execution_ir(&scene_ir) {
        Ok(ir) => ir,
        Err(reason) => return unsupported(reason),
    };
    let ir = scoped_ir.as_ref();
    if scene.events.is_empty() {
        return unsupported("a scene without events is not checked on the process route".into());
    }
    let mut events = Vec::with_capacity(scene.events.len());
    for event in &scene.events {
        if !matches!(
            &event.cardinality,
            crate::ir::types::Cardinality::Named(named) if named == "one"
        ) {
            return unsupported(
                "scene event cardinalities other than `one` are not yet supported on the process route".into(),
            );
        }
        let Some(args) = event
            .args
            .iter()
            .map(|expr| stores.argument(expr).or_else(|| literal_argument(expr)))
            .collect::<Option<Vec<_>>>()
        else {
            return unsupported(
                "process scene arguments must be bound entity references or integer and Boolean constants (literals and their negations)".into(),
            );
        };
        let system = match layout.owner(&event.system, event.instance.as_deref()) {
            Ok(owner) => owner,
            Err(reason) => return unsupported(reason),
        };
        events.push(ProcessRoot {
            system,
            command: event.event.clone(),
            args,
        });
    }
    let after = match scene_order(scene) {
        Ok(after) => after,
        Err(reason) => return unsupported(reason),
    };
    let mut aliases = scene.system_aliases.clone();
    for (alias, ty) in &mut aliases {
        *ty = match layout.owner(ty, Some(alias)) {
            Ok(owner) => owner,
            Err(reason) => return unsupported(reason),
        };
    }
    let assertions: Vec<IRExpr> = scene
        .assertions
        .iter()
        .map(|assertion| resolve_scene_aliases(assertion, &aliases))
        .collect();
    let config = scene_config(scene);
    let label = |index: usize| {
        let event = &events[index];
        if events.len() == 1 {
            format!("{}::{}", event.system, event.command)
        } else {
            format!(
                "{}::{} (event `{}`)",
                event.system, event.command, scene.events[index].var
            )
        }
    };
    let all = (0..events.len()).map(label).collect::<Vec<_>>().join(", ");
    let model = match stores.model(ir, config.slots_per_entity) {
        Ok(initial) => initial,
        Err(reason) => return unsupported(reason),
    };
    match find_scene_run(model, &events, &after, &config, MAX_ALTERNATIVES, &assertions) {
        Err(error) => unsupported(error.message),
        Ok(SceneSearch::Witness { schedule, trace }) => {
            let replayed = stores.model(ir, config.slots_per_entity)
                .and_then(|(model, state)| replay_from(model, state, &schedule, &config, &assertions).map_err(|e| e.message))
                .and_then(|(actual, holds)| {
                    same_process_trace(&trace, &actual)?;
                    if holds {
                        Ok(())
                    } else {
                        Err("scene assertions fail on replay".into())
                    }
                });
            if let Err(error) = replayed {
                return VerificationResult::SceneUnknown {
                    name: name.to_owned(),
                    category: VerificationErrorCategory::Internal,
                    phase: VerificationPhase::Verification,
                    backend: ENGINE.to_owned(),
                    reason: format!("a process scene witness did not replay: {error}"),
                    span: scene.span,
                    file: scene.file.clone(),
                };
            }
            match evidence(ir, &schedule, &trace) {
                Ok(evidence) => VerificationResult::ScenePass {
                    name: name.to_owned(),
                    time_ms: 0,
                    evidence: Some(evidence),
                    span: scene.span,
                    file: scene.file.clone(),
                },
                Err(error) => unsupported(format!("scene witness evidence failed: {error}")),
            }
        }
        Ok(SceneSearch::Fault { schedule, error }) => VerificationResult::SceneUnknown {
            name: name.to_owned(),
            category: VerificationErrorCategory::ContractViolation,
            phase: VerificationPhase::Verification,
            backend: ENGINE.to_owned(),
            reason: format!(
                "{} after {} boundaries: a contract fault (an invalid call or a broken `ensures`), not a disabled call; no legal run witnesses the scene",
                error.message,
                schedule.len()
            ),
            span: scene.span,
            file: scene.file.clone(),
        },
        Ok(SceneSearch::Incomplete { reason }) => unsupported(reason),
        Ok(SceneSearch::Unwitnessed {
            completed,
            never_admitted,
            blocked,
        }) => VerificationResult::SceneFail {
            name: name.to_owned(),
            reason: if let (0, Some(first)) = (completed, never_admitted.first()) {
                format!(
                    "{} is never admitted: its `when` guard (or a guard its atomic body depends on) is false whenever its predecessors allow it to start",
                    label(*first)
                )
            } else if let (0, Some(blocked)) = (completed, &blocked) {
                format!(
                    "{all}: an admitted invocation blocks before completing ({blocked}); a disabled call waits and the invocation never completes"
                )
            } else if completed == 0 {
                format!("{all}: the admitted invocations never all complete")
            } else {
                format!("none of the {completed} complete runs of {all} satisfies the scene assertions")
            },
            span: scene.span,
            file: scene.file.clone(),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn process_root_order_is_independent_of_ir_container_order() {
        let mut ir = super::super::tests::lower(include_str!(
            "../../../../../abide/tests/fixtures/payments-blocked.ab"
        ));
        ir.systems.sort_by(|a, b| b.name.cmp(&a.name));
        let ctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let row = check_verify_block(&ir, &ctx, &defs, &ir.verifies[0], &VerifyConfig::default());
        let VerificationResult::LivenessViolation { assumptions, .. } = row else {
            panic!("{row:?}")
        };
        let roots = assumptions
            .iter()
            .find_map(|a| {
                if let TrustedAssumption::ProcessScope { roots, .. } = a {
                    Some(roots)
                } else {
                    None
                }
            })
            .unwrap();
        assert_eq!(roots, &["Bank::confirm", "Payments::processNext"]);
    }

    #[test]
    fn process_verifier_evaluates_conditional_calls_after_domain_checks() {
        let ir = super::super::tests::lower(
            "fn positive(k:int):int requires k>0 { 1 }
            system Job { n:int=1; command step() { n' = 0; } }
            verify v [depth: 4] { assume { let j = Job {}; stutter; }
                assert always (if n > 0 { positive(n) == 1 } else { true }); }",
        );
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let config = VerifyConfig {
            bounded_only: true,
            ..VerifyConfig::default()
        };
        let outcome = check_verify_block(&ir, &vctx, &defs, &ir.verifies[0], &config);
        assert!(
            matches!(outcome, VerificationResult::Checked { .. }),
            "{outcome:?}"
        );
    }

    #[test]
    fn process_scene_preserves_reachable_callee_fault_beside_an_unrelated_system() {
        let ir = super::super::tests::lower(include_str!(
            "../../../../../abide/tests/fixtures/scene-scope-calls.ab"
        ));
        let scene = ir.scenes.iter().find(|s| s.name == "refused").unwrap();
        let result = check_scene(&ir, scene);
        assert!(
            matches!(&result, VerificationResult::SceneUnknown { reason, .. }
            if reason.contains("precondition failed: Callee::allowed")),
            "{result:?}"
        );
    }

    #[test]
    fn entity_evidence_parameters_follow_reference_then_value_order() {
        let ir = super::super::tests::lower("entity Worker { n: int = 0; } entity Account { n: int = 0; action charge[agent: Worker](amount: int) = { n' = n + amount; } }");
        assert_eq!(
            param_names(&ir, "$entity::Account", "charge").unwrap(),
            ["agent", "amount"]
        );
    }

    #[test]
    fn singleton_observation_resolves_current_fields_against_its_receiver() {
        let ir = super::super::tests::lower(
            "system Pay { flag: bool = true; command pay(retry: bool) = {} }
            verify single [depth: 2] { assume { let east = Pay {}; }
            assert always not (saw east.pay(east.flag)); }",
        );
        let result = check_verify_block(
            &ir,
            &VerifyContext::try_from_ir(&ir).unwrap(),
            &defenv::DefEnv::from_ir(&ir),
            &ir.verifies[0],
            &VerifyConfig::default(),
        );
        assert!(
            matches!(result, VerificationResult::Counterexample { .. }),
            "{result:?}"
        );
    }

    fn lit(value: LitVal) -> IRExpr {
        IRExpr::Lit {
            ty: IRType::Bool,
            value,
            span: None,
        }
    }

    fn unop(op: IRUnOp, operand: IRExpr) -> IRExpr {
        IRExpr::UnOp {
            op: op.as_str().to_owned(),
            operand: Box::new(operand),
            ty: IRType::Bool,
            span: None,
        }
    }

    #[test]
    fn constant_unary_arguments_fold_to_their_value() {
        let t = || lit(LitVal::Bool { value: true });
        let f = || lit(LitVal::Bool { value: false });
        let int = |value| lit(LitVal::Int { value });
        let value = |e: &IRExpr| literal_argument(e);
        assert_eq!(
            value(&unop(IRUnOp::OpNot, f())),
            Some(op::WitnessValue::Bool(true))
        );
        assert_eq!(
            value(&unop(IRUnOp::OpNot, t())),
            Some(op::WitnessValue::Bool(false))
        );
        let twice = unop(IRUnOp::OpNot, unop(IRUnOp::OpNot, t()));
        assert_eq!(value(&twice), Some(op::WitnessValue::Bool(true)));
        assert_eq!(
            value(&unop(IRUnOp::OpNeg, int(3))),
            Some(op::WitnessValue::Int(-3))
        );
        // Ill-sorted and overflowing forms are not constants.
        assert_eq!(value(&unop(IRUnOp::OpNot, int(1))), None);
        assert_eq!(value(&unop(IRUnOp::OpNeg, t())), None);
        assert_eq!(value(&unop(IRUnOp::OpNeg, int(i64::MIN))), None);
        // A state read is not a constant.
        let state = IRExpr::Var {
            name: "ready".into(),
            ty: IRType::Bool,
            span: None,
        };
        assert_eq!(value(&unop(IRUnOp::OpNot, state)), None);
    }

    #[test]
    fn the_scope_states_the_effective_stutter_policy() {
        let roots = [ProcessRoot {
            system: "Job".into(),
            command: "run".into(),
            args: vec![],
        }];
        let idle = describe_scope(4, 1, &roots, false);
        assert!(idle.contains("idle steps permitted"), "{idle}");
        assert!(!idle.contains("no idle steps"), "{idle}");
        let strict = describe_scope(4, 1, &roots, true);
        assert!(strict.contains("no idle steps"), "{strict}");
        assert!(!strict.contains("idle steps permitted"), "{strict}");
        assert!(
            strict.contains("transition depth 4") && strict.contains("Job::run"),
            "{strict}"
        );
    }
}

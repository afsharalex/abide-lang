//! Exact supplied-schedule execution; not temporal verification.
//!
//! Frames retain their own locals. Each supplied decision advances exactly one
//! boundary, including admission and void completion. Unsupported execution is
//! an error, never a proof or an implicit atomic replacement.
mod completions;
pub(super) use completions::CompletionHistory;
mod entities;
mod footprint;
mod instances;
mod scene_stores;
pub use instances::ProcessInstances;
use scene_stores::SceneStores;
pub(crate) mod liveness;
pub(crate) mod obligations;
pub(crate) mod verify;
pub use footprint::{FieldRef, Footprint};

use super::*;
use crate::ir::types::IRActionMatchScrutinee;
use abide_core::operation::OperationBodyKind;
use std::collections::BTreeSet;

#[derive(Clone, Debug)]
pub enum ProcessScheduleStep {
    Start {
        system: String,
        command: String,
        args: Vec<op::WitnessValue>,
        alternative: usize,
    },
    /// Resume a root handle; its deepest live child runs synchronously.
    Resume {
        invocation: usize,
        alternative: usize,
    },
    Idle,
}

#[derive(Clone, Debug, PartialEq)]
pub struct ProcessTrace {
    pub states: Vec<op::State>,
    /// Completed root handles; child completions are recorded in invocations.
    pub completed: Vec<usize>,
    pub invocations: Vec<ProcessInvocation>,
    pub events: Vec<ProcessEvent>,
    pub config: ProcessExecutionConfig,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProcessExecutionConfig {
    /// Modeled capacity, distinct from analysis/resource cutoffs.
    pub slots_per_entity: usize,
    pub max_boundaries: usize,
    pub max_live_roots: usize,
    /// Maximum live process frames per root, including suspended parents.
    pub max_call_depth: usize,
}
impl Default for ProcessExecutionConfig {
    fn default() -> Self {
        Self {
            slots_per_entity: 2,
            max_boundaries: 4096,
            max_live_roots: 64,
            max_call_depth: 64,
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct ProcessInvocation {
    pub id: usize,
    pub parent: Option<usize>,
    pub system: String,
    pub command: String,
    pub receiver: Option<op::EntitySlotRef>,
    pub args: Vec<op::WitnessValue>,
    pub entry_state: usize,
    pub completed_at: Option<usize>,
    pub result: Option<op::WitnessValue>,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProcessEventKind {
    Admission,
    Statement,
    Completion,
    Atomic,
    Idle,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProcessEvent {
    pub invocation: Option<usize>,
    pub kind: ProcessEventKind,
    pub boundary: usize,
}

/// Why a requested decision has no successor. The category is decided at the
/// site that detects it, never recovered from diagnostic text.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ProcessErrorKind {
    /// A contract fault on a legal, in-scope decision: a refutation.
    Fault(ContractFault),
    /// The decision is not a transition of the language semantics.
    NoTransition(NoTransition),
    /// An analysis scope blocked an otherwise eligible decision. The scope
    /// is not semantic disabledness and no contract of the blocked
    /// invocation is evaluated.
    ScopeLimit(ProcessScopeLimit),
    /// The request is malformed: unknown operation, argument arity, shape
    /// or base type, or an invalid search scope.
    Input,
    /// Outside this executor's capability; never a proof or a refutation.
    Unsupported,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum NoTransition {
    /// The admission guard (`when`) is false after `requires` held.
    Disabled,
    /// No alternative with this index exists at this boundary.
    AlternativeAbsent,
    /// The resumed root invocation is not live.
    NotLive,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ProcessScopeLimit {
    /// Concurrently live root process invocations.
    LiveRoots,
    /// Live process frames per root, including suspended parents.
    CallDepth,
    /// Boundaries per supplied schedule.
    Boundaries,
}

#[derive(Clone, Debug)]
pub struct ProcessExecutionError {
    pub kind: ProcessErrorKind,
    pub message: String,
    /// Committed prefix, including earlier process writes. No fault successor
    /// or completion is fabricated. Unsupported setup has no prefix.
    pub prefix: Option<Box<ProcessTrace>>,
    pub decision: Option<ProcessScheduleStep>,
}

/// Internal decision failure: a typed kind plus a readable diagnostic.
/// Untyped evaluator errors convert to `Unsupported`; typed contract faults
/// from shared operation semantics keep their fault kind.
#[derive(Clone, Debug)]
struct DecisionError {
    kind: ProcessErrorKind,
    message: String,
}

impl DecisionError {
    fn new(kind: ProcessErrorKind, message: impl Into<String>) -> Self {
        Self {
            kind,
            message: message.into(),
        }
    }
    fn fault(kind: ContractFault, message: impl Into<String>) -> Self {
        Self::new(ProcessErrorKind::Fault(kind), message)
    }
    fn absent(message: impl Into<String>) -> Self {
        Self::new(
            ProcessErrorKind::NoTransition(NoTransition::AlternativeAbsent),
            message,
        )
    }
    fn scope(limit: ProcessScopeLimit, message: impl Into<String>) -> Self {
        Self::new(ProcessErrorKind::ScopeLimit(limit), message)
    }
    fn input(message: impl Into<String>) -> Self {
        Self::new(ProcessErrorKind::Input, message)
    }
    /// Arguments of a nested call are computed by the caller, so a value
    /// outside the callee's declared parameter type is the caller's fault.
    fn nested_argument(self) -> Self {
        match self.kind {
            ProcessErrorKind::Input => Self::fault(ContractFault::ArgumentDomain, self.message),
            _ => self,
        }
    }
    fn into_execution(
        self,
        prefix: Option<Box<ProcessTrace>>,
        decision: Option<ProcessScheduleStep>,
    ) -> ProcessExecutionError {
        ProcessExecutionError {
            kind: self.kind,
            message: self.message,
            prefix,
            decision,
        }
    }
}

impl From<String> for DecisionError {
    fn from(message: String) -> Self {
        Self::new(ProcessErrorKind::Unsupported, message)
    }
}

impl From<&str> for DecisionError {
    fn from(message: &str) -> Self {
        message.to_owned().into()
    }
}

impl From<ExplicitError> for DecisionError {
    fn from(error: ExplicitError) -> Self {
        match error.fault {
            Some(fault) => Self::fault(fault, error.message),
            None => Self::new(ProcessErrorKind::Unsupported, error.message),
        }
    }
}
impl std::ops::Deref for ProcessExecutionError {
    type Target = str;
    fn deref(&self) -> &str {
        &self.message
    }
}
impl std::fmt::Display for ProcessExecutionError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.message)
    }
}
impl std::error::Error for ProcessExecutionError {}

pub fn execute_process_schedule(
    ir: &IRProgram,
    schedule: &[ProcessScheduleStep],
) -> Result<ProcessTrace, ProcessExecutionError> {
    execute_process_schedule_with_config(ir, schedule, &ProcessExecutionConfig::default())
}

pub fn execute_process_schedule_with_config(
    ir: &IRProgram,
    schedule: &[ProcessScheduleStep],
    config: &ProcessExecutionConfig,
) -> Result<ProcessTrace, ProcessExecutionError> {
    let (model, state) = process_model_with_capacity(ir, config.slots_per_entity)
        .map_err(|message| DecisionError::from(message).into_execution(None, None))?;
    Ok(execute_from(&model, state, schedule, config)?.trace)
}

/// Execute supplied boundaries from a scene's own initial bindings and stores.
/// The caller supplies the schedule. Scene search separately checks event
/// order, completion, and the final assertions.
pub fn execute_process_schedule_in_scene(
    ir: &IRProgram,
    scene: &crate::ir::types::IRScene,
    schedule: &[ProcessScheduleStep],
) -> Result<ProcessTrace, ProcessExecutionError> {
    let unsupported = |message| DecisionError::from(message).into_execution(None, None);
    let layout = ProcessInstances::for_scene(scene).map_err(unsupported)?;
    let stores = SceneStores::new(ir, scene).map_err(unsupported)?;
    let ir = layout.execution_ir(ir).map_err(unsupported)?;
    let config = verify::scene_config(scene);
    let (model, state) = stores
        .model(&ir, config.slots_per_entity)
        .map_err(unsupported)?;
    Ok(execute_from(&model, state, schedule, &config)?.trace)
}

fn execute_from(
    model: &ExplicitModel<'_>,
    state: ExplicitState,
    schedule: &[ProcessScheduleStep],
    config: &ProcessExecutionConfig,
) -> Result<Configuration, ProcessExecutionError> {
    let footprints = footprint::infer(model);
    let mut configuration = Configuration::initial(model, state, config);
    for (index, decision) in schedule.iter().enumerate() {
        if let Err(error) = apply_decision(
            model,
            &footprints,
            &mut configuration,
            index,
            decision,
            config,
        ) {
            return Err(
                error.into_execution(Some(Box::new(configuration.trace)), Some(decision.clone()))
            );
        }
    }
    Ok(configuration)
}

/// Shared state, live invocation stacks and the evidence recorded so far.
#[derive(Clone)]
struct Configuration {
    state: ExplicitState,
    stacks: BTreeMap<usize, Vec<Frame>>,
    trace: ProcessTrace,
}

impl Configuration {
    fn initial(
        model: &ExplicitModel<'_>,
        state: ExplicitState,
        config: &ProcessExecutionConfig,
    ) -> Self {
        let trace = ProcessTrace {
            states: vec![model.witness_state(&state)],
            completed: vec![],
            invocations: vec![],
            events: vec![],
            config: config.clone(),
        };
        Self {
            state,
            stacks: BTreeMap::new(),
            trace,
        }
    }

    /// Different root operations have no observable admission order once their
    /// state and live frames agree. Within one operation preserve admission
    /// order, including multiplicity and the position of a watched sibling.
    fn live_stacks(&self) -> Vec<(&usize, &Vec<Frame>)> {
        let mut live: Vec<_> = self
            .stacks
            .iter()
            .filter(|(_, stack)| !stack.is_empty())
            .collect();
        live.sort_by_key(|(_, stack)| stack[0].step);
        live
    }

    /// Identity of the configuration for exploration: shared state and every
    /// live frame, independent of invocation numbering and history.
    fn key(&self) -> String {
        let frames = self
            .live_stacks()
            .into_iter()
            .map(|(_, stack)| stack.iter().map(Frame::key).collect::<Vec<_>>().join(">"))
            .collect::<Vec<_>>();
        format!("{:?}|{}", self.state, frames.join("|"))
    }
}

/// Local progress of one loop instance: at every head visit that enters an
/// iteration the measure is a non-negative integer tuple, lexicographically
/// smaller than at the previous visit. This is local progress only; it
/// supplies no scheduling fairness and does not show the invocation completes.
fn check_loop_measure(
    model: &ExplicitModel<'_>,
    state: &ExplicitState,
    frame: &mut Frame,
    loop_key: &str,
    decreases: &crate::ir::types::IRDecreases,
) -> Result<(), DecisionError> {
    if decreases.star {
        return Err(
            "process loop `decreases *` establishes no progress and is not supported".into(),
        );
    }
    let mut values = Vec::with_capacity(decreases.measures.len());
    for measure in &decreases.measures {
        let value = evaluate(model, state, frame.step, &frame.locals, measure)?;
        let integer = value
            .as_integer()
            .ok_or("process loop measures other than integers are not supported")?;
        if integer < 0.into() {
            return Err(DecisionError::fault(
                ContractFault::LoopMeasure,
                "process loop measure is negative at its loop head",
            ));
        }
        values.push(value);
    }
    if let Some(previous) = frame.measures.get(loop_key) {
        let smaller = values
            .iter()
            .zip(previous)
            .map(|(now, before)| now.as_integer().cmp(&before.as_integer()))
            .find(|ordering| ordering.is_ne())
            == Some(std::cmp::Ordering::Less);
        if !smaller {
            return Err(DecisionError::fault(
                ContractFault::LoopMeasure,
                "process loop measure does not decrease between loop-head visits",
            ));
        }
    }
    frame.measures.insert(loop_key.to_owned(), values);
    Ok(())
}

/// The executing invocation's changes must stay inside its inferred
/// footprint. A violation is an inference fault, never filtered.
fn check_footprint(
    model: &ExplicitModel<'_>,
    footprints: &[Footprint],
    step: usize,
    before: &ExplicitState,
    after: &ExplicitState,
) -> Result<(), DecisionError> {
    match footprint::outside(model, &footprints[step], before, after) {
        None => Ok(()),
        Some(field) => Err(DecisionError::fault(
            ContractFault::Footprint,
            format!(
                "write to {field} lies outside the inferred footprint of {}::{}",
                model.steps[step].system, model.steps[step].step.name
            ),
        )),
    }
}

/// Inferred write footprint of every operation, keyed `System::operation`
/// (entity actions as `$entity::Entity::action`).
pub fn operation_footprints(ir: &IRProgram) -> Result<BTreeMap<String, Footprint>, String> {
    let (model, _) =
        process_model_with_capacity(ir, ProcessExecutionConfig::default().slots_per_entity)?;
    let footprints = footprint::infer(&model);
    Ok(model
        .steps
        .iter()
        .zip(footprints)
        .map(|(step, footprint)| (format!("{}::{}", step.system, step.step.name), footprint))
        .collect())
}

/// Apply one scheduler decision. On error the configuration keeps the
/// committed prefix (no fault successor is fabricated).
fn apply_decision(
    model: &ExplicitModel<'_>,
    footprints: &[Footprint],
    configuration: &mut Configuration,
    index: usize,
    decision: &ProcessScheduleStep,
    config: &ProcessExecutionConfig,
) -> Result<(), DecisionError> {
    let Configuration {
        state,
        stacks,
        trace,
    } = configuration;
    if index >= config.max_boundaries {
        return Err(DecisionError::scope(
            ProcessScopeLimit::Boundaries,
            "process execution boundary limit reached",
        ));
    }
    match decision {
        ProcessScheduleStep::Idle => trace.events.push(ProcessEvent {
            invocation: None,
            kind: ProcessEventKind::Idle,
            boundary: 0,
        }),
        ProcessScheduleStep::Start {
            system,
            command,
            args,
            alternative,
        } => {
            let (step, locals) = root_invocation(model, system, command, args)?;
            let operation = &model.steps[step];
            // Scheduling eligibility precedes every contract: a start the
            // scope cannot admit is never evaluated against `requires`.
            if operation.step.body_kind == OperationBodyKind::Process {
                if *alternative != 0 {
                    return Err(DecisionError::absent(
                        "process admission has no alternative at this boundary",
                    ));
                }
                if stacks.values().filter(|s| !s.is_empty()).count() >= config.max_live_roots {
                    return Err(DecisionError::scope(
                        ProcessScopeLimit::LiveRoots,
                        "process live invocation limit reached",
                    ));
                }
                if config.max_call_depth == 0 {
                    return Err(DecisionError::scope(
                        ProcessScopeLimit::CallDepth,
                        "process call depth limit reached",
                    ));
                }
            }
            // An atomic admission is part of its single-outcome selection
            // (`execute_atomic`); a process admission is its own boundary.
            if operation.step.body_kind == OperationBodyKind::Process {
                check_admission(model, state, step, &locals)?;
            }
            if operation.step.body_kind == OperationBodyKind::Atomic {
                let (next, value) = execute_atomic(model, state, step, &locals, *alternative)?;
                check_footprint(model, footprints, step, state, &next)?;
                let id = record_invocation(model, trace, step, &locals, None);
                complete_invocation(trace, id, value, ProcessEventKind::Atomic, 0);
                *state = next;
                stacks.insert(id, vec![]);
                trace.completed.push(id);
            } else {
                let id = record_invocation(model, trace, step, &locals, None);
                trace.events.push(ProcessEvent {
                    invocation: Some(id),
                    kind: ProcessEventKind::Admission,
                    boundary: 0,
                });
                stacks.insert(id, vec![new_frame(model, step, locals, None, id, state)]);
            }
        }
        ProcessScheduleStep::Resume {
            invocation,
            alternative,
        } => {
            let stack = stacks
                .get_mut(invocation)
                .filter(|stack| !stack.is_empty())
                .ok_or_else(|| {
                    DecisionError::new(
                        ProcessErrorKind::NoTransition(NoTransition::NotLive),
                        format!("root invocation {invocation} is not live"),
                    )
                })?;
            // Writes of this boundary belong to the deepest live frame (its
            // footprint includes its callees'); never to suspended invocations.
            let executing = stack.last().map(|frame| frame.step);
            let before = state.clone();
            let completed = advance(model, state, stack, *alternative, trace, config)?;
            if let Some(step) = executing {
                check_footprint(model, footprints, step, &before, state)?;
            }
            if completed {
                trace.completed.push(*invocation);
            }
        }
    }
    state.completions.record(trace)?;
    trace.states.push(model.witness_state(state));
    Ok(())
}

// ---------------------------------------------------------------------------
// Exhaustive process-contract exploration (abide-69cg.6 slice C).
// ---------------------------------------------------------------------------

/// One candidate root invocation the environment may start.
#[derive(Clone, Debug, PartialEq)]
pub struct ProcessRoot {
    pub system: String,
    pub command: String,
    pub args: Vec<op::WitnessValue>,
}

/// Analysis scope. Live roots, call depth and entity capacity are modeled
/// scopes, disclosed when they block an eligible decision; the alternative
/// cap is a search budget and never redefines the language's choices.
#[derive(Clone, Debug)]
pub struct ProcessContractScope {
    pub roots: Vec<ProcessRoot>,
    /// Transition depth (boundaries per schedule).
    pub max_boundaries: usize,
    /// Concurrently live root process invocations.
    pub max_live_roots: usize,
    pub max_call_depth: usize,
    /// Modeled entity capacity.
    pub slots_per_entity: usize,
    /// Alternatives explored per decision (atomic outcomes, match arms,
    /// selections). Must be at least 1. When a decision has a feasible
    /// alternative beyond the cap the result is `Incomplete`.
    pub max_alternatives: usize,
}

#[derive(Clone, Debug)]
pub enum ProcessContractOutcome {
    /// The reachable configuration graph closed with every feasible
    /// alternative explored: every schedule of the given roots, with at most
    /// `max_live_roots` live process roots and within entity capacity and
    /// call depth, satisfies every checked contract. `scope_limits` lists the
    /// modeled scopes that blocked an eligible decision; the claim then holds
    /// for that scope only.
    Exhausted {
        configurations: usize,
        scope_limits: BTreeSet<ProcessScopeLimit>,
    },
    /// No violation within `depth` boundaries; the frontier did not close.
    Checked {
        depth: usize,
        configurations: usize,
        scope_limits: BTreeSet<ProcessScopeLimit>,
    },
    /// No violation among the explored schedules, but a feasible alternative
    /// beyond `max_alternatives` was not explored, so no universal claim is
    /// made even within `depth`. `unexplored` is a schedule whose last
    /// decision selects the first such alternative.
    Incomplete {
        configurations: usize,
        unexplored: Vec<ProcessScheduleStep>,
        scope_limits: BTreeSet<ProcessScopeLimit>,
    },
    /// A contract fault on a legal, in-scope schedule; `error.kind` is
    /// `ProcessErrorKind::Fault` and the schedule replays through the
    /// supplied-schedule executor.
    Violation {
        schedule: Vec<ProcessScheduleStep>,
        error: ProcessExecutionError,
    },
}

/// Explore every schedule of `scope.roots` within the scope and check every
/// contract the executor checks (domains, requires, results, postconditions,
/// assertions, loop invariants and measures) at its own boundary. Malformed
/// roots or scopes are `ProcessErrorKind::Input` errors before exploration;
/// a reached unsupported construct is a `ProcessErrorKind::Unsupported`
/// error with its prefix. Neither is a proof or a refutation.
pub fn check_process_contracts(
    ir: &IRProgram,
    scope: &ProcessContractScope,
) -> Result<ProcessContractOutcome, ProcessExecutionError> {
    let config = ProcessExecutionConfig {
        slots_per_entity: scope.slots_per_entity,
        max_boundaries: scope.max_boundaries,
        max_live_roots: scope.max_live_roots,
        max_call_depth: scope.max_call_depth,
    };
    if scope.max_alternatives == 0 {
        return Err(DecisionError::input(
            "process contract scope must explore at least one alternative per decision",
        )
        .into_execution(None, None));
    }
    let (model, state) = process_model_with_capacity(ir, scope.slots_per_entity)
        .map_err(|message| DecisionError::from(message).into_execution(None, None))?;
    for root in &scope.roots {
        root_invocation(&model, &root.system, &root.command, &root.args).map_err(|error| {
            let decision = root_step(root, 0);
            error.into_execution(None, Some(decision))
        })?;
    }
    let footprints = footprint::infer(&model);
    let initial = Configuration::initial(&model, state, &config);
    let exploration = explore(
        &model,
        &footprints,
        initial,
        &scope.roots,
        &config,
        Search {
            max_alternatives: scope.max_alternatives,
            deadlock: false,
        },
        &mut |_| Ok(true),
    )?;
    Ok(match exploration {
        Exploration::Closed {
            configurations,
            scope_limits,
            unexplored: Some(unexplored),
        }
        | Exploration::DepthReached {
            configurations,
            scope_limits,
            unexplored: Some(unexplored),
            ..
        } => ProcessContractOutcome::Incomplete {
            configurations,
            unexplored,
            scope_limits,
        },
        Exploration::Closed {
            configurations,
            scope_limits,
            unexplored: None,
        } => ProcessContractOutcome::Exhausted {
            configurations,
            scope_limits,
        },
        Exploration::DepthReached {
            depth,
            configurations,
            scope_limits,
            unexplored: None,
        } => ProcessContractOutcome::Checked {
            depth,
            configurations,
            scope_limits,
        },
        Exploration::Fault { schedule, error } => {
            ProcessContractOutcome::Violation { schedule, error }
        }
        Exploration::Deadlocked { .. } | Exploration::Observed { .. } => {
            return Err(DecisionError::from(
                "process contract exploration observed no state property",
            )
            .into_execution(None, None))
        }
    })
}

/// Scope of a state-property check over every schedule of `roots`.
pub(crate) struct ProcessSafetyScope<'p> {
    pub roots: Vec<ProcessRoot>,
    pub config: ProcessExecutionConfig,
    /// Alternatives explored per decision; at least 1.
    pub max_alternatives: usize,
    /// State predicates over shared fields, checked at every configuration.
    pub properties: &'p [IRExpr],
    /// Without stuttering, a configuration with no transition is a deadlock.
    pub deadlock: bool,
}

/// A decision site with no transition in a deadlocked configuration.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct BlockedSite {
    pub system: String,
    pub command: String,
    pub reason: String,
}

/// Outcome of checking state properties at every reached configuration,
/// including those between the boundaries of an interleavable invocation.
#[derive(Debug)]
pub(crate) enum ProcessSafetyOutcome {
    /// A reached configuration falsifies a property; the schedule replays
    /// through the supplied-schedule executor to `trace`.
    Violated {
        schedule: Vec<ProcessScheduleStep>,
        trace: Box<ProcessTrace>,
    },
    /// A contract fault on a legal, in-scope schedule.
    Fault {
        schedule: Vec<ProcessScheduleStep>,
        error: ProcessExecutionError,
    },
    /// Without stuttering, no decision of a reached configuration moves.
    Deadlocked {
        schedule: Vec<ProcessScheduleStep>,
        trace: Box<ProcessTrace>,
        blocked: Vec<BlockedSite>,
    },
    /// The configuration graph closed: the properties hold at every reached
    /// configuration within entity capacity and the disclosed scope limits.
    Exhausted {
        configurations: usize,
        scope_limits: BTreeSet<ProcessScopeLimit>,
    },
    /// No violation within the configured transition depth; the frontier
    /// did not close.
    Checked {
        configurations: usize,
        scope_limits: BTreeSet<ProcessScopeLimit>,
    },
    /// A feasible alternative beyond the budget was not explored: no claim.
    Incomplete {
        configurations: usize,
        unexplored: Vec<ProcessScheduleStep>,
        scope_limits: BTreeSet<ProcessScopeLimit>,
    },
}

pub(crate) fn check_process_safety(
    ir: &IRProgram,
    scope: &ProcessSafetyScope<'_>,
) -> Result<ProcessSafetyOutcome, ProcessExecutionError> {
    if scope.max_alternatives == 0 {
        return Err(DecisionError::input(
            "process safety scope must explore at least one alternative per decision",
        )
        .into_execution(None, None));
    }
    let (model, state) = process_model_with_capacity(ir, scope.config.slots_per_entity)
        .map_err(|message| DecisionError::from(message).into_execution(None, None))?;
    for root in &scope.roots {
        root_invocation(&model, &root.system, &root.command, &root.args)
            .map_err(|error| error.into_execution(None, Some(root_step(root, 0))))?;
    }
    let footprints = footprint::infer(&model);
    let mut state = state;
    state
        .completions
        .register(&model, scope.properties)
        .map_err(|reason| DecisionError::from(reason).into_execution(None, None))?;
    let initial = Configuration::initial(&model, state, &scope.config);
    let properties = StateProperties::new(&model, scope.properties);
    let mut holds = |state: &ExplicitState| properties.holds(state);
    let exploration = explore(
        &model,
        &footprints,
        initial,
        &scope.roots,
        &scope.config,
        Search {
            max_alternatives: scope.max_alternatives,
            deadlock: scope.deadlock,
        },
        &mut holds,
    )?;
    Ok(match exploration {
        Exploration::Closed {
            configurations,
            scope_limits,
            unexplored: Some(unexplored),
        }
        | Exploration::DepthReached {
            configurations,
            scope_limits,
            unexplored: Some(unexplored),
            ..
        } => ProcessSafetyOutcome::Incomplete {
            configurations,
            unexplored,
            scope_limits,
        },
        Exploration::Closed {
            configurations,
            scope_limits,
            unexplored: None,
        } => ProcessSafetyOutcome::Exhausted {
            configurations,
            scope_limits,
        },
        Exploration::DepthReached {
            configurations,
            scope_limits,
            unexplored: None,
            ..
        } => ProcessSafetyOutcome::Checked {
            configurations,
            scope_limits,
        },
        Exploration::Fault { schedule, error } => ProcessSafetyOutcome::Fault { schedule, error },
        Exploration::Deadlocked {
            schedule,
            trace,
            blocked,
        } => ProcessSafetyOutcome::Deadlocked {
            schedule,
            trace,
            blocked,
        },
        Exploration::Observed { schedule, trace } => {
            ProcessSafetyOutcome::Violated { schedule, trace }
        }
    })
}

/// State predicates of a system-level claim. A field name unique among the
/// systems resolves without an owner, as in the atomic routes; operation
/// bodies keep resolving against their own system. Evaluation failure is
/// unsupported, never a pass.
struct StateProperties<'m, 'ir> {
    model: &'m ExplicitModel<'ir>,
    fields: HashMap<String, usize>,
    properties: &'m [IRExpr],
}

impl<'m, 'ir> StateProperties<'m, 'ir> {
    fn new(model: &'m ExplicitModel<'ir>, properties: &'m [IRExpr]) -> Self {
        let mut fields = model.system_field_indices.clone();
        let mut owners: HashMap<&str, usize> = HashMap::new();
        for field in &model.system_fields {
            *owners.entry(field.field.as_str()).or_default() += 1;
        }
        for (index, field) in model.system_fields.iter().enumerate() {
            if owners[field.field.as_str()] == 1 {
                fields.insert(field.field.clone(), index);
            }
        }
        Self {
            model,
            fields,
            properties,
        }
    }

    /// Evaluate property  alone.
    fn holds_one(&self, index: usize, state: &ExplicitState) -> Result<bool, DecisionError> {
        let property = self
            .properties
            .get(index)
            .ok_or_else(|| DecisionError::from("a monitor names a missing property"))?;
        Self {
            model: self.model,
            fields: self.fields.clone(),
            properties: std::slice::from_ref(property),
        }
        .holds(state)
    }

    fn holds(&self, state: &ExplicitState) -> Result<bool, DecisionError> {
        for property in self.properties {
            let value = eval_expr_with_store_ranges(
                ExplicitEvalCtx {
                    state,
                    successor: None,
                    current_system: None,
                    system_fields: &self.fields,
                    entity_specs: &self.model.entity_specs,
                    store_ranges: &self.model.store_ranges,
                    value_locals: &HashMap::new(),
                    slot_locals: &self.model.initial_slot_locals,
                },
                property,
            )?;
            match value {
                ExplicitValue::Bool(true) => {}
                ExplicitValue::Bool(false) => return Ok(false),
                other => {
                    return Err(format!("a state property evaluated to {other:?}").into());
                }
            }
        }
        Ok(true)
    }
}

/// Re-execute `schedule` through the supplied-schedule executor and evaluate
/// `properties` on its final state: the independent replay of a reported
/// behavior. Returns the executed trace and whether the properties hold.
pub(crate) fn replay_with_properties(
    ir: &IRProgram,
    schedule: &[ProcessScheduleStep],
    config: &ProcessExecutionConfig,
    properties: &[IRExpr],
) -> Result<(ProcessTrace, bool), ProcessExecutionError> {
    let (model, state) = process_model_with_capacity(ir, config.slots_per_entity)
        .map_err(|message| DecisionError::from(message).into_execution(None, None))?;
    replay_from(model, state, schedule, config, properties)
}

fn replay_from(
    model: ExplicitModel<'_>,
    state: ExplicitState,
    schedule: &[ProcessScheduleStep],
    config: &ProcessExecutionConfig,
    properties: &[IRExpr],
) -> Result<(ProcessTrace, bool), ProcessExecutionError> {
    let mut state = state;
    state
        .completions
        .register(&model, properties)
        .map_err(|reason| DecisionError::from(reason).into_execution(None, None))?;
    let configuration = execute_from(&model, state, schedule, config)?;
    let holds = StateProperties::new(&model, properties)
        .holds(&configuration.state)
        .map_err(|error| error.into_execution(Some(Box::new(configuration.trace.clone())), None))?;
    Ok((configuration.trace, holds))
}

/// Re-execute a reported deadlock: the schedule must replay and every
/// decision site of the reached configuration must have no transition.
pub(crate) fn replay_deadlock(
    ir: &IRProgram,
    schedule: &[ProcessScheduleStep],
    config: &ProcessExecutionConfig,
    roots: &[ProcessRoot],
) -> Result<(ProcessTrace, Vec<BlockedSite>), ProcessExecutionError> {
    let (model, state) = process_model_with_capacity(ir, config.slots_per_entity)
        .map_err(|message| DecisionError::from(message).into_execution(None, None))?;
    let footprints = footprint::infer(&model);
    let mut configuration = Configuration::initial(&model, state, config);
    for (index, decision) in schedule.iter().enumerate() {
        if let Err(error) = apply_decision(
            &model,
            &footprints,
            &mut configuration,
            index,
            decision,
            config,
        ) {
            return Err(
                error.into_execution(Some(Box::new(configuration.trace)), Some(decision.clone()))
            );
        }
    }
    let blocked = deadlock_sites(
        &model,
        &footprints,
        &configuration,
        roots,
        config,
        schedule.len(),
    )
    .map_err(|message| {
        DecisionError::from(message)
            .into_execution(Some(Box::new(configuration.trace.clone())), None)
    })?;
    Ok((configuration.trace, blocked))
}

/// Every decision site of `configuration`, when none has a transition. Any
/// site that moves, is cut by an analysis scope, faults or is unsupported
/// is an error: such a configuration is not a deadlock.
fn deadlock_sites(
    model: &ExplicitModel<'_>,
    footprints: &[Footprint],
    configuration: &Configuration,
    roots: &[ProcessRoot],
    config: &ProcessExecutionConfig,
    index: usize,
) -> Result<Vec<BlockedSite>, String> {
    let mut blocked = Vec::new();
    for decision in decision_sites(configuration, roots) {
        let mut probe = configuration.clone();
        // Alternatives are ordered indices: an absent first one closes it.
        let error = match apply_decision(model, footprints, &mut probe, index, &decision, config) {
            Ok(()) => return Err("a decision site of the configuration moves".into()),
            Err(error) => error,
        };
        if !matches!(error.kind, ProcessErrorKind::NoTransition(_)) {
            return Err(format!(
                "a decision site of the configuration is not disabled: {}",
                error.message
            ));
        }
        blocked.push(match &decision {
            ProcessScheduleStep::Start {
                system, command, ..
            } => BlockedSite {
                system: system.clone(),
                command: command.clone(),
                reason: format!("not admitted: {}", error.message),
            },
            ProcessScheduleStep::Resume { invocation, .. } => {
                let root = configuration
                    .trace
                    .invocations
                    .iter()
                    .find(|candidate| candidate.id == *invocation)
                    .ok_or("a live invocation has no record")?;
                BlockedSite {
                    system: root.system.clone(),
                    command: root.command.clone(),
                    reason: format!(
                        "invocation {invocation} of {}::{} is blocked: {}",
                        root.system, root.command, error.message
                    ),
                }
            }
            ProcessScheduleStep::Idle => continue,
        });
    }
    Ok(blocked)
}

/// Compare two traces of the same schedule (states, invocations, events).
pub(crate) fn same_process_trace(
    expected: &ProcessTrace,
    actual: &ProcessTrace,
) -> Result<(), String> {
    compare_process_traces(expected, actual)
}

/// Search for one scene run: `root` is admitted and every boundary of that
/// invocation runs until it completes, with no other invocation; the run
/// witnesses the scene when `assertions` hold at completion.
#[derive(Debug)]
pub(crate) enum SceneSearch {
    Witness {
        schedule: Vec<ProcessScheduleStep>,
        trace: Box<ProcessTrace>,
    },
    /// No witness; a legal run reaches this contract fault.
    Fault {
        schedule: Vec<ProcessScheduleStep>,
        error: ProcessExecutionError,
    },
    /// No witness, and a run was cut by a scope or the alternative budget.
    Incomplete { reason: String },
    /// Every run was explored: none completes with the assertions true.
    /// `completed` counts the complete runs; `never_admitted` lists events
    /// that start in no run (a false `when`, or a predecessor that never
    /// completes); `blocked` names a reached boundary where an admitted
    /// invocation waits at a disabled call.
    Unwitnessed {
        completed: usize,
        never_admitted: Vec<usize>,
        blocked: Option<String>,
    },
}

/// Search the runs of a scene's invocations until all of them complete.
/// `after[i]` lists the events that must complete before event `i` is
/// admitted (`a -> b`); unrelated events interleave freely (`a || b`). No
/// other invocation runs. A run witnesses the scene when every event has
/// completed and `assertions` hold. Configurations are identified by their
/// key together with each event's status and frames, so a run repeated in
/// another order is explored once.
fn find_scene_run(
    (model, state): (ExplicitModel<'_>, ExplicitState),
    events: &[ProcessRoot],
    after: &[Vec<usize>],
    config: &ProcessExecutionConfig,
    max_alternatives: usize,
    assertions: &[IRExpr],
) -> Result<SceneSearch, ProcessExecutionError> {
    for event in events {
        root_invocation(&model, &event.system, &event.command, &event.args)
            .map_err(|error| error.into_execution(None, Some(root_step(event, 0))))?;
    }
    let footprints = footprint::infer(&model);
    let properties = StateProperties::new(&model, assertions);
    let initial = Configuration::initial(&model, state, config);
    let mut stack = vec![(
        initial,
        Vec::<ProcessScheduleStep>::new(),
        vec![None::<usize>; events.len()],
    )];
    let mut seen = HashSet::new();
    let mut fault = None;
    let mut incomplete = None;
    let mut completed = 0;
    let mut admitted = vec![false; events.len()];
    let mut blocked = None;
    while let Some((configuration, schedule, handles)) = stack.pop() {
        let finished = |handle: &Option<usize>| {
            handle.is_some_and(|handle| configuration.trace.completed.contains(&handle))
        };
        let status: Vec<String> = handles
            .iter()
            .map(|handle| match handle {
                None => "-".to_owned(),
                Some(_) if finished(handle) => "done".to_owned(),
                Some(handle) => configuration.stacks[handle]
                    .iter()
                    .map(Frame::key)
                    .collect::<Vec<_>>()
                    .join(">"),
            })
            .collect();
        if !seen.insert((configuration.key(), status)) {
            continue;
        }
        if handles.iter().all(finished) {
            completed += 1;
            let holds = properties.holds(&configuration.state).map_err(|error| {
                error.into_execution(Some(Box::new(configuration.trace.clone())), None)
            })?;
            if holds {
                return Ok(SceneSearch::Witness {
                    schedule,
                    trace: Box::new(configuration.trace),
                });
            }
            continue;
        }
        let mut decisions = Vec::new();
        for (index, handle) in handles.iter().enumerate() {
            match handle {
                None if after[index]
                    .iter()
                    .all(|before| finished(&handles[*before])) =>
                {
                    decisions.push((index, root_step(&events[index], 0)));
                }
                Some(invocation) if !finished(handle) => decisions.push((
                    index,
                    ProcessScheduleStep::Resume {
                        invocation: *invocation,
                        alternative: 0,
                    },
                )),
                _ => {}
            }
        }
        let mut successors = Vec::new();
        for (index, decision) in decisions {
            let starting = matches!(decision, ProcessScheduleStep::Start { .. });
            for alternative in 0..=max_alternatives {
                let request = decision.with_alternative(alternative);
                let mut successor = configuration.clone();
                let applied = apply_decision(
                    &model,
                    &footprints,
                    &mut successor,
                    schedule.len(),
                    &request,
                    config,
                );
                let mut extended = schedule.clone();
                extended.push(request.clone());
                match applied {
                    Ok(()) if alternative == max_alternatives => {
                        incomplete.get_or_insert_with(|| {
                            format!("a decision has more than {max_alternatives} alternatives")
                        });
                        break;
                    }
                    Ok(()) => {
                        let mut next = handles.clone();
                        if starting {
                            admitted[index] = true;
                            let id = successor
                                .trace
                                .invocations
                                .iter()
                                .rev()
                                .find(|invocation| invocation.parent.is_none())
                                .map(|invocation| invocation.id)
                                .ok_or_else(|| {
                                    DecisionError::from("an admission recorded no invocation")
                                        .into_execution(None, Some(request.clone()))
                                })?;
                            next[index] = Some(id);
                        }
                        successors.push((successor, extended, next));
                    }
                    Err(error) => match error.kind {
                        ProcessErrorKind::NoTransition(_) => {
                            if alternative == 0 && !starting {
                                blocked.get_or_insert(error.message);
                            }
                            break;
                        }
                        ProcessErrorKind::ScopeLimit(limit) => {
                            incomplete.get_or_insert_with(|| {
                                format!("a run reached the {limit:?} scope before completing")
                            });
                            break;
                        }
                        ProcessErrorKind::Fault(_) => {
                            if fault.is_none() {
                                fault = Some((
                                    extended,
                                    error.into_execution(
                                        Some(Box::new(successor.trace)),
                                        Some(request),
                                    ),
                                ));
                            }
                        }
                        ProcessErrorKind::Input | ProcessErrorKind::Unsupported => {
                            return Err(error
                                .into_execution(Some(Box::new(successor.trace)), Some(request)));
                        }
                    },
                }
            }
        }
        // Depth-first in decision and alternative order.
        stack.extend(successors.into_iter().rev());
    }
    Ok(if let Some((schedule, error)) = fault {
        SceneSearch::Fault { schedule, error }
    } else if let Some(reason) = incomplete {
        SceneSearch::Incomplete { reason }
    } else {
        SceneSearch::Unwitnessed {
            completed,
            never_admitted: (0..events.len()).filter(|&i| !admitted[i]).collect(),
            blocked,
        }
    })
}

/// Result of one breadth-first exploration of the reachable configurations.
enum Exploration {
    /// The configuration graph closed. `unexplored` names a schedule
    /// reaching a feasible alternative beyond the alternative budget.
    Closed {
        configurations: usize,
        scope_limits: BTreeSet<ProcessScopeLimit>,
        unexplored: Option<Vec<ProcessScheduleStep>>,
    },
    /// The transition depth was reached with an open frontier.
    DepthReached {
        depth: usize,
        configurations: usize,
        scope_limits: BTreeSet<ProcessScopeLimit>,
        unexplored: Option<Vec<ProcessScheduleStep>>,
    },
    /// A contract fault on a legal, in-scope schedule.
    Fault {
        schedule: Vec<ProcessScheduleStep>,
        error: ProcessExecutionError,
    },
    /// Without stuttering, a reached configuration where no decision has a
    /// transition and no scope blocked one. `blocked` explains every site.
    Deadlocked {
        schedule: Vec<ProcessScheduleStep>,
        trace: Box<ProcessTrace>,
        blocked: Vec<BlockedSite>,
    },
    /// The observer rejected a reached configuration. `trace` is that
    /// schedule's complete committed evidence.
    Observed {
        schedule: Vec<ProcessScheduleStep>,
        trace: Box<ProcessTrace>,
    },
}

/// Per-search options of [`explore`].
#[derive(Clone, Copy)]
struct Search {
    /// Alternatives explored per decision; a further feasible one is
    /// reported unexplored.
    max_alternatives: usize,
    /// Report a configuration with no transition (and no scope cut) as a
    /// deadlock: the no-stutter trace policy.
    deadlock: bool,
}

/// Explore every schedule of `roots` breadth-first: live continuations and
/// admissions at every configuration, every feasible alternative up to
/// `max_alternatives`, shortest schedules first. `observe` sees the shared
/// state of every distinct configuration when it is first reached (the
/// initial one included); returning `false` stops with that schedule.
/// Unsupported or malformed decisions are errors, never results.
fn explore(
    model: &ExplicitModel<'_>,
    footprints: &[Footprint],
    initial: Configuration,
    roots: &[ProcessRoot],
    config: &ProcessExecutionConfig,
    search: Search,
    observe: &mut dyn FnMut(&ExplicitState) -> Result<bool, DecisionError>,
) -> Result<Exploration, ProcessExecutionError> {
    let Search {
        max_alternatives,
        deadlock,
    } = search;
    let observed = |configuration: &Configuration,
                    schedule: &[ProcessScheduleStep],
                    observe: &mut dyn FnMut(&ExplicitState) -> Result<bool, DecisionError>|
     -> Result<Option<Exploration>, ProcessExecutionError> {
        match observe(&configuration.state) {
            Ok(true) => Ok(None),
            Ok(false) => Ok(Some(Exploration::Observed {
                schedule: schedule.to_vec(),
                trace: Box::new(configuration.trace.clone()),
            })),
            Err(error) => Err(error.into_execution(
                Some(Box::new(configuration.trace.clone())),
                schedule.last().cloned(),
            )),
        }
    };
    if let Some(found) = observed(&initial, &[], observe)? {
        return Ok(found);
    }
    let mut seen = HashSet::from([initial.key()]);
    let mut frontier = vec![(initial, Vec::<ProcessScheduleStep>::new())];
    let mut scope_limits = BTreeSet::new();
    let mut unexplored: Option<Vec<ProcessScheduleStep>> = None;
    let mut depth = 0;
    while !frontier.is_empty() {
        if depth == config.max_boundaries {
            return Ok(Exploration::DepthReached {
                depth,
                configurations: seen.len(),
                scope_limits,
                unexplored,
            });
        }
        let mut next_frontier = Vec::new();
        for (configuration, schedule) in frontier {
            // Any transition (even to a seen configuration) or feasible
            // alternative is progress; a scope cut is not semantic
            // disabledness, so it never yields a deadlock.
            let mut moves = false;
            let mut scope_cut = false;
            for decision in decision_sites(&configuration, roots) {
                // Alternatives are indices into the executor's ordered outcome
                // list, so the first absent index closes the decision.
                let mut alternative = 0;
                loop {
                    let request = decision.with_alternative(alternative);
                    let mut successor = configuration.clone();
                    let applied =
                        apply_decision(model, footprints, &mut successor, depth, &request, config);
                    if alternative == max_alternatives {
                        // An unresolved probe does not show a feasible
                        // alternative: the search reached an unsupported
                        // evaluation and makes no claim.
                        let applied = match applied {
                            Err(error) if error.kind == ProcessErrorKind::Unsupported => {
                                return Err(error.into_execution(
                                    Some(Box::new(successor.trace)),
                                    Some(request),
                                ));
                            }
                            applied => applied,
                        };
                        // Budget probe: any outcome other than absence is a
                        // feasible alternative this search does not explore.
                        if !matches!(&applied, Err(e) if matches!(e.kind, ProcessErrorKind::NoTransition(_)))
                        {
                            moves = true;
                        }
                        if !matches!(&applied, Err(e) if matches!(e.kind, ProcessErrorKind::NoTransition(_)))
                            && unexplored.is_none()
                        {
                            let mut witness = schedule.clone();
                            witness.push(request);
                            unexplored = Some(witness);
                        }
                        break;
                    }
                    match applied {
                        Ok(()) => {
                            moves = true;
                            if seen.insert(successor.key()) {
                                let mut extended = schedule.clone();
                                extended.push(request);
                                if let Some(found) = observed(&successor, &extended, observe)? {
                                    return Ok(found);
                                }
                                next_frontier.push((successor, extended));
                            }
                        }
                        Err(error) => match error.kind {
                            ProcessErrorKind::NoTransition(_) => break,
                            ProcessErrorKind::ScopeLimit(limit) => {
                                scope_limits.insert(limit);
                                scope_cut = true;
                                break;
                            }
                            ProcessErrorKind::Fault(_) => {
                                let mut schedule = schedule.clone();
                                schedule.push(request.clone());
                                return Ok(Exploration::Fault {
                                    schedule,
                                    error: error.into_execution(
                                        Some(Box::new(successor.trace)),
                                        Some(request),
                                    ),
                                });
                            }
                            ProcessErrorKind::Input | ProcessErrorKind::Unsupported => {
                                return Err(error.into_execution(
                                    Some(Box::new(successor.trace)),
                                    Some(request),
                                ));
                            }
                        },
                    }
                    alternative += 1;
                }
            }
            if deadlock && !moves && !scope_cut {
                let blocked =
                    deadlock_sites(model, footprints, &configuration, roots, config, depth)
                        .map_err(|message| {
                            DecisionError::from(message).into_execution(
                                Some(Box::new(configuration.trace.clone())),
                                schedule.last().cloned(),
                            )
                        })?;
                return Ok(Exploration::Deadlocked {
                    schedule,
                    trace: Box::new(configuration.trace),
                    blocked,
                });
            }
        }
        frontier = next_frontier;
        depth += 1;
    }
    Ok(Exploration::Closed {
        configurations: seen.len(),
        scope_limits,
        unexplored,
    })
}

fn root_step(root: &ProcessRoot, alternative: usize) -> ProcessScheduleStep {
    ProcessScheduleStep::Start {
        system: root.system.clone(),
        command: root.command.clone(),
        args: root.args.clone(),
        alternative,
    }
}

impl ProcessScheduleStep {
    fn with_alternative(&self, alternative: usize) -> Self {
        let mut step = self.clone();
        match &mut step {
            ProcessScheduleStep::Start {
                alternative: slot, ..
            }
            | ProcessScheduleStep::Resume {
                alternative: slot, ..
            } => *slot = alternative,
            ProcessScheduleStep::Idle => {}
        }
        step
    }
}

/// Decision sites of a configuration: live continuations first (so suspended
/// invocations resume before new interference is admitted at the same
/// depth), then admissions. Alternatives are enumerated by the explorer.
fn decision_sites(
    configuration: &Configuration,
    roots: &[ProcessRoot],
) -> Vec<ProcessScheduleStep> {
    let mut decisions = Vec::new();
    for (invocation, stack) in &configuration.stacks {
        if !stack.is_empty() {
            decisions.push(ProcessScheduleStep::Resume {
                invocation: *invocation,
                alternative: 0,
            });
        }
    }
    decisions.extend(roots.iter().map(|root| root_step(root, 0)));
    decisions
}

/// Re-execute every supplied boundary and compare complete evidence. This is
/// trace replay, not a temporal proof or a claim that unfinished calls finish.
pub fn replay_process_schedule(
    ir: &IRProgram,
    schedule: &[ProcessScheduleStep],
    expected: &ProcessTrace,
) -> Result<(), ProcessExecutionError> {
    let actual = execute_process_schedule_with_config(ir, schedule, &expected.config)?;
    compare_process_traces(expected, &actual).map_err(|message| ProcessExecutionError {
        kind: ProcessErrorKind::Input,
        message,
        prefix: Some(Box::new(actual)),
        decision: None,
    })
}

#[derive(Clone, Debug)]
enum Continuation {
    Action(IRAction),
    RestorePattern {
        previous: HashMap<String, ExplicitValue>,
        pattern: crate::ir::types::IRPattern,
    },
}

#[derive(Clone)]
struct Frame(std::rc::Rc<FrameState>);

impl std::ops::Deref for Frame {
    type Target = FrameState;
    fn deref(&self) -> &FrameState {
        &self.0
    }
}

impl std::ops::DerefMut for Frame {
    fn deref_mut(&mut self) -> &mut FrameState {
        let state = std::rc::Rc::make_mut(&mut self.0);
        state.key.take();
        state
    }
}

#[derive(Clone)]
struct FrameState {
    key: std::cell::OnceCell<String>,
    id: usize,
    boundary: usize,
    step: usize,
    pending: VecDeque<Continuation>,
    locals: HashMap<String, ExplicitValue>,
    bind_result: Option<String>,
    /// Shared state at admission: the entry snapshot `ensures` relates to.
    entry: ExplicitState,
    /// Last measure of each active loop instance at its head (local progress).
    measures: BTreeMap<String, Vec<ExplicitValue>>,
}

fn record_invocation(
    model: &ExplicitModel<'_>,
    trace: &mut ProcessTrace,
    step: usize,
    locals: &HashMap<String, ExplicitValue>,
    parent: Option<usize>,
) -> usize {
    let operation = &model.steps[step];
    let id = trace.invocations.len();
    let receiver = if operation.system.starts_with("$entity::") {
        match locals.get("$process_receiver") {
            Some(ExplicitValue::SlotRef(slot)) => Some(slot.clone()),
            _ => None,
        }
    } else {
        None
    };
    // The receiver has its own evidence field; the remaining formal parameters
    // retain declaration order, including explicit entity reference arguments.
    let args = operation
        .step
        .params
        .iter()
        .filter(|p| p.name != "$process_receiver")
        .map(|p| witness_value(&locals[&p.name]))
        .collect();
    trace.invocations.push(ProcessInvocation {
        id,
        parent,
        system: operation.system.clone(),
        command: operation.step.name.clone(),
        receiver,
        args,
        entry_state: trace.states.len() - 1,
        completed_at: None,
        result: None,
    });
    id
}

fn complete_invocation(
    trace: &mut ProcessTrace,
    id: usize,
    value: Option<ExplicitValue>,
    kind: ProcessEventKind,
    boundary: usize,
) {
    trace.invocations[id].completed_at = Some(trace.states.len());
    trace.invocations[id].result = value.as_ref().map(witness_value);
    trace.events.push(ProcessEvent {
        invocation: Some(id),
        kind,
        boundary,
    });
}

fn operation_index(
    model: &ExplicitModel<'_>,
    system: &str,
    command: &str,
) -> Result<usize, DecisionError> {
    model
        .step_indices
        .get(&(system.into(), command.into()))
        .copied()
        .ok_or_else(|| {
            DecisionError::input(format!("unknown process operation {system}::{command}"))
        })
}

/// Resolve a requested root invocation: the operation must exist and its
/// supplied arguments must match the declared arity and base types. Every
/// failure here is an input error, independent of the reachable state.
fn root_invocation(
    model: &ExplicitModel<'_>,
    system: &str,
    command: &str,
    args: &[op::WitnessValue],
) -> Result<(usize, HashMap<String, ExplicitValue>), DecisionError> {
    let step = operation_index(model, system, command)?;
    let values = args
        .iter()
        .map(|arg| {
            witness_to_explicit_value(arg).ok_or_else(|| {
                DecisionError::input(format!(
                    "unsupported argument representation for {system}::{command}"
                ))
            })
        })
        .collect::<Result<Vec<_>, _>>()?;
    for value in &values {
        check_reference_capacity(model, value)?;
    }
    let locals = bind_process_arguments(&model.steps[step].step.params, values)?;
    Ok((step, locals))
}

/// Every entity reference in a root argument, including those nested in
/// composite values, must name a modeled slot. Slot existence is an input
/// property; whether an existing slot is active is checked at admission.
fn check_reference_capacity(
    model: &ExplicitModel<'_>,
    value: &ExplicitValue,
) -> Result<(), DecisionError> {
    match value {
        ExplicitValue::Set(values) => values
            .iter()
            .try_for_each(|v| check_reference_capacity(model, v)),
        ExplicitValue::Map(entries) => entries.iter().try_for_each(|(k, v)| {
            check_reference_capacity(model, k)?;
            check_reference_capacity(model, v)
        }),
        ExplicitValue::SlotRef(slot) => {
            let modeled = model
                .entity_indices
                .get(slot.entity())
                .is_some_and(|index| slot.slot() < model.entity_specs[*index].slot_count);
            if modeled {
                Ok(())
            } else {
                Err(DecisionError::input(format!(
                    "process argument reference `{}#{}` is outside the modeled entity capacity",
                    slot.entity(),
                    slot.slot()
                )))
            }
        }
        ExplicitValue::Tuple(values) | ExplicitValue::Seq(values) => values
            .iter()
            .try_for_each(|value| check_reference_capacity(model, value)),
        ExplicitValue::Record(fields) => fields
            .values()
            .try_for_each(|value| check_reference_capacity(model, value)),
        ExplicitValue::Enum { fields, .. } => fields
            .iter()
            .try_for_each(|(_, value)| check_reference_capacity(model, value)),
        ExplicitValue::Int(_)
        | ExplicitValue::BigInt(_)
        | ExplicitValue::IntDomain(_)
        | ExplicitValue::Real(_)
        | ExplicitValue::Float(_)
        | ExplicitValue::Bool(_)
        | ExplicitValue::Str(_)
        | ExplicitValue::Identity(_) => Ok(()),
    }
}

fn new_frame(
    model: &ExplicitModel<'_>,
    step: usize,
    locals: HashMap<String, ExplicitValue>,
    bind_result: Option<String>,
    id: usize,
    entry: &ExplicitState,
) -> Frame {
    Frame(std::rc::Rc::new(FrameState {
        key: std::cell::OnceCell::new(),
        entry: entry.clone(),
        measures: BTreeMap::new(),
        id,
        boundary: 1,
        step,
        pending: process_boundaries(&model.steps[step].step.body)
            .into_iter()
            .map(Continuation::Action)
            .collect(),
        locals,
        bind_result,
    }))
}

impl Frame {
    /// Exploration identity: everything that determines future behavior, but
    /// not the invocation number or the evidence boundary counter.
    fn key(&self) -> &str {
        self.0.key.get_or_init(|| {
            let mut locals: Vec<_> = self.locals.iter().collect();
            locals.sort_by(|a, b| a.0.cmp(b.0));
            format!(
                "{}:{:?}:{:?}:{:?}:{:?}:{:?}",
                self.step, self.pending, locals, self.bind_result, self.entry, self.measures
            )
        })
    }
}

/// Scope exits are deterministic bookkeeping, never scheduler steps. Run this
/// after the last arm boundary, including a suspended child completion.
fn settle_scopes(frame: &mut Frame) {
    while matches!(
        frame.pending.front(),
        Some(Continuation::RestorePattern { .. })
    ) {
        if let Some(Continuation::RestorePattern { previous, pattern }) = frame.pending.pop_front()
        {
            restore_pattern_value_locals(&previous, &pattern, &mut frame.locals);
        }
    }
}

fn evaluate(
    model: &ExplicitModel<'_>,
    state: &ExplicitState,
    step: usize,
    locals: &HashMap<String, ExplicitValue>,
    expr: &IRExpr,
) -> Result<ExplicitValue, String> {
    eval_expr(
        state,
        expr,
        Some(&model.steps[step].system),
        &model.system_field_indices,
        &model.entity_specs,
        locals,
        &HashMap::new(),
    )
}

fn check_admission(
    model: &ExplicitModel<'_>,
    state: &ExplicitState,
    step: usize,
    locals: &HashMap<String, ExplicitValue>,
) -> Result<(), DecisionError> {
    let operation = &model.steps[step];
    for value in locals.values() {
        if let ExplicitValue::SlotRef(slot) = value {
            let binding = explicit_slot_binding_for_ref(&model.entity_specs, slot)?;
            if !state.entity_slots[binding.entity_index][binding.slot].active {
                return Err(DecisionError::fault(
                    ContractFault::InactiveReference,
                    "process receiver/argument is inactive",
                ));
            }
        }
    }
    for param in &operation.step.params {
        check_parameter_domain(
            model,
            state,
            step,
            locals,
            &param.name,
            &param.ty,
            &locals[&param.name],
        )?;
    }
    for requirement in &operation.step.preconditions {
        if !expect_bool(evaluate(model, state, step, locals, requirement)?)? {
            return Err(DecisionError::fault(
                ContractFault::Precondition,
                format!(
                    "operation precondition failed: {}::{}",
                    operation.system, operation.step.name
                ),
            ));
        }
    }
    if !expect_bool(evaluate(model, state, step, locals, &operation.step.guard)?)? {
        return Err(DecisionError::new(
            ProcessErrorKind::NoTransition(NoTransition::Disabled),
            format!(
                "requested admission is disabled: {}::{}",
                operation.system, operation.step.name
            ),
        ));
    }
    Ok(())
}

fn check_parameter_domain(
    model: &ExplicitModel<'_>,
    state: &ExplicitState,
    step: usize,
    locals: &HashMap<String, ExplicitValue>,
    name: &str,
    ty: &IRType,
    value: &ExplicitValue,
) -> Result<(), DecisionError> {
    Ok(super::check_argument_domain(
        name,
        ty,
        value,
        &mut |predicate, value| {
            let mut bindings = locals.clone();
            bindings.insert("$".into(), value.clone());
            bindings.insert(name.into(), value.clone());
            expect_bool(evaluate(model, state, step, &bindings, predicate)?)
        },
    )?)
}

fn outcome(
    model: &ExplicitModel<'_>,
    state: &ExplicitState,
    step: usize,
    locals: &HashMap<String, ExplicitValue>,
) -> Result<Option<ExplicitValue>, DecisionError> {
    let operation = &model.steps[step];
    let value = operation
        .step
        .return_expr
        .as_ref()
        .map(|expr| evaluate(model, state, step, locals, expr))
        .transpose()?;
    // Process completion additionally rejects an undeclared outcome value.
    if operation.return_type.is_none() && value.is_some() {
        return Err(DecisionError::fault(
            ContractFault::ResultDomain,
            "operation completion is outside its declared result domain or is missing a required outcome",
        ));
    }
    super::check_operation_result(
        operation.return_type.as_ref(),
        value.as_ref(),
        &mut |predicate, candidate| {
            let mut bindings = locals.clone();
            bindings.insert("$".into(), candidate.clone());
            bindings.insert("result".into(), candidate.clone());
            expect_bool(evaluate(model, state, step, &bindings, predicate)?)
        },
    )?;
    Ok(value)
}

/// Check the invocation's two-state postcondition at its actual completion:
/// bare names read `admission`, `field'` reads `completion`, `result` the
/// returned value. A failure is a fault at this completion boundary.
fn check_completion_contract(
    model: &ExplicitModel<'_>,
    step: usize,
    admission: &ExplicitState,
    completion: &ExplicitState,
    locals: &HashMap<String, ExplicitValue>,
    result: Option<&ExplicitValue>,
) -> Result<(), DecisionError> {
    let operation = &model.steps[step];
    let Some(postcondition) = &operation.step.postcondition else {
        return Ok(());
    };
    let Some(entity) = operation.system.strip_prefix("$entity::") else {
        return Ok(super::check_command_postcondition(
            model, operation, admission, completion, locals, result,
        )?);
    };
    // Entity steps carry pre-split postconditions; primed receiver fields are
    // the `post_local` names, read from the receiver at completion.
    let mut bindings = locals.clone();
    let spec = &model.entity_specs[*model
        .entity_indices
        .get(entity)
        .ok_or("unknown entity process receiver")?];
    if let Some(ExplicitValue::SlotRef(slot)) = locals.get(entities::RECEIVER) {
        let binding = explicit_slot_binding_for_ref(&model.entity_specs, slot)?;
        let values = &completion.entity_slots[binding.entity_index][binding.slot].values;
        for (field, index) in &spec.field_indices {
            bindings.insert(
                crate::verify::postconditions::post_local(field),
                values[*index].clone(),
            );
        }
    }
    if expect_bool(evaluate(model, admission, step, &bindings, postcondition)?)? {
        Ok(())
    } else {
        Err(DecisionError::fault(
            ContractFault::Postcondition,
            format!(
                "{}: {}::{}",
                crate::messages::OPERATION_POSTCONDITION_FAILED,
                entity,
                operation.step.name
            ),
        ))
    }
}

fn ensure_exact_state(state: &ExplicitState) -> Result<(), DecisionError> {
    if state
        .system_values
        .iter()
        .any(ExplicitValue::has_abstract_integer)
        || state
            .entity_slots
            .iter()
            .flatten()
            .filter(|s| s.active)
            .any(|s| s.values.iter().any(ExplicitValue::has_abstract_integer))
    {
        return Err("exact process execution cannot publish an abstract integer region".into());
    }
    Ok(())
}

/// The alternatives of an operational body. A failure before the body
/// branched is its only alternative; a failure inside one branch is that
/// branch's alternative alone, never a sibling's.
fn alternatives<T>(
    branches: Result<Vec<ExplicitBranch<T>>, ExplicitError>,
) -> Vec<ExplicitBranch<T>> {
    branches.unwrap_or_else(|error| vec![Err(error)])
}

/// The requested alternative: `None` if absent, otherwise its own successor
/// or its own failure. A known fault occupies exactly its own index. An
/// unresolved (unsupported) branch hides how many alternatives it
/// contributes, so its own index and every later one are unsupported; only
/// the earlier indices remain independently selectable.
fn select<T, E: Into<DecisionError>>(
    alternatives: Vec<Result<T, E>>,
    alternative: usize,
) -> Option<Result<T, DecisionError>> {
    for (index, branch) in alternatives.into_iter().enumerate() {
        match branch.map_err(Into::into) {
            Err(error) if error.kind == ProcessErrorKind::Unsupported => return Some(Err(error)),
            branch if index == alternative => return Some(branch),
            _ => {}
        }
    }
    None
}

/// A known failure before an atomic body branches (argument evaluation,
/// binding, admission) is that invocation's only alternative: it is reported
/// at index 0, and every higher index is absent. A guard that disables the
/// call has no outcome at any index. An unsupported evaluation leaves the
/// number of alternatives unknown, so every index is unsupported.
fn single_outcome(error: DecisionError, alternative: usize) -> DecisionError {
    if alternative == 0
        || error.kind == ProcessErrorKind::Unsupported
        || matches!(error.kind, ProcessErrorKind::NoTransition(_))
    {
        error
    } else {
        DecisionError::absent(
            "requested atomic outcome is absent: the invocation failed before its body branched",
        )
    }
}

fn execute_atomic(
    model: &ExplicitModel<'_>,
    state: &ExplicitState,
    step: usize,
    locals: &HashMap<String, ExplicitValue>,
    alternative: usize,
) -> Result<(ExplicitState, Option<ExplicitValue>), DecisionError> {
    // Admission precedes the body: its failure is the single outcome.
    check_admission(model, state, step, locals)
        .map_err(|error| single_outcome(error, alternative))?;
    let operation = &model.steps[step];
    let outcomes = alternatives(execute_actions_branches(
        model,
        state.clone(),
        &operation.system,
        &operation.step.body,
        locals,
        &HashMap::new(),
    ));
    let (next, locals, _) = select(outcomes, alternative).ok_or_else(|| {
        DecisionError::absent("requested atomic outcome is disabled or its alternative is absent")
    })??;
    let next = &next;
    let locals = &locals;
    ensure_exact_state(next)?;
    let value = outcome(model, next, step, locals)?;
    // An atomic fault publishes nothing: the caller keeps `state`.
    check_completion_contract(model, step, state, next, locals, value.as_ref())?;
    Ok((next.clone(), value))
}

fn advance(
    model: &ExplicitModel<'_>,
    state: &mut ExplicitState,
    stack: &mut Vec<Frame>,
    alternative: usize,
    trace: &mut ProcessTrace,
    config: &ProcessExecutionConfig,
) -> Result<bool, DecisionError> {
    let depth = stack.len();
    let frame = stack.last_mut().ok_or("missing process frame")?;
    settle_scopes(frame);
    let current_id = frame.id;
    let boundary = frame.boundary;
    let operation = &model.steps[frame.step];
    let action = match frame.pending.front() {
        Some(Continuation::Action(action)) => Some(action.clone()),
        Some(Continuation::RestorePattern { .. }) => return Err("unsettled process scope".into()),
        None => None,
    };
    let Some(action) = action else {
        if alternative != 0 {
            return Err(DecisionError::absent(
                "process completion has no alternative",
            ));
        }
        let value = outcome(model, state, frame.step, &frame.locals)?;
        // Process completion: relate the admission snapshot to the actual
        // completion state, after any interference since the last write.
        check_completion_contract(
            model,
            frame.step,
            &frame.entry,
            state,
            &frame.locals,
            value.as_ref(),
        )?;
        let bind = frame.bind_result.clone();
        if bind.is_some() && value.is_none() {
            return Err(DecisionError::fault(
                ContractFault::ResultDomain,
                "called operation did not return a value",
            ));
        }
        complete_invocation(
            trace,
            frame.id,
            value.clone(),
            ProcessEventKind::Completion,
            boundary,
        );
        stack.pop();
        if let Some(parent) = stack.last_mut() {
            if let Some(bind) = bind {
                parent.locals.insert(
                    bind,
                    value.ok_or_else(|| {
                        DecisionError::fault(
                            ContractFault::ResultDomain,
                            "called operation did not return a value",
                        )
                    })?,
                );
            }
            settle_scopes(parent);
        }
        return Ok(stack.is_empty());
    };
    match &action {
        IRAction::CrossCall {
            system,
            command,
            args,
        }
        | IRAction::LetCrossCall {
            system,
            command,
            args,
            ..
        } => {
            let callee = operation_index(model, system, command)?;
            let process = model.steps[callee].step.body_kind == OperationBodyKind::Process;
            // Eligibility of a nested process start precedes its contracts.
            if process {
                if alternative != 0 {
                    return Err(DecisionError::absent(
                        "process admission has no alternative",
                    ));
                }
                if depth >= config.max_call_depth {
                    return Err(DecisionError::scope(
                        ProcessScopeLimit::CallDepth,
                        "process call depth limit reached",
                    ));
                }
                if stack.iter().any(|frame| frame.step == callee) {
                    return Err("recursive process calls are unsupported".into());
                }
            }
            let frame = stack.last_mut().ok_or("missing process frame")?;
            // Arguments are evaluated at admission. For an atomic callee every
            // failure before its body branches is its single outcome (index
            // 0); a process callee reaches here only at index 0.
            let locals = (|| {
                let values = args
                    .iter()
                    .map(|expr| evaluate(model, state, frame.step, &frame.locals, expr))
                    .collect::<Result<Vec<_>, _>>()?;
                bind_process_arguments(&model.steps[callee].step.params, values)
                    .map_err(DecisionError::nested_argument)
            })()
            .map_err(|error| single_outcome(error, alternative))?;
            if process {
                check_admission(model, state, callee, &locals)?;
            }
            let bind = match &action {
                IRAction::LetCrossCall { name, .. } => Some(name.clone()),
                _ => None,
            };
            if process {
                let caller = stack.last_mut().ok_or("missing caller frame")?;
                caller.pending.pop_front();
                caller.boundary += 1;
                let id = record_invocation(model, trace, callee, &locals, Some(current_id));
                trace.events.push(ProcessEvent {
                    invocation: Some(id),
                    kind: ProcessEventKind::Admission,
                    boundary: 0,
                });
                stack.push(new_frame(model, callee, locals, bind, id, state));
            } else {
                let (next, result) = execute_atomic(model, state, callee, &locals, alternative)?;
                if let Some(bind) = bind {
                    frame.locals.insert(
                        bind,
                        result.clone().ok_or_else(|| {
                            DecisionError::fault(
                                ContractFault::ResultDomain,
                                "called operation did not return a value",
                            )
                        })?,
                    );
                }
                let id = record_invocation(model, trace, callee, &locals, Some(current_id));
                complete_invocation(trace, id, result, ProcessEventKind::Atomic, 0);
                *state = next;
                frame.pending.pop_front();
                frame.boundary += 1;
            }
        }
        IRAction::ExprStmt {
            expr: IRExpr::Assert { expr, .. },
        } => {
            if alternative != 0 {
                return Err(DecisionError::absent(
                    "process assertion has no alternative",
                ));
            }
            if !expect_bool(evaluate(model, state, frame.step, &frame.locals, expr)?)? {
                return Err(DecisionError::fault(
                    ContractFault::Assertion,
                    "process assertion failed",
                ));
            }
            frame.pending.pop_front();
        }
        IRAction::ExprStmt {
            expr:
                IRExpr::While {
                    cond,
                    invariants,
                    body,
                    decreases,
                    ..
                },
        } => {
            if alternative != 0 {
                return Err(DecisionError::absent(
                    "process loop test has no alternative",
                ));
            }
            // Invariants are checked at every loop-head visit, against the
            // current shared state after any interference.
            for invariant in invariants {
                if !expect_bool(evaluate(
                    model,
                    state,
                    frame.step,
                    &frame.locals,
                    invariant,
                )?)? {
                    return Err(DecisionError::fault(
                        ContractFault::LoopInvariant,
                        "process loop invariant failed",
                    ));
                }
            }
            let loop_key = format!("{:?}", action);
            if expect_bool(evaluate(model, state, frame.step, &frame.locals, cond)?)? {
                if let Some(decreases) = decreases {
                    check_loop_measure(model, state, frame, &loop_key, decreases)?;
                }
                let body = expression_boundaries(body);
                for statement in body.into_iter().rev() {
                    frame.pending.push_front(Continuation::Action(statement));
                }
            } else {
                frame.measures.remove(&loop_key);
                frame.pending.pop_front();
            }
        }
        IRAction::ExprStmt {
            expr:
                IRExpr::IfElse {
                    cond,
                    then_body,
                    else_body,
                    ..
                },
        } => {
            if alternative != 0 {
                return Err(DecisionError::absent(
                    "process branch test has no alternative",
                ));
            }
            let branch = if expect_bool(evaluate(model, state, frame.step, &frame.locals, cond)?)? {
                Some(then_body.as_ref())
            } else {
                else_body.as_deref()
            };
            frame.pending.pop_front();
            if let Some(branch) = branch {
                for statement in expression_boundaries(branch).into_iter().rev() {
                    frame.pending.push_front(Continuation::Action(statement));
                }
            }
        }
        IRAction::Match {
            scrutinee: IRActionMatchScrutinee::Var { name },
            arms,
        } => {
            let value = frame
                .locals
                .get(name)
                .ok_or("unbound process match value")?;
            // Each selectable arm is its own alternative; an arm whose guard
            // cannot be evaluated fails only when it is the one selected.
            let mut selected = Vec::new();
            for arm in arms {
                if !pattern_matches(value, &arm.pattern) {
                    continue;
                }
                let locals = pattern_value_locals(&frame.locals, &arm.pattern, value);
                if let Some(guard) = &arm.guard {
                    match evaluate(model, state, frame.step, &locals, guard).and_then(expect_bool) {
                        Ok(true) => {}
                        Ok(false) => continue,
                        Err(error) => {
                            selected.push(Err(error));
                            continue;
                        }
                    }
                }
                selected.push(Ok((
                    locals,
                    process_boundaries(&arm.body),
                    arm.pattern.clone(),
                )));
            }
            let (locals, body, pattern) = select(selected, alternative).ok_or_else(|| {
                DecisionError::absent("requested process match alternative is absent")
            })??;
            let previous = std::mem::replace(&mut frame.locals, locals);
            frame.pending.pop_front();
            frame
                .pending
                .push_front(Continuation::RestorePattern { previous, pattern });
            for statement in body.into_iter().rev() {
                frame.pending.push_front(Continuation::Action(statement));
            }
        }
        IRAction::Choose {
            var,
            entity,
            filter,
            ops,
        } => {
            let entity_index = *model
                .entity_indices
                .get(entity)
                .ok_or("unknown process selection entity")?;
            let mut choices = Vec::new();
            for (slot, value) in state.entity_slots[entity_index].iter().enumerate() {
                if !value.active {
                    continue;
                }
                let mut locals = frame.locals.clone();
                locals.insert(
                    var.clone(),
                    ExplicitValue::SlotRef(op::EntitySlotRef::new(entity.clone(), slot)),
                );
                // Each selectable receiver is its own alternative.
                match evaluate(model, state, frame.step, &locals, filter).and_then(expect_bool) {
                    Ok(true) => choices.push(Ok(locals)),
                    Ok(false) => {}
                    Err(error) => choices.push(Err(error)),
                }
            }
            frame.locals = select(choices, alternative).ok_or_else(|| {
                DecisionError::absent(
                    "requested receiver selection is disabled or its alternative is absent",
                )
            })??;
            frame.pending.pop_front();
            for statement in process_boundaries(ops).into_iter().rev() {
                frame.pending.push_front(Continuation::Action(statement));
            }
        }
        IRAction::Apply {
            target,
            transition,
            refs,
            args,
        } => {
            let receiver = frame
                .locals
                .get(target)
                .ok_or("unbound process receiver")?
                .clone();
            let ExplicitValue::SlotRef(slot) = &receiver else {
                return Err("process receiver is not an entity identity".into());
            };
            let callee = operation_index(model, &entities::scope_name(slot.entity()), transition)?;
            let process = model.steps[callee].step.body_kind == OperationBodyKind::Process;
            // Eligibility of a nested process start precedes its arguments and
            // contracts, exactly as for system calls: an out-of-scope call
            // evaluates nothing.
            if process {
                if alternative != 0 {
                    return Err(DecisionError::absent(
                        "entity process admission has no alternative",
                    ));
                }
                if depth >= config.max_call_depth {
                    return Err(DecisionError::scope(
                        ProcessScopeLimit::CallDepth,
                        "process call depth limit reached",
                    ));
                }
            }
            // As for system calls: an atomic receiver call's pre-body
            // failure is its single outcome.
            let locals = (|| {
                let mut values = vec![receiver];
                for name in refs {
                    values.push(
                        frame
                            .locals
                            .get(name)
                            .ok_or("unbound process reference argument")?
                            .clone(),
                    );
                }
                for expr in args {
                    values.push(evaluate(model, state, frame.step, &frame.locals, expr)?);
                }
                bind_process_arguments(&model.steps[callee].step.params, values)
                    .map_err(DecisionError::nested_argument)
            })()
            .map_err(|error| single_outcome(error, alternative))?;
            if process {
                check_admission(model, state, callee, &locals)?;
            }
            if process {
                frame.pending.pop_front();
                frame.boundary += 1;
                let id = record_invocation(model, trace, callee, &locals, Some(current_id));
                trace.events.push(ProcessEvent {
                    invocation: Some(id),
                    kind: ProcessEventKind::Admission,
                    boundary: 0,
                });
                stack.push(new_frame(model, callee, locals, None, id, state));
            } else {
                let (next, result) = execute_atomic(model, state, callee, &locals, alternative)?;
                let id = record_invocation(model, trace, callee, &locals, Some(current_id));
                complete_invocation(trace, id, result, ProcessEventKind::Atomic, 0);
                *state = next;
                frame.pending.pop_front();
                frame.boundary += 1;
            }
        }
        _ => {
            let outcomes = alternatives(execute_actions_branches(
                model,
                state.clone(),
                &operation.system,
                std::slice::from_ref(&action),
                &frame.locals,
                &HashMap::new(),
            ));
            let (next, locals, _) = select(outcomes, alternative).ok_or_else(|| {
                DecisionError::absent(
                    "requested process outcome is disabled or its alternative is absent",
                )
            })??;
            ensure_exact_state(&next)?;
            *state = next;
            frame.locals = locals;
            frame.pending.pop_front();
        }
    }
    if !matches!(
        action,
        IRAction::CrossCall { .. } | IRAction::LetCrossCall { .. } | IRAction::Apply { .. }
    ) {
        trace.events.push(ProcessEvent {
            invocation: Some(current_id),
            kind: ProcessEventKind::Statement,
            boundary,
        });
        stack.last_mut().ok_or("missing continuing frame")?.boundary += 1;
    }
    if let Some(frame) = stack.last_mut() {
        settle_scopes(frame);
    }
    Ok(false)
}

fn expression_boundaries(expr: &IRExpr) -> Vec<IRAction> {
    match expr {
        IRExpr::Block { exprs, .. } => exprs.iter().flat_map(expression_boundaries).collect(),
        IRExpr::Tuple { elements, .. } if elements.is_empty() => vec![],
        IRExpr::VarDecl {
            name,
            ty,
            init,
            rest,
            span,
        } => {
            let mut result = vec![IRAction::ExprStmt {
                expr: IRExpr::VarDecl {
                    name: name.clone(),
                    ty: ty.clone(),
                    init: init.clone(),
                    span: *span,
                    rest: Box::new(IRExpr::Tuple {
                        elements: vec![],
                        ty: IRType::Tuple { elements: vec![] },
                        span: None,
                    }),
                },
            }];
            result.extend(expression_boundaries(rest));
            result
        }
        _ => vec![IRAction::ExprStmt { expr: expr.clone() }],
    }
}

fn process_boundaries(actions: &[IRAction]) -> Vec<IRAction> {
    let mut boundaries = Vec::new();
    for action in actions {
        match action {
            IRAction::Match {
                scrutinee:
                    IRActionMatchScrutinee::CrossCall {
                        system,
                        command,
                        args,
                    },
                arms,
            } => {
                // Compiler-reserved temporary: consumed by the following
                // branch selection before another match can reuse it.
                let name = "$process_match_result".to_owned();
                boundaries.push(IRAction::LetCrossCall {
                    name: name.clone(),
                    system: system.clone(),
                    command: command.clone(),
                    args: args.clone(),
                });
                boundaries.push(IRAction::Match {
                    scrutinee: IRActionMatchScrutinee::Var { name },
                    arms: arms.clone(),
                });
            }
            IRAction::UpdateGroup { ops } => boundaries.extend(process_boundaries(ops)),
            IRAction::ExprStmt { expr } => boundaries.extend(expression_boundaries(expr)),
            _ => boundaries.push(action.clone()),
        }
    }
    boundaries
}

#[cfg(test)]
fn process_model(ir: &IRProgram) -> Result<(ExplicitModel<'_>, ExplicitState), String> {
    process_model_with_capacity(ir, ProcessExecutionConfig::default().slots_per_entity)
}

fn process_model_with_capacity(
    ir: &IRProgram,
    slots_per_entity: usize,
) -> Result<(ExplicitModel<'_>, ExplicitState), String> {
    process_model_with_store_capacities(ir, slots_per_entity, &HashMap::new())
}

fn process_model_with_store_capacities<'a>(
    ir: &'a IRProgram,
    slots_per_entity: usize,
    capacities: &HashMap<String, usize>,
) -> Result<(ExplicitModel<'a>, ExplicitState), String> {
    let defs = defenv::DefEnv::from_ir(ir);
    let mut model = ExplicitModel {
        roots: vec![],
        system_fields: vec![],
        system_field_indices: HashMap::new(),
        entity_specs: vec![],
        entity_indices: HashMap::new(),
        steps: vec![],
        step_indices: HashMap::new(),
        safety_properties: vec![],
        persistent_responses: vec![],
        liveness_monitors: vec![],
        extern_assume_exprs: vec![],
        initial_constraints: vec![],
        initial_slot_locals: HashMap::new(),
        store_ranges: HashMap::new(),
        callee_store_ranges: HashMap::new(),
        stutter: false,
        weak_fair: vec![],
        strong_fair: vec![],
        per_tuple_fair: vec![],
    };
    let mut state = ExplicitState {
        completions: Default::default(),
        system_values: vec![],
        entity_slots: vec![],
    };
    entities::install(
        ir,
        &defs,
        &mut model,
        &mut state,
        slots_per_entity,
        capacities,
    )?;
    let mut stores = HashSet::new();
    for system in &ir.systems {
        for store in &system.store_params {
            if store.lo.is_some() || store.hi.is_some() || !stores.insert(store.entity_type.clone())
            {
                return Err("supplied process execution requires one unbounded store declaration per entity type; explicit instance/store wiring is unsupported".into());
            }
        }
        if is_extern_boundary_system(system)
            || !system.derived_fields.is_empty()
            || !system.fsm_decls.is_empty()
            || !system.procs.is_empty()
            || !system.let_bindings.is_empty()
        {
            return Err("unsupported system feature in supplied process execution".into());
        }
        for field in &system.fields {
            let values = system_field_initial_values(field)?;
            let [value] = values.as_slice() else {
                return Err("process execution requires a supplied unique initial value".into());
            };
            if value.has_abstract_integer() {
                return Err("exact process execution requires a concrete initial integer, not an abstract region".into());
            }
            model.system_field_indices.insert(
                qualified_system_field_name(&system.name, &field.name),
                state.system_values.len(),
            );
            model.system_fields.push(ExplicitFieldRef {
                system: system.name.clone(),
                field: field.name.clone(),
                ty: field.ty.clone(),
            });
            state.system_values.push(value.clone());
        }
        for action in &system.actions {
            let mut expanded = action.clone();
            expand_entity_state_expr(&mut expanded.guard, &defs)?;
            for requirement in &mut expanded.preconditions {
                expand_entity_state_expr(requirement, &defs)?;
            }
            expand_step_computations(&mut expanded.body, &defs)?;
            if let Some(result) = &mut expanded.return_expr {
                expand_entity_state_expr(result, &defs)?;
            }
            // Same sound helper expansion as `requires`: helper preconditions
            // become assertions evaluated at the completion check.
            if let Some(postcondition) = &mut expanded.postcondition {
                expand_entity_state_expr(postcondition, &defs)?;
            }
            validate_straight_line(&expanded.body)?;
            let key = (system.name.clone(), action.name.clone());
            if model.step_indices.insert(key, model.steps.len()).is_some() {
                return Err("multiple operation bodies need explicit outcome selection".into());
            }
            model.steps.push(ExplicitStepRef {
                system: system.name.clone(),
                external: false,
                store_param_count: 0,
                return_type: system
                    .commands
                    .iter()
                    .find(|command| command.name == action.name)
                    .and_then(|command| command.return_type.clone()),
                step: Cow::Owned(expanded),
            });
        }
    }
    validate_call_graph(&model)?;
    Ok((model, state))
}

fn validate_straight_line(actions: &[IRAction]) -> Result<(), String> {
    for action in actions {
        match action {
            IRAction::UpdateGroup { ops } if IRAction::valid_update_group(ops) => {
                validate_straight_line(ops)?
            }
            IRAction::ExprStmt {
                expr: IRExpr::Let { body, .. },
            } if matches!(body.as_ref(), IRExpr::Tuple { elements, .. } if elements.is_empty()) => {
            }
            IRAction::ExprStmt {
                expr: IRExpr::VarDecl { rest, .. },
            } if matches!(rest.as_ref(), IRExpr::Tuple { elements, .. } if elements.is_empty()) => {
            }
            IRAction::ExprStmt {
                expr: IRExpr::BinOp { op, left, .. },
            } if (op == "OpEq" && matches!(left.as_ref(), IRExpr::Prime { .. }))
                || op == "OpAssign" => {}
            IRAction::ExprStmt {
                expr: IRExpr::Assert { .. },
            } => {}
            IRAction::CrossCall { .. }
            | IRAction::LetCrossCall { .. }
            | IRAction::Apply { .. }
            | IRAction::Create { .. } => {}
            IRAction::Choose { ops, .. } => validate_straight_line(ops)?,
            IRAction::Match { arms, .. } => {
                for arm in arms {
                    validate_straight_line(&arm.body)?;
                }
            }
            IRAction::ExprStmt {
                expr: IRExpr::While { body, .. },
            } => validate_straight_line(&expression_boundaries(body))?,
            IRAction::ExprStmt {
                expr:
                    IRExpr::IfElse {
                        then_body,
                        else_body,
                        ..
                    },
            } => {
                validate_straight_line(&expression_boundaries(then_body))?;
                if let Some(body) = else_body {
                    validate_straight_line(&expression_boundaries(body))?;
                }
            }
            _ => return Err("unsupported process statement; no boundary was executed".into()),
        }
    }
    Ok(())
}

fn bind_process_arguments(
    params: &[IRTransParam],
    values: Vec<ExplicitValue>,
) -> Result<HashMap<String, ExplicitValue>, DecisionError> {
    if params.len() != values.len() {
        return Err(DecisionError::input("process argument arity mismatch"));
    }
    let mut locals = HashMap::new();
    for (param, value) in params.iter().zip(values) {
        if !process_value_has_type(&value, &param.ty)? {
            return Err(DecisionError::input(format!(
                "process argument `{}` is outside its declared type",
                param.name
            )));
        }
        locals.insert(param.name.clone(), value);
    }
    Ok(locals)
}

pub(super) fn process_value_has_type(value: &ExplicitValue, ty: &IRType) -> Result<bool, String> {
    Ok(match (value, explicit_runtime_type(ty)) {
        (ExplicitValue::Int(_) | ExplicitValue::BigInt(_), IRType::Int)
        | (ExplicitValue::Float(_), IRType::Float)
        | (ExplicitValue::Bool(_), IRType::Bool)
        | (ExplicitValue::Str(_), IRType::String)
        | (ExplicitValue::Identity(_), IRType::Identity) => true,
        (ExplicitValue::SlotRef(slot), IRType::Entity { name }) => slot.entity() == name,
        (ExplicitValue::Real(text), IRType::Real) => {
            parse_replay_real(text)?;
            true
        }
        (ExplicitValue::Tuple(values), IRType::Tuple { elements }) => {
            if values.len() != elements.len() {
                false
            } else {
                values
                    .iter()
                    .zip(elements)
                    .map(|(v, t)| process_value_has_type(v, t))
                    .collect::<Result<Vec<_>, _>>()?
                    .into_iter()
                    .all(|v| v)
            }
        }
        (ExplicitValue::Seq(values), IRType::Seq { element }) => values
            .iter()
            .map(|v| process_value_has_type(v, element))
            .collect::<Result<Vec<_>, _>>()?
            .into_iter()
            .all(|v| v),
        (ExplicitValue::Record(values), IRType::Record { fields, .. }) => {
            values.len() == fields.len()
                && fields
                    .iter()
                    .map(|field| {
                        values
                            .get(&field.name)
                            // abide-audit: allow-silent-fallback -- a missing required field rejects the argument; no value or proof is fabricated.
                            .map_or(Ok(false), |v| process_value_has_type(v, &field.ty))
                    })
                    .collect::<Result<Vec<_>, _>>()?
                    .into_iter()
                    .all(|v| v)
        }
        (
            ExplicitValue::Enum {
                enum_name,
                variant,
                fields: values,
            },
            IRType::Enum { name, variants },
        ) => {
            if enum_name != name {
                false
            } else if let Some(variant) = variants.iter().find(|v| v.name == *variant) {
                values.len() == variant.fields.len()
                    && variant
                        .fields
                        .iter()
                        .map(|field| {
                            values
                                .iter()
                                .find(|(n, _)| *n == field.name)
                                // abide-audit: allow-silent-fallback -- a missing constructor payload rejects the argument rather than inventing its value.
                                .map_or(Ok(false), |(_, v)| process_value_has_type(v, &field.ty))
                        })
                        .collect::<Result<Vec<_>, _>>()?
                        .into_iter()
                        .all(|v| v)
            } else {
                false
            }
        }
        (_, IRType::Set { .. } | IRType::Map { .. } | IRType::Fn { .. }) => {
            return Err("unsupported process argument type".into())
        }
        _ => false,
    })
}

fn validate_call_graph(model: &ExplicitModel<'_>) -> Result<(), String> {
    fn calls(
        model: &ExplicitModel<'_>,
        actions: &[IRAction],
        scope: &HashMap<String, String>,
        targets: &mut Vec<(String, String)>,
    ) -> Result<(), String> {
        for action in actions {
            match action {
                IRAction::CrossCall {
                    system, command, ..
                }
                | IRAction::LetCrossCall {
                    system, command, ..
                } => targets.push((system.clone(), command.clone())),
                IRAction::Apply {
                    target, transition, ..
                } => {
                    let entity = scope
                        .get(target)
                        .ok_or("unsupported untyped receiver in process call graph")?;
                    targets.push((entities::scope_name(entity), transition.clone()));
                }
                IRAction::UpdateGroup { ops } => calls(model, ops, scope, targets)?,
                IRAction::Choose {
                    var, entity, ops, ..
                }
                | IRAction::ForAll { var, entity, ops } => {
                    if !model.entity_indices.contains_key(entity) {
                        return Err("unknown entity in process call graph".into());
                    }
                    let mut nested = scope.clone();
                    nested.insert(var.clone(), entity.clone());
                    calls(model, ops, &nested, targets)?;
                }
                IRAction::Match { scrutinee, arms } => {
                    if let IRActionMatchScrutinee::CrossCall {
                        system, command, ..
                    } = scrutinee
                    {
                        targets.push((system.clone(), command.clone()));
                    }
                    for arm in arms {
                        calls(model, &arm.body, scope, targets)?;
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }
    let mut edges = vec![Vec::new(); model.steps.len()];
    for (index, operation) in model.steps.iter().enumerate() {
        let mut targets = Vec::new();
        let mut scope = HashMap::new();
        for param in &operation.step.params {
            if let IRType::Entity { name } = explicit_runtime_type(&param.ty) {
                scope.insert(param.name.clone(), name.clone());
            }
        }
        calls(model, &operation.step.body, &scope, &mut targets)?;
        for (system, command) in targets {
            let target = operation_index(model, &system, &command).map_err(|e| e.message)?;
            if operation.step.body_kind == OperationBodyKind::Atomic
                && model.steps[target].step.body_kind == OperationBodyKind::Process
            {
                return Err("an atomic operation cannot call an interleavable process".into());
            }
            edges[index].push(target);
        }
    }
    fn visit(
        node: usize,
        edges: &[Vec<usize>],
        active: &mut HashSet<usize>,
        done: &mut HashSet<usize>,
    ) -> Result<(), String> {
        if done.contains(&node) {
            return Ok(());
        }
        if !active.insert(node) {
            return Err(
                "recursive operation calls are unsupported by exact process execution".into(),
            );
        }
        for &target in &edges[node] {
            visit(target, edges, active, done)?;
        }
        active.remove(&node);
        done.insert(node);
        Ok(())
    }
    let mut done = HashSet::new();
    for index in 0..edges.len() {
        visit(index, &edges, &mut HashSet::new(), &mut done)?;
    }
    Ok(())
}

fn compare_process_traces(expected: &ProcessTrace, actual: &ProcessTrace) -> Result<(), String> {
    if expected == actual {
        Ok(())
    } else {
        Err("process replay mismatch in state, invocation, event, completion or scope".into())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn process_model_keeps_callee_category_and_declared_outcome() {
        let ast = abide_syntax::parse::parse_string("system Child { command run() -> int { return 7; } } system Parent { command run() { let r = Child::run(); } }").unwrap();
        let env = abide_sema::elab::collect::collect(&ast);
        let (elaborated, errors) = abide_sema::elab::elaborate_env_for_execution(env);
        assert!(errors.is_empty(), "{errors:?}");
        let (ir, diagnostics) = abide_ir::ir::lower::lower_for_execution(&elaborated);
        assert!(!diagnostics.has_errors(), "{diagnostics:?}");
        let (model, _) = process_model(&ir)
            .expect("callee must retain its process category and return continuation");
        let child = model.step_by_key("Child", "run").unwrap();
        assert_eq!(child.step.body_kind, OperationBodyKind::Process);
        assert_eq!(child.return_type, Some(IRType::Int));
        assert!(child.step.return_expr.is_some());
        let parent = model.step_by_key("Parent", "run").unwrap();
        assert!(matches!(
            process_boundaries(&parent.step.body).as_slice(),
            [IRAction::LetCrossCall { .. }]
        ));
    }

    pub(super) fn lower(source: &str) -> IRProgram {
        let ast = abide_syntax::parse::parse_string(source).unwrap();
        let (elaborated, errors) =
            abide_sema::elab::elaborate_env_for_execution(abide_sema::elab::collect::collect(&ast));
        assert!(errors.is_empty(), "{errors:?}");
        let (ir, diagnostics) = abide_ir::ir::lower::lower_for_execution(&elaborated);
        assert!(!diagnostics.has_errors(), "{diagnostics:?}");
        ir
    }

    #[test]
    fn payment_scene_initial_state_materializes_exact_active_stores_and_aliases() {
        let ir = lower(
            &include_str!("../../../../abide/tests/fixtures/payment_workers.ab")
                .replace("attempts: int = 0", "attempts: int = 7"),
        );
        let stores = SceneStores::new(&ir, &ir.scenes[0]).unwrap();
        let (model, state) = stores.model(&ir, 1).unwrap();
        let workers = model.entity_indices["PaymentWorker"];
        assert_eq!(state.entity_slots[workers].len(), 2);
        assert!(state.entity_slots[workers].iter().all(|s| s.active));
        for slot in &state.entity_slots[workers] {
            assert_eq!(
                slot.values[model.entity_specs[workers].field_indices["attempts"]],
                ExplicitValue::Int(7)
            );
        }
        assert_eq!(model.initial_slot_locals["east"].slot, 0);
        assert_eq!(model.initial_slot_locals["west"].slot, 1);
        for (alias, entity) in [("b", "Bill"), ("a", "ProviderAccount")] {
            let owner = model.entity_indices[entity];
            assert_eq!(state.entity_slots[owner].len(), 1);
            assert!(state.entity_slots[owner][0].active);
            assert_eq!(model.initial_slot_locals[alias].entity_index, owner);
        }
    }

    fn root(command: &str, alternative: usize) -> ProcessScheduleStep {
        ProcessScheduleStep::Start {
            system: "Counter".into(),
            command: command.into(),
            args: vec![],
            alternative,
        }
    }

    fn red_scope(command: &str, cap: usize) -> ProcessContractScope {
        ProcessContractScope {
            roots: vec![ProcessRoot {
                system: "Counter".into(),
                command: command.into(),
                args: vec![],
            }],
            max_boundaries: 8,
            max_live_roots: 1,
            max_call_depth: 4,
            slots_per_entity: 1,
            max_alternatives: cap,
        }
    }

    fn kind_of(result: Result<(), DecisionError>) -> Option<ProcessErrorKind> {
        result.err().map(|error| error.kind)
    }

    #[test]
    fn decision_alternatives_close_at_the_first_absent_index_and_the_cap_is_not_closure() {
        let ir = lower("system Counter { total: int = 0; command run() ensures total' == 1 = { let d: bool = true; match d { _ => { total' = 1; } _ => { total' = 2; } } } }");
        let (model, state) = process_model(&ir).unwrap();
        let footprints = footprint::infer(&model);
        let config = ProcessExecutionConfig::default();
        let initial = Configuration::initial(&model, state, &config);
        let apply = |alternative| {
            let mut successor = initial.clone();
            kind_of(apply_decision(
                &model,
                &footprints,
                &mut successor,
                0,
                &root("run", alternative),
                &config,
            ))
        };
        assert_eq!(apply(0), None);
        assert_eq!(
            apply(1),
            Some(ProcessErrorKind::Fault(ContractFault::Postcondition))
        );
        assert_eq!(
            apply(2),
            Some(ProcessErrorKind::NoTransition(
                NoTransition::AlternativeAbsent
            ))
        );
        let outcome = check_process_contracts(&ir, &red_scope("run", 1)).unwrap();
        assert!(
            matches!(&outcome, ProcessContractOutcome::Incomplete { unexplored, .. }
                if matches!(unexplored.as_slice(), [ProcessScheduleStep::Start { alternative: 1, .. }])),
            "{outcome:?}"
        );
    }

    #[test]
    fn an_occupied_live_slot_blocks_a_process_start_before_requires() {
        let ir = lower("system Counter { busy: bool = false; command run() requires not busy { busy' = true; busy' = false; } }");
        let (model, state) = process_model(&ir).unwrap();
        let footprints = footprint::infer(&model);
        for (live, expected) in [
            (
                1,
                ProcessErrorKind::ScopeLimit(ProcessScopeLimit::LiveRoots),
            ),
            (2, ProcessErrorKind::Fault(ContractFault::Precondition)),
        ] {
            let config = ProcessExecutionConfig {
                max_live_roots: live,
                ..ProcessExecutionConfig::default()
            };
            let mut configuration = Configuration::initial(&model, state.clone(), &config);
            for (index, decision) in [
                root("run", 0),
                ProcessScheduleStep::Resume {
                    invocation: 0,
                    alternative: 0,
                },
            ]
            .iter()
            .enumerate()
            {
                apply_decision(
                    &model,
                    &footprints,
                    &mut configuration,
                    index,
                    decision,
                    &config,
                )
                .unwrap();
            }
            let result = apply_decision(
                &model,
                &footprints,
                &mut configuration,
                2,
                &root("run", 0),
                &config,
            );
            assert_eq!(kind_of(result), Some(expected), "live roots {live}");
        }
    }

    #[test]
    fn decision_categories_come_from_the_detecting_site_not_the_diagnostic_text() {
        let fault = DecisionError::from(ExplicitError::fault(
            ContractFault::Postcondition,
            "operation postcondition failed: Counter::unsupported_payment",
        ));
        assert_eq!(
            fault.kind,
            ProcessErrorKind::Fault(ContractFault::Postcondition)
        );
        // Text that looks like a fault never upgrades an untyped error.
        let untyped =
            DecisionError::from("operation postcondition failed: Counter::bad".to_owned());
        assert_eq!(untyped.kind, ProcessErrorKind::Unsupported);
        let nested = DecisionError::input("process argument `n` is outside its declared type")
            .nested_argument();
        assert_eq!(
            nested.kind,
            ProcessErrorKind::Fault(ContractFault::ArgumentDomain)
        );
    }

    fn run_decisions(
        ir: &IRProgram,
        config: &ProcessExecutionConfig,
        decisions: &[ProcessScheduleStep],
    ) -> Option<ProcessErrorKind> {
        let (model, state) = process_model_with_capacity(ir, config.slots_per_entity).unwrap();
        let footprints = footprint::infer(&model);
        let mut configuration = Configuration::initial(&model, state, config);
        for (index, decision) in decisions.iter().enumerate() {
            if let Err(error) = apply_decision(
                &model,
                &footprints,
                &mut configuration,
                index,
                decision,
                config,
            ) {
                assert_eq!(index + 1, decisions.len(), "failed early: {error:?}");
                return Some(error.kind);
            }
        }
        None
    }

    fn resume(alternative: usize) -> ProcessScheduleStep {
        ProcessScheduleStep::Resume {
            invocation: 0,
            alternative,
        }
    }

    #[test]
    fn a_sibling_alternative_fault_never_escapes_before_selection() {
        let ir = lower("fn dec(x: int): int requires x > 0 { x - 1 } system Counter { total: int = 0; \
            command expect_positive(i: int) requires i > 0 = { total' = i; } \
            command run() = { let d: bool = true; match d { _ => { Counter::expect_positive(1); } _ => { Counter::expect_positive(0); } } } \
            command pick() { let d: bool = true; match d { _ => { total' = 1; } _ if dec(0) > 0 => { total' = 2; } } } }");
        let (model, state) = process_model(&ir).unwrap();
        let run = model.step_indices[&("Counter".to_owned(), "run".to_owned())];
        let atomic = |alternative| {
            execute_atomic(&model, &state, run, &HashMap::new(), alternative)
                .err()
                .map(|error| error.kind)
        };
        assert_eq!(atomic(0), None);
        assert_eq!(
            atomic(1),
            Some(ProcessErrorKind::Fault(ContractFault::Precondition))
        );
        assert_eq!(
            atomic(2),
            Some(ProcessErrorKind::NoTransition(
                NoTransition::AlternativeAbsent
            ))
        );
        // A process-frame arm whose guard cannot be evaluated is that arm's
        // outcome, not its sibling's.
        let config = ProcessExecutionConfig::default();
        let pick = |alternative| {
            run_decisions(
                &ir,
                &config,
                &[root("pick", 0), resume(0), resume(alternative)],
            )
        };
        assert_eq!(pick(0), None);
        assert_eq!(pick(1), Some(ProcessErrorKind::Unsupported));
        // Whether that arm exists is unknown, so no later index is absent.
        assert_eq!(pick(2), Some(ProcessErrorKind::Unsupported));
    }

    #[test]
    fn an_atomic_admission_failure_is_the_single_selectable_outcome() {
        let ir = lower("system Counter { total: int = 0; \
            command refuse() requires false = { total' = 1; } \
            command refuse_off() requires false when false = { total' = 1; } \
            command accept_off() requires true when false = { total' = 1; } \
            command branch() requires true = { let d: bool = true; match d { _ => { total' = 1; } _ => { total' = 2; } } } }");
        let (model, state) = process_model(&ir).unwrap();
        let kind = |command: &str, alternative| {
            let step = model.step_indices[&("Counter".to_owned(), command.to_owned())];
            execute_atomic(&model, &state, step, &HashMap::new(), alternative)
                .err()
                .map(|error| error.kind)
        };
        let fault = Some(ProcessErrorKind::Fault(ContractFault::Precondition));
        let absent = Some(ProcessErrorKind::NoTransition(
            NoTransition::AlternativeAbsent,
        ));
        for command in ["refuse", "refuse_off"] {
            assert_eq!(kind(command, 0), fault, "{command}");
            assert_eq!(kind(command, 1), absent, "{command}");
            assert_eq!(kind(command, 2), absent, "{command}");
        }
        let disabled = Some(ProcessErrorKind::NoTransition(NoTransition::Disabled));
        assert_eq!(kind("accept_off", 0), disabled);
        // A branching body keeps its higher-index successes.
        assert_eq!(kind("branch", 0), None);
        assert_eq!(kind("branch", 1), None);
        assert_eq!(kind("branch", 2), absent);
    }

    /// The receiver-application alternatives of `command`'s atomic body, with
    /// `Cell#0` holding 5 and `Cell#1` holding 1: per receiver, `Ok(value of
    /// each cell)` or the typed fault (`None` for an untyped error).
    fn entity_application(
        ir: &IRProgram,
        command: &str,
    ) -> Vec<Result<Vec<ExplicitValue>, Option<ContractFault>>> {
        let (model, mut state) = process_model_with_capacity(ir, 2).unwrap();
        let cell = model.entity_indices["Cell"];
        let value = model.entity_specs[cell].field_indices["value"];
        for (slot, initial) in [(0, 5), (1, 1)] {
            state.entity_slots[cell][slot].active = true;
            state.entity_slots[cell][slot].values[value] = ExplicitValue::Int(initial);
        }
        let step = model.step_indices[&("Counter".to_owned(), command.to_owned())];
        execute_actions_branches(
            &model,
            state,
            "Counter",
            &model.steps[step].step.body,
            &HashMap::new(),
            &HashMap::new(),
        )
        .unwrap()
        .into_iter()
        .map(|branch| {
            branch
                .map(|(next, _, _)| {
                    next.entity_slots[cell]
                        .iter()
                        .map(|slot| slot.values[value].clone())
                        .collect()
                })
                .map_err(|error| error.fault)
        })
        .collect()
    }

    #[test]
    fn an_atomic_entity_application_checks_its_contract_on_the_selected_receiver() {
        let ir = lower(
            "entity Cell { value: int = 0; \
            action bump() requires value > 1 = { value' = value + 10; } \
            action part(n: int { $ > 0 }) requires 10 / n > 0 = { value' = n; } \
            action off(n: int) requires n > 0 when false = { value' = n; } } \
            system Counter(cells: Store<Cell>) { \
            command bump_any() = { choose c: Cell where true { c.bump(); } } \
            command part_zero() = { choose c: Cell where true { c.part(0); } } \
            command part_two() = { choose c: Cell where true { c.part(2); } } \
            command off_bad() = { choose c: Cell where true { c.off(0); } } \
            command off_good() = { choose c: Cell where true { c.off(2); } } }",
        );
        let int = ExplicitValue::Int;
        // A receiver-field precondition: `Cell#0` (5) completes with only its
        // own update; `Cell#1` (1) is a precondition fault in its own branch.
        assert_eq!(
            entity_application(&ir, "bump_any"),
            vec![
                Ok(vec![int(15), int(1)]),
                Err(Some(ContractFault::Precondition))
            ]
        );
        // The declared domain precedes a requirement that is partial outside it.
        let domain = Err(Some(ContractFault::ArgumentDomain));
        assert_eq!(
            entity_application(&ir, "part_zero"),
            vec![domain.clone(), domain]
        );
        assert_eq!(
            entity_application(&ir, "part_two"),
            vec![Ok(vec![int(2), int(1)]), Ok(vec![int(5), int(2)])]
        );
        // A false `when` never hides a failed `requires`; with the contract
        // satisfied the call is disabled (no successor).
        let fault = Err(Some(ContractFault::Precondition));
        assert_eq!(
            entity_application(&ir, "off_bad"),
            vec![fault.clone(), fault]
        );
        assert_eq!(entity_application(&ir, "off_good"), vec![]);
    }

    /// The atomic body of `command` with active `Cell#0 = cell` and
    /// `Source#0 = source`: per alternative, the final `(Cell, Source)` values
    /// or the typed fault (`None` for an untyped error).
    fn scoped_application(
        ir: &IRProgram,
        command: &str,
        cell: i64,
        source: i64,
    ) -> Vec<Result<(ExplicitValue, ExplicitValue), Option<ContractFault>>> {
        let (model, mut state) = process_model_with_capacity(ir, 1).unwrap();
        let mut index = |entity: &str, value: i64| {
            let entity = model.entity_indices[entity];
            let field = model.entity_specs[entity].field_indices["value"];
            state.entity_slots[entity][0].active = true;
            state.entity_slots[entity][0].values[field] = ExplicitValue::Int(value);
            (entity, field)
        };
        let (cells, cell_field) = index("Cell", cell);
        let (sources, source_field) = index("Source", source);
        let step = model.step_indices[&("Counter".to_owned(), command.to_owned())];
        execute_actions_branches(
            &model,
            state,
            "Counter",
            &model.steps[step].step.body,
            &HashMap::new(),
            &HashMap::new(),
        )
        .unwrap()
        .into_iter()
        .map(|branch| {
            branch
                .map(|(next, _, _)| {
                    (
                        next.entity_slots[cells][0].values[cell_field].clone(),
                        next.entity_slots[sources][0].values[source_field].clone(),
                    )
                })
                .map_err(|error| error.fault)
        })
        .collect()
    }

    #[test]
    fn entity_action_validation_cannot_borrow_an_unbound_caller_value() {
        let ir = lower(
            "entity Cell { permitted: bool = true;
            action mark() when permitted = { permitted' = false; } }
            system Counter(cells: Store<Cell>) { command run(caller_only: bool) = {
            choose c: Cell where true { c.mark(); } } }",
        );
        let (mut model, _) = process_model_with_capacity(&ir, 1).unwrap();
        let validate = |model: &ExplicitModel<'_>| {
            let action = model.step_by_key("Counter", "run").unwrap();
            validate_actions(
                &action.step.body,
                &ExplicitValidationCtx {
                    current_system: "Counter",
                    system_fields: &model.system_field_indices,
                    entity_specs: &model.entity_specs,
                    steps: &model.steps,
                    step_indices: &model.step_indices,
                },
                ExplicitValidationScope {
                    system_field_types: &HashMap::from([("caller_only".into(), IRType::Bool)]),
                    value_locals: &HashSet::from(["caller_only".into()]),
                    slot_locals: &HashMap::new(),
                },
                &mut HashSet::new(),
            )
        };
        validate(&model).expect("the receiver field is bound");
        // Substitute a caller-only name into the guard to test the IR validator.
        model.entity_specs[0]
            .transitions
            .get_mut("mark")
            .unwrap()
            .to_mut()
            .guard = IRExpr::Var {
            name: "caller_only".into(),
            ty: IRType::Bool,
            span: None,
        };
        assert_eq!(
            validate(&model).unwrap_err(),
            "unsupported transition guard in explicit-state fragment"
        );
    }

    #[test]
    fn caller_arguments_read_caller_bindings_and_the_callee_reads_its_formals() {
        let ir = lower("entity Source { value: int = 0; } \
            entity Cell { value: int = 0; \
            action copy[other: Source](n: int) requires n > 0 = { value' = n; } \
            action take[other: Source]() requires other.value > 0 = { value' = other.value; } } \
            system Counter(cells: Store<Cell>, sources: Store<Source>) { \
            command pass() = { choose other: Cell where true { choose s: Source where true { other.copy[s](other.value); } } } \
            command read() = { choose other: Cell where true { choose s: Source where true { other.take[s](); } } } }");
        let int = ExplicitValue::Int;
        let fault = Err(Some(ContractFault::Precondition));
        // The caller's `other.value` is the Cell's value, never the callee
        // formal `other: Source`.
        assert_eq!(scoped_application(&ir, "pass", 0, 5), vec![fault.clone()]);
        assert_eq!(
            scoped_application(&ir, "pass", 7, 0),
            vec![Ok((int(7), int(0)))]
        );
        // Inside the action, `other` is its own reference formal: the Source.
        assert_eq!(
            scoped_application(&ir, "read", 0, 5),
            vec![Ok((int(5), int(5)))]
        );
        assert_eq!(scoped_application(&ir, "read", 7, 0), vec![fault]);
    }

    #[test]
    fn an_unresolved_branch_hides_every_later_index_but_not_a_known_prefix() {
        type Alt = Result<u8, DecisionError>;
        let fault = || -> Alt { Err(DecisionError::fault(ContractFault::Precondition, "fail")) };
        let unknown = || -> Alt { Err(DecisionError::from("unresolved".to_owned())) };
        let kind = |alternatives: Vec<Alt>, index| {
            select(alternatives, index).map(|branch| branch.map_err(|error| error.kind))
        };
        let unsupported = Some(Err(ProcessErrorKind::Unsupported));
        // Known prefix, unresolved branch, then a known fault.
        let mixed = || vec![Ok(1), unknown(), fault()];
        assert_eq!(kind(mixed(), 0), Some(Ok(1)));
        for index in [1, 2, 3] {
            assert_eq!(kind(mixed(), index), unsupported, "index {index}");
        }
        // Fully known alternatives keep exact positions and absence.
        let known = || vec![Ok(1), fault()];
        assert_eq!(
            kind(known(), 1),
            Some(Err(ProcessErrorKind::Fault(ContractFault::Precondition)))
        );
        assert_eq!(kind(known(), 2), None);
        // Composed through nested atomic evaluation.
        let ir = lower("system Counter { total: int = 0; \
            command pick() requires (all x: int | x == x) = { let d: bool = true; match d { _ => { total' = 1; } _ => { total' = 2; } } } \
            command fail() requires false = { total' = 3; } \
            command run() = { let d: bool = true; match d { _ => { Counter::pick(); } _ => { Counter::fail(); } } } }");
        let (model, state) = process_model(&ir).unwrap();
        let atomic = |command: &str, alternative| {
            let step = model.step_indices[&("Counter".to_owned(), command.to_owned())];
            execute_atomic(&model, &state, step, &HashMap::new(), alternative)
                .err()
                .map(|error| error.kind)
        };
        for alternative in [0, 1, 2] {
            assert_eq!(
                atomic("run", alternative),
                Some(ProcessErrorKind::Unsupported)
            );
            assert_eq!(
                atomic("pick", alternative),
                Some(ProcessErrorKind::Unsupported)
            );
        }
    }

    #[test]
    fn entity_process_call_depth_is_checked_before_argument_evaluation() {
        let ir = lower("fn positive(n: int): int requires n > 0 { n } \
            entity Cell { value: int = 0; action take(n: int) { value' = n; } } \
            system Counter(cells: Store<Cell>) { command run() { create Cell in cells { value = 0; } \
            choose c: Cell where true { c.take(positive(0)); } } }");
        let schedule = [root("run", 0), resume(0), resume(0), resume(0)];
        for (depth, expected) in [
            (
                1,
                ProcessErrorKind::ScopeLimit(ProcessScopeLimit::CallDepth),
            ),
            (2, ProcessErrorKind::Unsupported),
        ] {
            let config = ProcessExecutionConfig {
                slots_per_entity: 1,
                max_call_depth: depth,
                ..ProcessExecutionConfig::default()
            };
            assert_eq!(
                run_decisions(&ir, &config, &schedule),
                Some(expected),
                "depth {depth}"
            );
        }
    }

    #[test]
    fn root_references_are_validated_against_the_modeled_capacity() {
        let ir = lower(
            "entity Cell { value: int = 0; } system Counter(cells: Store<Cell>) { \
            command run(c: Cell) = { } command pair(p: (Cell, int)) = { } }",
        );
        let (model, _) = process_model_with_capacity(&ir, 1).unwrap();
        let cell = |slot| op::WitnessValue::SlotRef(op::EntitySlotRef::new("Cell", slot));
        let kind = |command: &str, args: Vec<op::WitnessValue>| {
            root_invocation(&model, "Counter", command, &args)
                .err()
                .map(|error| error.kind)
        };
        assert_eq!(kind("run", vec![cell(0)]), None);
        assert_eq!(kind("run", vec![cell(1)]), Some(ProcessErrorKind::Input));
        assert_eq!(
            kind(
                "pair",
                vec![op::WitnessValue::Tuple(vec![
                    cell(1),
                    op::WitnessValue::Int(0)
                ])]
            ),
            Some(ProcessErrorKind::Input)
        );
        assert_eq!(
            kind(
                "pair",
                vec![op::WitnessValue::Tuple(vec![
                    cell(0),
                    op::WitnessValue::Int(0)
                ])]
            ),
            None
        );
    }

    #[test]
    fn command_postcondition_helpers_are_expanded_like_requires() {
        let ir = lower("fn add_one(x: int): int = x + 1; system Counter { total: int = 0; command post() ensures total' == add_one(0) = { total' = 1; } }");
        let (model, _) = process_model(&ir).unwrap();
        let post = model.step_by_key("Counter", "post").unwrap();
        let text = format!("{:?}", post.step.postcondition);
        assert!(!text.contains("App"), "{text}");
    }

    #[test]
    fn process_model_rejects_atomic_to_process_edges_before_execution() {
        let ast = abide_syntax::parse::parse_string(
            "system S { command child() { } command wrapper() = { S::child(); } }",
        )
        .unwrap();
        let (elaborated, errors) =
            abide_sema::elab::elaborate_env_for_execution(abide_sema::elab::collect::collect(&ast));
        assert!(errors.is_empty(), "{errors:?}");
        let (ir, _) = abide_ir::ir::lower::lower_for_execution(&elaborated);
        assert!(
            matches!(process_model(&ir), Err(message) if message.contains("atomic") && message.contains("process")),
            "an atomic wrapper cannot acquire a process edge"
        );
    }

    #[test]
    fn process_arguments_preserve_exact_values_and_reject_wrong_domains() {
        let params = vec![IRTransParam {
            name: "n".into(),
            ty: IRType::Int,
        }];
        let values = vec![ExplicitValue::Int(7)];
        let bindings =
            bind_process_arguments(&params, values).expect("exact supplied integer must bind");
        assert_eq!(bindings["n"], ExplicitValue::Int(7));
        assert!(bind_process_arguments(&params, vec![ExplicitValue::Bool(true)]).is_err());
        assert!(bind_process_arguments(&params, vec![]).is_err());
    }

    #[test]
    fn process_trace_comparison_checks_the_whole_prefix_and_completion() {
        let original = ProcessTrace {
            states: vec![op::State::builder()
                .system_field("S", "x", op::WitnessValue::Int(0))
                .build()],
            completed: vec![],
            invocations: vec![],
            events: vec![],
            config: ProcessExecutionConfig::default(),
        };
        assert!(compare_process_traces(&original, &original).is_ok());
        let mut changed = original.clone();
        changed.states[0] = op::State::builder()
            .system_field("S", "x", op::WitnessValue::Int(1))
            .build();
        assert!(
            compare_process_traces(&original, &changed).is_err(),
            "replay must compare exact state values"
        );
        let mut changed = original.clone();
        changed.completed.push(0);
        assert!(
            compare_process_traces(&original, &changed).is_err(),
            "a fabricated completion is not replayable"
        );
    }

    #[test]
    fn process_match_call_is_a_child_boundary_before_branch_selection() {
        let actions = vec![IRAction::Match {
            scrutinee: crate::ir::types::IRActionMatchScrutinee::CrossCall {
                system: "S".into(),
                command: "choose".into(),
                args: vec![],
            },
            arms: vec![],
        }];
        let boundaries = process_boundaries(&actions);
        assert_eq!(
            boundaries.len(),
            2,
            "call and branch selection are distinct boundaries"
        );
        assert!(matches!(boundaries[0], IRAction::LetCrossCall { .. }));
        assert!(matches!(
            boundaries[1],
            IRAction::Match {
                scrutinee: crate::ir::types::IRActionMatchScrutinee::Var { .. },
                ..
            }
        ));
    }

    #[test]
    fn process_match_scope_restores_only_pattern_bindings() {
        let original = HashMap::from([
            ("saved".into(), ExplicitValue::Int(7)),
            ("outer".into(), ExplicitValue::Int(1)),
        ]);
        let pattern = crate::ir::types::IRPattern::PVar {
            name: "saved".into(),
        };
        let mut current = pattern_value_locals(&original, &pattern, &ExplicitValue::Int(3));
        current.insert("outer".into(), ExplicitValue::Int(2));
        restore_pattern_value_locals(&original, &pattern, &mut current);
        assert_eq!(current["saved"], ExplicitValue::Int(7));
        assert_eq!(current["outer"], ExplicitValue::Int(2));
    }

    fn write(name: &str) -> IRAction {
        IRAction::ExprStmt {
            expr: IRExpr::BinOp {
                op: "OpEq".into(),
                ty: IRType::Bool,
                left: Box::new(IRExpr::Prime {
                    expr: Box::new(IRExpr::Var {
                        name: name.into(),
                        ty: IRType::Int,
                        span: None,
                    }),
                    span: None,
                }),
                right: Box::new(IRExpr::Lit {
                    ty: IRType::Int,
                    value: LitVal::Int { value: 1 },
                    span: None,
                }),
                span: None,
            },
        }
    }

    #[test]
    fn process_continuation_preserves_local_and_adjacent_write_boundaries() {
        let unit = IRExpr::Tuple {
            ty: IRType::Tuple { elements: vec![] },
            elements: vec![],
            span: None,
        };
        let actions = vec![
            IRAction::ExprStmt {
                expr: IRExpr::VarDecl {
                    name: "saved".into(),
                    ty: IRType::Int,
                    init: Box::new(IRExpr::Lit {
                        ty: IRType::Int,
                        value: LitVal::Int { value: 0 },
                        span: None,
                    }),
                    rest: Box::new(unit.clone()),
                    span: None,
                },
            },
            IRAction::UpdateGroup {
                ops: vec![write("x"), write("y")],
            },
        ];
        assert_eq!(
            process_boundaries(&actions).len(),
            3,
            "process local and both writes must be separate boundaries"
        );
    }

    fn bank_safety(roots: &[&str], depth: usize) -> ProcessSafetyOutcome {
        let ir = lower(
            "system Bank { a: int = 100; b: int = 0;
               command transfer() when a >= 10 { a' = a - 10; b' = b + 10; }
               command atomic() when a >= 10 = { a' = a - 10; b' = b + 10; } }
             verify conserved [depth: 4] { assume { let k = Bank {}; stutter; } assert always a + b == 100; }",
        );
        let IRExpr::Always { body, .. } = &ir.verifies[0].asserts[0] else {
            panic!("expected an invariant");
        };
        let properties = [body.as_ref().clone()];
        check_process_safety(
            &ir,
            &ProcessSafetyScope {
                roots: roots
                    .iter()
                    .map(|command| ProcessRoot {
                        system: "Bank".into(),
                        command: (*command).into(),
                        args: vec![],
                    })
                    .collect(),
                config: ProcessExecutionConfig {
                    slots_per_entity: 1,
                    max_boundaries: depth,
                    max_live_roots: depth,
                    max_call_depth: depth,
                },
                max_alternatives: 8,
                properties: &properties,
                deadlock: false,
            },
        )
        .unwrap()
    }

    #[test]
    fn completed_replica_observations_survive_idle_and_exclude_other_receivers() {
        let ir = lower(
            "system Payments { command pay(flag: bool) {} }
            verify observed [depth: 5] { assume { let east = Payments {}; let west = Payments {}; }
                assert always saw east.pay(true); }",
        );
        let block = &ir.verifies[0];
        let IRExpr::Always { body, .. } = &block.asserts[0] else {
            panic!("expected always")
        };
        let layout = ProcessInstances::for_verify(block).unwrap();
        let model = layout.execution_ir(&ir).unwrap();
        let start = |owner: &str, flag| ProcessScheduleStep::Start {
            system: owner.into(),
            command: "pay".into(),
            args: vec![op::WitnessValue::Bool(flag)],
            alternative: 0,
        };
        let resume = |invocation| ProcessScheduleStep::Resume {
            invocation,
            alternative: 0,
        };
        let schedule = [
            start("Payments[west]", true),
            resume(0),
            start("Payments[east]", false),
            resume(1),
            start("Payments[east]", true),
            resume(2),
            ProcessScheduleStep::Idle,
        ];
        for length in 0..=schedule.len() {
            let (_, seen) = replay_with_properties(
                &model,
                &schedule[..length],
                &ProcessExecutionConfig::default(),
                std::slice::from_ref(body.as_ref()),
            )
            .unwrap();
            assert_eq!(seen, length >= 6, "at boundary {length}");
        }
    }

    fn bank_balances(trace: &ProcessTrace) -> Vec<(op::WitnessValue, op::WitnessValue)> {
        trace
            .states
            .iter()
            .map(|state| {
                let bank = &state.system_fields()["Bank"];
                (bank["a"].clone(), bank["b"].clone())
            })
            .collect()
    }

    #[test]
    fn a_state_property_is_checked_between_the_writes_of_an_interleaved_invocation() {
        let ProcessSafetyOutcome::Violated { schedule, trace } = bank_safety(&["transfer"], 6)
        else {
            panic!("the deficit after the debit must falsify the invariant");
        };
        assert!(matches!(
            schedule.as_slice(),
            [
                ProcessScheduleStep::Start { command, alternative: 0, .. },
                ProcessScheduleStep::Resume { invocation: 0, alternative: 0 },
            ] if command == "transfer"
        ));
        let int = op::WitnessValue::Int;
        assert_eq!(
            bank_balances(&trace),
            vec![(int(100), int(0)), (int(100), int(0)), (int(90), int(0))]
        );
        // The atomic definition of the same writes closes its graph: ten
        // transfers, then the guard disables it.
        assert!(matches!(
            bank_safety(&["atomic"], 16),
            ProcessSafetyOutcome::Exhausted { configurations: 11, ref scope_limits }
                if scope_limits.is_empty()
        ));
    }

    const GATED: &str = "system Inner { open: bool = false; command pass() when open = { } }
         system Outer { started: bool = false; done: bool = false;
           command go() when not started { started' = true; Inner::pass(); done' = true; } }";

    fn go_root() -> ProcessRoot {
        ProcessRoot {
            system: "Outer".into(),
            command: "go".into(),
            args: vec![],
        }
    }

    fn gated_safety(source: &str, live_roots: usize, deadlock: bool) -> ProcessSafetyOutcome {
        let ir = lower(source);
        check_process_safety(
            &ir,
            &ProcessSafetyScope {
                roots: vec![go_root()],
                config: ProcessExecutionConfig {
                    slots_per_entity: 1,
                    max_boundaries: 8,
                    max_live_roots: live_roots,
                    max_call_depth: 8,
                },
                max_alternatives: 8,
                properties: &[],
                deadlock,
            },
        )
        .unwrap()
    }

    #[test]
    fn without_stuttering_a_blocked_frame_deadlocks_but_a_scope_cut_never_does() {
        let ProcessSafetyOutcome::Deadlocked {
            schedule,
            trace,
            blocked,
        } = gated_safety(GATED, 8, true)
        else {
            panic!("the frame waiting at the disabled call must deadlock");
        };
        // Admitted, `started` written, then the call waits forever.
        assert_eq!(schedule.len(), 2);
        assert!(trace.completed.is_empty());
        assert_eq!(blocked.len(), 2);
        assert!(blocked
            .iter()
            .any(|site| site.reason.contains("blocked") && site.reason.contains("Inner::pass")));
        assert!(blocked
            .iter()
            .any(|site| site.reason.contains("not admitted") && site.reason.contains("Outer::go")));
        // With stuttering the same configuration idles; it is no deadlock.
        assert!(!matches!(
            gated_safety(GATED, 8, false),
            ProcessSafetyOutcome::Deadlocked { .. }
        ));
        // A live-root scope that cuts an otherwise eligible admission is not
        // semantic disabledness: guard-free roots never deadlock.
        let unguarded = GATED.replace("go() when not started", "go()");
        assert!(!matches!(
            gated_safety(&unguarded, 1, true),
            ProcessSafetyOutcome::Deadlocked { .. }
        ));
        // Open, the invocation completes; only then does the system end.
        let ProcessSafetyOutcome::Deadlocked { trace, .. } = gated_safety(
            &GATED.replace("open: bool = false", "open: bool = true"),
            8,
            true,
        ) else {
            panic!("the completed system has nothing left to do");
        };
        assert_eq!(trace.completed, vec![0]);
    }

    #[test]
    fn scene_search_tells_a_never_admitted_call_from_one_blocked_at_a_disabled_call() {
        let config = ProcessExecutionConfig {
            slots_per_entity: 1,
            max_boundaries: 64,
            max_live_roots: 1,
            max_call_depth: 64,
        };
        let blocked_ir = lower(GATED);
        let Ok(SceneSearch::Unwitnessed {
            completed: 0,
            never_admitted,
            blocked: Some(reason),
        }) = find_scene_run(
            process_model_with_capacity(&blocked_ir, config.slots_per_entity).unwrap(),
            &[go_root()],
            &[vec![]],
            &config,
            8,
            &[],
        )
        else {
            panic!("the admitted invocation must block at Inner::pass");
        };
        assert!(reason.contains("Inner::pass"));
        assert!(never_admitted.is_empty());
        let never = lower(&GATED.replace("started: bool = false", "started: bool = true"));
        assert!(matches!(
            find_scene_run(process_model_with_capacity(&never, config.slots_per_entity).unwrap(), &[go_root()], &[vec![]], &config, 8, &[]),
            Ok(SceneSearch::Unwitnessed {
                completed: 0,
                ref never_admitted,
                blocked: None,
            }) if never_admitted == &[0]
        ));
    }

    fn job_liveness(
        middle: &str,
        fairness: &[(liveness::FairTarget, bool)],
    ) -> liveness::ProcessLivenessOutcome {
        job_liveness_with(
            &format!("when not started {{ started' = true; {middle}done' = true; }}"),
            2,
            fairness,
        )
    }

    fn job_liveness_with(
        header_and_body: &str,
        live_roots: usize,
        fairness: &[(liveness::FairTarget, bool)],
    ) -> liveness::ProcessLivenessOutcome {
        let ir = lower(&format!(
            "system Gate {{ open: bool = false; command pass() when open = {{ }} }}
             system Job {{ started: bool = false; done: bool = false;
               command run() {header_and_body} }}"
        ));
        let done = IRExpr::Var {
            name: "done".into(),
            ty: IRType::Bool,
            span: None,
        };
        let monitors = [liveness::LivenessMonitor {
            trigger: IRExpr::Lit {
                ty: IRType::Bool,
                value: LitVal::Bool { value: true },
                span: None,
            },
            response: done,
            oneshot: true,
            obligations: Vec::new(),
        }];
        let fairness: Vec<liveness::ProcessFairness> = fairness
            .iter()
            .map(|(target, strong)| liveness::ProcessFairness {
                system: "Job".into(),
                command: "run".into(),
                target: *target,
                strong: *strong,
            })
            .collect();
        liveness::check_process_liveness(
            &ir,
            &liveness::ProcessLivenessScope {
                roots: vec![ProcessRoot {
                    system: "Job".into(),
                    command: "run".into(),
                    args: vec![],
                }],
                config: ProcessExecutionConfig {
                    slots_per_entity: 1,
                    max_boundaries: 8,
                    max_live_roots: live_roots,
                    max_call_depth: 8,
                },
                max_alternatives: 8,
                properties: &[],
                monitors: &monitors,
                fairness: &fairness,
                stutter: true,
                returns: None,
            },
        )
        .unwrap()
    }

    fn job_flags(trace: &ProcessTrace, index: usize) -> (op::WitnessValue, op::WitnessValue) {
        let job = &trace.states[index].system_fields()["Job"];
        (job["started"].clone(), job["done"].clone())
    }

    const NESTED: &str = "system Bank { phase: int = 0;
        command child() when phase == 0 { phase' = 1; phase' = 2; }
        command outer() when phase == 0 { Bank::child(); } }";

    fn bank_roots() -> Vec<ProcessRoot> {
        ["child", "outer"]
            .iter()
            .map(|command| ProcessRoot {
                system: "Bank".into(),
                command: (*command).into(),
                args: vec![],
            })
            .collect()
    }

    fn continue_child(strong: bool) -> Vec<liveness::ProcessFairness> {
        vec![liveness::ProcessFairness {
            system: "Bank".into(),
            command: "child".into(),
            target: liveness::FairTarget::Step,
            strong,
        }]
    }

    fn nested_config() -> ProcessExecutionConfig {
        ProcessExecutionConfig {
            slots_per_entity: 1,
            max_boundaries: 6,
            max_live_roots: 6,
            max_call_depth: 6,
        }
    }

    #[test]
    fn nested_continuation_fairness_covers_the_executing_child_frame() {
        let ir = lower(NESTED);
        let phase = |value: i64| IRExpr::BinOp {
            op: "OpEq".into(),
            left: Box::new(IRExpr::Var {
                name: "phase".into(),
                ty: IRType::Int,
                span: None,
            }),
            right: Box::new(IRExpr::Lit {
                ty: IRType::Int,
                value: LitVal::Int { value },
                span: None,
            }),
            ty: IRType::Bool,
            span: None,
        };
        let monitors = [liveness::LivenessMonitor {
            trigger: phase(1),
            response: phase(2),
            oneshot: false,
            obligations: Vec::new(),
        }];
        for strong in [false, true] {
            let outcome = liveness::check_process_liveness(
                &ir,
                &liveness::ProcessLivenessScope {
                    roots: bank_roots(),
                    config: nested_config(),
                    max_alternatives: 8,
                    properties: &[],
                    monitors: &monitors,
                    fairness: &continue_child(strong),
                    stutter: true,
                    returns: None,
                },
            )
            .unwrap();
            assert!(
                matches!(
                    outcome,
                    liveness::ProcessLivenessOutcome::Checked { .. }
                        | liveness::ProcessLivenessOutcome::Exhausted { .. }
                ),
                "strong={strong}: {outcome:?}"
            );
        }
    }

    /// A response helper's call-site obligation is checked where the monitor
    /// evaluates the response, when triggered and while pending, and only
    /// there: a trigger in an earlier state does not discharge it.
    #[test]
    fn response_obligations_hold_where_the_monitor_evaluates_the_response() {
        let ir = lower(
            "system Bank { phase: int = 0;
               command step() when phase < 2 = { phase' = phase + 1; } }",
        );
        let phase = |op: &str, value: i64| IRExpr::BinOp {
            op: op.into(),
            left: Box::new(IRExpr::Var {
                name: "phase".into(),
                ty: IRType::Int,
                span: None,
            }),
            right: Box::new(IRExpr::Lit {
                ty: IRType::Int,
                value: LitVal::Int { value },
                span: None,
            }),
            ty: IRType::Bool,
            span: None,
        };
        let check = |monitor: liveness::LivenessMonitor| {
            liveness::check_process_liveness(
                &ir,
                &liveness::ProcessLivenessScope {
                    roots: vec![ProcessRoot {
                        system: "Bank".into(),
                        command: "step".into(),
                        args: vec![],
                    }],
                    config: nested_config(),
                    max_alternatives: 8,
                    properties: &[],
                    monitors: std::slice::from_ref(&monitor),
                    fairness: &[liveness::ProcessFairness {
                        system: "Bank".into(),
                        command: "step".into(),
                        target: liveness::FairTarget::Start,
                        strong: false,
                    }],
                    stutter: true,
                    returns: None,
                },
            )
            .unwrap()
        };
        // Triggered at phase 0 and pending into phase 1, where the helper's
        // requirement `phase == 0` fails.
        let outcome = check(liveness::LivenessMonitor {
            trigger: phase("OpEq", 0),
            response: phase("OpEq", 2),
            oneshot: false,
            obligations: vec![("at_zero".into(), phase("OpEq", 0))],
        });
        let liveness::ProcessLivenessOutcome::OutsideDomain {
            schedule,
            trace,
            monitor: 0,
            obligation: 0,
        } = outcome
        else {
            panic!("pending response outside the domain: {outcome:?}");
        };
        assert_eq!(schedule.len(), 1);
        assert_eq!(
            trace.states.last().unwrap().system_fields()["Bank"]["phase"],
            op::WitnessValue::Int(1)
        );
        // Evaluated only from phase 1, where `phase >= 1` holds; phase 0 is
        // reached but never evaluates the response.
        let outcome = check(liveness::LivenessMonitor {
            trigger: phase("OpEq", 1),
            response: phase("OpEq", 2),
            oneshot: false,
            obligations: vec![("from_one".into(), phase("OpGe", 1))],
        });
        assert!(
            matches!(
                outcome,
                liveness::ProcessLivenessOutcome::Checked { .. }
                    | liveness::ProcessLivenessOutcome::Exhausted { .. }
            ),
            "{outcome:?}"
        );
    }

    #[test]
    fn independent_admissions_have_the_same_configuration_up_to_root_numbering() {
        let ir = lower("system Counter { phase: int = 0; command a() { phase' = 1; } command b() { phase' = 2; } }");
        let (model, state) = process_model(&ir).unwrap();
        let cfg = ProcessExecutionConfig::default();
        let key = |names: &[&str]| {
            let schedule: Vec<_> = names.iter().map(|name| root(name, 0)).collect();
            execute_from(&model, state.clone(), &schedule, &cfg)
                .unwrap()
                .key()
        };
        assert_eq!(key(&["a", "b"]), key(&["b", "a"]));
        assert_ne!(key(&["a", "a"]), key(&["a", "b"]));
        assert_ne!(key(&["a"]), key(&["a", "a"]));
    }

    #[test]
    fn a_cycle_that_starves_an_enabled_nested_child_is_unfair() {
        let ir = lower(NESTED);
        let resume = |invocation| ProcessScheduleStep::Resume {
            invocation,
            alternative: 0,
        };
        // Admit outer, let it call child, child writes phase 1; then idle
        // forever while the child's next write stays enabled.
        let schedule = vec![
            ProcessScheduleStep::Start {
                system: "Bank".into(),
                command: "outer".into(),
                args: vec![],
                alternative: 0,
            },
            resume(0),
            resume(0),
            ProcessScheduleStep::Idle,
        ];
        let loop_start = 3;
        for strong in [false, true] {
            let error = liveness::validate_cycle_fairness(
                &ir,
                &bank_roots(),
                &nested_config(),
                8,
                &schedule,
                loop_start,
                &continue_child(strong),
            )
            .expect_err("the idle cycle starves the enabled child continuation");
            assert!(error.contains("Bank::child"), "{error}");
        }
        // Without the assumption the same cycle is fair.
        assert!(liveness::validate_cycle_fairness(
            &ir,
            &bank_roots(),
            &nested_config(),
            8,
            &schedule,
            loop_start,
            &[]
        )
        .is_ok());
        // Fairness of the suspended parent is not violated: outer is not
        // enabled while its callee is on top.
        let parent = vec![liveness::ProcessFairness {
            system: "Bank".into(),
            command: "outer".into(),
            target: liveness::FairTarget::Step,
            strong: true,
        }];
        let analysis = liveness::validate_cycle_fairness(
            &ir,
            &bank_roots(),
            &nested_config(),
            8,
            &schedule,
            loop_start,
            &parent,
        )
        .unwrap();
        assert!(!analysis[0].enabled && !analysis[0].taken, "{analysis:?}");
    }

    #[test]
    fn fair_continuation_rules_out_a_starving_cycle_but_not_a_blocked_one() {
        use liveness::{FairTarget::*, ProcessLivenessOutcome as Outcome};
        let flag = op::WitnessValue::Bool;
        for strong in [false, true] {
            // Both targets fair: no fair cycle keeps `done` false.
            assert!(
                matches!(
                    job_liveness("", &[(Start, strong), (Step, strong)]),
                    Outcome::Checked { .. } | Outcome::Exhausted { .. }
                ),
                "strong={strong}"
            );
            // Fair admission alone: the started invocation idles forever.
            let Outcome::Violated {
                schedule,
                trace,
                loop_start,
                fairness,
                ..
            } = job_liveness("", &[(Start, strong)])
            else {
                panic!("the pending invocation must starve, strong={strong}");
            };
            assert_eq!(job_flags(&trace, loop_start), (flag(true), flag(false)));
            assert_eq!(trace.states.len(), schedule.len() + 1);
            assert!(trace.completed.is_empty());
            assert!(!fairness[0].enabled && !fairness[0].taken);
            // Fair continuation alone: nothing is ever admitted.
            let Outcome::Violated {
                trace, loop_start, ..
            } = job_liveness("", &[(Step, strong)])
            else {
                panic!("an unadmitted job must violate, strong={strong}");
            };
            assert_eq!(job_flags(&trace, loop_start), (flag(false), flag(false)));
            // Blocked at a disabled call, the continuation is not enabled.
            let Outcome::Violated {
                trace, loop_start, ..
            } = job_liveness("Gate::pass(); ", &[(Start, strong), (Step, strong)])
            else {
                panic!("fairness must not make a blocked call return, strong={strong}");
            };
            assert_eq!(job_flags(&trace, loop_start), (flag(true), flag(false)));
        }
        // One live root: once a run is admitted, further admissions are cut
        // by the scope, not disabled. The only pending cycles pass through
        // those cut configurations, so no lasso is reported.
        assert!(matches!(
            job_liveness_with("{ done' = true; }", 1, &[(Start, false)]),
            Outcome::Checked { .. }
        ));
    }

    fn fairness_of(
        system: &str,
        command: &str,
        targets: &[(liveness::FairTarget, bool)],
    ) -> Vec<liveness::ProcessFairness> {
        targets
            .iter()
            .map(|(target, strong)| liveness::ProcessFairness {
                system: system.into(),
                command: command.into(),
                target: *target,
                strong: *strong,
            })
            .collect()
    }

    /// One submitted payment: the first body step claims it (no further
    /// start is eligible), a later step settles it.
    const PAYMENTS: &str = "system Payments { pending: int = 1; settled: int = 0;
        command processNext() when pending > 0 { pending' = pending - 1; settled' = settled + 1; } }";

    /// `fair* X` contributes two independent constraints. The idle cycle
    /// before any start violates only the start component; the cycle that
    /// starves the claimed payment violates only the step component; the
    /// conjunction rules out both.
    #[test]
    fn each_component_of_starred_fairness_rules_out_its_own_starvation_cycle() {
        use liveness::FairTarget::{Start, Step};
        let ir = lower(PAYMENTS);
        let roots = vec![ProcessRoot {
            system: "Payments".into(),
            command: "processNext".into(),
            args: vec![],
        }];
        let config = ProcessExecutionConfig {
            slots_per_entity: 1,
            max_boundaries: 8,
            max_live_roots: 2,
            max_call_depth: 8,
        };
        let idle_before_start = (vec![ProcessScheduleStep::Idle], 0);
        let starved_after_claim = (
            vec![
                ProcessScheduleStep::Start {
                    system: "Payments".into(),
                    command: "processNext".into(),
                    args: vec![],
                    alternative: 0,
                },
                ProcessScheduleStep::Resume {
                    invocation: 0,
                    alternative: 0,
                },
                ProcessScheduleStep::Idle,
            ],
            2,
        );
        let validate = |lasso: &(Vec<ProcessScheduleStep>, usize),
                        targets: &[(liveness::FairTarget, bool)]| {
            liveness::validate_cycle_fairness(
                &ir,
                &roots,
                &config,
                8,
                &lasso.0,
                lasso.1,
                &fairness_of("Payments", "processNext", targets),
            )
        };
        for strong in [false, true] {
            let start = validate(&idle_before_start, &[(Start, strong)]).unwrap_err();
            assert!(
                start.contains("start fairness of Payments::processNext"),
                "{start}"
            );
            assert!(validate(&idle_before_start, &[(Step, strong)]).is_ok());
            let step = validate(&starved_after_claim, &[(Step, strong)]).unwrap_err();
            assert!(
                step.contains("step fairness of Payments::processNext"),
                "{step}"
            );
            assert!(validate(&starved_after_claim, &[(Start, strong)]).is_ok());
            for lasso in [&idle_before_start, &starved_after_claim] {
                assert!(validate(lasso, &[(Start, strong), (Step, strong)]).is_err());
            }
        }
    }

    /// Invocations of one operation with identical (empty) arguments.
    /// Invocation #1 is admitted at `live == 1` and claims; in the cycle a
    /// fresh invocation is admitted in that same state and reaches exactly
    /// #1's frame content (same step, locals and admission snapshot), then
    /// releases and completes. The cycle closes, replays, honours start
    /// fairness and takes a step of #1's content every time, yet #1 never
    /// moves: a sibling's step does not serve it.
    #[test]
    fn a_sibling_with_identical_content_does_not_serve_a_starving_invocation() {
        use liveness::FairTarget::{Start, Step};
        let ir = lower(
            "system Job { live: int = 0;
               command run() when live < 2 { live' = live + 1; live' = live - 1; } }",
        );
        let roots = vec![ProcessRoot {
            system: "Job".into(),
            command: "run".into(),
            args: vec![],
        }];
        let config = ProcessExecutionConfig {
            slots_per_entity: 1,
            max_boundaries: 16,
            max_live_roots: 4,
            max_call_depth: 8,
        };
        let start = || ProcessScheduleStep::Start {
            system: "Job".into(),
            command: "run".into(),
            args: vec![],
            alternative: 0,
        };
        let resume = |invocation| ProcessScheduleStep::Resume {
            invocation,
            alternative: 0,
        };
        // Prefix: #0 claims (live 1); #1 is admitted at live 1 and claims
        // (live 2); #0 releases and completes (live 1). Cycle: #2 is admitted
        // at live 1, claims (live 2), releases (live 1) and completes at its
        // own boundary; the configuration key returns to its entry.
        let prefix = [start(), resume(0), start(), resume(1), resume(0), resume(0)];
        let schedule = [&prefix[..], &[start(), resume(2), resume(2), resume(2)]].concat();
        let loop_start = prefix.len();
        let trace = execute_process_schedule(&ir, &schedule).unwrap();
        assert_eq!(trace.completed, vec![0, 2]);
        for strong in [false, true] {
            let error = liveness::validate_cycle_fairness(
                &ir,
                &roots,
                &config,
                8,
                &schedule,
                loop_start,
                &fairness_of("Job", "run", &[(Start, strong), (Step, strong)]),
            )
            .unwrap_err();
            assert!(error.contains("invocation #1"), "{error}");
            assert!(error.contains("step fairness of Job::run"), "{error}");
        }
        // The reporting boundary must also reject the producer's unfair
        // candidate. The same realized cycle is a valid violation with only
        // start fairness, and retains that assumption in its evidence.
        for (constraints, valid) in [
            (vec![(Start, false), (Step, false)], false),
            (vec![(Start, false)], true),
        ] {
            let fairness = fairness_of("Job", "run", &constraints);
            let scope = liveness::ProcessLivenessScope {
                roots: roots.clone(),
                config: config.clone(),
                max_alternatives: 8,
                properties: &[],
                monitors: &[],
                fairness: &fairness,
                stutter: true,
                returns: None,
            };
            let candidate = liveness::certified_violation(
                &ir,
                &scope,
                schedule.clone(),
                trace.clone(),
                loop_start,
                None,
            );
            if valid {
                let liveness::ProcessLivenessOutcome::Violated { fairness, .. } =
                    candidate.unwrap()
                else {
                    panic!("expected the start-fair cycle to certify");
                };
                assert_eq!(fairness.len(), 1);
                assert!(fairness[0].taken);
            } else {
                let message = candidate.unwrap_err();
                assert!(
                    message.contains("invocation #1") && message.contains("step fairness"),
                    "{message}"
                );
            }
        }
        // Start fairness alone accepts the same cycle.
        assert!(liveness::validate_cycle_fairness(
            &ir,
            &roots,
            &config,
            8,
            &schedule,
            loop_start,
            &fairness_of("Job", "run", &[(Start, false)]),
        )
        .is_ok());
        // Serving #1 instead (it releases and completes; #2 takes its place)
        // is fair.
        let served = [&prefix[..], &[start(), resume(2), resume(1), resume(1)]].concat();
        assert_eq!(
            execute_process_schedule(&ir, &served).unwrap().completed,
            vec![0, 1]
        );
        assert!(liveness::validate_cycle_fairness(
            &ir,
            &roots,
            &config,
            8,
            &served,
            loop_start,
            &fairness_of("Job", "run", &[(Start, false), (Step, false)]),
        )
        .is_ok());
    }

    /// Two overlapping identical calls; one enters the one-slot gate and
    /// returns, the other blocks after its last write. Validation follows
    /// the watched invocation by identity: the pending call validates, the
    /// returned sibling does not, and neither does a cycle that does not
    /// close.
    #[test]
    fn a_watched_cycle_is_validated_for_the_watched_invocation_only() {
        use liveness::FairTarget::{Start, Step};
        let ir = lower(
            "system Gate { slots: int = 1; command enter() when slots > 0 = { slots' = slots - 1; } }
             system Job { started: int = 0;
               command run() when started < 2 { started' = started + 1; Gate::enter(); } }",
        );
        let roots = vec![ProcessRoot {
            system: "Job".into(),
            command: "run".into(),
            args: vec![],
        }];
        let config = ProcessExecutionConfig {
            slots_per_entity: 1,
            max_boundaries: 16,
            max_live_roots: 4,
            max_call_depth: 8,
        };
        let start = || ProcessScheduleStep::Start {
            system: "Job".into(),
            command: "run".into(),
            args: vec![],
            alternative: 0,
        };
        let resume = |invocation| ProcessScheduleStep::Resume {
            invocation,
            alternative: 0,
        };
        // Both admitted and both written; #0 enters the gate and returns.
        let mut schedule = vec![start(), start(), resume(0), resume(1)];
        while !execute_process_schedule(&ir, &schedule)
            .unwrap()
            .completed
            .contains(&0)
        {
            schedule.push(resume(0));
            assert!(schedule.len() < 10, "#0 must return");
        }
        // #1 now waits at the disabled gate; the cycle idles.
        assert!(execute_process_schedule(&ir, &[&schedule[..], &[resume(1)]].concat()).is_err());
        let loop_start = schedule.len();
        schedule.push(ProcessScheduleStep::Idle);
        let operation = ("Job".to_owned(), "run".to_owned());
        let fairness = fairness_of("Job", "run", &[(Start, false), (Step, false)]);
        let validate = |schedule: &[ProcessScheduleStep], loop_start, watched| {
            liveness::validate_watched_cycle(
                &ir, &config, schedule, loop_start, &operation, watched, 8, &roots, &fairness,
            )
        };
        assert_eq!(validate(&schedule, loop_start, 1), Ok(()));
        let sibling = validate(&schedule, loop_start, 0).unwrap_err();
        assert!(sibling.contains("#0"), "{sibling}");
        // A cycle that starts before #0 returns does not close.
        let open = validate(&schedule, loop_start - 1, 1).unwrap_err();
        assert!(open.contains("does not return"), "{open}");
    }

    /// A lasso whose cycle does not return to its entry configuration is
    /// rejected; the same schedule with the cycle placed where it closes is
    /// accepted.
    #[test]
    fn a_lasso_that_does_not_close_is_rejected() {
        let ir = lower(PAYMENTS);
        let roots = vec![ProcessRoot {
            system: "Payments".into(),
            command: "processNext".into(),
            args: vec![],
        }];
        let config = ProcessExecutionConfig {
            slots_per_entity: 1,
            max_boundaries: 8,
            max_live_roots: 2,
            max_call_depth: 8,
        };
        let schedule = vec![
            ProcessScheduleStep::Start {
                system: "Payments".into(),
                command: "processNext".into(),
                args: vec![],
                alternative: 0,
            },
            ProcessScheduleStep::Resume {
                invocation: 0,
                alternative: 0,
            },
            ProcessScheduleStep::Idle,
        ];
        let validate = |loop_start| {
            liveness::validate_cycle_fairness(&ir, &roots, &config, 8, &schedule, loop_start, &[])
        };
        assert!(validate(2).is_ok());
        for open in [0, 1] {
            let error = validate(open).unwrap_err();
            assert!(error.contains("does not return to its entry"), "{error}");
        }
        assert!(validate(3).unwrap_err().contains("empty cycle"));
    }

    #[test]
    fn scene_search_orders_events_and_lets_unordered_ones_overlap() {
        let ir = lower(
            "system Bank { a: int = 10; b: int = 0;
               command transfer() when a >= 10 { a' = a - 10; b' = b + 10; }
               query total() = a + b; }
             scene s { given { let k = Bank {}; } when { k.transfer(); } then { assert k.total() == 0; } }",
        );
        let transfer = || ProcessRoot {
            system: "Bank".into(),
            command: "transfer".into(),
            args: vec![],
        };
        let config = ProcessExecutionConfig {
            slots_per_entity: 1,
            max_boundaries: 64,
            max_live_roots: 2,
            max_call_depth: 64,
        };
        let overdrawn = [IRExpr::BinOp {
            op: "OpEq".into(),
            left: Box::new(IRExpr::Var {
                name: "a".into(),
                ty: IRType::Int,
                span: None,
            }),
            right: Box::new(IRExpr::Lit {
                ty: IRType::Int,
                value: LitVal::Int { value: -10 },
                span: None,
            }),
            ty: IRType::Bool,
            span: None,
        }];
        let events = [transfer(), transfer()];
        // In sequence the second admission sees the first debit: disabled.
        assert!(matches!(
            find_scene_run(process_model_with_capacity(&ir, config.slots_per_entity).unwrap(), &events, &[vec![], vec![0]], &config, 8, &overdrawn),
            Ok(SceneSearch::Unwitnessed { completed: 0, ref never_admitted, .. })
                if never_admitted == &[1]
        ));
        // Unordered, both are admitted before either debits.
        let Ok(SceneSearch::Witness { trace, .. }) = find_scene_run(
            process_model_with_capacity(&ir, config.slots_per_entity).unwrap(),
            &events,
            &[vec![], vec![]],
            &config,
            8,
            &overdrawn,
        ) else {
            panic!("overlapping admissions must witness the overdraft");
        };
        assert_eq!(trace.completed.len(), 2);
        // The scene's `k.total()` was inlined to the query body over the
        // alias's fields; no field named `total` remains.
        let assertion = format!("{:?}", ir.scenes[0].assertions[0]);
        assert!(!assertion.contains("\"total\""), "{assertion}");
        assert!(
            assertion.contains("\"a\"") && assertion.contains("\"b\""),
            "{assertion}"
        );
    }
}

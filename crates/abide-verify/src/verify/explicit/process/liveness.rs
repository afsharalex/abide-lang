//! Liveness of system claims over interleavable operations.
//!
//! The reachable configurations (shared state plus live frames) are built
//! breadth-first within the scope, in product with one monitor per liveness
//! pattern. A violation is a reachable cycle that keeps a monitor pending
//! and is fair. Idle (stuttering) is a self-loop of every expanded
//! configuration when the claim admits it.
//!
//! Fairness targets are explicit and opt-in:
//!
//! - start of `X` (from `fair X` and `fair* X`): an eligible root
//!   invocation of `X` starts;
//! - step of `X` (from `fair* X`): each live invocation of `X`, including a
//!   nested one, takes its next enabled boundary.
//!
//! `fair* X` contributes both targets as separate constraints, so a stream
//! of new starts never discharges a live invocation's step obligation and
//! steps of a sibling never discharge it either.
//!
//! Completion is never scheduled on its own, and a continuation blocked at
//! a disabled call is not enabled, so fairness cannot make it return.
//!
//! Invocations are identified by their frame stack. A stack that is never
//! resumed keeps its content, and stacks with equal content are
//! interchangeable, so a walk that resumes a stack of content `F` can be
//! realized resuming every live stack of content `F` in turn. Fairness of
//! each continuation is therefore decided per content, which keeps the
//! classical strongly-connected-component refinement exact. The exception is
//! a return claim (`assert returns X;`): the product also tracks the watched
//! invocation by stack position and frame depth, and the watched stack's
//! steps are a fairness decision of their own, so an identical sibling never
//! serves it. Configurations
//! cut by a scope limit or left at the depth are never part of a cycle, so
//! no cycle relies on unexplored behavior; their presence only prevents a
//! proof.
use super::*;

pub(crate) use abide_core::operation::FairTarget;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ProcessFairness {
    pub system: String,
    pub command: String,
    pub target: FairTarget,
    pub strong: bool,
}

/// One liveness monitor: after `trigger` holds, `response` must eventually
/// hold (`oneshot`: once satisfied, satisfied forever).
#[derive(Clone, Debug)]
pub(crate) struct LivenessMonitor {
    pub trigger: IRExpr,
    pub response: IRExpr,
    pub oneshot: bool,
    /// The call-site obligations of the helpers `response` calls, each a
    /// state predicate named by its helper. They must hold wherever the
    /// monitor evaluates the response: when it is triggered and while it is
    /// pending.
    pub obligations: Vec<(String, IRExpr)>,
}

pub(crate) struct ProcessLivenessScope<'p> {
    pub roots: Vec<ProcessRoot>,
    pub config: ProcessExecutionConfig,
    pub max_alternatives: usize,
    /// State properties checked at every configuration (safety parts).
    pub properties: &'p [IRExpr],
    pub monitors: &'p [LivenessMonitor],
    pub fairness: &'p [ProcessFairness],
    /// Idle self-loops (stuttering); without them a configuration with no
    /// transition is a deadlock.
    pub stutter: bool,
    /// A return claim: every admitted invocation of this operation
    /// eventually reaches its own completion.
    pub returns: Option<(String, String)>,
}

/// How one fairness assumption behaves on the reported cycle.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct CycleFairness {
    pub fairness: ProcessFairness,
    pub enabled: bool,
    pub taken: bool,
}

#[derive(Debug)]
pub(crate) enum ProcessLivenessOutcome {
    /// A state property fails at a reached configuration.
    SafetyViolated {
        schedule: Vec<ProcessScheduleStep>,
        trace: Box<ProcessTrace>,
    },
    /// A fair cycle keeps a monitor pending forever. The schedule
    /// is the realized stem followed by one traversal of the cycle; the
    /// trace's state `loop_start` is where the cycle begins and its final
    /// state closes the cycle.
    Violated {
        schedule: Vec<ProcessScheduleStep>,
        trace: Box<ProcessTrace>,
        loop_start: usize,
        fairness: Vec<CycleFairness>,
        /// For a return claim: the invocation admitted in the stem that
        /// stays live, never completing, throughout the cycle.
        watched: Option<usize>,
    },
    Fault {
        schedule: Vec<ProcessScheduleStep>,
        error: ProcessExecutionError,
    },
    /// Monitor `monitor` evaluates its response at a reached configuration
    /// where call-site obligation `obligation` of a helper the response
    /// calls is false.
    OutsideDomain {
        schedule: Vec<ProcessScheduleStep>,
        trace: Box<ProcessTrace>,
        monitor: usize,
        obligation: usize,
    },
    Deadlocked {
        schedule: Vec<ProcessScheduleStep>,
        trace: Box<ProcessTrace>,
        blocked: Vec<BlockedSite>,
    },
    /// Every configuration was expanded with no scope cut and no fair
    /// pending cycle exists.
    Exhausted { configurations: usize },
    /// No fair pending cycle among the expanded configurations; some were
    /// cut by a scope or left at the depth, so this is no proof.
    Checked {
        configurations: usize,
        unexpanded: usize,
        scope_limits: BTreeSet<ProcessScopeLimit>,
    },
    /// A decision has more alternatives than the budget: no claim.
    Incomplete { configurations: usize },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Status {
    Idle,
    Pending,
    Done,
}

/// The watched invocation of a return claim, as a product component.
/// `Pending` names the live stack by its position among the non-empty stacks
/// (the order `Configuration::key` lists them) and the frame by its depth,
/// so an interchangeable sibling of equal content is never taken for it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Watch {
    Off,
    Pending { ordinal: usize, frame: usize },
}

fn live_stacks(configuration: &Configuration) -> impl Iterator<Item = (&usize, &Vec<Frame>)> {
    configuration
        .stacks
        .iter()
        .filter(|(_, stack)| !stack.is_empty())
}

fn ordinal_of(configuration: &Configuration, root: usize) -> Option<usize> {
    live_stacks(configuration).position(|(id, _)| *id == root)
}

fn root_at(configuration: &Configuration, ordinal: usize) -> Option<usize> {
    live_stacks(configuration).nth(ordinal).map(|(id, _)| *id)
}

/// The invocation a pending watch denotes on `configuration`.
fn watched_invocation(configuration: &Configuration, watch: Watch) -> Option<usize> {
    let Watch::Pending { ordinal, frame } = watch else {
        return None;
    };
    let root = root_at(configuration, ordinal)?;
    configuration.stacks.get(&root)?.get(frame).map(|f| f.id)
}

/// Where invocation `id`'s frame is on `configuration`, if it is live.
fn locate(configuration: &Configuration, id: usize) -> Option<Watch> {
    live_stacks(configuration)
        .enumerate()
        .find_map(|(ordinal, (_, stack))| {
            stack
                .iter()
                .position(|frame| frame.id == id)
                .map(|frame| Watch::Pending { ordinal, frame })
        })
}

fn is_operation(invocation: &ProcessInvocation, operation: &(String, String)) -> bool {
    invocation.system == operation.0 && invocation.command == operation.1
}

/// The watches after a move from `before` to `after`. `Off` may start
/// watching any invocation of `operation` the move admitted that is still
/// live (one that completed within the move has already returned). A
/// pending watch follows its own invocation and ends only when that
/// invocation completes: no other completion discharges it.
fn next_watches(
    before: &Configuration,
    after: &Configuration,
    watch: Watch,
    operation: &(String, String),
) -> Result<Vec<Watch>, String> {
    match watch {
        Watch::Off => {
            let mut out = vec![Watch::Off];
            for invocation in &after.trace.invocations[before.trace.invocations.len()..] {
                if is_operation(invocation, operation) && invocation.completed_at.is_none() {
                    out.push(
                        locate(after, invocation.id)
                            .ok_or("an admitted live invocation has no frame")?,
                    );
                }
            }
            Ok(out)
        }
        Watch::Pending { .. } => {
            let id =
                watched_invocation(before, watch).ok_or("the watched invocation has no frame")?;
            if after.trace.invocations[id].completed_at.is_some() {
                return Ok(vec![]);
            }
            Ok(vec![locate(after, id).ok_or(
                "the watched invocation left its stack without completing",
            )?])
        }
    }
}

/// A product edge. `Resume` names the resumed stack by content, and by its
/// position among the live stacks of the source configuration; `watched`
/// marks the stack holding a return claim's watched invocation.
#[derive(Clone, Debug)]
enum Label {
    Idle,
    Start {
        decision: ProcessScheduleStep,
        operation: (String, String),
    },
    Resume {
        operation: (String, String),
        content: String,
        ordinal: usize,
        watched: bool,
        alternative: usize,
        /// The decision taken on the expanded representative.
        decision: ProcessScheduleStep,
    },
}

struct Node {
    configuration: Configuration,
    monitors: Vec<Status>,
    watch: Watch,
    depth: usize,
    /// Expanded without any scope cut or unexplored alternative.
    complete: bool,
    expanded: bool,
    /// Root operations with an admission transition.
    admissible: HashSet<(String, String)>,
    /// Live stacks with a transition: fairness key (see [`step_key`]) and
    /// operation.
    resumable: HashSet<(String, (String, String))>,
    parent: Option<(usize, Label)>,
}

/// The live root stacks in position order (the order of the configuration
/// key).
fn live_roots(configuration: &Configuration) -> Vec<usize> {
    live_stacks(configuration).map(|(root, _)| *root).collect()
}

fn stack_key(stack: &[Frame]) -> String {
    stack.iter().map(Frame::key).collect::<Vec<_>>().join(">")
}

fn invocation_operation(configuration: &Configuration, id: usize) -> Option<(String, String)> {
    configuration
        .trace
        .invocations
        .iter()
        .find(|invocation| invocation.id == id)
        .map(|invocation| (invocation.system.clone(), invocation.command.clone()))
}

/// The operation whose boundary resuming `root`'s stack executes: the frame
/// on top, which is a nested callee while its caller is suspended.
fn executing_operation(configuration: &Configuration, root: usize) -> Option<(String, String)> {
    let top = configuration.stacks.get(&root)?.last()?;
    invocation_operation(configuration, top.id)
}

struct Monitors<'m, 'ir> {
    properties: StateProperties<'m, 'ir>,
    triggers: StateProperties<'m, 'ir>,
    responses: StateProperties<'m, 'ir>,
    /// Per monitor, the call-site obligations of its response.
    obligations: Vec<StateProperties<'m, 'ir>>,
    specs: &'m [LivenessMonitor],
}

/// The monitors' next statuses, or the first response evaluated outside a
/// helper's domain.
enum Advance {
    Next(Vec<Status>),
    OutsideDomain { monitor: usize, obligation: usize },
}

impl Monitors<'_, '_> {
    fn advance(&self, current: &[Status], state: &ExplicitState) -> Result<Advance, DecisionError> {
        let mut next = Vec::with_capacity(current.len());
        for (index, (status, spec)) in current.iter().zip(self.specs).enumerate() {
            if *status == Status::Done {
                next.push(Status::Done);
                continue;
            }
            let trigger = self.triggers.holds_one(index, state)?;
            // The response is evaluated while pending, when triggered and,
            // for a one-shot monitor, until it is first satisfied. Elsewhere
            // its value is not used, and it is not evaluated.
            if *status == Status::Idle && !trigger && !spec.oneshot {
                next.push(Status::Idle);
                continue;
            }
            for obligation in 0..spec.obligations.len() {
                if !self.obligations[index].holds_one(obligation, state)? {
                    return Ok(Advance::OutsideDomain {
                        monitor: index,
                        obligation,
                    });
                }
            }
            let response = self.responses.holds_one(index, state)?;
            next.push(match status {
                Status::Done => Status::Done,
                _ if spec.oneshot && response => Status::Done,
                Status::Pending if response => Status::Idle,
                Status::Pending => Status::Pending,
                Status::Idle if trigger && !response => Status::Pending,
                Status::Idle => Status::Idle,
            });
        }
        Ok(Advance::Next(next))
    }
}

pub(crate) fn check_process_liveness(
    ir: &IRProgram,
    scope: &ProcessLivenessScope<'_>,
) -> Result<ProcessLivenessOutcome, ProcessExecutionError> {
    if scope.max_alternatives == 0 {
        return Err(DecisionError::input(
            "process liveness scope must explore at least one alternative per decision",
        )
        .into_execution(None, None));
    }
    let (model, state) = process_model_with_capacity(ir, scope.config.slots_per_entity)
        .map_err(|message| DecisionError::from(message).into_execution(None, None))?;
    for root in &scope.roots {
        root_invocation(&model, &root.system, &root.command, &root.args)
            .map_err(|error| error.into_execution(None, Some(root_step(root, 0))))?;
    }
    for fairness in scope.fairness {
        let index = operation_index(&model, &fairness.system, &fairness.command)
            .map_err(|error| error.into_execution(None, None))?;
        if fairness.target == FairTarget::Step
            && model.steps[index].step.body_kind != OperationBodyKind::Process
        {
            return Err(DecisionError::input(format!(
                "{} of {}::{} targets an atomic operation, which has no separately schedulable body step",
                fairness.target.describe(fairness.strong),
                fairness.system,
                fairness.command,
            ))
            .into_execution(None, None));
        }
    }
    if let Some((system, command)) = &scope.returns {
        operation_index(&model, system, command)
            .map_err(|error| error.into_execution(None, None))?;
    }
    let footprints = footprint::infer(&model);
    let triggers: Vec<IRExpr> = scope.monitors.iter().map(|m| m.trigger.clone()).collect();
    let responses: Vec<IRExpr> = scope.monitors.iter().map(|m| m.response.clone()).collect();
    let obligations: Vec<Vec<IRExpr>> = scope
        .monitors
        .iter()
        .map(|m| m.obligations.iter().map(|(_, expr)| expr.clone()).collect())
        .collect();
    let mut state = state;
    state
        .completions
        .register(
            &model,
            scope
                .properties
                .iter()
                .chain(&triggers)
                .chain(&responses)
                .chain(obligations.iter().flatten()),
        )
        .map_err(|reason| DecisionError::from(reason).into_execution(None, None))?;
    let monitors = Monitors {
        properties: StateProperties::new(&model, scope.properties),
        triggers: StateProperties::new(&model, &triggers),
        responses: StateProperties::new(&model, &responses),
        obligations: obligations
            .iter()
            .map(|exprs| StateProperties::new(&model, exprs))
            .collect(),
        specs: scope.monitors,
    };
    let fail = |error: DecisionError, configuration: &Configuration| {
        error.into_execution(Some(Box::new(configuration.trace.clone())), None)
    };
    let initial = Configuration::initial(&model, state, &scope.config);
    if !monitors
        .properties
        .holds(&initial.state)
        .map_err(|e| fail(e, &initial))?
    {
        return Ok(ProcessLivenessOutcome::SafetyViolated {
            schedule: vec![],
            trace: Box::new(initial.trace),
        });
    }
    let start = match monitors
        .advance(&vec![Status::Idle; scope.monitors.len()], &initial.state)
        .map_err(|e| fail(e, &initial))?
    {
        Advance::Next(start) => start,
        Advance::OutsideDomain {
            monitor,
            obligation,
        } => {
            return Ok(ProcessLivenessOutcome::OutsideDomain {
                schedule: vec![],
                trace: Box::new(initial.trace),
                monitor,
                obligation,
            })
        }
    };
    let mut nodes = vec![Node {
        configuration: initial,
        monitors: start,
        watch: Watch::Off,
        depth: 0,
        complete: false,
        expanded: false,
        admissible: HashSet::new(),
        resumable: HashSet::new(),
        parent: None,
    }];
    let mut index_of: HashMap<(String, Vec<Status>, Watch), usize> = HashMap::from([(
        (
            nodes[0].configuration.key(),
            nodes[0].monitors.clone(),
            Watch::Off,
        ),
        0,
    )]);
    let mut edges: Vec<Vec<(usize, Label)>> = vec![Vec::new()];
    let mut scope_limits = BTreeSet::new();
    let mut incomplete = false;
    let mut cursor = 0;
    while cursor < nodes.len() {
        let current = cursor;
        cursor += 1;
        if nodes[current].depth >= scope.config.max_boundaries {
            continue;
        }
        let depth = nodes[current].depth;
        let configuration = nodes[current].configuration.clone();
        let mut complete = true;
        let mut moves = false;
        let mut out = Vec::new();
        let mut admissible = HashSet::new();
        let mut resumable = HashSet::new();
        for decision in decision_sites(&configuration, &scope.roots) {
            let (operation, content) = match &decision {
                ProcessScheduleStep::Start {
                    system, command, ..
                } => ((system.clone(), command.clone()), None),
                ProcessScheduleStep::Resume { invocation, .. } => {
                    // The boundary belongs to the frame on top of the stack:
                    // a nested callee runs on its caller's stack.
                    let operation =
                        executing_operation(&configuration, *invocation).ok_or_else(|| {
                            fail("a live invocation has no record".into(), &configuration)
                        })?;
                    let ordinal = ordinal_of(&configuration, *invocation).ok_or_else(|| {
                        fail("a live invocation has no stack".into(), &configuration)
                    })?;
                    let watched = matches!(
                        nodes[current].watch,
                        Watch::Pending { ordinal: w, .. } if w == ordinal
                    );
                    (
                        operation,
                        Some((
                            stack_key(&configuration.stacks[invocation]),
                            ordinal,
                            watched,
                        )),
                    )
                }
                ProcessScheduleStep::Idle => continue,
            };
            let mut alternative = 0;
            loop {
                let request = decision.with_alternative(alternative);
                let mut successor = configuration.clone();
                let applied = apply_decision(
                    &model,
                    &footprints,
                    &mut successor,
                    depth,
                    &request,
                    &scope.config,
                );
                if alternative == scope.max_alternatives {
                    match applied {
                        Err(error) if error.kind == ProcessErrorKind::Unsupported => {
                            return Err(error
                                .into_execution(Some(Box::new(successor.trace)), Some(request)));
                        }
                        Err(error) if matches!(error.kind, ProcessErrorKind::NoTransition(_)) => {}
                        _ => {
                            incomplete = true;
                            complete = false;
                        }
                    }
                    break;
                }
                match applied {
                    Ok(()) => {
                        moves = true;
                        match &content {
                            None => admissible.insert(operation.clone()),
                            Some((content, _, watched)) => {
                                resumable.insert((step_key(content, *watched), operation.clone()))
                            }
                        };
                        if !monitors
                            .properties
                            .holds(&successor.state)
                            .map_err(|e| fail(e, &successor))?
                        {
                            let mut schedule = schedule_to(&nodes, current);
                            schedule.push(request);
                            return Ok(ProcessLivenessOutcome::SafetyViolated {
                                schedule,
                                trace: Box::new(successor.trace),
                            });
                        }
                        let statuses = match monitors
                            .advance(&nodes[current].monitors, &successor.state)
                            .map_err(|e| fail(e, &successor))?
                        {
                            Advance::Next(statuses) => statuses,
                            Advance::OutsideDomain {
                                monitor,
                                obligation,
                            } => {
                                let mut schedule = schedule_to(&nodes, current);
                                schedule.push(request);
                                return Ok(ProcessLivenessOutcome::OutsideDomain {
                                    schedule,
                                    trace: Box::new(successor.trace),
                                    monitor,
                                    obligation,
                                });
                            }
                        };
                        let label = match &content {
                            None => Label::Start {
                                decision: request.clone(),
                                operation: operation.clone(),
                            },
                            Some((content, ordinal, watched)) => Label::Resume {
                                operation: operation.clone(),
                                content: content.clone(),
                                ordinal: *ordinal,
                                watched: *watched,
                                alternative,
                                decision: request.clone(),
                            },
                        };
                        let watches = match &scope.returns {
                            None => vec![nodes[current].watch],
                            Some(watched) => next_watches(
                                &configuration,
                                &successor,
                                nodes[current].watch,
                                watched,
                            )
                            .map_err(|message| fail(message.into(), &successor))?,
                        };
                        let successor_key = successor.key();
                        for watch in watches {
                            let key = (successor_key.clone(), statuses.clone(), watch);
                            let target = match index_of.get(&key) {
                                Some(target) => *target,
                                None => {
                                    nodes.push(Node {
                                        configuration: successor.clone(),
                                        monitors: statuses.clone(),
                                        watch,
                                        depth: depth + 1,
                                        complete: false,
                                        expanded: false,
                                        admissible: HashSet::new(),
                                        resumable: HashSet::new(),
                                        parent: Some((current, label.clone())),
                                    });
                                    edges.push(Vec::new());
                                    index_of.insert(key, nodes.len() - 1);
                                    nodes.len() - 1
                                }
                            };
                            out.push((target, label.clone()));
                        }
                    }
                    Err(error) => match error.kind {
                        ProcessErrorKind::NoTransition(_) => break,
                        ProcessErrorKind::ScopeLimit(limit) => {
                            scope_limits.insert(limit);
                            complete = false;
                            break;
                        }
                        ProcessErrorKind::Fault(_) => {
                            let mut schedule = schedule_to(&nodes, current);
                            schedule.push(request.clone());
                            return Ok(ProcessLivenessOutcome::Fault {
                                schedule,
                                error: error
                                    .into_execution(Some(Box::new(successor.trace)), Some(request)),
                            });
                        }
                        ProcessErrorKind::Input | ProcessErrorKind::Unsupported => {
                            return Err(error
                                .into_execution(Some(Box::new(successor.trace)), Some(request)));
                        }
                    },
                }
                alternative += 1;
            }
        }
        if !scope.stutter && !moves && complete {
            let blocked = deadlock_sites(
                &model,
                &footprints,
                &configuration,
                &scope.roots,
                &scope.config,
                depth,
            )
            .map_err(|message| fail(message.into(), &configuration))?;
            return Ok(ProcessLivenessOutcome::Deadlocked {
                schedule: schedule_to(&nodes, current),
                trace: Box::new(configuration.trace),
                blocked,
            });
        }
        if scope.stutter {
            out.push((current, Label::Idle));
        }
        let node = &mut nodes[current];
        node.expanded = true;
        node.complete = complete;
        node.admissible = admissible;
        node.resumable = resumable;
        edges[current] = out;
    }
    if incomplete {
        return Ok(ProcessLivenessOutcome::Incomplete {
            configurations: nodes.len(),
        });
    }
    let settled = |n: usize| nodes[n].expanded && nodes[n].complete;
    let mut pending_sets: Vec<HashSet<usize>> = (0..scope.monitors.len())
        .map(|monitor| {
            (0..nodes.len())
                .filter(|&n| settled(n) && nodes[n].monitors[monitor] == Status::Pending)
                .collect()
        })
        .collect();
    if scope.returns.is_some() {
        pending_sets.push(
            (0..nodes.len())
                .filter(|&n| settled(n) && nodes[n].watch != Watch::Off)
                .collect(),
        );
    }
    for candidates in pending_sets {
        if let Some(component) = fair_component(&nodes, &edges, candidates, scope.fairness) {
            let entry = *component
                .iter()
                .min_by_key(|&&n| (nodes[n].depth, n))
                .ok_or_else(|| fail("an empty fair component".into(), &nodes[0].configuration))?;
            let walk = closed_walk(&nodes, &edges, &component, entry, scope.fairness)
                .map_err(|message| fail(message.into(), &nodes[entry].configuration))?;
            let stem = labels_to(&nodes, entry);
            let loop_start = stem.len();
            let (schedule, trace, watched) = realize(
                &model,
                &footprints,
                &scope.config,
                &nodes,
                &stem,
                &walk,
                entry,
                scope.returns.as_ref(),
            )
            .map_err(|message| fail(message.into(), &nodes[entry].configuration))?;
            return certified_violation(ir, scope, schedule, trace, loop_start, watched)
                .map_err(|message| fail(message.into(), &nodes[entry].configuration));
        }
    }
    let unexpanded = nodes
        .iter()
        .filter(|node| !node.expanded || !node.complete)
        .count();
    Ok(if unexpanded == 0 {
        ProcessLivenessOutcome::Exhausted {
            configurations: nodes.len(),
        }
    } else {
        ProcessLivenessOutcome::Checked {
            configurations: nodes.len(),
            unexpanded,
            scope_limits,
        }
    })
}

/// Construct a violation only after independently replaying the proposed cycle.
pub(super) fn certified_violation(
    ir: &IRProgram,
    scope: &ProcessLivenessScope<'_>,
    schedule: Vec<ProcessScheduleStep>,
    trace: ProcessTrace,
    loop_start: usize,
    watched: Option<usize>,
) -> Result<ProcessLivenessOutcome, String> {
    // Independently: the watched invocation is admitted in the stem,
    // stays live without completing through the cycle and two
    // repetitions of it, and is in the same place when it closes.
    if let (Some(operation), Some(watched)) = (&scope.returns, watched) {
        validate_watched_cycle(
            ir,
            &scope.config,
            &schedule,
            loop_start,
            operation,
            watched,
            scope.max_alternatives,
            &scope.roots,
            scope.fairness,
        )?;
    }
    // Independently: the realized cycle must satisfy every fairness
    // assumption, and its analysis is recomputed by re-execution.
    let fairness = validate_cycle_fairness(
        ir,
        &scope.roots,
        &scope.config,
        scope.max_alternatives,
        &schedule,
        loop_start,
        scope.fairness,
    )?;
    Ok(ProcessLivenessOutcome::Violated {
        schedule,
        trace: Box::new(trace),
        loop_start,
        fairness,
        watched,
    })
}

/// Independently re-execute `schedule` and decide, for every fairness
/// assumption and every decision it constrains, whether the cycle starting
/// at state `loop_start` is fair: a weakly fair decision enabled at every
/// cycle state, or a strongly fair one enabled at some cycle state, must be
/// taken in the cycle. A continuation is attributed to the frame whose
/// boundary executes. Step fairness is also decided per invocation: the
/// lasso repeats its decisions by stack position, so a live stack that the
/// cycle never resumes and that ends the cycle at its starting position is
/// never resumed in any repetition; resuming a sibling of identical content
/// does not serve it. Returns how each assumption behaves on the cycle, or
/// why the cycle violates one.
pub(crate) fn validate_cycle_fairness(
    ir: &IRProgram,
    roots: &[ProcessRoot],
    config: &ProcessExecutionConfig,
    max_alternatives: usize,
    schedule: &[ProcessScheduleStep],
    loop_start: usize,
    fairness: &[ProcessFairness],
) -> Result<Vec<CycleFairness>, String> {
    if loop_start >= schedule.len() {
        return Err("the reported lasso has an empty cycle".into());
    }
    let (model, state) = process_model_with_capacity(ir, config.slots_per_entity)?;
    let footprints = footprint::infer(&model);
    let config = ProcessExecutionConfig {
        max_boundaries: schedule.len() + 1,
        ..config.clone()
    };
    let mut configuration = Configuration::initial(&model, state, &config);
    // Per cycle state: the enabled `(operation, content)` decisions, and
    // the decision the cycle takes there.
    let mut enabled: Vec<HashSet<Decision>> = Vec::new();
    let mut taken: Vec<Option<Decision>> = Vec::new();
    // Per cycle state: the root stacks whose resumption is enabled; the
    // stacks the cycle resumes; and the stacks live at the cycle entry.
    let mut resumable: Vec<HashSet<usize>> = Vec::new();
    let mut resumed: HashSet<usize> = HashSet::new();
    let mut entry_stacks: Vec<(usize, Option<(String, String)>)> = Vec::new();
    let mut entry = None;
    for (index, decision) in schedule.iter().enumerate() {
        if index == loop_start {
            entry = Some(configuration.key());
            entry_stacks = live_roots(&configuration)
                .into_iter()
                .map(|root| (root, executing_operation(&configuration, root)))
                .collect();
        }
        if index >= loop_start {
            if let ProcessScheduleStep::Resume { invocation, .. } = decision {
                resumed.insert(*invocation);
            }
            let mut stacks_here = HashSet::new();
            let mut here = HashSet::new();
            for site in decision_sites(&configuration, roots) {
                let Some(key) = decision_key(&configuration, &site) else {
                    continue;
                };
                for alternative in 0..max_alternatives {
                    let mut probe = configuration.clone();
                    match apply_decision(
                        &model,
                        &footprints,
                        &mut probe,
                        index,
                        &site.with_alternative(alternative),
                        &config,
                    ) {
                        Ok(()) => {
                            if let ProcessScheduleStep::Resume { invocation, .. } = &site {
                                stacks_here.insert(*invocation);
                            }
                            here.insert(key);
                            break;
                        }
                        Err(error) if matches!(error.kind, ProcessErrorKind::NoTransition(_)) => {
                            break;
                        }
                        Err(error) if matches!(error.kind, ProcessErrorKind::ScopeLimit(_)) => {
                            break;
                        }
                        Err(_) => {}
                    }
                }
            }
            enabled.push(here);
            resumable.push(stacks_here);
            taken.push(decision_key(&configuration, decision));
        }
        apply_decision(
            &model,
            &footprints,
            &mut configuration,
            index,
            decision,
            &config,
        )
        .map_err(|error| format!("the lasso does not replay: {}", error.message))?;
    }
    if entry.as_deref() != Some(configuration.key().as_str()) {
        return Err("the lasso cycle does not return to its entry".into());
    }
    let exit_stacks = live_roots(&configuration);
    let mut analysis = Vec::with_capacity(fairness.len());
    for constraint in fairness {
        if constraint.target == FairTarget::Step {
            let operation = (constraint.system.clone(), constraint.command.clone());
            for (position, (root, executing)) in entry_stacks.iter().enumerate() {
                if executing.as_ref() != Some(&operation)
                    || resumed.contains(root)
                    || exit_stacks.get(position) != Some(root)
                {
                    continue;
                }
                let states = resumable.iter().filter(|here| here.contains(root)).count();
                let everywhere = states == resumable.len();
                if states > 0 && (constraint.strong || everywhere) {
                    let invocation = configuration
                        .stacks
                        .get(root)
                        .and_then(|stack| stack.last())
                        .map_or(*root, |frame| frame.id);
                    return Err(format!(
                        "the reported cycle violates {} of {}::{}: invocation #{invocation} stays enabled {} and is never resumed (progress by another invocation does not serve it)",
                        constraint.target.describe(constraint.strong),
                        constraint.system,
                        constraint.command,
                        if everywhere { "throughout the cycle" } else { "on the cycle" },
                    ));
                }
            }
        }
        let serves = |key: &Decision| {
            key.target == constraint.target
                && key.operation == (constraint.system.clone(), constraint.command.clone())
        };
        let decisions: HashSet<&Decision> =
            enabled.iter().flatten().filter(|k| serves(k)).collect();
        // Each collected decision is enabled at some cycle state.
        for decision in &decisions {
            let everywhere = enabled.iter().all(|here| here.contains(*decision));
            let took = taken.iter().flatten().any(|key| key == *decision);
            if !took && (constraint.strong || everywhere) {
                return Err(format!(
                    "the reported cycle violates {} of {}::{}: a decision stays enabled {} and is never taken",
                    constraint.target.describe(constraint.strong),
                    constraint.system,
                    constraint.command,
                    if everywhere { "throughout the cycle" } else { "on the cycle" },
                ));
            }
        }
        analysis.push(CycleFairness {
            fairness: constraint.clone(),
            enabled: !decisions.is_empty(),
            taken: taken.iter().flatten().any(serves),
        });
    }
    Ok(analysis)
}

/// A fairness-relevant decision: admission of an operation, or resuming a
/// stack of a given content whose top frame runs the operation.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct Decision {
    target: FairTarget,
    operation: (String, String),
    content: Option<String>,
}

fn decision_key(configuration: &Configuration, decision: &ProcessScheduleStep) -> Option<Decision> {
    match decision {
        ProcessScheduleStep::Start {
            system, command, ..
        } => Some(Decision {
            target: FairTarget::Start,
            operation: (system.clone(), command.clone()),
            content: None,
        }),
        ProcessScheduleStep::Resume { invocation, .. } => Some(Decision {
            target: FairTarget::Step,
            operation: executing_operation(configuration, *invocation)?,
            content: Some(stack_key(configuration.stacks.get(invocation)?)),
        }),
        ProcessScheduleStep::Idle => None,
    }
}

/// Labels from the initial node to `target` along BFS parents.
fn labels_to(nodes: &[Node], target: usize) -> Vec<(usize, usize, Label)> {
    let mut path = Vec::new();
    let mut current = target;
    while let Some((parent, label)) = &nodes[current].parent {
        path.push((*parent, current, label.clone()));
        current = *parent;
    }
    path.reverse();
    path
}

/// The supplied schedule reaching `target`; representatives of BFS parents
/// are the configurations the decisions were taken on, so their invocation
/// handles are valid along this path.
fn schedule_to(nodes: &[Node], target: usize) -> Vec<ProcessScheduleStep> {
    let mut steps = Vec::new();
    let mut current = target;
    while let Some((parent, label)) = &nodes[current].parent {
        steps.push(match label {
            Label::Idle => ProcessScheduleStep::Idle,
            Label::Start { decision, .. } | Label::Resume { decision, .. } => decision.clone(),
        });
        current = *parent;
    }
    steps.reverse();
    steps
}

/// The fairness-relevant decisions enabled at a node: admission of the
/// target operation, or each resumable stack content of it.
fn enabled_at<'n>(
    node: &'n Node,
    fairness: &'n ProcessFairness,
) -> Box<dyn Iterator<Item = Option<String>> + 'n> {
    let operation = (fairness.system.clone(), fairness.command.clone());
    match fairness.target {
        FairTarget::Start => Box::new(
            node.admissible
                .contains(&operation)
                .then_some(None)
                .into_iter(),
        ),
        FairTarget::Step => Box::new(
            node.resumable
                .iter()
                .filter(move |(_, op)| *op == operation)
                .map(|(content, _)| Some(content.clone())),
        ),
    }
}

/// Whether `label` takes the decision `fairness` constrains (any content
/// for continuation).
fn label_serves(label: &Label, fairness: &ProcessFairness) -> bool {
    let target = (fairness.system.as_str(), fairness.command.as_str());
    match (label, fairness.target) {
        (Label::Start { operation, .. }, FairTarget::Start)
        | (Label::Resume { operation, .. }, FairTarget::Step) => {
            (operation.0.as_str(), operation.1.as_str()) == target
        }
        _ => false,
    }
}

/// The step decision a resume takes, for fairness: stacks of equal content
/// are interchangeable, except the stack holding the watched invocation of a
/// return claim, whose steps a sibling never serves.
fn step_key(content: &str, watched: bool) -> String {
    if watched {
        format!("{content}#watched")
    } else {
        content.to_owned()
    }
}

/// Whether `label` takes the specific decision `(fairness, content)`.
fn label_takes(label: &Label, fairness: &ProcessFairness, content: &Option<String>) -> bool {
    label_serves(label, fairness)
        && match (label, content) {
            (
                Label::Resume {
                    content: taken,
                    watched,
                    ..
                },
                Some(content),
            ) => step_key(taken, *watched) == *content,
            (Label::Start { .. }, None) => true,
            _ => false,
        }
}

fn has_cycle(component: &HashSet<usize>, edges: &[Vec<(usize, Label)>]) -> bool {
    component.len() > 1
        || component
            .iter()
            .any(|&n| edges[n].iter().any(|(target, _)| *target == n))
}

/// A strongly connected set of `candidates` containing a cycle that visits
/// all of it and is fair, by Emerson–Lei refinement: a weakly fair decision
/// enabled throughout and never taken rules the component out; a strongly
/// fair one enabled somewhere and never taken removes its enabling nodes.
fn fair_component(
    nodes: &[Node],
    edges: &[Vec<(usize, Label)>],
    candidates: HashSet<usize>,
    fairness: &[ProcessFairness],
) -> Option<HashSet<usize>> {
    let mut work = vec![candidates];
    while let Some(set) = work.pop() {
        'components: for component in components(edges, &set) {
            if !has_cycle(&component, edges) {
                continue;
            }
            let inner: Vec<&Label> = component
                .iter()
                .flat_map(|&n| edges[n].iter())
                .filter(|(target, _)| component.contains(target))
                .map(|(_, label)| label)
                .collect();
            for constraint in fairness {
                let decisions: HashSet<Option<String>> = component
                    .iter()
                    .flat_map(|&n| enabled_at(&nodes[n], constraint))
                    .collect();
                for decision in decisions {
                    if inner
                        .iter()
                        .any(|label| label_takes(label, constraint, &decision))
                    {
                        continue;
                    }
                    let enabling: HashSet<usize> = component
                        .iter()
                        .copied()
                        .filter(|&n| enabled_at(&nodes[n], constraint).any(|d| d == decision))
                        .collect();
                    if constraint.strong {
                        work.push(component.difference(&enabling).copied().collect());
                        continue 'components;
                    }
                    if enabling.len() == component.len() {
                        continue 'components;
                    }
                }
            }
            return Some(component);
        }
    }
    None
}

/// Tarjan over the edges restricted to `subset`.
fn components(edges: &[Vec<(usize, Label)>], subset: &HashSet<usize>) -> Vec<HashSet<usize>> {
    struct State<'a> {
        edges: &'a [Vec<(usize, Label)>],
        subset: &'a HashSet<usize>,
        index: usize,
        indices: HashMap<usize, usize>,
        low: HashMap<usize, usize>,
        stack: Vec<usize>,
        on_stack: HashSet<usize>,
        out: Vec<HashSet<usize>>,
    }
    fn visit(s: &mut State<'_>, node: usize) {
        s.indices.insert(node, s.index);
        s.low.insert(node, s.index);
        s.index += 1;
        s.stack.push(node);
        s.on_stack.insert(node);
        for (next, _) in &s.edges[node] {
            if !s.subset.contains(next) {
                continue;
            }
            if !s.indices.contains_key(next) {
                visit(s, *next);
                let low = s.low[&node].min(s.low[next]);
                s.low.insert(node, low);
            } else if s.on_stack.contains(next) {
                let low = s.low[&node].min(s.indices[next]);
                s.low.insert(node, low);
            }
        }
        if s.low[&node] == s.indices[&node] {
            let mut component = HashSet::new();
            while let Some(popped) = s.stack.pop() {
                s.on_stack.remove(&popped);
                component.insert(popped);
                if popped == node {
                    break;
                }
            }
            s.out.push(component);
        }
    }
    let mut state = State {
        edges,
        subset,
        index: 0,
        indices: HashMap::new(),
        low: HashMap::new(),
        stack: Vec::new(),
        on_stack: HashSet::new(),
        out: Vec::new(),
    };
    let mut ordered: Vec<usize> = subset.iter().copied().collect();
    ordered.sort_unstable();
    for node in ordered {
        if !state.indices.contains_key(&node) {
            visit(&mut state, node);
        }
    }
    state.out
}

/// A closed walk from `entry` inside `component` that visits every node and
/// takes, for every fairness decision taken somewhere in the component, one
/// edge taking it. Each step is `(from, to, label)`.
fn closed_walk(
    nodes: &[Node],
    edges: &[Vec<(usize, Label)>],
    component: &HashSet<usize>,
    entry: usize,
    fairness: &[ProcessFairness],
) -> Result<Vec<(usize, usize, Label)>, String> {
    let inside = |n: usize| component.contains(&n);
    let path = |from: usize, to: usize| -> Result<Vec<(usize, usize, Label)>, String> {
        if from == to {
            return Ok(vec![]);
        }
        let mut parent: HashMap<usize, (usize, Label)> = HashMap::new();
        let mut queue = std::collections::VecDeque::from([from]);
        while let Some(node) = queue.pop_front() {
            for (next, label) in &edges[node] {
                if inside(*next) && *next != from && !parent.contains_key(next) {
                    parent.insert(*next, (node, label.clone()));
                    if *next == to {
                        let mut steps = Vec::new();
                        let mut current = to;
                        while current != from {
                            let (previous, label) = parent[&current].clone();
                            steps.push((previous, current, label));
                            current = previous;
                        }
                        steps.reverse();
                        return Ok(steps);
                    }
                    queue.push_back(*next);
                }
            }
        }
        Err("a fair component is not strongly connected".into())
    };
    let mut required: Vec<(usize, usize, Label)> = Vec::new();
    for constraint in fairness {
        let mut served: HashSet<Option<String>> = HashSet::new();
        for &n in component {
            for (target, label) in &edges[n] {
                if !inside(*target) || !label_serves(label, constraint) {
                    continue;
                }
                let decision = match label {
                    Label::Resume {
                        content, watched, ..
                    } => Some(step_key(content, *watched)),
                    _ => None,
                };
                if served.insert(decision) {
                    required.push((n, *target, label.clone()));
                }
            }
        }
    }
    let mut ordered: Vec<usize> = component.iter().copied().collect();
    ordered.sort_unstable_by_key(|&n| (nodes[n].depth, n));
    let mut walk = Vec::new();
    let mut at = entry;
    for (from, to, label) in required {
        walk.extend(path(at, from)?);
        walk.push((from, to, label));
        at = to;
    }
    for node in ordered {
        walk.extend(path(at, node)?);
        at = node;
    }
    walk.extend(path(at, entry)?);
    if walk.is_empty() {
        // A single configuration whose cycle is its self-loop.
        let label = edges[entry]
            .iter()
            .find(|(target, _)| *target == entry)
            .map(|(_, label)| label.clone())
            .ok_or("a fair component without a cycle")?;
        walk.push((entry, entry, label));
    }
    Ok(walk)
}

/// Re-execute the stem and one traversal of the cycle through the
/// supplied-schedule executor, choosing for every edge the concrete
/// decision it denotes (resuming the live stack at the labelled position,
/// which has the labelled content). Each step must reach the edge's
/// configuration and, for a return claim, keep the edge's watch; the cycle
/// must return to its entry configuration. Returns the schedule, the trace
/// and, for a return claim, the watched invocation at the cycle's entry.
#[allow(clippy::too_many_arguments)]
fn realize(
    model: &ExplicitModel<'_>,
    footprints: &[Footprint],
    config: &ProcessExecutionConfig,
    nodes: &[Node],
    stem: &[(usize, usize, Label)],
    walk: &[(usize, usize, Label)],
    entry: usize,
    returns: Option<&(String, String)>,
) -> Result<(Vec<ProcessScheduleStep>, ProcessTrace, Option<usize>), String> {
    let steps = stem.len() + walk.len();
    let config = ProcessExecutionConfig {
        max_boundaries: steps + 1,
        ..config.clone()
    };
    let initial_state = nodes[0].configuration.state.clone();
    let mut configuration = Configuration::initial(model, initial_state, &config);
    let mut schedule = Vec::with_capacity(steps);
    let mut watch = Watch::Off;
    let mut watched = None;
    for (index, (_, to, label)) in stem.iter().chain(walk).enumerate() {
        if index == stem.len() {
            watched = watched_invocation(&configuration, watch);
        }
        let decision = match label {
            Label::Idle => ProcessScheduleStep::Idle,
            Label::Start { decision, .. } => decision.clone(),
            Label::Resume {
                content,
                ordinal,
                alternative,
                ..
            } => {
                let invocation = root_at(&configuration, *ordinal)
                    .filter(|root| stack_key(&configuration.stacks[root]) == *content)
                    .ok_or("the realized lasso has no live stack of the labelled content")?;
                ProcessScheduleStep::Resume {
                    invocation,
                    alternative: *alternative,
                }
            }
        };
        let before = returns.map(|_| configuration.clone());
        apply_decision(
            model,
            footprints,
            &mut configuration,
            index,
            &decision,
            &config,
        )
        .map_err(|error| format!("the lasso does not replay: {}", error.message))?;
        if configuration.key() != nodes[*to].configuration.key() {
            return Err("the lasso replays to a different configuration".into());
        }
        if let (Some(operation), Some(before)) = (returns, before) {
            let options = match label {
                Label::Idle => vec![watch],
                _ => next_watches(&before, &configuration, watch, operation)?,
            };
            if !options.contains(&nodes[*to].watch) {
                return Err("the lasso does not keep the watched invocation".into());
            }
            watch = nodes[*to].watch;
        }
        schedule.push(decision);
    }
    if configuration.key() != nodes[entry].configuration.key() || watch != nodes[entry].watch {
        return Err("the lasso cycle does not return to its entry".into());
    }
    Ok((schedule, configuration.trace, watched))
}

/// Independently re-execute a reported return-claim lasso: invocation
/// `watched` of `operation` is admitted in the stem; it is live and never
/// completes at every state of the cycle; the cycle closes on an equal
/// configuration with the watched frame in the same place; and the cycle
/// replays a second time (resuming stacks by position, as interchangeable
/// stacks are renamed by the first traversal) with the same outcome and
/// satisfying the declared fairness on that repetition too.
#[allow(clippy::too_many_arguments)]
pub(crate) fn validate_watched_cycle(
    ir: &IRProgram,
    config: &ProcessExecutionConfig,
    schedule: &[ProcessScheduleStep],
    loop_start: usize,
    operation: &(String, String),
    watched: usize,
    max_alternatives: usize,
    roots: &[ProcessRoot],
    fairness: &[ProcessFairness],
) -> Result<(), String> {
    if loop_start >= schedule.len() {
        return Err("the reported lasso has an empty cycle".into());
    }
    let (model, state) = process_model_with_capacity(ir, config.slots_per_entity)?;
    let footprints = footprint::infer(&model);
    let cycle = schedule.len() - loop_start;
    let config = ProcessExecutionConfig {
        max_boundaries: schedule.len() + cycle + 1,
        ..config.clone()
    };
    let mut configuration = Configuration::initial(&model, state, &config);
    let mut entry = None;
    // Positions of the resumed stacks in the first traversal of the cycle.
    let mut positions = Vec::with_capacity(cycle);
    let check_live = |configuration: &Configuration| -> Result<Watch, String> {
        if configuration.trace.invocations[watched]
            .completed_at
            .is_some()
        {
            return Err(format!(
                "the watched invocation #{watched} completes within the cycle"
            ));
        }
        locate(configuration, watched).ok_or_else(|| {
            format!("the watched invocation #{watched} is not live throughout the cycle")
        })
    };
    for (index, decision) in schedule.iter().enumerate() {
        if index == loop_start {
            let record = configuration
                .trace
                .invocations
                .get(watched)
                .ok_or_else(|| {
                    format!("the watched invocation #{watched} is not admitted before the cycle")
                })?;
            if !is_operation(record, operation) {
                return Err(format!(
                    "the watched invocation #{watched} is {}::{}, not {}::{}",
                    record.system, record.command, operation.0, operation.1
                ));
            }
            entry = Some((configuration.key(), check_live(&configuration)?));
        }
        if index >= loop_start {
            positions.push(match decision {
                ProcessScheduleStep::Resume { invocation, .. } => Some(
                    ordinal_of(&configuration, *invocation)
                        .ok_or("the cycle resumes a stack that is not live")?,
                ),
                _ => None,
            });
        }
        apply_decision(
            &model,
            &footprints,
            &mut configuration,
            index,
            decision,
            &config,
        )
        .map_err(|error| format!("the lasso does not replay: {}", error.message))?;
        if index >= loop_start {
            check_live(&configuration)?;
        }
    }
    let (key, place) = entry.ok_or("the reported lasso has no cycle entry")?;
    let closes = |configuration: &Configuration| {
        configuration.key() == key && locate(configuration, watched) == Some(place)
    };
    if !closes(&configuration) {
        return Err(
            "the cycle does not return to its entry with the watched invocation in the same place"
                .into(),
        );
    }
    // Second traversal of the cycle.
    let mut repeated = schedule.to_vec();
    for (offset, (decision, position)) in schedule[loop_start..].iter().zip(&positions).enumerate()
    {
        let decision = match (decision, position) {
            (ProcessScheduleStep::Resume { alternative, .. }, Some(position)) => {
                ProcessScheduleStep::Resume {
                    invocation: root_at(&configuration, *position)
                        .ok_or("the repeated cycle has no live stack at a resumed position")?,
                    alternative: *alternative,
                }
            }
            _ => decision.clone(),
        };
        apply_decision(
            &model,
            &footprints,
            &mut configuration,
            schedule.len() + offset,
            &decision,
            &config,
        )
        .map_err(|error| format!("the repeated cycle does not replay: {}", error.message))?;
        check_live(&configuration)?;
        repeated.push(decision);
    }
    if !closes(&configuration) {
        return Err("the repeated cycle does not return to its entry".into());
    }
    validate_cycle_fairness(
        ir,
        roots,
        &config,
        max_alternatives,
        &repeated,
        schedule.len(),
        fairness,
    )
    .map_err(|message| format!("the repeated cycle: {message}"))?;
    Ok(())
}

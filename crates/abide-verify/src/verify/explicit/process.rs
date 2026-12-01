//! Exact supplied-schedule execution; not temporal verification.
//!
//! Frames retain their own locals. Each supplied decision advances exactly one
//! boundary, including admission and void completion. Unsupported execution is
//! an error, never a proof or an implicit atomic replacement.
mod entities;

use super::*;
use crate::ir::types::IRActionMatchScrutinee;
use abide_core::operation::OperationBodyKind;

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

#[derive(Clone, Debug)]
pub struct ProcessExecutionError {
    pub message: String,
    /// Committed prefix, including earlier process writes. No fault successor
    /// or completion is fabricated. Unsupported setup has no prefix.
    pub prefix: Option<Box<ProcessTrace>>,
    pub decision: Option<ProcessScheduleStep>,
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
    let (model, mut state) =
        process_model_with_capacity(ir, config.slots_per_entity).map_err(|message| {
            ProcessExecutionError {
                message,
                prefix: None,
                decision: None,
            }
        })?;
    let mut stacks: BTreeMap<usize, Vec<Frame>> = BTreeMap::new();
    let mut trace = ProcessTrace {
        states: vec![model.witness_state(&state)],
        completed: vec![],
        invocations: vec![],
        events: vec![],
        config: config.clone(),
    };
    for (index, decision) in schedule.iter().enumerate() {
        let result = (|| -> Result<(), String> {
            if index >= config.max_boundaries {
                return Err("process execution boundary limit reached".into());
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
                    let step = operation_index(&model, system, command)?;
                    let operation = &model.steps[step];
                    let values = args
                        .iter()
                        .map(|arg| {
                            witness_to_explicit_value(arg).ok_or_else(|| {
                                "unsupported process argument representation".to_owned()
                            })
                        })
                        .collect::<Result<Vec<_>, _>>()?;
                    let locals = bind_process_arguments(&operation.step.params, values)?;
                    check_admission(&model, &state, step, &locals)?;
                    if operation.step.body_kind == OperationBodyKind::Atomic {
                        let (next, value) =
                            execute_atomic(&model, &state, step, &locals, *alternative)?;
                        let id = record_invocation(&model, &mut trace, step, &locals, None);
                        complete_invocation(&mut trace, id, value, ProcessEventKind::Atomic, 0);
                        state = next;
                        stacks.insert(id, vec![]);
                        trace.completed.push(id);
                    } else {
                        if *alternative != 0 {
                            return Err(
                                "process admission has no alternative at this boundary".into()
                            );
                        }
                        if stacks.values().filter(|s| !s.is_empty()).count()
                            >= config.max_live_roots
                            || config.max_call_depth == 0
                        {
                            return Err("process live invocation limit reached".into());
                        }
                        let id = record_invocation(&model, &mut trace, step, &locals, None);
                        trace.events.push(ProcessEvent {
                            invocation: Some(id),
                            kind: ProcessEventKind::Admission,
                            boundary: 0,
                        });
                        stacks.insert(id, vec![new_frame(&model, step, locals, None, id, &state)]);
                    }
                }
                ProcessScheduleStep::Resume {
                    invocation,
                    alternative,
                } => {
                    let stack = stacks
                        .get_mut(invocation)
                        .filter(|stack| !stack.is_empty())
                        .ok_or_else(|| format!("root invocation {invocation} is not live"))?;
                    if advance(&model, &mut state, stack, *alternative, &mut trace, config)? {
                        trace.completed.push(*invocation);
                    }
                }
            }
            Ok(())
        })();
        if let Err(message) = result {
            return Err(ProcessExecutionError {
                message,
                prefix: Some(Box::new(trace)),
                decision: Some(decision.clone()),
            });
        }
        trace.states.push(model.witness_state(&state));
    }
    Ok(trace)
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
        message,
        prefix: Some(Box::new(actual)),
        decision: None,
    })
}

#[derive(Clone)]
enum Continuation {
    Action(IRAction),
    RestorePattern {
        previous: HashMap<String, ExplicitValue>,
        pattern: crate::ir::types::IRPattern,
    },
}

struct Frame {
    id: usize,
    boundary: usize,
    step: usize,
    pending: VecDeque<Continuation>,
    locals: HashMap<String, ExplicitValue>,
    bind_result: Option<String>,
    /// Shared state at admission: the entry snapshot `ensures` relates to.
    entry: ExplicitState,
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
) -> Result<usize, String> {
    model
        .step_indices
        .get(&(system.into(), command.into()))
        .copied()
        .ok_or_else(|| format!("unknown process operation {system}::{command}"))
}

fn new_frame(
    model: &ExplicitModel<'_>,
    step: usize,
    locals: HashMap<String, ExplicitValue>,
    bind_result: Option<String>,
    id: usize,
    entry: &ExplicitState,
) -> Frame {
    Frame {
        entry: entry.clone(),
        id,
        boundary: 1,
        step,
        pending: process_boundaries(&model.steps[step].step.body)
            .into_iter()
            .map(Continuation::Action)
            .collect(),
        locals,
        bind_result,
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
) -> Result<(), String> {
    let operation = &model.steps[step];
    for value in locals.values() {
        if let ExplicitValue::SlotRef(slot) = value {
            let binding = explicit_slot_binding_for_ref(&model.entity_specs, slot)?;
            if !state.entity_slots[binding.entity_index][binding.slot].active {
                return Err("process receiver/argument is inactive".into());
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
            return Err(format!(
                "operation precondition failed: {}::{}",
                operation.system, operation.step.name
            ));
        }
    }
    if !expect_bool(evaluate(model, state, step, locals, &operation.step.guard)?)? {
        return Err(format!(
            "requested admission is disabled: {}::{}",
            operation.system, operation.step.name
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
) -> Result<(), String> {
    super::check_argument_domain(name, ty, value, &mut |predicate, value| {
        let mut bindings = locals.clone();
        bindings.insert("$".into(), value.clone());
        bindings.insert(name.into(), value.clone());
        expect_bool(evaluate(model, state, step, &bindings, predicate)?)
    })
}

fn outcome(
    model: &ExplicitModel<'_>,
    state: &ExplicitState,
    step: usize,
    locals: &HashMap<String, ExplicitValue>,
) -> Result<Option<ExplicitValue>, String> {
    let operation = &model.steps[step];
    let value = operation
        .step
        .return_expr
        .as_ref()
        .map(|expr| evaluate(model, state, step, locals, expr))
        .transpose()?;
    // Process completion additionally rejects an undeclared outcome value.
    if operation.return_type.is_none() && value.is_some() {
        return Err("operation completion is outside its declared result domain or is missing a required outcome".into());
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
) -> Result<(), String> {
    let operation = &model.steps[step];
    let Some(postcondition) = &operation.step.postcondition else {
        return Ok(());
    };
    let Some(entity) = operation.system.strip_prefix("$entity::") else {
        return super::check_command_postcondition(
            model, operation, admission, completion, locals, result,
        );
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
        Err(format!(
            "{}: {}::{}",
            crate::messages::OPERATION_POSTCONDITION_FAILED,
            entity,
            operation.step.name
        ))
    }
}

fn ensure_exact_state(state: &ExplicitState) -> Result<(), String> {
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

fn execute_atomic(
    model: &ExplicitModel<'_>,
    state: &ExplicitState,
    step: usize,
    locals: &HashMap<String, ExplicitValue>,
    alternative: usize,
) -> Result<(ExplicitState, Option<ExplicitValue>), String> {
    let operation = &model.steps[step];
    let outcomes = execute_actions(
        model,
        state.clone(),
        &operation.system,
        &operation.step.body,
        locals,
        &HashMap::new(),
    )?;
    let (next, locals, _) = outcomes
        .get(alternative)
        .ok_or("requested atomic outcome is disabled or its alternative is absent")?;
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
) -> Result<bool, String> {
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
            return Err("process completion has no alternative".into());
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
            return Err("called operation did not return a value".into());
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
                    value.ok_or("called operation did not return a value")?,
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
            let values = args
                .iter()
                .map(|expr| evaluate(model, state, frame.step, &frame.locals, expr))
                .collect::<Result<Vec<_>, _>>()?;
            let locals = bind_process_arguments(&model.steps[callee].step.params, values)?;
            check_admission(model, state, callee, &locals)?;
            let bind = match &action {
                IRAction::LetCrossCall { name, .. } => Some(name.clone()),
                _ => None,
            };
            if model.steps[callee].step.body_kind == OperationBodyKind::Process {
                if alternative != 0 {
                    return Err("process admission has no alternative".into());
                }
                if depth >= config.max_call_depth {
                    return Err("process call depth limit reached".into());
                }
                if stack.iter().any(|frame| frame.step == callee) {
                    return Err("recursive process calls are unsupported".into());
                }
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
                        result
                            .clone()
                            .ok_or("called operation did not return a value")?,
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
                return Err("process assertion has no alternative".into());
            }
            if !expect_bool(evaluate(model, state, frame.step, &frame.locals, expr)?)? {
                return Err("process assertion failed".into());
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
                return Err("process loop test has no alternative".into());
            }
            if decreases.is_some() {
                return Err("process loop decrease checking is not supported yet".into());
            }
            for invariant in invariants {
                if !expect_bool(evaluate(
                    model,
                    state,
                    frame.step,
                    &frame.locals,
                    invariant,
                )?)? {
                    return Err("process loop invariant failed".into());
                }
            }
            if expect_bool(evaluate(model, state, frame.step, &frame.locals, cond)?)? {
                let body = expression_boundaries(body);
                for statement in body.into_iter().rev() {
                    frame.pending.push_front(Continuation::Action(statement));
                }
            } else {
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
                return Err("process branch test has no alternative".into());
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
            let mut selected = Vec::new();
            for arm in arms {
                if !pattern_matches(value, &arm.pattern) {
                    continue;
                }
                let locals = pattern_value_locals(&frame.locals, &arm.pattern, value);
                if let Some(guard) = &arm.guard {
                    if !expect_bool(evaluate(model, state, frame.step, &locals, guard)?)? {
                        continue;
                    }
                }
                selected.push((locals, process_boundaries(&arm.body), arm.pattern.clone()));
            }
            let (locals, body, pattern) = selected
                .get(alternative)
                .cloned()
                .ok_or("requested process match alternative is absent")?;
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
                if expect_bool(evaluate(model, state, frame.step, &locals, filter)?)? {
                    choices.push(locals);
                }
            }
            frame.locals = choices
                .get(alternative)
                .ok_or("requested receiver selection is disabled or its alternative is absent")?
                .clone();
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
            let locals = bind_process_arguments(&model.steps[callee].step.params, values)?;
            check_admission(model, state, callee, &locals)?;
            if model.steps[callee].step.body_kind == OperationBodyKind::Process {
                if alternative != 0 {
                    return Err("entity process admission has no alternative".into());
                }
                if depth >= config.max_call_depth {
                    return Err("process call depth limit reached".into());
                }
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
            let outcomes = execute_actions(
                model,
                state.clone(),
                &operation.system,
                std::slice::from_ref(&action),
                &frame.locals,
                &HashMap::new(),
            )?;
            let (next, locals, _) = outcomes
                .get(alternative)
                .ok_or("requested process outcome is disabled or its alternative is absent")?;
            ensure_exact_state(next)?;
            *state = next.clone();
            frame.locals = locals.clone();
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
        liveness_monitors: vec![],
        extern_assume_exprs: vec![],
        initial_constraints: vec![],
        initial_slot_locals: HashMap::new(),
        store_ranges: HashMap::new(),
        stutter: false,
        weak_fair: vec![],
        strong_fair: vec![],
        per_tuple_fair: vec![],
    };
    let mut state = ExplicitState {
        system_values: vec![],
        entity_slots: vec![],
    };
    entities::install(ir, &defs, &mut model, &mut state, slots_per_entity)?;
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
) -> Result<HashMap<String, ExplicitValue>, String> {
    if params.len() != values.len() {
        return Err("process argument arity mismatch".into());
    }
    let mut locals = HashMap::new();
    for (param, value) in params.iter().zip(values) {
        if !process_value_has_type(&value, &param.ty)? {
            return Err(format!(
                "process argument `{}` is outside its declared domain",
                param.name
            ));
        }
        locals.insert(param.name.clone(), value);
    }
    Ok(locals)
}

pub(super) fn process_value_has_type(value: &ExplicitValue, ty: &IRType) -> Result<bool, String> {
    Ok(match (value, explicit_runtime_type(ty)) {
        (ExplicitValue::Int(_) | ExplicitValue::BigInt(_), IRType::Int)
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
        (_, IRType::Float | IRType::Set { .. } | IRType::Map { .. } | IRType::Fn { .. }) => {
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
            let target = operation_index(model, &system, &command)?;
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
}

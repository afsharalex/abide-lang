//! Operational simulator for lowered IR.
//!
//! Drives an [`IRProgram`] forward step by step, picking enabled
//! commands and resolving nondeterminism with a seeded PRNG. The
//! resulting trace materializes as an [`op::Behavior`] so it can be
//! rendered with the same machinery as a verifier counterexample.
//!
//! The simulator is for exploration only — it is not a verifier and
//! does not soundly refute properties.

use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};

use crate::ir::types::{
    IRAction, IRActionMatchScrutinee, IRCreateField, IREntity, IRExpr, IRField, IRFunction,
    IRMatchArm, IRPattern, IRProgram, IRSystem, IRSystemAction, IRTransition, IRType, IRVariant,
    LetBinding, LitVal,
};
use crate::verify::{postconditions, VerifyStoreLayout};
use crate::witness::op::{
    self, AtomicStepId, Behavior, Binding, Choice, EntitySlotRef, EntityState,
    TransitionObservation, WitnessValue,
};

/// User-facing configuration for the simulator.
///
/// `slots_per_entity` is the default pool size per entity type;
/// `entity_slot_overrides` lets callers raise (or lower) it for
/// specific entity types. `system` optionally narrows simulation to
/// one system in a multi-system program.
#[derive(Clone, Debug)]
pub struct SimulateConfig {
    pub steps: usize,
    pub seed: u64,
    pub slots_per_entity: usize,
    pub entity_slot_overrides: BTreeMap<String, usize>,
    pub system: Option<String>,
}

impl Default for SimulateConfig {
    fn default() -> Self {
        Self {
            steps: 25,
            seed: 0,
            slots_per_entity: 4,
            entity_slot_overrides: BTreeMap::new(),
            system: None,
        }
    }
}

/// Why the simulator stopped.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum SimulationTermination {
    /// Reached the requested step count.
    StepLimit,
    /// Hit a state with no enabled commands; `reasons` lists each
    /// disabled command and why it failed to fire.
    Deadlock { reasons: Vec<String> },
}

/// Output of one simulator run.
///
/// `violations` collects any contract checks that failed mid-trace
/// without halting (the simulator runs past violations to surface
/// later issues too).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SimulationResult {
    pub systems: Vec<String>,
    pub seed: u64,
    pub steps_requested: usize,
    pub steps_executed: usize,
    pub termination: SimulationTermination,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub violations: Vec<SimulationViolation>,
    pub behavior: Behavior,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SimulationViolation {
    pub verify: String,
    pub assert_index: usize,
    pub step: usize,
    pub message: String,
}

impl SimulationResult {
    pub fn render_text(&self) -> String {
        let mut out = String::new();
        self.render_summary_text(&mut out);
        self.render_states_text(&mut out);
        out
    }

    fn render_summary_text(&self, out: &mut String) {
        out.push_str("Simulation\n");
        out.push_str(&format!("systems: {}\n", self.systems.join(", ")));
        out.push_str(&format!("seed: {}\n", self.seed));
        out.push_str(&format!(
            "steps: {}/{}\n",
            self.steps_executed, self.steps_requested
        ));
        match &self.termination {
            SimulationTermination::StepLimit => out.push_str("termination: step limit reached\n"),
            SimulationTermination::Deadlock { reasons } => {
                out.push_str("termination: deadlock\n");
                for reason in reasons {
                    out.push_str(&format!("  - {reason}\n"));
                }
            }
        }
        if self.violations.is_empty() {
            out.push_str("sampled assertions: no violations found (simulation is not proof)\n");
        } else {
            out.push_str("sampled assertions: violation found\n");
            for violation in &self.violations {
                out.push_str(&format!(
                    "  - {} assert #{} failed at state {}: {}\n",
                    violation.verify,
                    violation.assert_index + 1,
                    violation.step,
                    violation.message
                ));
            }
        }
    }

    fn render_states_text(&self, out: &mut String) {
        for (index, state) in self.behavior.states().iter().enumerate() {
            out.push('\n');
            out.push_str(&format!("state {index}\n"));
            Self::render_state_text(out, state);

            if let Some(transition) = self.behavior.transition_after_state(index) {
                self.render_transition_text(out, index, state, transition);
            }
        }
    }

    fn render_state_text(out: &mut String, state: &op::State) {
        for (slot_ref, entity_state) in state.entity_slots() {
            if !entity_state.active() {
                continue;
            }
            out.push_str(&format!("  {}[{}]\n", slot_ref.entity(), slot_ref.slot()));
            for (field, value) in entity_state.fields() {
                out.push_str(&format!("    {field} = {}\n", render_value(value)));
            }
        }
        for (system, fields) in state.system_fields() {
            out.push_str(&format!("  System::{system}\n"));
            for (field, value) in fields {
                out.push_str(&format!("    {field} = {}\n", render_value(value)));
            }
        }
    }

    fn render_transition_text(
        &self,
        out: &mut String,
        index: usize,
        state: &op::State,
        transition: &op::Transition,
    ) {
        out.push_str("  ->\n");
        for atomic in transition.atomic_steps() {
            Self::render_atomic_step_text(out, atomic);
        }
        for observation in transition.observations() {
            out.push_str(&format!(
                "    observation {} = {}\n",
                observation.name(),
                render_value(observation.value())
            ));
        }
        if let Some(next_state) = self.behavior.state(index + 1) {
            Self::render_state_changes_text(out, state, next_state);
        }
    }

    fn render_atomic_step_text(out: &mut String, atomic: &op::AtomicStep) {
        out.push_str(&format!("    {}::{}", atomic.system(), atomic.command()));
        if atomic.params().is_empty() {
            out.push_str("()");
        } else {
            let params = atomic
                .params()
                .iter()
                .map(|binding| format!("{}={}", binding.name(), render_value(binding.value())))
                .collect::<Vec<_>>()
                .join(", ");
            out.push_str(&format!("({params})"));
        }
        if let Some(step_name) = atomic.step_name() {
            out.push_str(&format!(" [{step_name}]"));
        }
        out.push('\n');
        for choice in atomic.choices() {
            Self::render_choice_text(out, choice);
        }
        if let Some(result) = atomic.result() {
            out.push_str(&format!("      result = {}\n", render_value(result)));
        }
    }

    fn render_choice_text(out: &mut String, choice: &Choice) {
        match choice {
            Choice::Choose { binder, selected } => {
                out.push_str(&format!(
                    "      choose {binder} = {}[{}]\n",
                    selected.entity(),
                    selected.slot()
                ));
            }
            Choice::ForAll { binder, iterated } => {
                let items = iterated
                    .iter()
                    .map(|slot| format!("{}[{}]", slot.entity(), slot.slot()))
                    .collect::<Vec<_>>()
                    .join(", ");
                out.push_str(&format!("      forall {binder} in [{items}]\n"));
            }
            Choice::Create { created } => {
                out.push_str(&format!(
                    "      create {}[{}]\n",
                    created.entity(),
                    created.slot()
                ));
            }
        }
    }

    fn render_state_changes_text(out: &mut String, state: &op::State, next_state: &op::State) {
        let changes = render_state_changes(state, next_state);
        if changes.is_empty() {
            out.push_str("    changes: none\n");
        } else {
            out.push_str("    changes\n");
            for change in changes {
                out.push_str(&format!("      {change}\n"));
            }
        }
    }
}

fn render_state_changes(before: &op::State, after: &op::State) -> Vec<String> {
    let before = rendered_state_fields(before);
    let after = rendered_state_fields(after);
    before
        .keys()
        .chain(after.keys())
        .cloned()
        .collect::<BTreeSet<_>>()
        .into_iter()
        .filter_map(|key| {
            let before_value = before.get(&key);
            let after_value = after.get(&key);
            (before_value != after_value).then(|| match (before_value, after_value) {
                (Some(before), Some(after)) => format!("{key}: {before} -> {after}"),
                (None, Some(after)) => format!("{key}: <absent> -> {after}"),
                (Some(before), None) => format!("{key}: {before} -> <absent>"),
                (None, None) => format!("{key}: <absent> -> <absent>"),
            })
        })
        .collect()
}

fn rendered_state_fields(state: &op::State) -> BTreeMap<String, String> {
    let mut fields = BTreeMap::new();
    for (slot_ref, entity_state) in state.entity_slots() {
        if !entity_state.active() {
            continue;
        }
        for (field, value) in entity_state.fields() {
            fields.insert(
                format!("{}[{}].{field}", slot_ref.entity(), slot_ref.slot()),
                render_value(value),
            );
        }
    }
    for (system, system_fields) in state.system_fields() {
        for (field, value) in system_fields {
            fields.insert(format!("System::{system}.{field}"), render_value(value));
        }
    }
    fields
}

pub fn simulate_program(
    program: &IRProgram,
    config: &SimulateConfig,
) -> Result<SimulationResult, String> {
    program.require_atomic_operations()?;
    postconditions::validate(program)?;
    let selected_systems = select_systems(program, config)?;
    let mut runtime = Runtime::new(program, config.clone(), &selected_systems)?;

    let mut states = vec![runtime.snapshot()];
    let mut violations = runtime.sample_assertion_violations(0)?;
    let mut transitions = Vec::new();
    let mut executed = 0usize;
    let termination = loop {
        if executed >= config.steps {
            break SimulationTermination::StepLimit;
        }

        let candidates = runtime.command_candidates()?;
        if candidates.is_empty() {
            break SimulationTermination::Deadlock {
                reasons: runtime.deadlock_reasons(),
            };
        }

        let index = runtime.rng.next_index(candidates.len());
        let transition = runtime.execute_candidate(&candidates[index])?;
        transitions.push(transition);
        states.push(runtime.snapshot());
        executed += 1;
        violations.extend(runtime.sample_assertion_violations(executed)?);
    };

    let behavior = op::Behavior::from_parts(states, transitions)
        .map_err(|err| format!("failed to build simulation behavior: {err}"))?;
    Ok(SimulationResult {
        systems: selected_systems
            .iter()
            .map(|system| system.name.clone())
            .collect(),
        seed: config.seed,
        steps_requested: config.steps,
        steps_executed: executed,
        termination,
        violations,
        behavior,
    })
}

fn select_systems<'a>(
    program: &'a IRProgram,
    config: &SimulateConfig,
) -> Result<Vec<&'a IRSystem>, String> {
    if program.systems.is_empty() {
        return Err("no systems found to simulate".to_owned());
    }
    if let Some(name) = config.system.as_deref() {
        let system = program
            .systems
            .iter()
            .find(|system| system.name == name)
            .ok_or_else(|| format!("unknown system `{name}`"))?;
        if is_extern_system(system) {
            return Err(format!(
                "cannot simulate extern system `{name}` directly; select a system that depends on it"
            ));
        }
        return Ok(vec![system]);
    }
    let systems = program
        .systems
        .iter()
        .filter(|system| !is_extern_system(system))
        .collect::<Vec<_>>();
    if systems.is_empty() {
        return Err("no non-extern systems found to simulate".to_owned());
    }
    Ok(systems)
}

fn is_extern_system(system: &IRSystem) -> bool {
    system
        .preds
        .iter()
        .any(|pred| pred.name == "__abide_extern__marker")
}

fn simulation_state_assertion(assertion: &IRExpr) -> Option<&IRExpr> {
    match assertion {
        IRExpr::Always { body, .. } => Some(body),
        IRExpr::Eventually { .. }
        | IRExpr::Until { .. }
        | IRExpr::Historically { .. }
        | IRExpr::Once { .. }
        | IRExpr::Previously { .. }
        | IRExpr::Since { .. }
        | IRExpr::Saw { .. } => None,
        other => Some(other),
    }
}

fn system_projection_path(expr: &IRExpr) -> Option<String> {
    match expr {
        IRExpr::Var { name, .. } => Some(name.clone()),
        IRExpr::Field { expr, field, .. } => {
            Some(format!("{}.{field}", system_projection_path(expr)?))
        }
        _ => None,
    }
}

/// Simulation traces store record components under flat names. Reconstruct a value
/// on read, keeping a single canonical state representation for frames/traces.
fn system_record_value(
    fields: &BTreeMap<String, WitnessValue>,
    name: &str,
) -> Option<WitnessValue> {
    if let Some(value) = fields.get(name) {
        return Some(value.clone());
    }
    let prefix = format!("{name}.");
    let children: BTreeSet<_> = fields
        .keys()
        .filter_map(|key| key.strip_prefix(&prefix)?.split('.').next())
        .collect();
    if children.is_empty() {
        let (parent, field) = name.rsplit_once('.')?;
        let WitnessValue::Record(record) = system_record_value(fields, parent)? else {
            return None;
        };
        return record.get(field).cloned();
    }
    let mut record = BTreeMap::new();
    for child in children {
        record.insert(
            child.to_owned(),
            system_record_value(fields, &format!("{prefix}{child}"))?,
        );
    }
    Some(WitnessValue::Record(record))
}

fn assign_system_record_value(
    fields: &mut BTreeMap<String, WitnessValue>,
    name: &str,
    value: WitnessValue,
) -> Result<(), String> {
    if fields.contains_key(name) {
        fields.insert(name.to_owned(), value);
        return Ok(());
    }
    let prefix = format!("{name}.");
    let mut updates = Vec::new();
    for key in fields.keys().filter(|key| key.starts_with(&prefix)) {
        let mut component = &value;
        for field in key[prefix.len()..].split('.') {
            let WitnessValue::Record(record) = component else {
                return Err(format!(
                    "expected record when assigning system field `{key}`"
                ));
            };
            component = record
                .get(field)
                .ok_or_else(|| format!("missing component `{field}` when assigning `{name}`"))?;
        }
        updates.push((key.clone(), component.clone()));
    }
    if updates.is_empty() {
        if let Some((parent, field)) = name.rsplit_once('.') {
            if let Some(WitnessValue::Record(mut record)) = system_record_value(fields, parent) {
                let component = record
                    .get_mut(field)
                    .ok_or_else(|| format!("unknown record component `{name}` in simulation"))?;
                *component = value;
                return assign_system_record_value(fields, parent, WitnessValue::Record(record));
            }
        }
        return Err(format!("unknown system field `{name}` in simulation"));
    }
    // Validate all projections before changing the canonical flat state.
    fields.extend(updates);
    Ok(())
}

#[derive(Clone, Debug)]
struct LcgRng {
    state: u64,
}

impl LcgRng {
    fn new(seed: u64) -> Self {
        Self {
            state: seed.wrapping_add(0x9E37_79B9_7F4A_7C15),
        }
    }

    fn next_u64(&mut self) -> u64 {
        self.state = self
            .state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        self.state
    }

    fn next_index(&mut self, len: usize) -> usize {
        if len <= 1 {
            0
        } else {
            (self.next_u64() as usize) % len
        }
    }
}

#[derive(Clone, Debug)]
struct SlotState {
    active: bool,
    fields: BTreeMap<String, WitnessValue>,
}

#[derive(Clone, Debug, Default)]
struct RuntimeState {
    entity_slots: BTreeMap<String, Vec<SlotState>>,
    system_fields: BTreeMap<String, BTreeMap<String, WitnessValue>>,
}

#[derive(Clone, Debug)]
struct Runtime<'a> {
    contract_depth: std::cell::Cell<usize>,
    active_nullary: std::cell::RefCell<BTreeSet<String>>,
    definitions: std::rc::Rc<crate::verify::defenv::DefEnv>,
    program: &'a IRProgram,
    systems: BTreeMap<String, &'a IRSystem>,
    entry_systems: BTreeSet<String>,
    entities: BTreeMap<String, &'a IREntity>,
    functions: BTreeMap<String, &'a IRFunction>,
    extern_assume_exprs: Vec<IRExpr>,
    state: RuntimeState,
    // Ordinary expressions read the atomic event pre-state. Explicit flat
    // groups instead evaluate against successive private snapshots.
    command_pre_state: Option<std::sync::Arc<RuntimeState>>,
    rng: LcgRng,
    next_identity: usize,
}

struct ParameterSamples {
    bindings: Vec<BTreeMap<String, WitnessValue>>,
    exhaustive: bool,
}

fn exhaustive_candidates(ty: &IRType) -> bool {
    match ty {
        IRType::Bool | IRType::Entity { .. } => true,
        IRType::Enum { variants, .. } => variants.iter().all(|v| v.fields.is_empty()),
        _ => false,
    }
}

#[derive(Clone, Debug)]
struct CommandCandidate {
    system: String,
    step: String,
    params: BTreeMap<String, WitnessValue>,
}

/// Expected disabledness is separate from an evaluator/implementation failure.
/// Candidate probing may discard only the former.
#[derive(Debug)]
enum ExecutionError {
    Disabled(String),
    Evaluation(String),
}

impl From<String> for ExecutionError {
    fn from(reason: String) -> Self {
        Self::Evaluation(reason)
    }
}

impl std::fmt::Display for ExecutionError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Disabled(reason) | Self::Evaluation(reason) => formatter.write_str(reason),
        }
    }
}

impl ExecutionError {
    fn in_command(self, system: &str, command: &str) -> Self {
        match self {
            Self::Disabled(reason) => Self::Disabled(format!("{system}::{command}: {reason}")),
            Self::Evaluation(reason) => Self::Evaluation(format!("{system}::{command}: {reason}")),
        }
    }
}

#[derive(Clone, Debug)]
struct AtomicCapture {
    atomic_step: op::AtomicStep,
    observations: Vec<op::TransitionObservation>,
}

#[derive(Clone, Copy)]
struct ActionExecutionCtx<'a> {
    system: &'a IRSystem,
    current_system: &'a str,
    current_slot: Option<&'a EntitySlotRef>,
}

struct ActionEffects<'a> {
    choices: &'a mut Vec<Choice>,
    observations: &'a mut Vec<op::TransitionObservation>,
}

impl AtomicCapture {
    fn result(&self) -> Result<&WitnessValue, String> {
        self.atomic_step.result().ok_or_else(|| {
            format!(
                "simulated cross-call `{}`::`{}` did not return a value",
                self.atomic_step.system(),
                self.atomic_step.command()
            )
        })
    }
}

fn initial_system_fields(
    system: &IRSystem,
    defaults: &crate::verify::defenv::DefEnv,
) -> Result<BTreeMap<String, WitnessValue>, String> {
    let mut fields = BTreeMap::new();
    for field in &system.fields {
        let initializer = field
            .default
            .as_ref()
            .and_then(|expr| defaults.data_initializer_name(expr));
        let value = match (&field.ty, initializer) {
            (IRType::Record { .. }, Some(name)) => {
                let data = defaults
                    .nullary_data_value(name)
                    .ok_or_else(|| format!("unsupported record initializer `{name}`"))?;
                if matches!(field.default, Some(IRExpr::Var { .. }))
                    && system.fields.iter().any(|f| f.name == name)
                {
                    return Err(format!(
                        "ambiguous record initializer `{name}` also names a state field"
                    ));
                }
                eval_static_expr(&data, None)?
            }
            _ => initial_field_value(field, None, defaults)?,
        };
        match value {
            WitnessValue::Record(members) if !members.is_empty() => {
                for (member, value) in members {
                    fields.insert(format!("{}.{member}", field.name), value);
                }
            }
            value => {
                fields.insert(field.name.clone(), value);
            }
        }
    }
    Ok(fields)
}

impl<'a> Runtime<'a> {
    fn new(
        program: &'a IRProgram,
        config: SimulateConfig,
        selected_systems: &[&'a IRSystem],
    ) -> Result<Self, String> {
        let mut systems: BTreeMap<_, _> = selected_systems
            .iter()
            .map(|system| (system.name.clone(), *system))
            .collect();
        let entry_systems = systems.keys().cloned().collect();

        for system in selected_systems {
            for step in &system.actions {
                collect_crosscall_systems(program, step, &mut systems)?;
            }
        }

        let entities: BTreeMap<_, _> = program
            .entities
            .iter()
            .map(|entity| (entity.name.clone(), entity))
            .collect();
        let functions: BTreeMap<_, _> = program
            .functions
            .iter()
            .map(|function| (function.name.clone(), function))
            .collect();
        let extern_assume_exprs = systems
            .values()
            .filter(|system| {
                system
                    .preds
                    .iter()
                    .any(|pred| pred.name == "__abide_extern__marker")
            })
            .flat_map(|system| {
                system
                    .preds
                    .iter()
                    .filter(|pred| {
                        pred.name
                            .strip_prefix("__abide_extern_assume_expr__")
                            .is_some()
                    })
                    .map(|pred| pred.body.clone())
            })
            .collect::<Vec<_>>();

        let defaults = crate::verify::defenv::DefEnv::from_ir(program);
        let mut state = RuntimeState::default();
        let mut required_entities = BTreeSet::new();
        for system in systems.values() {
            required_entities.extend(system.entities.iter().cloned());
            let fields = initial_system_fields(system, &defaults)?;
            state.system_fields.insert(system.name.clone(), fields);
        }

        for entity_name in config.entity_slot_overrides.keys() {
            if !required_entities.contains(entity_name) {
                return Err(format!(
                    "simulation scope override names unknown or unused entity `{entity_name}`"
                ));
            }
        }

        for entity_name in required_entities {
            let entity = entities
                .get(&entity_name)
                .ok_or_else(|| format!("unknown entity `{entity_name}` in system scope"))?;
            let mut slots = Vec::new();
            let slot_count = config
                .entity_slot_overrides
                .get(&entity_name)
                .copied()
                .unwrap_or(config.slots_per_entity);
            for _ in 0..slot_count {
                let mut fields = BTreeMap::new();
                for field in &entity.fields {
                    let value = initial_field_value(field, None, &defaults)?;
                    fields.insert(field.name.clone(), value);
                }
                slots.push(SlotState {
                    active: false,
                    fields,
                });
            }
            state.entity_slots.insert(entity_name, slots);
        }

        let runtime = Self {
            contract_depth: std::cell::Cell::default(),
            active_nullary: std::cell::RefCell::default(),
            definitions: std::rc::Rc::new(defaults),
            program,
            systems,
            entry_systems,
            entities,
            functions,
            extern_assume_exprs,
            state,
            command_pre_state: None,
            rng: LcgRng::new(config.seed),
            next_identity: 1,
        };
        if !runtime.state_satisfies_extern_assumptions()? {
            return Err(
                "extern assume expression is not satisfied in the initial simulation state"
                    .to_owned(),
            );
        }
        Ok(runtime)
    }

    fn read_state(&self) -> &RuntimeState {
        self.command_pre_state.as_deref().unwrap_or(&self.state)
    }

    fn snapshot(&self) -> op::State {
        let mut builder = op::State::builder();
        for (entity, slots) in &self.state.entity_slots {
            for (slot_index, slot) in slots.iter().enumerate() {
                let mut entity_builder = EntityState::builder(slot.active);
                for (field, value) in &slot.fields {
                    entity_builder = entity_builder.field(field.clone(), value.clone());
                }
                builder = builder.entity_slot(
                    EntitySlotRef::new(entity.clone(), slot_index),
                    entity_builder.build(),
                );
            }
        }
        for (system, fields) in &self.state.system_fields {
            for (field, value) in fields {
                builder = builder.system_field(system.clone(), field.clone(), value.clone());
            }
        }
        builder.build()
    }

    fn deadlock_reasons(&self) -> Vec<String> {
        self.entry_systems
            .iter()
            .filter_map(|name| self.systems.get(name))
            .flat_map(|system| {
                system.actions.iter().map(|step| {
                    format!(
                        "{}::{} has no synthesized parameter instance with a true guard",
                        system.name, step.name
                    )
                })
            })
            .collect()
    }

    fn command_candidates(&self) -> Result<Vec<CommandCandidate>, String> {
        let mut out = Vec::new();
        let mut exhaustive = true;
        for system in self
            .entry_systems
            .iter()
            .filter_map(|name| self.systems.get(name))
        {
            for step in &system.actions {
                let samples = self.enumerate_param_bindings(system, step);
                exhaustive &= samples.exhaustive;
                for params in samples.bindings {
                    let env = EvalEnv {
                        stores: None,
                        current_system: &system.name,
                        current_slot: None,
                        locals: params.clone(),
                    };
                    if self.eval_bool(&step.guard, &env)? {
                        let mut probe = self.clone();
                        match probe.execute_step(system, step, &params, false) {
                            Ok(_) => {}
                            Err(ExecutionError::Disabled(_)) => continue,
                            Err(error @ ExecutionError::Evaluation(_)) => {
                                return Err(error.to_string())
                            }
                        }
                        if !probe.state_satisfies_extern_assumptions()? {
                            continue;
                        }
                        out.push(CommandCandidate {
                            system: system.name.clone(),
                            step: step.name.clone(),
                            params,
                        });
                    }
                }
            }
        }
        if out.is_empty() && !exhaustive {
            return Err("simulation inconclusive: incomplete parameter search found no enabled command; sampled values do not establish deadlock".to_owned());
        }
        Ok(out)
    }

    fn sample_assertion_violations(&self, step: usize) -> Result<Vec<SimulationViolation>, String> {
        let mut violations = Vec::new();
        for verify in &self.program.verifies {
            if !self.verify_applies_to_selected_systems(verify) {
                continue;
            }
            let current_system = verify
                .systems
                .first()
                .map_or_else(|| self.default_eval_system(), |system| system.name.clone());
            let stores = VerifyStoreLayout::new(verify);
            for (assert_index, assertion) in verify.asserts.iter().enumerate() {
                if assertion.contains_prime() {
                    return Err("primed assertions need adjacent states and cannot be sampled as state assertions".into());
                }
                let Some(state_expr) = simulation_state_assertion(assertion) else {
                    continue;
                };
                let env = EvalEnv {
                    stores: Some(&stores),
                    current_system: &current_system,
                    current_slot: None,
                    locals: BTreeMap::new(),
                };
                if !self.eval_bool(state_expr, &env)? {
                    violations.push(SimulationViolation {
                        verify: verify.name.clone(),
                        assert_index,
                        step,
                        message: format!(
                            "sampled state does not satisfy `{}`",
                            expr_kind(state_expr)
                        ),
                    });
                }
            }
        }
        Ok(violations)
    }

    fn verify_applies_to_selected_systems(&self, verify: &crate::ir::types::IRVerify) -> bool {
        verify.systems.is_empty()
            || verify
                .systems
                .iter()
                .any(|system| self.entry_systems.contains(&system.name))
    }

    fn default_eval_system(&self) -> String {
        self.entry_systems
            .iter()
            .next()
            .cloned()
            .unwrap_or_default()
    }

    fn enumerate_param_bindings(
        &self,
        system: &IRSystem,
        step: &IRSystemAction,
    ) -> ParameterSamples {
        const LIMIT: usize = 128;
        let mut candidates_per_param = Vec::new();
        let mut exhaustive = true;
        let mut product_size = Some(1usize);
        for param in &step.params {
            let values = self.candidate_values(system, &param.ty);
            // Only these domains are enumerated fully by candidate_values.
            // Numeric/string/identity samples and omitted compound values
            // cannot establish absence of an enabled command.
            exhaustive &= exhaustive_candidates(&param.ty);
            product_size = product_size.and_then(|n| n.checked_mul(values.len()));
            candidates_per_param.push((param.name.clone(), values));
        }
        // Finite component domains can still exceed the Cartesian-product cap.
        exhaustive &= product_size.is_some_and(|n| n <= LIMIT);
        let mut bindings = Vec::new();
        let mut current = BTreeMap::new();
        enumerate_bindings_recursive(&candidates_per_param, 0, &mut current, &mut bindings, LIMIT);
        ParameterSamples {
            bindings,
            exhaustive,
        }
    }

    fn candidate_values(&self, system: &IRSystem, ty: &IRType) -> Vec<WitnessValue> {
        match ty {
            IRType::Bool => vec![WitnessValue::Bool(false), WitnessValue::Bool(true)],
            IRType::Int => {
                let mut values = vec![-1, 0, 1, 2, 3, 5, 10];
                values.extend(self.ints_in_state());
                values.sort_unstable();
                values.dedup();
                values.into_iter().map(WitnessValue::Int).collect()
            }
            IRType::Real => vec![
                WitnessValue::Real("0".to_owned()),
                WitnessValue::Real("1".to_owned()),
            ],
            IRType::Float => vec![
                WitnessValue::Float("0".to_owned()),
                WitnessValue::Float("1".to_owned()),
            ],
            IRType::String => {
                let mut values = vec![String::new(), "sample".to_owned()];
                values.extend(self.strings_in_state());
                values.sort();
                values.dedup();
                values.into_iter().map(WitnessValue::String).collect()
            }
            IRType::Identity => {
                let mut values = self.identities_in_state();
                values.push(format!("sim-{}", self.next_identity));
                values.sort();
                values.dedup();
                values.into_iter().map(WitnessValue::Identity).collect()
            }
            IRType::Enum { name, variants } => variants
                .iter()
                .filter(|variant| variant.fields.is_empty())
                .map(|variant| WitnessValue::EnumVariant {
                    enum_name: name.clone(),
                    variant: variant.name.clone(),
                    fields: BTreeMap::new(),
                })
                .collect(),
            IRType::Entity { name } => self
                .active_slots_for_entity(system, name)
                .into_iter()
                .map(WitnessValue::SlotRef)
                .collect(),
            _ => Vec::new(),
        }
    }

    fn ints_in_state(&self) -> Vec<i64> {
        let mut values = Vec::new();
        for slots in self.read_state().entity_slots.values() {
            for slot in slots {
                for value in slot.fields.values() {
                    if let WitnessValue::Int(v) = value {
                        values.push(*v);
                    }
                }
            }
        }
        for fields in self.read_state().system_fields.values() {
            for value in fields.values() {
                if let WitnessValue::Int(v) = value {
                    values.push(*v);
                }
            }
        }
        values
    }

    fn strings_in_state(&self) -> Vec<String> {
        let mut values = Vec::new();
        for slots in self.read_state().entity_slots.values() {
            for slot in slots {
                for value in slot.fields.values() {
                    match value {
                        WitnessValue::String(v) | WitnessValue::Identity(v) => {
                            values.push(v.clone());
                        }
                        _ => {}
                    }
                }
            }
        }
        values
    }

    fn identities_in_state(&self) -> Vec<String> {
        let mut values = Vec::new();
        for slots in self.read_state().entity_slots.values() {
            for slot in slots {
                if !slot.active {
                    continue;
                }
                for value in slot.fields.values() {
                    if let WitnessValue::Identity(v) = value {
                        values.push(v.clone());
                    }
                }
            }
        }
        values
    }

    fn active_slots_for_entity(&self, system: &IRSystem, entity_name: &str) -> Vec<EntitySlotRef> {
        if !system.entities.iter().any(|entity| entity == entity_name) {
            return Vec::new();
        }
        self.read_state()
            .entity_slots
            .get(entity_name)
            .into_iter()
            .flat_map(|slots| {
                slots
                    .iter()
                    .enumerate()
                    .filter(|(_, slot)| slot.active)
                    .map(|(index, _)| EntitySlotRef::new(entity_name.to_owned(), index))
            })
            .collect()
    }

    fn execute_candidate(
        &mut self,
        candidate: &CommandCandidate,
    ) -> Result<op::Transition, String> {
        let system = self
            .systems
            .get(&candidate.system)
            .copied()
            .ok_or_else(|| format!("unknown system `{}`", candidate.system))?;
        let step = system
            .actions
            .iter()
            .find(|step| step.name == candidate.step)
            .ok_or_else(|| {
                format!(
                    "unknown step `{}` on system `{}`",
                    candidate.step, system.name
                )
            })?;

        let capture = self
            .execute_step(system, step, &candidate.params, true)
            .map_err(|error| error.to_string())?;
        if !self.state_satisfies_extern_assumptions()? {
            return Err(
                "extern assume expression is not satisfied after simulation step".to_owned(),
            );
        }
        let mut builder = op::Transition::builder().atomic_step(capture.atomic_step);
        for observation in capture.observations {
            builder = builder.observation(observation);
        }
        builder
            .build()
            .map_err(|err| format!("failed to build simulation transition: {err}"))
    }

    fn execute_step(
        &mut self,
        system: &IRSystem,
        step: &IRSystemAction,
        params: &BTreeMap<String, WitnessValue>,
        top_level: bool,
    ) -> Result<AtomicCapture, ExecutionError> {
        let staged = step
            .body
            .iter()
            .any(|a| matches!(a, IRAction::UpdateGroup { .. }));
        if staged && (self.command_pre_state.is_some() || !system.fsm_decls.is_empty()) {
            return Err(ExecutionError::Evaluation(
                "staged simulation is unsupported for nested calls or FSMs".into(),
            )
            .in_command(&system.name, &step.name));
        }
        // Each invocation admits against the current private state, even
        // when the caller has an older snapshot for its own expressions.
        let caller = self.command_pre_state.take();
        let admission = std::sync::Arc::new(self.state.clone());
        let identity = self.next_identity;
        let rng = self.rng.clone();
        if !staged {
            self.command_pre_state = Some(admission.clone());
        }
        let result = self
            .execute_step_body(system, step, params, top_level, staged)
            .map_err(|error| error.in_command(&system.name, &step.name))
            .and_then(|capture| {
                if let Some(post) = &step.postcondition {
                    self.command_pre_state = Some(admission.clone());
                    let mut env = Self::eval_env(&system.name, None, params);
                    if let Some(value) = capture.atomic_step.result() {
                        env.locals.insert("result".into(), value.clone());
                    }
                    let fields =
                        self.state.system_fields.get(&system.name).ok_or_else(|| {
                            format!("missing runtime system scope `{}`", system.name)
                        })?;
                    self.check_postcondition(&system.name, &step.name, post, env, fields)?;
                }
                Ok(capture)
            });
        self.command_pre_state = caller;
        if result.is_err() {
            self.state = std::sync::Arc::unwrap_or_clone(admission);
            self.next_identity = identity;
            self.rng = rng;
        }
        result
    }

    fn execute_step_body(
        &mut self,
        system: &IRSystem,
        step: &IRSystemAction,
        params: &BTreeMap<String, WitnessValue>,
        top_level: bool,
        staged: bool,
    ) -> Result<AtomicCapture, ExecutionError> {
        let mut locals = params.clone();
        let env = Self::eval_env(&system.name, None, &locals);
        if !self.eval_bool(&step.guard, &env)? {
            return Err(ExecutionError::Disabled(format!(
                "step guard became false during execution: {}::{}",
                system.name, step.name
            )));
        }

        let step_id = AtomicStepId::new(format!(
            "{}:{}:{}",
            system.name, step.name, self.next_identity
        ))
        .map_err(|err| format!("invalid atomic step id: {err}"))?;
        let mut atomic_builder =
            op::AtomicStep::builder(step_id, system.name.clone(), step.name.clone())
                .step_name(step.name.clone());
        let mut choices = Vec::new();
        for (name, value) in params {
            let binding = Binding::new(name.clone(), value.clone())
                .map_err(|err| format!("invalid simulation binding: {err}"))?;
            atomic_builder = atomic_builder.param(binding);
        }

        let mut observations = Vec::new();
        if staged {
            self.execute_flat_stages(&system.name, &step.body, &mut locals)?;
        } else {
            let ctx = ActionExecutionCtx {
                system,
                current_system: &system.name,
                current_slot: None,
            };
            let mut effects = ActionEffects {
                choices: &mut choices,
                observations: &mut observations,
            };
            for action in &step.body {
                self.execute_action(action, ctx, &mut locals, &mut effects)?;
            }
        }
        if top_level {
            let observation = TransitionObservation::new(
                "event",
                WitnessValue::String(format!("{}::{}", system.name, step.name)),
            )
            .map_err(|err| format!("invalid simulation observation: {err}"))?;
            observations.push(observation);
        }

        // A return observes the completed writes, including nested calls.
        self.command_pre_state = None;
        let result = if let Some(expr) = &step.return_expr {
            let env = Self::eval_env(&system.name, None, &locals);
            Some(self.eval_expr(expr, &env)?)
        } else {
            None
        };
        if let Some(result) = result {
            atomic_builder = atomic_builder.result(result);
        }
        for choice in choices {
            atomic_builder = atomic_builder.choice(choice);
        }

        Ok(AtomicCapture {
            atomic_step: atomic_builder
                .build()
                .map_err(|err| format!("failed to build atomic simulation step: {err}"))?,
            observations,
        })
    }

    fn execute_flat_stages(
        &mut self,
        system: &str,
        body: &[IRAction],
        locals: &mut BTreeMap<String, WitnessValue>,
    ) -> Result<(), ExecutionError> {
        for action in body {
            match action {
                IRAction::ExprStmt {
                    expr: IRExpr::Let { bindings, body, .. },
                } => {
                    if !matches!(body.as_ref(), IRExpr::Tuple { elements, .. } if elements.is_empty()) {
                        return Err("unsupported expression body in staged let".to_owned().into());
                    }
                    for binding in bindings {
                        let mut env = Self::eval_env(system, None, locals);
                        let value = self.eval_expr(&binding.expr, &env)?;
                        let mut ty = &binding.ty;
                        while let IRType::Refinement { base, predicate } = ty {
                            env.locals.insert("$".into(), value.clone());
                            env.locals.insert(binding.name.clone(), value.clone());
                            self.check_requirements(
                                "local refinement",
                                std::slice::from_ref(predicate.as_ref()),
                                &env,
                            )?;
                            ty = base;
                        }
                        locals.insert(binding.name.clone(), value);
                    }
                }
                IRAction::UpdateGroup { ops } if IRAction::valid_update_group(ops) => {
                    self.execute_flat_group(ops, &Self::eval_env(system, None, locals))?;
                }
                _ => return Err(ExecutionError::Evaluation(
                    "unsupported staged simulation body, expected immutable locals and flat system updates".into(),
                )),
            }
        }
        Ok(())
    }

    // Match exact replay: every RHS reads the same group entry state.
    // Contradictory equalities disable the transition. Evaluation errors
    // instead propagate through candidate selection.
    fn execute_flat_group(
        &mut self,
        ops: &[IRAction],
        env: &EvalEnv<'_>,
    ) -> Result<(), ExecutionError> {
        let mut pending = BTreeMap::new();
        for op in ops {
            let IRAction::ExprStmt {
                expr: IRExpr::BinOp { left, right, .. },
            } = op
            else {
                return Err("invalid atomic update group".to_owned().into());
            };
            let IRExpr::Prime { expr, .. } = left.as_ref() else {
                return Err("expected a primed update target".to_owned().into());
            };
            let IRExpr::Var { name, .. } = expr.as_ref() else {
                return Err("non-flat update group unsupported in simulation"
                    .to_owned()
                    .into());
            };
            let value = self.eval_expr(right, env)?;
            if pending.get(name).is_some_and(|prior| prior != &value) {
                return Err(ExecutionError::Disabled(format!(
                    "conflicting updates to `{name}`"
                )));
            }
            pending.insert(name, value);
        }
        let fields = self
            .state
            .system_fields
            .get_mut(env.current_system)
            .ok_or_else(|| format!("missing runtime system scope `{}`", env.current_system))?;
        for (name, value) in pending {
            assign_system_record_value(fields, name, value)?;
        }
        Ok(())
    }

    fn execute_action(
        &mut self,
        action: &IRAction,
        ctx: ActionExecutionCtx<'_>,
        locals: &mut BTreeMap<String, WitnessValue>,
        effects: &mut ActionEffects<'_>,
    ) -> Result<(), ExecutionError> {
        match action {
            IRAction::UpdateGroup { .. } => {
                Err("explicit update groups require exact operational execution"
                    .to_owned()
                    .into())
            }
            IRAction::Choose { .. } => self.execute_choose_action(action, ctx, locals, effects),
            IRAction::ForAll { .. } => self.execute_forall_action(action, ctx, locals, effects),
            IRAction::Create { entity, fields, .. } => {
                let env = Self::eval_env(ctx.current_system, ctx.current_slot, locals);
                let created = self.create_entity(entity, fields, &env)?;
                effects.choices.push(Choice::Create { created });
                Ok(())
            }
            IRAction::Apply {
                target,
                transition,
                refs,
                args,
            } => {
                let target_value = locals
                    .get(target)
                    .ok_or_else(|| format!("unknown apply target `{target}`"))?;
                let slot = match target_value {
                    WitnessValue::SlotRef(slot) => slot.clone(),
                    other => {
                        return Err((format!(
                            "apply target `{target}` must be an entity slot, found {}",
                            render_value(other)
                        ))
                        .into())
                    }
                };
                let env = Self::eval_env(ctx.current_system, ctx.current_slot, locals);
                self.apply_entity_transition(&slot, transition, refs, args, &env)
            }
            IRAction::CrossCall { .. } => {
                self.execute_cross_call_action(action, ctx, locals, effects)
            }
            IRAction::LetCrossCall { .. } => {
                self.execute_let_cross_call_action(action, ctx, locals, effects)
            }
            IRAction::Match { .. } => self.execute_match_action(action, ctx, locals, effects),
            IRAction::ExprStmt { .. } => {
                self.execute_expr_stmt_action(action, ctx, locals, effects)
            }
        }
    }

    fn execute_choose_action(
        &mut self,
        action: &IRAction,
        ctx: ActionExecutionCtx<'_>,
        locals: &BTreeMap<String, WitnessValue>,
        effects: &mut ActionEffects<'_>,
    ) -> Result<(), ExecutionError> {
        let IRAction::Choose {
            var,
            entity,
            filter,
            ops,
        } = action
        else {
            return Err(("internal simulation error: expected choose action".to_owned()).into());
        };
        let mut candidates = Vec::new();
        for slot in self.active_slots_for_entity(ctx.system, entity) {
            let mut local_locals = locals.clone();
            local_locals.insert(var.to_owned(), WitnessValue::SlotRef(slot.clone()));
            let local_env = Self::eval_env(ctx.current_system, None, &local_locals);
            let matches = self.eval_bool(filter, &local_env).map_err(|reason| {
                ExecutionError::Evaluation(format!(
                    "choose `{var}: {entity}` in {}: {reason}",
                    ctx.current_system
                ))
            })?;
            if matches {
                candidates.push(slot);
            }
        }
        if candidates.is_empty() {
            return Err(ExecutionError::Disabled(format!(
                "choose `{var}: {entity}` found no active matching slot in {}::{}",
                ctx.system.name, ctx.current_system
            )));
        }
        let selected = candidates[self.rng.next_index(candidates.len())].clone();
        effects.choices.push(Choice::Choose {
            binder: var.to_owned(),
            selected: selected.clone(),
        });
        let mut local_locals = locals.clone();
        local_locals.insert(var.to_owned(), WitnessValue::SlotRef(selected));
        let nested_ctx = ActionExecutionCtx {
            current_slot: None,
            ..ctx
        };
        for op in ops {
            self.execute_action(op, nested_ctx, &mut local_locals, effects)?;
        }
        Ok(())
    }

    fn execute_forall_action(
        &mut self,
        action: &IRAction,
        ctx: ActionExecutionCtx<'_>,
        locals: &BTreeMap<String, WitnessValue>,
        effects: &mut ActionEffects<'_>,
    ) -> Result<(), ExecutionError> {
        let IRAction::ForAll { var, entity, ops } = action else {
            return Err(("internal simulation error: expected forall action".to_owned()).into());
        };
        let iterated = self.active_slots_for_entity(ctx.system, entity);
        effects.choices.push(Choice::ForAll {
            binder: var.to_owned(),
            iterated: iterated.clone(),
        });
        let nested_ctx = ActionExecutionCtx {
            current_slot: None,
            ..ctx
        };
        for slot in iterated {
            let mut local_locals = locals.clone();
            local_locals.insert(var.to_owned(), WitnessValue::SlotRef(slot));
            for op in ops {
                self.execute_action(op, nested_ctx, &mut local_locals, effects)?;
            }
        }
        Ok(())
    }

    fn execute_cross_call_action(
        &mut self,
        action: &IRAction,
        ctx: ActionExecutionCtx<'_>,
        locals: &BTreeMap<String, WitnessValue>,
        effects: &mut ActionEffects<'_>,
    ) -> Result<(), ExecutionError> {
        let IRAction::CrossCall {
            system: target_system,
            command,
            args,
        } = action
        else {
            return Err(
                ("internal simulation error: expected cross-call action".to_owned()).into(),
            );
        };
        let capture = self.execute_cross_call(
            target_system,
            command,
            args,
            ctx.current_system,
            ctx.current_slot,
            locals,
        )?;
        Self::record_cross_call_observations(target_system, command, &capture, effects.observations)
            .map_err(Into::into)
    }

    fn execute_let_cross_call_action(
        &mut self,
        action: &IRAction,
        ctx: ActionExecutionCtx<'_>,
        locals: &mut BTreeMap<String, WitnessValue>,
        effects: &mut ActionEffects<'_>,
    ) -> Result<(), ExecutionError> {
        let IRAction::LetCrossCall {
            name,
            system: target_system,
            command,
            args,
        } = action
        else {
            return Err(
                ("internal simulation error: expected let cross-call action".to_owned()).into(),
            );
        };
        let capture = self.execute_cross_call(
            target_system,
            command,
            args,
            ctx.current_system,
            ctx.current_slot,
            locals,
        )?;
        Self::record_cross_call_observations(
            target_system,
            command,
            &capture,
            effects.observations,
        )?;
        locals.insert(name.clone(), capture.result()?.clone());
        Ok(())
    }

    fn execute_match_action(
        &mut self,
        action: &IRAction,
        ctx: ActionExecutionCtx<'_>,
        locals: &BTreeMap<String, WitnessValue>,
        effects: &mut ActionEffects<'_>,
    ) -> Result<(), ExecutionError> {
        let IRAction::Match { scrutinee, arms } = action else {
            return Err(("internal simulation error: expected match action".to_owned()).into());
        };
        let scrutinee_value = self.eval_action_match_scrutinee(scrutinee, ctx, locals, effects)?;
        let (locals, body) = self
            .select_match_arm(
                &scrutinee_value,
                arms,
                &Self::eval_env(ctx.current_system, ctx.current_slot, locals),
            )?
            .ok_or_else(|| "no simulation match arm matched".to_owned())?;
        let mut local_locals = locals;
        let nested_ctx = ActionExecutionCtx {
            current_slot: None,
            ..ctx
        };
        for op in body {
            self.execute_action(op, nested_ctx, &mut local_locals, effects)?;
        }
        Ok(())
    }

    fn eval_action_match_scrutinee(
        &mut self,
        scrutinee: &IRActionMatchScrutinee,
        ctx: ActionExecutionCtx<'_>,
        locals: &BTreeMap<String, WitnessValue>,
        effects: &mut ActionEffects<'_>,
    ) -> Result<WitnessValue, ExecutionError> {
        match scrutinee {
            IRActionMatchScrutinee::Var { name } => locals.get(name).cloned().ok_or_else(|| {
                ExecutionError::Evaluation(format!("unknown match scrutinee `{name}`"))
            }),
            IRActionMatchScrutinee::CrossCall {
                system: target_system,
                command,
                args,
            } => {
                let capture = self.execute_cross_call(
                    target_system,
                    command,
                    args,
                    ctx.current_system,
                    ctx.current_slot,
                    locals,
                )?;
                Self::record_cross_call_observations(
                    target_system,
                    command,
                    &capture,
                    effects.observations,
                )?;
                Ok(capture.result()?.clone())
            }
        }
    }

    fn execute_expr_stmt_action(
        &mut self,
        action: &IRAction,
        ctx: ActionExecutionCtx<'_>,
        locals: &mut BTreeMap<String, WitnessValue>,
        effects: &mut ActionEffects<'_>,
    ) -> Result<(), ExecutionError> {
        let IRAction::ExprStmt { expr } = action else {
            return Err(
                ("internal simulation error: expected expr statement action".to_owned()).into(),
            );
        };
        if self.try_execute_assignment(expr, ctx.current_system, ctx.current_slot, locals)? {
            return Ok(());
        }
        let env = Self::eval_env(ctx.current_system, ctx.current_slot, locals);
        let value = self.eval_expr(expr, &env)?;
        let observation = TransitionObservation::new(format!("expr:{}", expr_kind(expr)), value)
            .map_err(|err| format!("invalid expr observation: {err}"))?;
        effects.observations.push(observation);
        Ok(())
    }

    fn execute_cross_call(
        &mut self,
        target_system: &str,
        command: &str,
        args: &[IRExpr],
        current_system: &str,
        current_slot: Option<&EntitySlotRef>,
        locals: &BTreeMap<String, WitnessValue>,
    ) -> Result<AtomicCapture, ExecutionError> {
        let env = Self::eval_env(current_system, current_slot, locals);
        let params = self.eval_call_args(target_system, command, args, &env)?;
        let target = self
            .systems
            .get(target_system)
            .copied()
            .ok_or_else(|| format!("unknown cross-call system `{target_system}`"))?;
        let steps = target
            .actions
            .iter()
            .filter(|step| step.name == command)
            .collect::<Vec<_>>();
        if steps.is_empty() {
            return Err(
                (format!("unknown cross-call command `{target_system}::{command}`")).into(),
            );
        }
        let mut executable_steps = Vec::new();
        for step in steps {
            // execute_step checks the guard in the callee's admission state.
            let mut probe = self.clone();
            match probe.execute_step(target, step, &params, false) {
                Ok(_) => {
                    if probe.state_satisfies_extern_assumptions()? {
                        executable_steps.push(step);
                    }
                }
                Err(ExecutionError::Disabled(_)) => {}
                Err(error @ ExecutionError::Evaluation(_)) => return Err(error),
            }
        }
        if executable_steps.is_empty() {
            return Err(ExecutionError::Disabled(format!(
                "cross-call command `{target_system}::{command}` has no executable outcome"
            )));
        }
        let selected_index = self.rng.next_index(executable_steps.len());
        let step = executable_steps[selected_index];
        self.execute_step(target, step, &params, false)
    }

    fn state_satisfies_extern_assumptions(&self) -> Result<bool, String> {
        let default_system = self.default_eval_system();
        for expr in &self.extern_assume_exprs {
            let env = EvalEnv {
                stores: None,
                current_system: &default_system,
                current_slot: None,
                locals: BTreeMap::new(),
            };
            if !self.eval_bool(expr, &env).map_err(|err| {
                format!("unsupported extern assume expression in simulation: {err}")
            })? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn record_cross_call_observations(
        target_system: &str,
        command: &str,
        capture: &AtomicCapture,
        observations: &mut Vec<op::TransitionObservation>,
    ) -> Result<(), String> {
        let summary = TransitionObservation::new(
            format!("cross_call:{target_system}::{command}"),
            WitnessValue::Bool(true),
        )
        .map_err(|err| format!("invalid cross-call observation: {err}"))?;
        observations.push(summary);
        let nested = TransitionObservation::new(
            format!("cross_call_atomic:{target_system}::{command}"),
            WitnessValue::String(format!(
                "{}::{}",
                capture.atomic_step.system(),
                capture.atomic_step.command()
            )),
        )
        .map_err(|err| format!("invalid nested observation: {err}"))?;
        observations.push(nested);
        Ok(())
    }

    fn try_execute_assignment(
        &mut self,
        expr: &IRExpr,
        current_system: &str,
        current_slot: Option<&EntitySlotRef>,
        locals: &BTreeMap<String, WitnessValue>,
    ) -> Result<bool, String> {
        let IRExpr::BinOp {
            op, left, right, ..
        } = expr
        else {
            return Ok(false);
        };
        if op != "OpEq" && op != "==" {
            return Ok(false);
        }
        let Some(target) = self.assignment_target(left, current_system, current_slot, locals)?
        else {
            return Ok(false);
        };
        let env = Self::eval_env(current_system, current_slot, locals);
        let value = self.eval_expr(right, &env)?;
        match target {
            AssignmentTarget::SystemField { system, field } => {
                let fields = self
                    .state
                    .system_fields
                    .get_mut(&system)
                    .ok_or_else(|| format!("missing runtime system scope `{system}`"))?;
                assign_system_record_value(fields, &field, value)?;
            }
            AssignmentTarget::EntityField { slot, field } => {
                let slot_state = self
                    .state
                    .entity_slots
                    .get_mut(slot.entity())
                    .and_then(|slots| slots.get_mut(slot.slot()))
                    .ok_or_else(|| {
                        format!(
                            "missing slot during simulated assignment {}[{}]",
                            slot.entity(),
                            slot.slot()
                        )
                    })?;
                slot_state.fields.insert(field, value);
            }
        }
        Ok(true)
    }

    fn assignment_target(
        &self,
        expr: &IRExpr,
        current_system: &str,
        current_slot: Option<&EntitySlotRef>,
        locals: &BTreeMap<String, WitnessValue>,
    ) -> Result<Option<AssignmentTarget>, String> {
        let IRExpr::Prime { expr, .. } = expr else {
            return Ok(None);
        };
        match expr.as_ref() {
            IRExpr::Var { name, .. } => {
                if let Some(slot) = current_slot {
                    if self.slot_field(slot, name).is_some() {
                        return Ok(Some(AssignmentTarget::EntityField {
                            slot: slot.clone(),
                            field: name.clone(),
                        }));
                    }
                }
                Ok(Some(AssignmentTarget::SystemField {
                    system: current_system.to_owned(),
                    field: name.clone(),
                }))
            }
            IRExpr::Field {
                expr: base, field, ..
            } => {
                if let Some(path) = system_projection_path(expr) {
                    let root = path.split('.').next().expect("nonempty field path");
                    let shadowed = locals.contains_key(root)
                        || current_slot.is_some_and(|slot| self.slot_field(slot, root).is_some());
                    if !shadowed
                        && self
                            .read_state()
                            .system_fields
                            .get(current_system)
                            .and_then(|fields| system_record_value(fields, &path))
                            .is_some()
                    {
                        return Ok(Some(AssignmentTarget::SystemField {
                            system: current_system.to_owned(),
                            field: path,
                        }));
                    }
                }
                let env = Self::eval_env(current_system, current_slot, locals);
                match self.eval_expr(base, &env)? {
                    WitnessValue::SlotRef(slot) => Ok(Some(AssignmentTarget::EntityField {
                        slot,
                        field: field.clone(),
                    })),
                    other => Err(format!(
                        "primed field assignment target must be an entity slot, found {}",
                        render_value(&other)
                    )),
                }
            }
            _ => Ok(None),
        }
    }

    fn create_entity(
        &mut self,
        entity_name: &str,
        fields: &[IRCreateField],
        env: &EvalEnv<'_>,
    ) -> Result<EntitySlotRef, ExecutionError> {
        let entity = self
            .entities
            .get(entity_name)
            .copied()
            .ok_or_else(|| format!("unknown created entity `{entity_name}`"))?;
        let mut computed = BTreeMap::new();
        for field in &entity.fields {
            let value = initial_field_value(field, Some(self.next_identity), &self.definitions)?;
            computed.insert(field.name.clone(), value);
        }
        for IRCreateField { name, value } in fields {
            computed.insert(name.clone(), self.eval_expr(value, env)?);
        }
        let slots = self
            .state
            .entity_slots
            .get_mut(entity_name)
            .ok_or_else(|| format!("entity `{entity_name}` is not in simulation scope"))?;
        let slot_index = slots.iter().position(|slot| !slot.active).ok_or_else(|| {
            ExecutionError::Disabled(format!("no inactive slot available for `{entity_name}`"))
        })?;
        let slot = slots
            .get_mut(slot_index)
            .ok_or_else(|| format!("missing slot {slot_index} for `{entity_name}`"))?;
        slot.active = true;
        slot.fields = computed;
        self.next_identity += 1;
        Ok(EntitySlotRef::new(entity_name.to_owned(), slot_index))
    }

    fn apply_entity_transition(
        &mut self,
        slot: &EntitySlotRef,
        transition_name: &str,
        refs: &[String],
        args: &[IRExpr],
        env: &EvalEnv<'_>,
    ) -> Result<(), ExecutionError> {
        let entity = self
            .entities
            .get(slot.entity())
            .copied()
            .ok_or_else(|| format!("unknown entity `{}`", slot.entity()))?;
        let transition = entity
            .transitions
            .iter()
            .find(|transition| transition.name == transition_name)
            .ok_or_else(|| {
                format!(
                    "unknown transition `{transition_name}` on `{}`",
                    slot.entity()
                )
            })?;
        let mut locals = Self::eval_transition_refs(transition, refs, env)?;
        for (name, value) in self.eval_transition_args(transition, args, env)? {
            locals.insert(name, value);
        }
        let local_env = EvalEnv {
            stores: None,
            current_system: env.current_system,
            current_slot: Some(slot.clone()),
            locals,
        };
        // Entity calls compose in source order. Their guards and simultaneous
        // updates read the state before this call, while call arguments above
        // still read the enclosing event's pre-state.
        let mut action_runtime = self.clone();
        action_runtime.command_pre_state = None;
        if !action_runtime.eval_bool(&transition.guard, &local_env)? {
            return Err(ExecutionError::Disabled(format!(
                "entity transition guard failed for {}[{}].{}",
                slot.entity(),
                slot.slot(),
                transition_name
            )));
        }

        let new_values = transition
            .updates
            .iter()
            .map(|update| {
                action_runtime
                    .eval_expr(&update.value, &local_env)
                    .map(|value| (update.field.clone(), value))
            })
            .collect::<Result<Vec<_>, _>>()?;

        let slot_state = self
            .state
            .entity_slots
            .get_mut(slot.entity())
            .and_then(|slots| slots.get_mut(slot.slot()))
            .ok_or_else(|| format!("missing slot {}[{}]", slot.entity(), slot.slot()))?;
        if let Some(post) = &transition.postcondition {
            let mut completion = slot_state.fields.clone();
            completion.extend(new_values);
            action_runtime.check_postcondition(
                slot.entity(),
                transition_name,
                post,
                local_env,
                &completion,
            )?;
            slot_state.fields = completion;
        } else {
            slot_state.fields.extend(new_values);
        }
        Ok(())
    }

    fn eval_call_args(
        &self,
        system_name: &str,
        command_name: &str,
        args: &[IRExpr],
        env: &EvalEnv<'_>,
    ) -> Result<BTreeMap<String, WitnessValue>, String> {
        let target = self
            .systems
            .get(system_name)
            .copied()
            .ok_or_else(|| format!("unknown system `{system_name}`"))?;
        let step = target
            .actions
            .iter()
            .find(|step| step.name == command_name)
            .ok_or_else(|| format!("unknown command `{system_name}::{command_name}`"))?;
        self.eval_param_args(&step.params, args, env)
    }

    fn eval_transition_args(
        &self,
        transition: &IRTransition,
        args: &[IRExpr],
        env: &EvalEnv<'_>,
    ) -> Result<BTreeMap<String, WitnessValue>, String> {
        self.eval_param_args(&transition.params, args, env)
    }

    fn eval_transition_refs(
        transition: &IRTransition,
        refs: &[String],
        env: &EvalEnv<'_>,
    ) -> Result<BTreeMap<String, WitnessValue>, String> {
        if transition.refs.len() != refs.len() {
            return Err(format!(
                "transition ref arity mismatch: expected {} refs, found {}",
                transition.refs.len(),
                refs.len()
            ));
        }

        let mut out = BTreeMap::new();
        for (decl, ref_name) in transition.refs.iter().zip(refs) {
            let value = env
                .locals
                .get(ref_name)
                .ok_or_else(|| format!("unknown transition ref `{ref_name}`"))?;
            let slot = match value {
                WitnessValue::SlotRef(slot) => slot.clone(),
                other => {
                    return Err(format!(
                        "transition ref `{ref_name}` must be an entity slot, found {}",
                        render_value(other)
                    ))
                }
            };
            if normalize_type_name(slot.entity()) != normalize_type_name(&decl.entity) {
                return Err(format!(
                    "transition ref `{}` expected entity `{}`, found `{}`",
                    decl.name,
                    decl.entity,
                    slot.entity()
                ));
            }
            out.insert(decl.name.clone(), WitnessValue::SlotRef(slot));
        }
        Ok(out)
    }

    fn eval_param_args(
        &self,
        params: &[crate::ir::types::IRTransParam],
        args: &[IRExpr],
        env: &EvalEnv<'_>,
    ) -> Result<BTreeMap<String, WitnessValue>, String> {
        if params.len() != args.len() {
            return Err(format!(
                "arity mismatch: expected {} args, found {}",
                params.len(),
                args.len()
            ));
        }
        let mut out = BTreeMap::new();
        for (param, arg) in params.iter().zip(args) {
            out.insert(param.name.clone(), self.eval_expr(arg, env)?);
        }
        Ok(out)
    }

    fn eval_bool(&self, expr: &IRExpr, env: &EvalEnv<'_>) -> Result<bool, String> {
        match self.eval_expr(expr, env)? {
            WitnessValue::Bool(value) => Ok(value),
            other => Err(format!("expected bool, found {}", render_value(&other))),
        }
    }

    fn eval_binary_expr(
        &self,
        op: &str,
        left: &IRExpr,
        right: &IRExpr,
        env: &EvalEnv<'_>,
    ) -> Result<WitnessValue, String> {
        let left = self.eval_expr(left, env)?;
        match (op, &left) {
            ("and" | "&&" | "OpAnd", WitnessValue::Bool(false)) => {
                return Ok(WitnessValue::Bool(false));
            }
            ("or" | "||" | "OpOr", WitnessValue::Bool(true))
            | ("implies" | "=>" | "OpImplies", WitnessValue::Bool(false)) => {
                return Ok(WitnessValue::Bool(true));
            }
            _ => {}
        }
        let right = self.eval_expr(right, env)?;
        eval_binop(op, &left, &right)
    }

    fn eval_expr(&self, expr: &IRExpr, env: &EvalEnv<'_>) -> Result<WitnessValue, String> {
        match expr {
            IRExpr::Lit { value, .. } => Ok(match value {
                LitVal::Int { value } => WitnessValue::Int(*value),
                LitVal::BigInt { value } => WitnessValue::BigInt(value.clone()),
                LitVal::Real { value } => real_witness_value(*value),
                LitVal::Float { value } => float_witness_value(*value),
                LitVal::Bool { value } => WitnessValue::Bool(*value),
                LitVal::Str { value } => WitnessValue::String(value.clone()),
            }),
            IRExpr::Var { name, .. } => self.eval_var_expr(name, env),
            IRExpr::Ctor {
                enum_name,
                ctor,
                args,
                ..
            } => self.eval_ctor_expr(enum_name, ctor, args, env),
            IRExpr::BinOp {
                op, left, right, ..
            } => self.eval_binary_expr(op, left, right, env),
            IRExpr::UnOp { op, operand, .. } => {
                let operand = self.eval_expr(operand, env)?;
                eval_unop(op, &operand)
            }
            IRExpr::Let { bindings, body, .. } => self.eval_let_expr(bindings, body, env),
            IRExpr::Field { expr, field, .. } => self.eval_field_expr(expr, field, env),
            IRExpr::Exists {
                var, domain, body, ..
            } => self.eval_quantifier_expr(var, domain, body, env, EvalQuantifierMode::Exists),
            IRExpr::Forall {
                var, domain, body, ..
            } => self.eval_quantifier_expr(var, domain, body, env, EvalQuantifierMode::Forall),
            IRExpr::One {
                var, domain, body, ..
            } => self.eval_quantifier_expr(var, domain, body, env, EvalQuantifierMode::One),
            IRExpr::Lone {
                var, domain, body, ..
            } => self.eval_quantifier_expr(var, domain, body, env, EvalQuantifierMode::Lone),
            IRExpr::Match {
                scrutinee, arms, ..
            } => self.eval_match_expr(scrutinee, arms, env),
            IRExpr::Choose {
                var,
                domain,
                predicate,
                ..
            } => self.eval_choose_expr(var, domain, predicate.as_deref(), env),
            IRExpr::Assert { expr, .. } | IRExpr::Assume { expr, .. } => self.eval_expr(expr, env),
            IRExpr::Lam { .. } => {
                Err("lambda values are not directly executable in simulation".to_owned())
            }
            IRExpr::Block { exprs, .. } => self.eval_block_expr(exprs, env),
            IRExpr::IfElse {
                cond,
                then_body,
                else_body,
                ..
            } => self.eval_if_else_expr(cond, then_body, else_body.as_deref(), env),
            IRExpr::App { .. } => self.eval_app(expr, env),
            IRExpr::SetLit { elements, .. } => self.eval_set_lit_expr(elements, env),
            IRExpr::SetComp { .. } => self.eval_set_comp_expr(expr, env),
            IRExpr::SeqLit { elements, .. } => self.eval_seq_lit_expr(elements, env),
            IRExpr::Tuple { elements, ty, .. } => self.eval_tuple_expr(elements, ty, env),
            IRExpr::MapLit { entries, .. } => {
                eval_map_literal(entries, |expr| self.eval_expr(expr, env))
            }
            IRExpr::MapUpdate {
                map, key, value, ..
            } => self.eval_map_update_expr(map, key, value, env),
            IRExpr::Index { map, key, .. } => self.eval_index_expr(map, key, env),
            IRExpr::Card { expr, .. } => self.eval_card_expr(expr, env),
            IRExpr::VarDecl {
                init, rest, name, ..
            } => self.eval_var_decl_expr(name, init, rest, env),
            IRExpr::Sorry { .. } | IRExpr::Todo { .. } => {
                Err("cannot simulate sorry/todo expressions".to_owned())
            }
            IRExpr::Prime { .. }
            | IRExpr::Always { .. }
            | IRExpr::Eventually { .. }
            | IRExpr::Until { .. }
            | IRExpr::Historically { .. }
            | IRExpr::Once { .. }
            | IRExpr::Previously { .. }
            | IRExpr::Since { .. }
            | IRExpr::Aggregate { .. }
            | IRExpr::Saw { .. }
            | IRExpr::RelComp { .. }
            | IRExpr::While { .. } => Err(format!(
                "simulation does not yet support expression kind `{}`",
                expr_kind(expr)
            )),
        }
    }

    fn eval_if_else_expr(
        &self,
        cond: &IRExpr,
        then_body: &IRExpr,
        else_body: Option<&IRExpr>,
        env: &EvalEnv<'_>,
    ) -> Result<WitnessValue, String> {
        if self.eval_bool(cond, env)? {
            self.eval_expr(then_body, env)
        } else if let Some(else_body) = else_body {
            self.eval_expr(else_body, env)
        } else {
            Ok(WitnessValue::Bool(true))
        }
    }

    fn eval_tuple_expr(
        &self,
        elements: &[IRExpr],
        ty: &IRType,
        env: &EvalEnv<'_>,
    ) -> Result<WitnessValue, String> {
        elements
            .iter()
            .map(|element| self.eval_expr(element, env))
            .collect::<Result<Vec<_>, _>>()
            .and_then(|values| product_witness_value(ty, values))
    }

    fn eval_var_expr(&self, name: &str, env: &EvalEnv<'_>) -> Result<WitnessValue, String> {
        if let Some((owner, field)) = name.rsplit_once("::") {
            if let Some(value) = self
                .read_state()
                .system_fields
                .get(owner)
                .and_then(|fields| system_record_value(fields, field))
            {
                return Ok(value);
            }
        }
        if let Some(value) = env.locals.get(name) {
            return Ok(value.clone());
        }
        if let Some(slot) = &env.current_slot {
            if let Some(value) = self.slot_field(slot, name) {
                return Ok(value.clone());
            }
        }
        if let Some(fields) = self.read_state().system_fields.get(env.current_system) {
            if let Some(value) = system_record_value(fields, name) {
                return Ok(value);
            }
        }
        if let Some(constant) = self
            .program
            .constants
            .iter()
            .find(|constant| constant.name == *name)
        {
            if let Some(reason) = self.definitions.constant_error(name) {
                return Err(reason.to_owned());
            }
            // A module definition has neither a receiver nor caller locals.
            return self.eval_expr(
                &constant.value,
                &EvalEnv {
                    stores: None,
                    current_system: "",
                    current_slot: None,
                    locals: BTreeMap::new(),
                },
            );
        }
        // Only definitions with value syntax (e.g. propositions) expand here.
        if let Some(function) = self.functions.get(name) {
            if !function.is_nullary_fn && !matches!(function.body, IRExpr::Lam { .. }) {
                return self.eval_nullary(function, env);
            }
        }
        Err(format!("unknown variable `{name}` in simulation"))
    }

    fn eval_ctor_expr(
        &self,
        enum_name: &str,
        ctor: &str,
        args: &[(String, IRExpr)],
        env: &EvalEnv<'_>,
    ) -> Result<WitnessValue, String> {
        if args.is_empty() {
            return Ok(WitnessValue::EnumVariant {
                enum_name: enum_name.to_owned(),
                variant: ctor.to_owned(),
                fields: BTreeMap::new(),
            });
        }
        let mut fields = BTreeMap::new();
        fields.insert("__ctor".to_owned(), WitnessValue::String(ctor.to_owned()));
        fields.insert(
            "__enum".to_owned(),
            WitnessValue::String(enum_name.to_owned()),
        );
        for (field, expr) in args {
            fields.insert(field.clone(), self.eval_expr(expr, env)?);
        }
        Ok(WitnessValue::Record(fields))
    }

    fn eval_let_expr(
        &self,
        bindings: &[LetBinding],
        body: &IRExpr,
        env: &EvalEnv<'_>,
    ) -> Result<WitnessValue, String> {
        let mut locals = env.locals.clone();
        for binding in bindings {
            let local_env = env.with_locals(locals.clone());
            let value = self.eval_expr(&binding.expr, &local_env)?;
            locals.insert(binding.name.clone(), value);
        }
        self.eval_expr(body, &env.with_locals(locals))
    }

    fn eval_field_expr(
        &self,
        expr: &IRExpr,
        field: &str,
        env: &EvalEnv<'_>,
    ) -> Result<WitnessValue, String> {
        match self.eval_expr(expr, env)? {
            WitnessValue::SlotRef(slot) => {
                self.slot_field(&slot, field).cloned().ok_or_else(|| {
                    format!(
                        "missing field `{field}` on {}[{}]",
                        slot.entity(),
                        slot.slot()
                    )
                })
            }
            WitnessValue::Tuple(values) => crate::ir::types::tuple_field_index(field)
                .and_then(|i| values.get(i))
                .cloned()
                .ok_or_else(|| format!("unknown tuple component `{field}`")),
            WitnessValue::Record(fields) => fields
                .get(field)
                .cloned()
                .ok_or_else(|| format!("missing record field `{field}`")),
            other => Err(format!(
                "cannot project field `{field}` from {}",
                render_value(&other)
            )),
        }
    }

    fn eval_quantifier_expr(
        &self,
        var: &str,
        domain: &IRType,
        body: &IRExpr,
        env: &EvalEnv<'_>,
        mode: EvalQuantifierMode,
    ) -> Result<WitnessValue, String> {
        // A qualified binder ranges over its live slots, even when the
        // verification block names a different system first. Do not evaluate
        // its predicate on inactive slots or members of another store.
        let scoped = match (env.stores, domain) {
            (Some(stores), IRType::Entity { name }) => stores
                .quantified_body(var, name, body, matches!(mode, EvalQuantifierMode::Forall))
                .map(|(range, predicate)| (stores, name, range, predicate)),
            _ => None,
        };
        let (candidates, body) = if let Some((stores, name, range, predicate)) = scoped {
            let slots =
                self.read_state().entity_slots.get(name).ok_or_else(|| {
                    format!("store entity `{name}` is outside the simulation scope")
                })?;
            let capacity = stores
                .capacity(name)
                .ok_or_else(|| format!("missing store capacity for `{name}`"))?;
            if slots.iter().skip(capacity).any(|slot| slot.active) {
                return Err(format!(
                    "active `{name}` slot outside the declared stores in simulation"
                ));
            }
            let active = (range.start..range.end.min(slots.len()))
                .filter(|&i| slots[i].active)
                .map(|i| WitnessValue::SlotRef(EntitySlotRef::new(name.clone(), i)))
                .collect();
            (active, predicate)
        } else {
            (self.candidate_values_for_quantifier(domain, env), body)
        };
        let mut count = 0usize;
        for candidate in candidates {
            let local_env = env.with_binding(var, candidate);
            let holds = self.eval_bool(body, &local_env)?;
            match mode {
                EvalQuantifierMode::Exists if holds => return Ok(WitnessValue::Bool(true)),
                EvalQuantifierMode::Forall if !holds => return Ok(WitnessValue::Bool(false)),
                EvalQuantifierMode::One | EvalQuantifierMode::Lone if holds => count += 1,
                _ => {}
            }
        }
        // A concrete witness or a failing instance above is decisive. Exhausting
        // a sample cannot establish a helper's domain, even under negation.
        if self.contract_depth.get() != 0 && !exhaustive_candidates(domain) {
            return Err("incomplete quantifier domain in simulation".into());
        }
        Ok(WitnessValue::Bool(match mode {
            EvalQuantifierMode::Exists => false,
            EvalQuantifierMode::Forall => true,
            EvalQuantifierMode::One => count == 1,
            EvalQuantifierMode::Lone => count <= 1,
        }))
    }

    fn eval_match_expr(
        &self,
        scrutinee: &IRExpr,
        arms: &[IRMatchArm],
        env: &EvalEnv<'_>,
    ) -> Result<WitnessValue, String> {
        let scrutinee = self.eval_expr(scrutinee, env)?;
        let (locals, body) = self
            .select_expr_match_arm(&scrutinee, arms, env)?
            .ok_or_else(|| "non-exhaustive match in simulation".to_owned())?;
        self.eval_expr(body, &env.with_locals(locals))
    }

    fn eval_choose_expr(
        &self,
        var: &str,
        domain: &IRType,
        predicate: Option<&IRExpr>,
        env: &EvalEnv<'_>,
    ) -> Result<WitnessValue, String> {
        for candidate in self.candidate_values_for_quantifier(domain, env) {
            if let Some(predicate) = predicate {
                let local_env = env.with_binding(var, candidate.clone());
                if !self.eval_bool(predicate, &local_env)? {
                    continue;
                }
            }
            return Ok(candidate);
        }
        Err(format!(
            "pure choose `{var}: {}` found no matching candidate in simulation",
            render_type(domain)
        ))
    }

    fn eval_block_expr(&self, exprs: &[IRExpr], env: &EvalEnv<'_>) -> Result<WitnessValue, String> {
        let mut last = WitnessValue::Bool(true);
        let mut locals = env.locals.clone();
        for expr in exprs {
            let local_env = env.with_locals(locals.clone());
            last = self.eval_expr(expr, &local_env)?;
            if let IRExpr::VarDecl { name, init, .. } = expr {
                let value = self.eval_expr(init, &local_env)?;
                locals.insert(name.clone(), value);
            }
        }
        Ok(last)
    }

    fn eval_set_comp_expr(&self, expr: &IRExpr, env: &EvalEnv<'_>) -> Result<WitnessValue, String> {
        // A sampled type domain cannot stand in for the complete source.
        let IRExpr::SetComp {
            var,
            source: Some(source),
            filter,
            projection,
            ..
        } = expr
        else {
            return Err(
                "simulation needs an explicit finite set source for a comprehension".into(),
            );
        };
        let WitnessValue::Set(members) = self.eval_expr(source, env)? else {
            return Err("simulation requires a concrete set comprehension source".into());
        };
        let mut image = Vec::new();
        for member in members {
            let local = env.with_binding(var, member.clone());
            if self.eval_bool(filter, &local)? {
                let value = match projection {
                    Some(expr) => self.eval_expr(expr, &local)?,
                    None => member,
                };
                insert_set_member(&mut image, value);
            }
        }
        Ok(WitnessValue::Set(image))
    }

    fn eval_set_lit_expr(
        &self,
        elements: &[IRExpr],
        env: &EvalEnv<'_>,
    ) -> Result<WitnessValue, String> {
        let mut members = Vec::new();
        for element in elements {
            insert_set_member(&mut members, self.eval_expr(element, env)?);
        }
        Ok(WitnessValue::Set(members))
    }

    fn eval_seq_lit_expr(
        &self,
        elements: &[IRExpr],
        env: &EvalEnv<'_>,
    ) -> Result<WitnessValue, String> {
        Ok(WitnessValue::Seq(
            elements
                .iter()
                .map(|element| self.eval_expr(element, env))
                .collect::<Result<Vec<_>, _>>()?,
        ))
    }

    fn eval_map_update_expr(
        &self,
        map: &IRExpr,
        key: &IRExpr,
        value: &IRExpr,
        env: &EvalEnv<'_>,
    ) -> Result<WitnessValue, String> {
        let map = self.eval_expr(map, env)?;
        let key = self.eval_expr(key, env)?;
        let value = self.eval_expr(value, env)?;
        match map {
            WitnessValue::Seq(mut elements) => {
                let index = usize::try_from(expect_int(&key)?)
                    .map_err(|_| "sequence update index is out of bounds".to_owned())?;
                let target = elements
                    .get_mut(index)
                    .ok_or_else(|| "sequence update index is out of bounds".to_owned())?;
                *target = value;
                Ok(WitnessValue::Seq(elements))
            }
            WitnessValue::Map(mut entries) => {
                store_map_value(&mut entries, key, value);
                Ok(WitnessValue::Map(entries))
            }
            other => Err(format!(
                "cannot update non-map value {}",
                render_value(&other)
            )),
        }
    }

    fn eval_index_expr(
        &self,
        map: &IRExpr,
        key: &IRExpr,
        env: &EvalEnv<'_>,
    ) -> Result<WitnessValue, String> {
        let map = self.eval_expr(map, env)?;
        let key = self.eval_expr(key, env)?;
        match map {
            WitnessValue::Set(values) => Ok(WitnessValue::Bool(set_contains(&values, &key))),
            WitnessValue::Map(entries) => entries
                .into_iter()
                .find(|(existing, _)| *existing == key)
                .map(|(_, value)| value)
                .ok_or_else(|| "missing map key during simulation".to_owned()),
            WitnessValue::Seq(values) => {
                let index = expect_int(&key)? as usize;
                values
                    .get(index)
                    .cloned()
                    .ok_or_else(|| format!("sequence index {index} out of bounds"))
            }
            other => Err(format!("cannot index value {}", render_value(&other))),
        }
    }

    fn eval_card_expr(&self, expr: &IRExpr, env: &EvalEnv<'_>) -> Result<WitnessValue, String> {
        match self.eval_expr(expr, env)? {
            WitnessValue::Set(values) | WitnessValue::Seq(values) => {
                Ok(WitnessValue::Int(values.len() as i64))
            }
            WitnessValue::Map(entries) => Ok(WitnessValue::Int(entries.len() as i64)),
            other => Err(format!(
                "cannot take cardinality of {}",
                render_value(&other)
            )),
        }
    }

    fn eval_var_decl_expr(
        &self,
        name: &str,
        init: &IRExpr,
        rest: &IRExpr,
        env: &EvalEnv<'_>,
    ) -> Result<WitnessValue, String> {
        let value = self.eval_expr(init, env)?;
        let local_env = env.with_binding(name, value);
        self.eval_expr(rest, &local_env)
    }

    fn eval_nullary(
        &self,
        function: &IRFunction,
        env: &EvalEnv<'_>,
    ) -> Result<WitnessValue, String> {
        let name = &function.name;
        if !self.active_nullary.borrow_mut().insert(name.clone()) {
            return Err(format!("recursive nullary call to `{name}` in simulation"));
        }
        let result = self.eval_named_callable(function, &[], env, false);
        self.active_nullary.borrow_mut().remove(name);
        result
    }

    fn eval_app(&self, expr: &IRExpr, env: &EvalEnv<'_>) -> Result<WitnessValue, String> {
        let (head, args) = expr.application_parts();
        let IRExpr::Var { name, .. } = head else {
            return Err(
                "simulation only supports simple named function/query applications".to_owned(),
            );
        };

        if let Some(function) = self.functions.get(name) {
            if args.is_empty() {
                return self.eval_nullary(function, env);
            }
            return self.eval_named_callable(function, &args, env, false);
        }

        if let Some(system) = self.systems.get(env.current_system) {
            let member = name
                .rsplit_once("::")
                .filter(|(owner, _)| *owner == env.current_system)
                .map_or(name.as_str(), |(_, member)| member);
            if let Some(query) = system.queries.iter().find(|query| query.name == member) {
                if query.params.len() != args.len() {
                    return Err(format!(
                        "arity mismatch calling query `{name}`: expected {}, found {}",
                        query.params.len(),
                        args.len()
                    ));
                }
                let mut locals = BTreeMap::new();
                for (param, arg) in query.params.iter().zip(args) {
                    locals.insert(param.name.clone(), self.eval_expr(arg, env)?);
                }
                let local_env = EvalEnv {
                    stores: None,
                    current_system: env.current_system,
                    current_slot: env.current_slot.clone(),
                    locals,
                };
                self.check_requirements(name, &query.requires, &local_env)?;
                let mut query_locals = local_env.locals.clone();
                return self.eval_exec_expr(
                    &query.body,
                    local_env.current_system,
                    local_env.current_slot.as_ref(),
                    &mut query_locals,
                );
            }
            if let Some(pred) = system.preds.iter().find(|pred| pred.name == member) {
                return self.eval_named_callable(pred, &args, env, true);
            }
        }

        Err(format!("unknown callable `{name}` in simulation"))
    }

    /// Bare reads (including entity refs) use this invocation's admission.
    /// Only owner primes and the returned value come from completion.
    fn check_postcondition(
        &self,
        owner: &str,
        operation: &str,
        post: &IRExpr,
        mut env: EvalEnv<'_>,
        completion: &BTreeMap<String, WitnessValue>,
    ) -> Result<(), String> {
        let mut evaluate = || -> Result<bool, String> {
            let (expr, primed) = postconditions::split_states(post)?;
            for field in primed {
                let value = system_record_value(completion, &field)
                    .ok_or_else(|| format!("missing completion field `{field}`"))?;
                env.locals.insert(postconditions::post_local(&field), value);
            }
            self.eval_contract_bool(&expr, &env)
        };
        if !evaluate().map_err(|reason| {
            format!("evaluating postcondition of {owner}::{operation}: {reason}")
        })? {
            return Err(format!(
                "{}: {owner}::{operation}",
                crate::messages::OPERATION_POSTCONDITION_FAILED
            ));
        }
        Ok(())
    }

    fn eval_contract_bool(&self, expr: &IRExpr, env: &EvalEnv<'_>) -> Result<bool, String> {
        let depth = self.contract_depth.get();
        if depth >= 32 {
            return Err("nested contract evaluation limit reached".into());
        }
        self.contract_depth.set(depth + 1);
        let result = self.eval_bool(expr, env);
        self.contract_depth.set(depth);
        result
    }

    fn check_requirements(
        &self,
        name: &str,
        requirements: &[IRExpr],
        env: &EvalEnv<'_>,
    ) -> Result<(), String> {
        for requirement in requirements {
            let result = self.eval_contract_bool(requirement, env);
            if !result.map_err(|reason| format!("evaluating precondition of `{name}`: {reason}"))? {
                return Err(format!("precondition of `{name}` failed in simulation"));
            }
        }
        Ok(())
    }

    fn eval_named_callable(
        &self,
        function: &IRFunction,
        args: &[&IRExpr],
        env: &EvalEnv<'_>,
        system_predicate: bool,
    ) -> Result<WitnessValue, String> {
        let (params, body) = lam_chain(&function.body);
        if params.len() != args.len() {
            return Err(format!(
                "arity mismatch calling `{}`: expected {}, found {}",
                function.name,
                params.len(),
                args.len()
            ));
        }
        // Evaluate actuals in the caller. Only a system predicate has a
        // receiver. A pure definition must not capture a caller's locals or
        // fields, including names used for zero-argument calls in requires.
        let mut locals = BTreeMap::new();
        for ((param_name, _param_ty), arg) in params.iter().zip(args) {
            locals.insert(param_name.clone(), self.eval_expr(arg, env)?);
        }
        let local_env = EvalEnv {
            stores: None,
            current_system: if system_predicate {
                env.current_system
            } else {
                ""
            },
            current_slot: if system_predicate {
                env.current_slot.clone()
            } else {
                None
            },
            locals,
        };
        if let Some(width) = crate::ir::word_constructor_width(&function.name) {
            let ([(param, _)], [domain]) = (params.as_slice(), function.requires.as_slice()) else {
                return Err("invalid checked word constructor".into());
            };
            if !self.eval_bool(domain, &local_env)? {
                let value = local_env
                    .locals
                    .get(param)
                    .and_then(WitnessValue::as_integer)
                    .ok_or("expected an integer argument to checked word construction")?;
                return Err(crate::ir::word_fit_error(width, &value));
            }
        } else {
            self.check_requirements(&function.name, &function.requires, &local_env)?;
        }
        let mut call_locals = local_env.locals.clone();
        self.eval_exec_expr(
            body,
            local_env.current_system,
            local_env.current_slot.as_ref(),
            &mut call_locals,
        )
    }

    fn candidate_values_for_quantifier(
        &self,
        domain: &IRType,
        env: &EvalEnv<'_>,
    ) -> Vec<WitnessValue> {
        let system = self
            .systems
            .get(env.current_system)
            .copied()
            .or_else(|| self.systems.values().next().copied());
        system
            .map(|system| self.candidate_values(system, domain))
            .unwrap_or_default()
    }

    fn select_match_arm<'b>(
        &self,
        scrutinee: &WitnessValue,
        arms: &'b [crate::ir::types::IRActionMatchArm],
        env: &EvalEnv<'_>,
    ) -> Result<Option<(BTreeMap<String, WitnessValue>, &'b [IRAction])>, String> {
        for arm in arms {
            if let Some(bindings) = pattern_bindings(scrutinee, &arm.pattern) {
                let mut locals = env.locals.clone();
                locals.extend(bindings);
                let local_env = env.with_locals(locals.clone());
                if let Some(guard) = &arm.guard {
                    if !self.eval_bool(guard, &local_env)? {
                        continue;
                    }
                }
                return Ok(Some((locals, &arm.body)));
            }
        }
        Ok(None)
    }

    fn select_expr_match_arm<'b>(
        &self,
        scrutinee: &WitnessValue,
        arms: &'b [IRMatchArm],
        env: &EvalEnv<'_>,
    ) -> Result<Option<(BTreeMap<String, WitnessValue>, &'b IRExpr)>, String> {
        for arm in arms {
            if let Some(bindings) = pattern_bindings(scrutinee, &arm.pattern) {
                let mut locals = env.locals.clone();
                locals.extend(bindings);
                let local_env = env.with_locals(locals.clone());
                if let Some(guard) = &arm.guard {
                    if !self.eval_bool(guard, &local_env)? {
                        continue;
                    }
                }
                return Ok(Some((locals, &arm.body)));
            }
        }
        Ok(None)
    }

    fn slot_field<'b>(&'b self, slot: &EntitySlotRef, field: &str) -> Option<&'b WitnessValue> {
        self.read_state()
            .entity_slots
            .get(slot.entity())
            .and_then(|slots| slots.get(slot.slot()))
            .and_then(|slot| slot.fields.get(field))
    }

    fn eval_env<'b>(
        current_system: &'b str,
        current_slot: Option<&EntitySlotRef>,
        locals: &BTreeMap<String, WitnessValue>,
    ) -> EvalEnv<'b> {
        EvalEnv {
            stores: None,
            current_system,
            current_slot: current_slot.cloned(),
            locals: locals.clone(),
        }
    }

    fn eval_exec_expr(
        &self,
        expr: &IRExpr,
        current_system: &str,
        current_slot: Option<&EntitySlotRef>,
        locals: &mut BTreeMap<String, WitnessValue>,
    ) -> Result<WitnessValue, String> {
        match expr {
            IRExpr::Block { exprs, .. } => {
                let mut last = WitnessValue::Bool(true);
                for expr in exprs {
                    last = self.eval_exec_stmt(expr, current_system, current_slot, locals)?;
                }
                Ok(last)
            }
            IRExpr::VarDecl {
                name, init, rest, ..
            } => {
                let env = Self::eval_env(current_system, current_slot, locals);
                let value = self.eval_expr(init, &env)?;
                let mut scoped = locals.clone();
                scoped.insert(name.clone(), value);
                self.eval_exec_expr(rest, current_system, current_slot, &mut scoped)
            }
            IRExpr::While { cond, body, .. } => {
                const LOOP_LIMIT: usize = 1024;
                for _ in 0..LOOP_LIMIT {
                    let env = Self::eval_env(current_system, current_slot, locals);
                    if !self.eval_bool(cond, &env)? {
                        return Ok(WitnessValue::Bool(true));
                    }
                    self.eval_exec_stmt(body, current_system, current_slot, locals)?;
                }
                Err("simulation loop iteration limit exceeded".to_owned())
            }
            IRExpr::IfElse {
                cond,
                then_body,
                else_body,
                ..
            } => {
                let env = Self::eval_env(current_system, current_slot, locals);
                if self.eval_bool(cond, &env)? {
                    self.eval_exec_expr(then_body, current_system, current_slot, locals)
                } else if let Some(else_body) = else_body {
                    self.eval_exec_expr(else_body, current_system, current_slot, locals)
                } else {
                    Ok(WitnessValue::Bool(true))
                }
            }
            IRExpr::Match {
                scrutinee, arms, ..
            } => {
                let env = Self::eval_env(current_system, current_slot, locals);
                let scrutinee = self.eval_expr(scrutinee, &env)?;
                let (mut arm_locals, body) = self
                    .select_expr_match_arm(&scrutinee, arms, &env)?
                    .ok_or_else(|| "non-exhaustive match in simulation".to_owned())?;
                self.eval_exec_expr(body, current_system, current_slot, &mut arm_locals)
            }
            IRExpr::Let { bindings, body, .. } => {
                let mut scoped = locals.clone();
                for binding in bindings {
                    let env = Self::eval_env(current_system, current_slot, &scoped);
                    let value = self.eval_expr(&binding.expr, &env)?;
                    scoped.insert(binding.name.clone(), value);
                }
                self.eval_exec_expr(body, current_system, current_slot, &mut scoped)
            }
            _ => {
                let env = Self::eval_env(current_system, current_slot, locals);
                self.eval_expr(expr, &env)
            }
        }
    }

    fn eval_exec_stmt(
        &self,
        expr: &IRExpr,
        current_system: &str,
        current_slot: Option<&EntitySlotRef>,
        locals: &mut BTreeMap<String, WitnessValue>,
    ) -> Result<WitnessValue, String> {
        if let IRExpr::BinOp {
            op, left, right, ..
        } = expr
        {
            // Assignment (`=`) is the dedicated `OpAssign` op, distinct from
            // an equality comparison (`OpEq`). Keying on `OpAssign` keeps a
            // body-position `a == b` from being executed as the mutation
            // `a := b`.
            if op == "OpAssign" {
                if let IRExpr::Var { name, .. } = left.as_ref() {
                    let value = self.eval_exec_expr(right, current_system, current_slot, locals)?;
                    locals.insert(name.clone(), value);
                    return Ok(WitnessValue::Bool(true));
                }
            }
        }
        self.eval_exec_expr(expr, current_system, current_slot, locals)
    }
}

#[derive(Clone, Debug)]
struct EvalEnv<'a> {
    stores: Option<&'a VerifyStoreLayout>,
    current_system: &'a str,
    current_slot: Option<EntitySlotRef>,
    locals: BTreeMap<String, WitnessValue>,
}

impl EvalEnv<'_> {
    fn with_locals(&self, locals: BTreeMap<String, WitnessValue>) -> Self {
        Self {
            stores: self.stores,
            current_system: self.current_system,
            current_slot: self.current_slot.clone(),
            locals,
        }
    }

    fn with_binding(&self, name: &str, value: WitnessValue) -> Self {
        let mut locals = self.locals.clone();
        locals.insert(name.to_owned(), value);
        self.with_locals(locals)
    }
}

#[derive(Clone, Copy)]
enum EvalQuantifierMode {
    Exists,
    Forall,
    One,
    Lone,
}

#[derive(Clone, Debug)]
enum AssignmentTarget {
    SystemField { system: String, field: String },
    EntityField { slot: EntitySlotRef, field: String },
}

fn enumerate_bindings_recursive(
    params: &[(String, Vec<WitnessValue>)],
    index: usize,
    current: &mut BTreeMap<String, WitnessValue>,
    out: &mut Vec<BTreeMap<String, WitnessValue>>,
    limit: usize,
) {
    if out.len() >= limit {
        return;
    }
    if index == params.len() {
        out.push(current.clone());
        return;
    }
    let (name, values) = &params[index];
    for value in values {
        current.insert(name.clone(), value.clone());
        enumerate_bindings_recursive(params, index + 1, current, out, limit);
        current.remove(name);
        if out.len() >= limit {
            return;
        }
    }
}

fn initial_field_value(
    field: &IRField,
    fresh_identity: Option<usize>,
    definitions: &crate::verify::defenv::DefEnv,
) -> Result<WitnessValue, String> {
    if !field.is_identity {
        if let Some(value) = definitions.constant_field_value(field)? {
            return Ok(value);
        }
    }
    deterministic_field_value(field, fresh_identity)
}

fn deterministic_field_value(
    field: &IRField,
    fresh_identity: Option<usize>,
) -> Result<WitnessValue, String> {
    if field.is_identity {
        return Ok(WitnessValue::Identity(format!(
            "sim-{}",
            fresh_identity.unwrap_or(0)
        )));
    }
    if let Some(default) = &field.default {
        // Evaluate static defaults recursively, including collection elements.
        return eval_static_expr(default, fresh_identity);
    }
    zero_value_for_type(&field.ty, fresh_identity)
}

fn product_witness_value(ty: &IRType, values: Vec<WitnessValue>) -> Result<WitnessValue, String> {
    match ty {
        IRType::Record { fields, .. } if fields.len() == values.len() => Ok(WitnessValue::Record(
            fields
                .iter()
                .map(|field| field.name.clone())
                .zip(values)
                .collect(),
        )),
        IRType::Tuple { elements } if elements.len() == values.len() => {
            Ok(WitnessValue::Tuple(values))
        }
        _ => Err("product literal type or arity mismatch".to_owned()),
    }
}

fn eval_static_expr(expr: &IRExpr, fresh_identity: Option<usize>) -> Result<WitnessValue, String> {
    match expr {
        IRExpr::MapLit { entries, .. } => {
            eval_map_literal(entries, |expr| eval_static_expr(expr, fresh_identity))
        }
        IRExpr::SeqLit { elements, .. } => Ok(WitnessValue::Seq(
            elements
                .iter()
                .map(|element| eval_static_expr(element, fresh_identity))
                .collect::<Result<Vec<_>, _>>()?,
        )),
        IRExpr::UnOp { op, operand, .. } => {
            eval_unop(op, &eval_static_expr(operand, fresh_identity)?)
        }
        IRExpr::Lit { value, .. } => Ok(match value {
            LitVal::Int { value } => WitnessValue::Int(*value),
            LitVal::BigInt { value } => WitnessValue::BigInt(value.clone()),
            LitVal::Real { value } => real_witness_value(*value),
            LitVal::Float { value } => float_witness_value(*value),
            LitVal::Bool { value } => WitnessValue::Bool(*value),
            LitVal::Str { value } => WitnessValue::String(value.clone()),
        }),
        IRExpr::Ctor {
            enum_name,
            ctor,
            args,
            ..
        } => {
            if args.is_empty() {
                Ok(WitnessValue::EnumVariant {
                    enum_name: enum_name.clone(),
                    variant: ctor.clone(),
                    fields: BTreeMap::new(),
                })
            } else {
                let mut fields = BTreeMap::new();
                fields.insert("__ctor".to_owned(), WitnessValue::String(ctor.clone()));
                fields.insert("__enum".to_owned(), WitnessValue::String(enum_name.clone()));
                for (field, value) in args {
                    fields.insert(field.clone(), eval_static_expr(value, fresh_identity)?);
                }
                Ok(WitnessValue::Record(fields))
            }
        }
        IRExpr::Tuple { elements, ty, .. } => {
            let values = elements
                .iter()
                .map(|element| eval_static_expr(element, fresh_identity))
                .collect::<Result<Vec<_>, _>>()?;
            product_witness_value(ty, values)
        }
        IRExpr::Var { name, .. } if name == "$" => match fresh_identity {
            Some(index) => Ok(WitnessValue::Identity(format!("sim-{index}"))),
            None => Err("unexpected `$` in static default evaluation".to_owned()),
        },
        _ => Err(format!(
            "simulation default evaluation does not support expression kind `{}`",
            expr_kind(expr)
        )),
    }
}

fn zero_value_for_type(ty: &IRType, fresh_identity: Option<usize>) -> Result<WitnessValue, String> {
    match ty {
        IRType::Int => Ok(WitnessValue::Int(0)),
        IRType::Bool => Ok(WitnessValue::Bool(false)),
        IRType::String => Ok(WitnessValue::String(String::new())),
        IRType::Identity => Ok(WitnessValue::Identity(format!(
            "sim-{}",
            fresh_identity.unwrap_or(0)
        ))),
        IRType::Real => Ok(WitnessValue::Real("0".to_owned())),
        IRType::Float => Ok(WitnessValue::Float("0".to_owned())),
        IRType::Enum { name, variants } => {
            let variant = variants
                .first()
                .ok_or_else(|| format!("enum `{name}` has no variants"))?;
            if variant.fields.is_empty() {
                Ok(WitnessValue::EnumVariant {
                    enum_name: name.clone(),
                    variant: variant.name.clone(),
                    fields: BTreeMap::new(),
                })
            } else {
                record_value_for_variant(name, variant, fresh_identity)
            }
        }
        IRType::Set { .. } => Ok(WitnessValue::Set(Vec::new())),
        IRType::Seq { .. } => Ok(WitnessValue::Seq(Vec::new())),
        IRType::Map { .. } => Ok(WitnessValue::Map(Vec::new())),
        IRType::Tuple { elements } => Ok(WitnessValue::Tuple(
            elements
                .iter()
                .map(|element| zero_value_for_type(element, fresh_identity))
                .collect::<Result<Vec<_>, _>>()?,
        )),
        IRType::Record { fields, .. } => {
            let mut out = BTreeMap::new();
            for field in fields {
                out.insert(
                    field.name.clone(),
                    zero_value_for_type(&field.ty, fresh_identity)?,
                );
            }
            Ok(WitnessValue::Record(out))
        }
        IRType::Refinement { base, .. } => zero_value_for_type(base, fresh_identity),
        IRType::Entity { name } => Err(format!(
            "cannot synthesize standalone default entity value for `{name}`"
        )),
        IRType::Fn { .. } => Ok(WitnessValue::Opaque {
            display: "<fn>".to_owned(),
            ty: None,
        }),
    }
}

fn record_value_for_variant(
    enum_name: &str,
    variant: &IRVariant,
    fresh_identity: Option<usize>,
) -> Result<WitnessValue, String> {
    let mut fields = BTreeMap::new();
    fields.insert(
        "__ctor".to_owned(),
        WitnessValue::String(variant.name.clone()),
    );
    fields.insert(
        "__enum".to_owned(),
        WitnessValue::String(enum_name.to_owned()),
    );
    for field in &variant.fields {
        fields.insert(
            field.name.clone(),
            zero_value_for_type(&field.ty, fresh_identity)?,
        );
    }
    Ok(WitnessValue::Record(fields))
}

fn collect_crosscall_systems<'a>(
    program: &'a IRProgram,
    step: &IRSystemAction,
    out: &mut BTreeMap<String, &'a IRSystem>,
) -> Result<(), String> {
    for action in &step.body {
        collect_action_crosscalls(program, action, out)?;
    }
    Ok(())
}

fn collect_action_crosscalls<'a>(
    program: &'a IRProgram,
    action: &IRAction,
    out: &mut BTreeMap<String, &'a IRSystem>,
) -> Result<(), String> {
    match action {
        IRAction::Choose { ops, .. }
        | IRAction::ForAll { ops, .. }
        | IRAction::UpdateGroup { ops } => {
            for op in ops {
                collect_action_crosscalls(program, op, out)?;
            }
        }
        IRAction::CrossCall { system, .. } | IRAction::LetCrossCall { system, .. } => {
            let target = program
                .systems
                .iter()
                .find(|candidate| candidate.name == *system)
                .ok_or_else(|| format!("unknown cross-call system `{system}`"))?;
            out.entry(system.clone()).or_insert(target);
            for step in &target.actions {
                collect_crosscall_systems(program, step, out)?;
            }
        }
        IRAction::Match { arms, .. } => {
            if let IRAction::Match {
                scrutinee:
                    IRActionMatchScrutinee::CrossCall {
                        system,
                        command: _,
                        args: _,
                    },
                ..
            } = action
            {
                let target = program
                    .systems
                    .iter()
                    .find(|candidate| candidate.name == *system)
                    .ok_or_else(|| format!("unknown cross-call system `{system}`"))?;
                out.entry(system.clone()).or_insert(target);
                for step in &target.actions {
                    collect_crosscall_systems(program, step, out)?;
                }
            }
            for arm in arms {
                for op in &arm.body {
                    collect_action_crosscalls(program, op, out)?;
                }
            }
        }
        IRAction::Create { .. } | IRAction::Apply { .. } | IRAction::ExprStmt { .. } => {}
    }
    Ok(())
}

fn lam_chain(expr: &IRExpr) -> (Vec<(String, IRType)>, &IRExpr) {
    let mut params = Vec::new();
    let mut current = expr;
    while let IRExpr::Lam {
        param,
        param_type,
        body,
        ..
    } = current
    {
        params.push((param.clone(), param_type.clone()));
        current = body.as_ref();
    }
    (params, current)
}

fn pattern_bindings(
    value: &WitnessValue,
    pattern: &IRPattern,
) -> Option<BTreeMap<String, WitnessValue>> {
    match pattern {
        IRPattern::PWild => Some(BTreeMap::new()),
        IRPattern::PVar { name } => {
            let mut bindings = BTreeMap::new();
            bindings.insert(name.clone(), value.clone());
            Some(bindings)
        }
        IRPattern::POr { left, right } => {
            pattern_bindings(value, left).or_else(|| pattern_bindings(value, right))
        }
        IRPattern::PCtor { name, fields } => match value {
            WitnessValue::EnumVariant { variant, .. } if variant == name && fields.is_empty() => {
                Some(BTreeMap::new())
            }
            WitnessValue::Record(record) => {
                let Some(WitnessValue::String(ctor)) = record.get("__ctor") else {
                    return None;
                };
                if ctor != name {
                    return None;
                }
                let mut bindings = BTreeMap::new();
                for field in fields {
                    let field_value = record.get(&field.name)?;
                    let nested = pattern_bindings(field_value, &field.pattern)?;
                    bindings.extend(nested);
                }
                Some(bindings)
            }
            _ => None,
        },
    }
}

/// Parse a real-typed witness value as an exact rational.
/// Returns `None` for non-real operands so callers fall through to
/// other type handling.
fn real_operand(value: &WitnessValue) -> Option<Result<abide_core::real::Real, String>> {
    match value {
        WitnessValue::Real(text) => Some(
            text.parse::<abide_core::real::Real>()
                .map_err(|err| format!("cannot execute real value `{text}` exactly: {err}")),
        ),
        _ => None,
    }
}

/// Parse a witness value as an IEEE-754 binary64 `float` (DDR-059). `float` is
/// host `f64`, distinct from mathematical `real`; parsing also accepts
/// `NaN`/`inf`/`-inf`. Returns `None` for non-float operands.
fn float_operand(value: &WitnessValue) -> Option<Result<f64, String>> {
    match value {
        WitnessValue::Float(text) => Some(
            text.parse::<f64>()
                .map_err(|err| format!("invalid float value `{text}`: {err}")),
        ),
        _ => None,
    }
}

/// Render an `f64` as a witness string that round-trips (`NaN`, `inf`, `-inf`,
/// `-0` are all parseable by `f64::from_str`).
fn float_witness(value: f64) -> WitnessValue {
    WitnessValue::Float(value.to_string())
}

/// Evaluate a binary operator on two `float` operands with host `f64`
/// (IEEE-754 binary64) semantics, matching the SMT backend's FP theory. Returns
/// `None` unless both operands are float-typed.
// `==`/`!=` on f64 is the intended IEEE comparison (NaN unordered, +0 == -0),
// not an approximate-equality bug, so the float_cmp lint does not apply.
#[allow(clippy::float_cmp)]
fn try_float_binop(
    op: &str,
    left: &WitnessValue,
    right: &WitnessValue,
) -> Option<Result<WitnessValue, String>> {
    let (left, right) = (float_operand(left)?, float_operand(right)?);
    Some((|| {
        let (l, r) = (left?, right?);
        Ok(match op {
            "+" | "OpAdd" => float_witness(l + r),
            "-" | "OpSub" => float_witness(l - r),
            "*" | "OpMul" => float_witness(l * r),
            "/" | "OpDiv" => float_witness(l / r),
            // Exact Euclidean remainder rounded once to binary64. The host
            // primitive avoids an overflowing quotient; endpoint |r| is kept.
            "%" | "OpMod" => {
                if r == 0.0 {
                    return Err("float modulo by zero".to_owned());
                }
                let remainder = if l.is_finite() && r.is_finite() {
                    l.rem_euclid(r)
                } else {
                    f64::NAN
                };
                float_witness(if remainder == 0.0 { 0.0 } else { remainder })
            }
            // IEEE comparisons: NaN is unordered, +0.0 == -0.0.
            "==" | "OpEq" => WitnessValue::Bool(l == r),
            "!=" | "OpNEq" => WitnessValue::Bool(l != r),
            ">" | "OpGt" => WitnessValue::Bool(l > r),
            ">=" | "OpGe" => WitnessValue::Bool(l >= r),
            "<" | "OpLt" => WitnessValue::Bool(l < r),
            "<=" | "OpLe" => WitnessValue::Bool(l <= r),
            other => {
                return Err(format!(
                    "unsupported float operator `{other}` in simulation"
                ))
            }
        })
    })())
}

/// Render an exact rational real back into a witness value.
fn real_witness(value: abide_core::real::Real) -> WitnessValue {
    WitnessValue::Real(value.to_string())
}

/// Evaluate supported real operations exactly on rational representations.
/// This is a partial evaluator of mathematical real arithmetic, never an
/// approximation through `f64`. Only embed integers when paired with a real.
fn try_real_binop(
    op: &str,
    left: &WitnessValue,
    right: &WitnessValue,
) -> Option<Result<WitnessValue, String>> {
    if !matches!(left, WitnessValue::Real(_)) && !matches!(right, WitnessValue::Real(_)) {
        return None;
    }
    let operand = |value: &WitnessValue| {
        real_operand(value).or_else(|| {
            value
                .as_integer()
                .map(|int| abide_core::real::Real::from_integer(int).map_err(|err| err.to_string()))
        })
    };
    let (left, right) = (operand(left)?, operand(right)?);
    Some((|| {
        let (l, r) = (left?, right?);
        let arith = |res: Result<abide_core::real::Real, abide_core::real::RealArithError>| {
            res.map(real_witness).map_err(|err| err.to_string())
        };
        match op {
            "+" | "OpAdd" => arith(l.checked_add(r)),
            "-" | "OpSub" => arith(l.checked_sub(r)),
            "*" | "OpMul" => arith(l.checked_mul(r)),
            "/" | "OpDiv" => arith(l.checked_div(r)),
            "%" | "mod" | "OpMod" => arith(l.checked_rem_euclid(r)),
            "==" | "OpEq" => Ok(WitnessValue::Bool(l == r)),
            "!=" | "OpNEq" => Ok(WitnessValue::Bool(l != r)),
            ">" | "OpGt" => Ok(WitnessValue::Bool(l > r)),
            ">=" | "OpGe" => Ok(WitnessValue::Bool(l >= r)),
            "<" | "OpLt" => Ok(WitnessValue::Bool(l < r)),
            "<=" | "OpLe" => Ok(WitnessValue::Bool(l <= r)),
            other => Err(format!("unsupported real operator `{other}` in simulation")),
        }
    })())
}

/// Mathematical integers share one evaluator regardless of storage width.
fn try_integer_binop(
    op: &str,
    left: &WitnessValue,
    right: &WitnessValue,
) -> Option<Result<WitnessValue, String>> {
    let (l, r) = (left.as_integer()?, right.as_integer()?);
    let value = WitnessValue::from_integer;
    Some(match op {
        "+" | "OpAdd" | "OpConc" => Ok(value(l + r)),
        "-" | "OpSub" => Ok(value(l - r)),
        "*" | "OpMul" => Ok(value(l * r)),
        "/" | "OpDiv" => abide_core::integer::div_rem_euclid(&l, &r)
            .map(|(q, _)| value(q))
            .map_err(|err| err.to_string()),
        "%" | "mod" | "OpMod" => abide_core::integer::div_rem_euclid(&l, &r)
            .map(|(_, rem)| value(rem))
            .map_err(|_| "modulo by zero".to_owned()),
        "==" | "OpEq" => Ok(WitnessValue::Bool(l == r)),
        "!=" | "OpNEq" => Ok(WitnessValue::Bool(l != r)),
        ">=" | "OpGe" => Ok(WitnessValue::Bool(l >= r)),
        ">" | "OpGt" => Ok(WitnessValue::Bool(l > r)),
        "<=" | "OpLe" => Ok(WitnessValue::Bool(l <= r)),
        "<" | "OpLt" => Ok(WitnessValue::Bool(l < r)),
        _ => return None,
    })
}

fn eval_map_literal(
    entries: &[(IRExpr, IRExpr)],
    mut eval: impl FnMut(&IRExpr) -> Result<WitnessValue, String>,
) -> Result<WitnessValue, String> {
    let mut result = Vec::with_capacity(entries.len());
    for (key, value) in entries {
        store_map_value(&mut result, eval(key)?, eval(value)?);
    }
    Ok(WitnessValue::Map(result))
}

fn store_map_value(
    entries: &mut Vec<(WitnessValue, WitnessValue)>,
    key: WitnessValue,
    value: WitnessValue,
) {
    if let Some(entry) = entries.iter_mut().find(|(existing, _)| existing == &key) {
        entry.1 = value;
    } else {
        entries.push((key, value));
    }
}

fn eval_binop(op: &str, left: &WitnessValue, right: &WitnessValue) -> Result<WitnessValue, String> {
    // `real` operands use exact-rational arithmetic and `float` operands use
    // host f64 (IEEE-754 binary64) — both matching the SMT backend — before the
    // integer/collection handling below. The two never mix (DDR-059).
    if let Some(result) = try_real_binop(op, left, right) {
        return result;
    }
    if let Some(result) = try_float_binop(op, left, right) {
        return result;
    }
    if let Some(result) = try_integer_binop(op, left, right) {
        return result;
    }
    match op {
        "OpSeqPrefix" | "OpSeqSuffix" | "OpSeqContains" => {
            let WitnessValue::Seq(values) = left else {
                return Err("expected a sequence".into());
            };
            if op == "OpSeqContains" {
                for value in values {
                    if matches!(eval_binop("OpEq", value, right)?, WitnessValue::Bool(true)) {
                        return Ok(WitnessValue::Bool(true));
                    }
                }
                return Ok(WitnessValue::Bool(false));
            }
            let cut = usize::try_from(expect_int(right)?)
                .ok()
                .filter(|n| *n <= values.len())
                .ok_or_else(|| "sequence slice out of bounds".to_owned())?;
            let (prefix, suffix) = values.split_at(cut);
            Ok(WitnessValue::Seq(
                if op == "OpSeqPrefix" { prefix } else { suffix }.to_vec(),
            ))
        }
        "OpSeqConcat" | "OpSeqCons" => match (left, right) {
            (WitnessValue::Seq(left), WitnessValue::Seq(right)) => Ok(WitnessValue::Seq(
                left.iter().chain(right).cloned().collect(),
            )),
            _ => Err(format!("`{op}` requires two sequences in simulation")),
        },
        "==" | "OpEq" => Ok(WitnessValue::Bool(witness_values_equal(left, right))),
        "!=" | "OpNEq" => Ok(WitnessValue::Bool(!witness_values_equal(left, right))),
        "and" | "&&" | "OpAnd" => Ok(WitnessValue::Bool(
            expect_bool(left)? && expect_bool(right)?,
        )),
        "or" | "||" | "OpOr" => Ok(WitnessValue::Bool(
            expect_bool(left)? || expect_bool(right)?,
        )),
        "implies" | "=>" | "OpImplies" => Ok(WitnessValue::Bool(
            !expect_bool(left)? || expect_bool(right)?,
        )),
        "+" | "OpAdd" | "OpConc" => match (left, right) {
            (WitnessValue::String(l), WitnessValue::String(r)) => {
                Ok(WitnessValue::String(format!("{l}{r}")))
            }
            (WitnessValue::Set(l), WitnessValue::Set(r)) => {
                let mut values = l.clone();
                for value in r {
                    insert_set_member(&mut values, value.clone());
                }
                Ok(WitnessValue::Set(values))
            }
            (WitnessValue::Seq(l), WitnessValue::Seq(r)) => {
                let mut values = l.clone();
                values.extend(r.clone());
                Ok(WitnessValue::Seq(values))
            }
            _ => Err(format!(
                "unsupported `+` operands: {} and {}",
                render_value(left),
                render_value(right)
            )),
        },
        "OpMapHas" => match left {
            WitnessValue::Map(entries) => Ok(WitnessValue::Bool(
                entries.iter().any(|(key, _)| key == right),
            )),
            _ => Err(format!(
                "map membership requires a map, found {}",
                render_value(left)
            )),
        },
        "in" => match right {
            WitnessValue::Set(values) => Ok(WitnessValue::Bool(set_contains(values, left))),
            WitnessValue::Seq(values) => Ok(WitnessValue::Bool(values.contains(left))),
            _ => Err(format!(
                "unsupported `in` right operand: {}",
                render_value(right)
            )),
        },
        _ => Err(format!("unsupported binary operator `{op}` in simulation")),
    }
}

fn set_contains(members: &[WitnessValue], value: &WitnessValue) -> bool {
    members
        .iter()
        .any(|member| witness_values_equal(member, value))
}

fn insert_set_member(members: &mut Vec<WitnessValue>, value: WitnessValue) {
    if !set_contains(members, &value) {
        members.push(value);
    }
}

fn witness_values_equal(left: &WitnessValue, right: &WitnessValue) -> bool {
    match (left, right) {
        (WitnessValue::Set(a), WitnessValue::Set(b)) => {
            a.iter().all(|v| set_contains(b, v)) && b.iter().all(|v| set_contains(a, v))
        }
        (
            WitnessValue::EnumVariant {
                enum_name: left_enum,
                variant: left_variant,
                ..
            },
            WitnessValue::EnumVariant {
                enum_name: right_enum,
                variant: right_variant,
                ..
            },
        ) => {
            left_variant == right_variant
                && normalize_type_name(left_enum) == normalize_type_name(right_enum)
        }
        _ => left == right,
    }
}

fn normalize_type_name(name: &str) -> &str {
    name.rsplit("::").next().unwrap_or(name)
}

fn eval_unop(op: &str, value: &WitnessValue) -> Result<WitnessValue, String> {
    match op {
        "OpSeqHead" | "OpSeqTail" | "OpSeqLength" | "OpSeqEmpty" => {
            let WitnessValue::Seq(values) = value else {
                return Err(format!("`{op}` requires a sequence in simulation"));
            };
            match op {
                "OpSeqHead" => values
                    .first()
                    .cloned()
                    .ok_or_else(|| "Seq::head is undefined for an empty sequence".to_owned()),
                "OpSeqTail" => Ok(WitnessValue::Seq(values.iter().skip(1).cloned().collect())),
                "OpSeqLength" => i64::try_from(values.len())
                    .map(WitnessValue::Int)
                    .map_err(|_| "sequence length exceeds supported integer range".to_owned()),
                _ => Ok(WitnessValue::Bool(values.is_empty())),
            }
        }
        "not" | "!" | "OpNot" => Ok(WitnessValue::Bool(!expect_bool(value)?)),
        // Real negation uses the exact-rational contract.
        "-" | "OpNeg" if real_operand(value).is_some() => {
            let real = real_operand(value).expect("real operand")?;
            real.checked_neg()
                .map(real_witness)
                .map_err(|err| err.to_string())
        }
        // Float negation uses host f64 (IEEE-754, preserves signed zero/NaN).
        "-" | "OpNeg" if float_operand(value).is_some() => float_operand(value)
            .expect("float operand")
            .map(|f| float_witness(-f)),
        // Checked integer negation via the shared contract: `-i64::MIN` is an
        // error, never a panic or wrap, matching the explicit-state checker and SMT.
        "-" | "OpNeg" => value
            .as_integer()
            .map(|value| WitnessValue::from_integer(-value))
            .ok_or_else(|| format!("expected int, found {}", render_value(value))),
        _ => Err(format!("unsupported unary operator `{op}` in simulation")),
    }
}

fn expect_bool(value: &WitnessValue) -> Result<bool, String> {
    match value {
        WitnessValue::Bool(value) => Ok(*value),
        other => Err(format!("expected bool, found {}", render_value(other))),
    }
}

fn expect_int(value: &WitnessValue) -> Result<i64, String> {
    match value {
        WitnessValue::Int(value) => Ok(*value),
        other => Err(format!("expected int, found {}", render_value(other))),
    }
}

fn expr_kind(expr: &IRExpr) -> &'static str {
    match expr {
        IRExpr::Lit { .. } => "lit",
        IRExpr::Var { .. } => "var",
        IRExpr::Ctor { .. } => "ctor",
        IRExpr::BinOp { .. } => "binop",
        IRExpr::UnOp { .. } => "unop",
        IRExpr::App { .. } => "app",
        IRExpr::Lam { .. } => "lam",
        IRExpr::Let { .. } => "let",
        IRExpr::Forall { .. } => "forall",
        IRExpr::Exists { .. } => "exists",
        IRExpr::One { .. } => "one",
        IRExpr::Lone { .. } => "lone",
        IRExpr::Field { .. } => "field",
        IRExpr::Prime { .. } => "prime",
        IRExpr::Always { .. } => "always",
        IRExpr::Eventually { .. } => "eventually",
        IRExpr::Until { .. } => "until",
        IRExpr::Historically { .. } => "historically",
        IRExpr::Once { .. } => "once",
        IRExpr::Previously { .. } => "previously",
        IRExpr::Since { .. } => "since",
        IRExpr::Aggregate { .. } => "aggregate",
        IRExpr::Saw { .. } => "saw",
        IRExpr::Match { .. } => "match",
        IRExpr::Choose { .. } => "choose",
        IRExpr::MapUpdate { .. } => "map_update",
        IRExpr::Index { .. } => "index",
        IRExpr::SetLit { .. } => "set_lit",
        IRExpr::SeqLit { .. } => "seq_lit",
        IRExpr::Tuple { .. } => "tuple",
        IRExpr::MapLit { .. } => "map_lit",
        IRExpr::SetComp { .. } => "set_comp",
        IRExpr::RelComp { .. } => "rel_comp",
        IRExpr::Card { .. } => "card",
        IRExpr::Sorry { .. } => "sorry",
        IRExpr::Todo { .. } => "todo",
        IRExpr::Assert { .. } => "assert",
        IRExpr::Assume { .. } => "assume",
        IRExpr::Block { .. } => "block",
        IRExpr::VarDecl { .. } => "var_decl",
        IRExpr::While { .. } => "while",
        IRExpr::IfElse { .. } => "if_else",
    }
}

/// Build a witness from the exact source-denoted real value.
fn real_witness_value(value: abide_core::real::Real) -> WitnessValue {
    WitnessValue::Real(value.to_string())
}

/// Build an IEEE-754 binary64 witness value.
fn float_witness_value(value: f64) -> WitnessValue {
    // Preserve the actual binary64 value.
    float_witness(value)
}

fn render_value(value: &WitnessValue) -> String {
    match value {
        WitnessValue::Unknown => "?".to_owned(),
        WitnessValue::Int(value) => value.to_string(),
        WitnessValue::BigInt(value) => value.to_string(),
        WitnessValue::Bool(value) => value.to_string(),
        WitnessValue::Real(value)
        | WitnessValue::Float(value)
        | WitnessValue::String(value)
        | WitnessValue::Identity(value) => value.clone(),
        WitnessValue::EnumVariant {
            enum_name, variant, ..
        } => format!("@{enum_name}::{variant}"),
        WitnessValue::SlotRef(slot) => format!("{}[{}]", slot.entity(), slot.slot()),
        WitnessValue::Tuple(values) => format!(
            "({})",
            values
                .iter()
                .map(render_value)
                .collect::<Vec<_>>()
                .join(", ")
        ),
        WitnessValue::Record(fields) => format!(
            "{{{}}}",
            fields
                .iter()
                .map(|(field, value)| format!("{field}: {}", render_value(value)))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        WitnessValue::Set(values) => format!(
            "{{{}}}",
            values
                .iter()
                .map(render_value)
                .collect::<Vec<_>>()
                .join(", ")
        ),
        WitnessValue::Seq(values) => format!(
            "[{}]",
            values
                .iter()
                .map(render_value)
                .collect::<Vec<_>>()
                .join(", ")
        ),
        WitnessValue::Map(entries) => format!(
            "{{{}}}",
            entries
                .iter()
                .map(|(key, value)| format!("{} -> {}", render_value(key), render_value(value)))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        WitnessValue::Opaque { display, .. } => display.clone(),
    }
}

fn render_type(ty: &IRType) -> String {
    match ty {
        IRType::Bool => "bool".to_owned(),
        IRType::Int => "int".to_owned(),
        IRType::Real => "real".to_owned(),
        IRType::Float => "float".to_owned(),
        IRType::String => "string".to_owned(),
        IRType::Identity => "identity".to_owned(),
        IRType::Entity { name } => name.clone(),
        IRType::Enum { name, .. } => name.clone(),
        IRType::Set { element } => format!("Set<{}>", render_type(element)),
        IRType::Seq { element } => format!("Seq<{}>", render_type(element)),
        IRType::Map { key, value } => format!("Map<{}, {}>", render_type(key), render_type(value)),
        IRType::Tuple { elements } => format!(
            "({})",
            elements
                .iter()
                .map(render_type)
                .collect::<Vec<_>>()
                .join(", ")
        ),
        IRType::Record { name, .. } => name.clone(),
        IRType::Fn { .. } => "<fn>".to_owned(),
        IRType::Refinement { base, .. } => render_type(base),
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn simulation_ensures_rolls_back_the_entire_delegating_command() {
        let lowered = lower_source(
            "system Worker { x: int = 1; command bump() ensures x' < 3 = { x' = x + 1; } }
             system Caller { mark: int = 0;
               command twice() = { mark' = 7; Worker::bump(); Worker::bump(); }
             }",
        );
        assert!(lowered.diagnostics.is_empty(), "{:?}", lowered.diagnostics);
        let config = SimulateConfig {
            system: Some("Caller".into()),
            ..Default::default()
        };
        let selected = select_systems(&lowered.ir_program, &config).unwrap();
        let mut runtime = Runtime::new(&lowered.ir_program, config, &selected).unwrap();
        let error = runtime
            .execute_step(selected[0], &selected[0].actions[0], &BTreeMap::new(), true)
            .unwrap_err();
        assert!(
            matches!(&error, ExecutionError::Evaluation(msg) if msg.contains("operation postcondition failed: Worker::bump")),
            "{error}"
        );
        assert_eq!(
            runtime.state.system_fields["Caller"]["mark"],
            WitnessValue::Int(0)
        );
        assert_eq!(
            runtime.state.system_fields["Worker"]["x"],
            WitnessValue::Int(1)
        );
        assert!(runtime.command_pre_state.is_none());
    }

    #[test]
    fn simulation_ensures_checks_return_and_parameters_against_their_own_snapshot() {
        let lowered = lower_source(
            "system Counter { x: int = 2; command add(n: int) -> int
                ensures x' == x + n and result == x' = { x' = x + n; return x; } }",
        );
        assert!(lowered.diagnostics.is_empty(), "{:?}", lowered.diagnostics);
        let config = SimulateConfig::default();
        let selected = select_systems(&lowered.ir_program, &config).unwrap();
        let mut runtime = Runtime::new(&lowered.ir_program, config, &selected).unwrap();
        let params = BTreeMap::from([("n".to_owned(), WitnessValue::Int(3))]);
        let capture = runtime
            .execute_step(selected[0], &selected[0].actions[0], &params, true)
            .unwrap();
        assert_eq!(capture.result().unwrap(), &WitnessValue::Int(5));
    }

    #[test]
    fn simulation_ensures_entity_fault_keeps_the_admission_slot() {
        let lowered = lower_source(
            "entity Cell { n: int = 0; action add(k: int) ensures n' == n = { n' = n + k; } }
             system S(cells: Store<Cell>) { command init() = { create Cell {} } }",
        );
        assert!(lowered.diagnostics.is_empty(), "{:?}", lowered.diagnostics);
        let config = SimulateConfig::default();
        let selected = select_systems(&lowered.ir_program, &config).unwrap();
        let mut runtime = Runtime::new(&lowered.ir_program, config, &selected).unwrap();
        runtime
            .execute_step(selected[0], &selected[0].actions[0], &BTreeMap::new(), true)
            .unwrap();
        let slot = EntitySlotRef::new("Cell", 0);
        let arg = IRExpr::Lit {
            value: LitVal::Int { value: 3 },
            ty: IRType::Int,
            span: None,
        };
        let env = Runtime::eval_env("S", None, &BTreeMap::new());
        let error = runtime
            .apply_entity_transition(&slot, "add", &[], &[arg], &env)
            .unwrap_err();
        assert!(
            matches!(&error, ExecutionError::Evaluation(msg) if msg.contains("operation postcondition failed: Cell::add")),
            "{error}"
        );
        assert_eq!(runtime.slot_field(&slot, "n"), Some(&WitnessValue::Int(0)));
    }

    #[test]
    fn atomic_flat_simulation_publishes_only_the_final_group_and_return() {
        let lowered = lower_source(
            "system Counter { x: int = 2; y: int = 7;
               command tick() -> int = {
                 let before: int = x;
                 x' = y; y' = x;
                 let after: int { $ > before } = x;
                 y' = after + before;
                 return y + before;
               }
             }",
        );
        assert!(lowered.diagnostics.is_empty(), "{:?}", lowered.diagnostics);
        let config = SimulateConfig::default();
        let selected = select_systems(&lowered.ir_program, &config).unwrap();
        let mut runtime = Runtime::new(&lowered.ir_program, config, &selected).unwrap();
        let step = &selected[0].actions[0];
        assert_eq!(runtime.command_candidates().unwrap().len(), 1);
        assert_eq!(
            runtime.state.system_fields["Counter"]["x"],
            WitnessValue::Int(2)
        );
        let result = runtime
            .execute_step(selected[0], step, &BTreeMap::new(), true)
            .unwrap();
        assert_eq!(result.result().unwrap(), &WitnessValue::Int(11));
        assert_eq!(
            runtime.state.system_fields["Counter"]["x"],
            WitnessValue::Int(7)
        );
        assert_eq!(
            runtime.state.system_fields["Counter"]["y"],
            WitnessValue::Int(9)
        );
        assert_eq!(runtime.state.system_fields["Counter"].len(), 2);
        assert_eq!(result.observations.len(), 1);
        assert!(runtime.command_pre_state.is_none());
    }

    #[test]
    fn atomic_flat_simulation_requires_agreement_on_repeated_writes() {
        for (other, enabled) in [(8, true), (9, false)] {
            let lowered = lower_source(&format!(
                "system S {{ x: int = 0;
                  command tick() = {{ let n: int = 8; x' = n; x' = {other}; }}
                }}"
            ));
            assert!(lowered.diagnostics.is_empty(), "{:?}", lowered.diagnostics);
            let config = SimulateConfig::default();
            let selected = select_systems(&lowered.ir_program, &config).unwrap();
            let runtime = Runtime::new(&lowered.ir_program, config, &selected).unwrap();
            assert_eq!(
                runtime.command_candidates().unwrap().len(),
                usize::from(enabled)
            );
            assert_eq!(runtime.state.system_fields["S"]["x"], WitnessValue::Int(0));
        }
    }

    #[test]
    fn atomic_flat_simulation_cannot_admit_an_unchecked_contract() {
        let lowered = lower_source(
            "system S { x: int = 0;
              command tick() ensures x' == 9 = { let n: int = 8; x' = n; }
            }",
        );
        assert!(lowered.diagnostics.is_empty(), "{:?}", lowered.diagnostics);
        let config = SimulateConfig::default();
        let selected = select_systems(&lowered.ir_program, &config).unwrap();
        let runtime = Runtime::new(&lowered.ir_program, config, &selected).unwrap();
        let candidates = runtime.command_candidates();
        assert!(
            matches!(&candidates, Err(reason) if reason.contains("operation postcondition failed: S::tick")),
            "{candidates:?}"
        );
    }

    #[test]
    fn atomic_flat_simulation_rolls_back_a_late_fault() {
        let lowered = lower_source(
            "system S { x: int = 1;
              command tick() = { let saved: int = x; x' = saved + 1;
                let n: int = x - 2; x' = 1 / n; }
            }",
        );
        assert!(lowered.diagnostics.is_empty(), "{:?}", lowered.diagnostics);
        let config = SimulateConfig::default();
        let selected = select_systems(&lowered.ir_program, &config).unwrap();
        let mut runtime = Runtime::new(&lowered.ir_program, config, &selected).unwrap();
        let error = runtime
            .execute_step(selected[0], &selected[0].actions[0], &BTreeMap::new(), true)
            .unwrap_err();
        assert!(
            matches!(&error, ExecutionError::Evaluation(reason) if reason.contains("division by zero")),
            "{error}"
        );
        assert_eq!(runtime.state.system_fields["S"]["x"], WitnessValue::Int(1));
        assert!(runtime.command_pre_state.is_none());
    }

    #[test]
    fn pure_callees_resolve_nullary_helpers_in_their_own_scope() {
        let lowered = lower_source(
            "fn bound(): int requires true { 42 }
            fn check(n: int): bool requires n <= bound() { true }
            system Guard { bound: int = 43; command step() when check(bound) = {} }",
        );
        assert!(lowered.diagnostics.is_empty(), "{:?}", lowered.diagnostics);
        let config = SimulateConfig::default();
        let selected = select_systems(&lowered.ir_program, &config).unwrap();
        let runtime = Runtime::new(&lowered.ir_program, config, &selected).unwrap();
        let env = EvalEnv {
            stores: None,
            current_system: "Guard",
            current_slot: None,
            locals: BTreeMap::new(),
        };
        let result = runtime.eval_bool(&selected[0].actions[0].guard, &env);
        assert!(
            matches!(result, Err(ref reason) if reason.contains("precondition") && reason.contains("check")),
            "{result:?}"
        );
    }
    #[test]
    fn helper_preconditions_use_actual_parameters_and_propagate_nested_errors() {
        let src = "fn limit(x: int): bool requires x != 0 { 10 / x > 0 }
                   fn check(x: int, y: int): bool requires x < y requires limit(x) { true }
                   system Guard { x: int = 7; command step() when CALL = {} }";
        for (call, expected) in [
            ("check(1, x)", Ok(true)),
            ("check(7, x)", Err("check")),
            ("check(0, x)", Err("limit")),
            ("false and check(0, x)", Ok(false)),
        ] {
            let lowered = lower_source(&src.replace("CALL", call));
            assert!(lowered.diagnostics.is_empty(), "{:?}", lowered.diagnostics);
            let config = SimulateConfig::default();
            let selected = select_systems(&lowered.ir_program, &config).unwrap();
            let runtime = Runtime::new(&lowered.ir_program, config, &selected).unwrap();
            let env = EvalEnv {
                stores: None,
                current_system: "Guard",
                current_slot: None,
                locals: BTreeMap::new(),
            };
            let result = runtime.eval_bool(&selected[0].actions[0].guard, &env);
            match expected {
                Ok(value) => assert_eq!(result, Ok(value), "{call}"),
                Err(name) => assert!(
                    matches!(result, Err(ref reason) if reason.contains("precondition") && reason.contains(name) && !reason.contains("division by zero")),
                    "{call}: {result:?}"
                ),
            }
        }
    }
    #[test]
    fn algebraic_real_execution_reports_capability_without_rounding() {
        let root = super::WitnessValue::Real("(root-obj (+ (^ x 2) (- 2)) 2)".to_owned());
        let one = super::WitnessValue::Real("1".to_owned());
        for op in ["OpAdd", "OpEq", "OpLt"] {
            let error = super::eval_binop(op, &root, &one).unwrap_err();
            assert!(
                error.contains("unsupported exact rational representation"),
                "{error}"
            );
            assert!(!error.contains("invalid real value"), "{error}");
        }
        assert_eq!(
            super::eval_binop("OpDiv", &one, &super::WitnessValue::Real("3".to_owned())),
            Ok(super::WitnessValue::Real("1/3".to_owned()))
        );
    }

    use super::*;
    use crate::driver;
    use std::io::Write;

    fn lower_source(src: &str) -> driver::LoweredFiles {
        let dir = tempfile::tempdir().expect("tempdir");
        let path = dir.path().join("sim.ab");
        let mut file = std::fs::File::create(&path).expect("create source");
        write!(file, "{src}").expect("write source");
        driver::lower_files(std::slice::from_ref(&path)).expect("lower source")
    }

    #[test]
    fn incomplete_parameter_search_cannot_certify_deadlock() {
        let eight_bools = (0..8)
            .map(|i| format!("b{i}: bool"))
            .collect::<Vec<_>>()
            .join(", ");
        let all_true = (0..8)
            .map(|i| format!("b{i}"))
            .collect::<Vec<_>>()
            .join(" and ");
        for source in [
            "system S { command step(x: real) when x * x == 2.0 = {} }".to_owned(),
            "system S { command step(x: int) when x == 42 = {} }".to_owned(),
            "system S { command step(x: string) when x == \"missing\" = {} }".to_owned(),
            format!("system S {{ command step({eight_bools}) when {all_true} = {{}} }}"),
        ] {
            let lowered = lower_source(&source);
            assert!(lowered.diagnostics.is_empty(), "{:?}", lowered.diagnostics);
            let error = simulate_program(&lowered.ir_program, &SimulateConfig::default())
                .expect_err("incomplete sampling cannot certify a deadlock");
            assert!(error.contains("incomplete parameter search"), "{error}");
        }
    }

    #[test]
    fn complete_parameter_search_preserves_deadlocks_and_successful_samples() {
        let seven_bools = (0..7)
            .map(|i| format!("b{i}: bool"))
            .collect::<Vec<_>>()
            .join(", ");
        let all_true = (0..7)
            .map(|i| format!("b{i}"))
            .collect::<Vec<_>>()
            .join(" and ");
        for (source, enabled) in [
            (
                "system S { command step(x: bool) when x and not x = {} }".to_owned(),
                false,
            ),
            (
                "system S { command step(x: real) when x == 1.0 = {} }".to_owned(),
                true,
            ),
            (
                format!("system S {{ command step({seven_bools}) when {all_true} = {{}} }}"),
                true,
            ),
            (
                format!("system S {{ command step({seven_bools}) when false = {{}} }}"),
                false,
            ),
        ] {
            let lowered = lower_source(&source);
            assert!(lowered.diagnostics.is_empty(), "{:?}", lowered.diagnostics);
            let result = simulate_program(
                &lowered.ir_program,
                &SimulateConfig {
                    steps: 1,
                    ..SimulateConfig::default()
                },
            )
            .unwrap();
            assert_eq!(result.steps_executed, usize::from(enabled), "{source}");
            assert_eq!(
                matches!(result.termination, SimulationTermination::StepLimit),
                enabled
            );
            assert_eq!(
                matches!(result.termination, SimulationTermination::Deadlock { .. }),
                !enabled
            );
        }
    }

    #[test]
    fn choose_evaluation_errors_survive_execution_and_candidate_probing() {
        for (filter, update) in [("1 / c.zero == 0", "value + 1"), ("true", "1 / zero")] {
            let lowered = lower_source(&format!(
                r"
entity Counter {{
  zero: int = 0;
  value: int = 0;
  action tick() = {{ value' = {update}; }}
}}
system Demo(counters: Store<Counter>) {{
  ready: bool = false;
  command initialize() when not ready = {{ create Counter {{}} ready' = true; }}
  command step() when ready = {{ choose c: Counter where {filter} {{ c.tick(); }} }}
}}
"
            ));
            let config = SimulateConfig {
                slots_per_entity: 1,
                ..SimulateConfig::default()
            };
            let selected = select_systems(&lowered.ir_program, &config).unwrap();
            let mut runtime = Runtime::new(&lowered.ir_program, config, &selected).unwrap();
            let candidates = runtime.command_candidates().unwrap();
            runtime.execute_candidate(&candidates[0]).unwrap();
            let system = selected[0];
            let step = system
                .actions
                .iter()
                .find(|step| step.name == "step")
                .unwrap();
            let direct = runtime
                .clone()
                .execute_step(system, step, &BTreeMap::new(), false);
            let reason = direct
                .expect_err("invalid expression must fail")
                .to_string();
            assert!(reason.contains("division by zero"), "{reason}");
            let reason = runtime
                .command_candidates()
                .expect_err("invalid commands must not disappear");
            assert!(reason.contains("division by zero"), "{reason}");
        }
    }

    #[test]
    fn delegated_evaluation_errors_survive_outcome_probing() {
        let lowered = lower_source(
            r"
system Worker {
  zero: int = 0;
  command fail() = { zero' = 1 / zero; }
}
system Caller { command step() = { Worker::fail(); } }
",
        );
        let result = simulate_program(
            &lowered.ir_program,
            &SimulateConfig {
                system: Some("Caller".to_owned()),
                steps: 1,
                ..SimulateConfig::default()
            },
        );
        let reason = result.expect_err("delegated evaluation failure must propagate");
        assert!(reason.contains("division by zero"), "{reason}");
    }

    #[test]
    fn computed_constants_do_not_capture_simulation_locals() {
        let lowered = lower_source("const limit = caller + 1; system S { command tick() = {} }");
        assert!(lowered.diagnostics.is_empty(), "{:?}", lowered.diagnostics);
        let config = SimulateConfig::default();
        let selected = select_systems(&lowered.ir_program, &config).unwrap();
        let runtime = Runtime::new(&lowered.ir_program, config, &selected).unwrap();
        let env = EvalEnv {
            stores: None,
            current_system: "S",
            current_slot: None,
            locals: BTreeMap::from([("caller".into(), WitnessValue::Int(7))]),
        };
        let result = runtime.eval_var_expr("::limit", &env);
        assert!(
            matches!(result,Err(ref e) if e.contains("caller")),
            "{result:?}"
        );
    }

    #[test]
    fn computed_constants_initialize_closed_system_fields() {
        let lowered = lower_source(
            "const base=4; const limit=base + 1; system S { x:int=limit; command idle() = {} }",
        );
        assert!(lowered.diagnostics.is_empty(), "{:?}", lowered.diagnostics);
        let defaults = crate::verify::defenv::DefEnv::from_ir(&lowered.ir_program);
        let fields = initial_system_fields(&lowered.ir_program.systems[0], &defaults).unwrap();
        assert_eq!(fields["x"], WitnessValue::Int(5));
    }

    #[test]
    fn simulation_query_guard_reads_receiver_before_caller_locals() {
        let lowered=lower_source("system S { x:int=0; query pos() = x > 0; command inc(x:int) when not pos() = { x' = 1; } }");
        assert!(lowered.diagnostics.is_empty(), "{:?}", lowered.diagnostics);
        let config = SimulateConfig::default();
        let selected = select_systems(&lowered.ir_program, &config).unwrap();
        let runtime = Runtime::new(&lowered.ir_program, config, &selected).unwrap();
        let env = EvalEnv {
            stores: None,
            current_system: "S",
            current_slot: None,
            locals: BTreeMap::from([("x".into(), WitnessValue::Int(7))]),
        };
        assert_eq!(
            runtime.eval_bool(&selected[0].actions[0].guard, &env),
            Ok(true)
        );
    }

    #[test]
    fn boolean_guards_short_circuit_only_unreachable_operands() {
        for (guard, expected) in [
            ("false and 1 / zero == 0", Some(false)),
            ("true or 1 / zero == 0", Some(true)),
            ("false implies 1 / zero == 0", Some(true)),
            ("true and 1 / zero == 0", None),
            ("false or 1 / zero == 0", None),
            ("true implies 1 / zero == 0", None),
        ] {
            let lowered = lower_source(&format!(
                "system Guard {{ zero: int = 0; command step() when {guard} = {{}} }}"
            ));
            let config = SimulateConfig::default();
            let selected = select_systems(&lowered.ir_program, &config).unwrap();
            let runtime = Runtime::new(&lowered.ir_program, config, &selected).unwrap();
            let env = EvalEnv {
                stores: None,
                current_system: "Guard",
                current_slot: None,
                locals: BTreeMap::new(),
            };
            let result = runtime.eval_bool(&selected[0].actions[0].guard, &env);
            match expected {
                Some(value) => assert_eq!(result, Ok(value), "{guard}"),
                None => assert!(
                    matches!(result, Err(ref reason) if reason.contains("division by zero")),
                    "{guard}: {result:?}"
                ),
            }
        }
    }

    #[test]
    fn expected_disabled_outcomes_remain_deadlocks() {
        for (source, expected_steps) in [
            ("entity Item {} system Demo(items: Store<Item>) { command pick() = { choose item: Item where true {} } }", 0),
            ("system Demo { command disabled() when false = {} }", 0),
            ("entity Item {} system Demo(items: Store<Item>) { command create_item() = { create Item {} } }", 1),
            (r"entity Item { action disabled() when false = {} }
system Demo(items: Store<Item>) {
  ready: bool = false;
  command initialize() when not ready = { create Item {} ready' = true; }
  command disabled() when ready = { choose item: Item where true { item.disabled(); } }
}", 1),
            ("system Worker { command disabled() when false = {} } system Demo { command disabled() = { Worker::disabled(); } }", 0),
        ] {
            let lowered = lower_source(source);
            let result = simulate_program(&lowered.ir_program, &SimulateConfig {
                system: Some("Demo".to_owned()), steps: 2, slots_per_entity: 1, ..SimulateConfig::default()
            }).unwrap();
            assert_eq!(result.steps_executed, expected_steps, "{source}");
            assert!(matches!(result.termination, SimulationTermination::Deadlock { .. }), "{result:?}");
        }
    }

    #[test]
    fn record_product_default_keeps_named_field_values() {
        let ty = IRType::Record {
            name: "Point".to_owned(),
            fields: vec![crate::ir::types::IRRecordField {
                name: "x".to_owned(),
                ty: IRType::Int,
            }],
        };
        let expr = IRExpr::Tuple {
            ty,
            elements: vec![IRExpr::Lit {
                ty: IRType::Int,
                value: LitVal::Int { value: 7 },
                span: None,
            }],
            span: None,
        };
        assert_eq!(
            eval_static_expr(&expr, None),
            Ok(WitnessValue::Record(BTreeMap::from([(
                "x".to_owned(),
                WitnessValue::Int(7)
            )])))
        );
    }

    #[test]
    fn exact_integer_runtime_promotes_and_demotes_without_overflow() {
        use WitnessValue::{BigInt, Int};
        let large = BigInt("9223372036854775808".parse().unwrap());
        assert_eq!(
            eval_binop("OpAdd", &Int(i64::MAX), &Int(1)),
            Ok(large.clone())
        );
        assert_eq!(eval_binop("OpSub", &large, &Int(1)), Ok(Int(i64::MAX)));
        assert_eq!(eval_unop("OpNeg", &Int(i64::MIN)), Ok(large.clone()));
        assert_eq!(eval_unop("OpNeg", &large), Ok(Int(i64::MIN)));
        assert_eq!(
            eval_binop("OpDiv", &Int(i64::MIN), &Int(-1)),
            Ok(large.clone())
        );
        let operand = BigInt("18446744073709551616".parse().unwrap());
        assert_eq!(
            eval_binop("OpMul", &operand, &operand),
            Ok(BigInt(
                "340282366920938463463374607431768211456".parse().unwrap()
            ))
        );
        assert_eq!(
            eval_binop("OpGt", &large, &Int(i64::MAX)),
            Ok(WitnessValue::Bool(true))
        );
        assert_eq!(
            eval_binop("OpLt", &Int(i64::MAX), &large),
            Ok(WitnessValue::Bool(true))
        );
    }

    #[test]
    fn simulation_map_membership_tests_keys_including_a_stored_false_value() {
        use WitnessValue::{Bool, Int, Map};
        let map = Map(vec![(Int(1), Bool(false))]);
        assert_eq!(eval_binop("OpMapHas", &map, &Int(1)), Ok(Bool(true)));
        assert_eq!(eval_binop("OpMapHas", &map, &Int(2)), Ok(Bool(false)));
    }

    #[test]
    fn exact_integer_runtime_division_is_euclidean_for_all_signs() {
        use WitnessValue::{BigInt, Int};
        for (a, b, quotient, remainder) in [
            ("18446744073709551617", 3, 6_148_914_691_236_517_205, 2),
            ("-18446744073709551617", 3, -6_148_914_691_236_517_206, 1),
            ("18446744073709551617", -3, -6_148_914_691_236_517_205, 2),
            ("-18446744073709551617", -3, 6_148_914_691_236_517_206, 1),
        ] {
            let a = BigInt(a.parse().unwrap());
            assert_eq!(eval_binop("OpDiv", &a, &Int(b)), Ok(Int(quotient)));
            assert_eq!(eval_binop("OpMod", &a, &Int(b)), Ok(Int(remainder)));
            assert!(eval_binop("OpDiv", &a, &Int(0)).is_err());
            assert!(eval_binop("OpMod", &a, &Int(0)).is_err());
        }
    }

    #[test]
    fn closed_record_initializer_supplies_the_initial_trace_fields() {
        let program = lower_source("struct IndexState { staged: int } fn seed(): IndexState = IndexState { staged: 7 }; system S { index: IndexState = seed(); command idle() = {} }");
        let simulation = super::simulate_program(
            &program.ir_program,
            &super::SimulateConfig {
                steps: 0,
                ..Default::default()
            },
        )
        .unwrap();
        assert_eq!(
            simulation.behavior.states()[0].system_fields()["S"]["index.staged"],
            super::WitnessValue::Int(7)
        );
    }

    #[test]
    fn system_record_helper_reads_initial_value_and_updates_flat_state() {
        let lowered = lower_source(
            r"struct Cell { value: int, retained: int }
fn changed(c: Cell): Cell { c[value := c.value + 1] }
system Editing { cell: Cell = Cell { value: 0, retained: 7 };
command change() = { cell' = changed(cell); } }",
        );
        assert!(lowered.diagnostics.iter().all(|d| !d.is_error()));
        let result = simulate_program(
            &lowered.ir_program,
            &SimulateConfig {
                steps: 2,
                ..SimulateConfig::default()
            },
        )
        .expect("record helper execution");
        for (index, state) in result.behavior.states().iter().enumerate() {
            let fields = &state.system_fields()["Editing"];
            assert_eq!(fields["cell.value"], WitnessValue::Int(index as i64));
            assert_eq!(fields["cell.retained"], WitnessValue::Int(7));
            assert!(!fields.contains_key("cell"));
        }
    }

    #[test]
    fn system_record_leaf_assignment_agrees_with_whole_value_reads() {
        let lowered = lower_source(
            r"struct Cell { value: int, retained: int }
system Editing { cell: Cell = Cell { value: 0, retained: 7 };
command change() = { cell.value' = cell.value + 1; } }",
        );
        assert!(lowered.diagnostics.iter().all(|d| !d.is_error()));
        let result = simulate_program(
            &lowered.ir_program,
            &SimulateConfig {
                steps: 1,
                ..SimulateConfig::default()
            },
        )
        .expect("record field execution");
        let fields = &result.behavior.states()[1].system_fields()["Editing"];
        assert_eq!(fields["cell.value"], WitnessValue::Int(1));
        assert_eq!(fields["cell.retained"], WitnessValue::Int(7));
    }

    #[test]
    fn command_assignments_read_atomic_prestate() {
        let lowered = lower_source(
            r"
system Swap {
  x: int = 1;
  y: int = 2;
  command swap() = { x' = y; y' = x; }
}",
        );
        let result = simulate_program(
            &lowered.ir_program,
            &SimulateConfig {
                steps: 1,
                ..SimulateConfig::default()
            },
        )
        .expect("simulate swap");
        let fields = &result.behavior.states()[1].system_fields()["Swap"];
        assert_eq!(fields["x"], WitnessValue::Int(2));
        assert_eq!(fields["y"], WitnessValue::Int(1));
    }

    #[test]
    fn sequential_entity_calls_keep_local_prestate_and_command_reads_use_event_prestate() {
        let lowered = lower_source(
            r"
entity Counter {
  value: int = 0;
  old: int = -1;
  action increment() = { value' = value + 1; old' = value; }
}
system Demo(counters: Store<Counter>) {
  ready: bool = false;
  observed: int = -1;
  command initialize() when not ready = { create Counter {} ready' = true; }
  command twice() when ready = {
    choose c: Counter where true {
      c.increment();
      c.increment();
      observed' = c.value;
    }
  }
}",
        );
        let result = simulate_program(
            &lowered.ir_program,
            &SimulateConfig {
                steps: 2,
                slots_per_entity: 1,
                ..SimulateConfig::default()
            },
        )
        .expect("simulate repeated calls");
        let state = &result.behavior.states()[2];
        let slot = state
            .entity_slots()
            .values()
            .find(|slot| slot.active())
            .unwrap();
        assert_eq!(slot.fields()["value"], WitnessValue::Int(2));
        assert_eq!(slot.fields()["old"], WitnessValue::Int(1));
        assert_eq!(
            state.system_fields()["Demo"]["observed"],
            WitnessValue::Int(0)
        );
    }

    #[test]
    fn sequence_slice_and_membership_require_exact_order_and_bounds() {
        use WitnessValue::{Bool, Int, Seq};
        let check = |op: &str, n: i64| eval_binop(op, &Seq(vec![Int(3), Int(8), Int(8)]), &Int(n));
        assert_eq!(check("OpSeqPrefix", 2), Ok(Seq(vec![Int(3), Int(8)])));
        assert_eq!(check("OpSeqSuffix", 1), Ok(Seq(vec![Int(8), Int(8)])));
        assert_eq!(check("OpSeqSuffix", 3), Ok(Seq(vec![])));
        assert!(check("OpSeqPrefix", 4).is_err());
        assert!(check("OpSeqSuffix", -1).is_err());
        assert_eq!(check("OpSeqContains", 8), Ok(Bool(true)));
        assert_eq!(check("OpSeqContains", 1), Ok(Bool(false)));
    }

    #[test]
    fn sequence_runtime_head_tail_preserve_order_and_reject_invalid_head() {
        use WitnessValue::{Int, Seq};
        let values = Seq(vec![Int(4), Int(8)]);
        assert_eq!(eval_unop("OpSeqHead", &values), Ok(Int(4)));
        assert_eq!(eval_unop("OpSeqTail", &values), Ok(Seq(vec![Int(8)])));
        assert_eq!(eval_unop("OpSeqTail", &Seq(vec![])), Ok(Seq(vec![])));
        assert!(eval_unop("OpSeqHead", &Seq(vec![])).is_err());
        assert!(eval_unop("OpSeqTail", &Int(1)).is_err());
    }

    #[test]
    fn sequence_runtime_concat_preserves_both_sides_and_empty_identity() {
        use WitnessValue::{Int, Seq};
        let left = Seq(vec![Int(4), Int(8)]);
        let right = Seq(vec![Int(9)]);
        assert_eq!(
            eval_binop("OpSeqConcat", &left, &right),
            Ok(Seq(vec![Int(4), Int(8), Int(9)]))
        );
        assert_eq!(
            eval_binop("OpSeqConcat", &left, &Seq(vec![])),
            Ok(left.clone())
        );
        assert_eq!(
            eval_binop("OpSeqConcat", &Seq(vec![]), &left),
            Ok(left.clone())
        );
        assert!(eval_binop("OpSeqConcat", &left, &Int(1)).is_err());
    }

    #[test]
    fn sequence_runtime_length_and_empty_agree() {
        use WitnessValue::{Bool, Int, Seq};
        for (values, length) in [(vec![], 0), (vec![Int(4), Int(8)], 2)] {
            let seq = Seq(values);
            assert_eq!(eval_unop("OpSeqLength", &seq), Ok(Int(length)));
            assert_eq!(eval_unop("OpSeqEmpty", &seq), Ok(Bool(length == 0)));
        }
        assert!(eval_unop("OpSeqLength", &Int(1)).is_err());
    }

    #[test]
    fn static_sequence_defaults_preserve_nested_order_and_signed_elements() {
        let lowered = lower_source(
            r"
enum Op = Push | Halt;
system Defaults {
  items: Seq<Seq<int>> = Seq(Seq(8, -2), Seq());
  code: Seq<Op> = Seq(@Push, @Halt);
  command noop() = {}
}
",
        );
        let fields = &lowered.ir_program.systems[0].fields;
        let items = fields.iter().find(|field| field.name == "items").unwrap();
        assert_eq!(
            deterministic_field_value(items, None).unwrap(),
            WitnessValue::Seq(vec![
                WitnessValue::Seq(vec![WitnessValue::Int(8), WitnessValue::Int(-2)]),
                WitnessValue::Seq(vec![])
            ])
        );
        let code = fields.iter().find(|field| field.name == "code").unwrap();
        let WitnessValue::Seq(ops) = deterministic_field_value(code, None).unwrap() else {
            panic!("sequence")
        };
        assert!(matches!(&ops[0], WitnessValue::EnumVariant { variant, .. } if variant == "Push"));
        assert!(matches!(&ops[1], WitnessValue::EnumVariant { variant, .. } if variant == "Halt"));
        let unsupported = IRExpr::SeqLit {
            ty: IRType::Seq {
                element: Box::new(IRType::Int),
            },
            elements: vec![IRExpr::Var {
                name: "unbound".to_owned(),
                ty: IRType::Int,
                span: None,
            }],
            span: None,
        };
        assert!(
            eval_static_expr(&unsupported, None).is_err(),
            "invalid elements must not disappear from defaults"
        );
    }

    #[test]
    fn intrinsic_identity_simulation_allocates_named_owner_and_preserves_business_id() {
        for ordinary_field in ["", "id: int = 7;"] {
            let lowered = lower_source(&format!("entity User {{ identity key; {ordinary_field} }} system Auth(users: Store<User>) {{ command add() = {{ create User {{}} }} }}"));
            let result = simulate_program(
                &lowered.ir_program,
                &SimulateConfig {
                    steps: 2,
                    seed: 0,
                    slots_per_entity: 2,
                    entity_slot_overrides: BTreeMap::new(),
                    system: Some("Auth".to_owned()),
                },
            )
            .unwrap();
            let final_state = result.behavior.states().last().unwrap();
            let slots: Vec<_> = final_state
                .entity_slots()
                .values()
                .filter(|state| state.active())
                .collect();
            assert_eq!(slots.len(), 2);
            assert_ne!(slots[0].fields()["key"], slots[1].fields()["key"]);
            if !ordinary_field.is_empty() {
                for slot in slots {
                    assert_eq!(slot.fields()["id"], WitnessValue::Int(7));
                }
            }
        }
    }

    /// The witness/QA simulator computes integer `/` and `%` with Euclidean
    /// semantics (matching the SMT backends and the explicit-state checker) and
    /// rejects division/modulo by zero conservatively instead of panicking.
    #[test]
    fn eval_binop_int_div_mod_are_euclidean_and_reject_zero() {
        use WitnessValue::Int;
        assert!(matches!(
            eval_binop("OpDiv", &Int(-7), &Int(2)),
            Ok(Int(-4))
        ));
        assert!(matches!(eval_binop("OpMod", &Int(-7), &Int(2)), Ok(Int(1))));
        assert!(matches!(
            eval_binop("OpDiv", &Int(7), &Int(-2)),
            Ok(Int(-3))
        ));
        assert!(matches!(eval_binop("OpMod", &Int(7), &Int(-2)), Ok(Int(1))));
        // Division / modulo by zero is rejected, never a panic.
        assert!(eval_binop("OpDiv", &Int(1), &Int(0)).is_err());
        assert!(eval_binop("OpMod", &Int(1), &Int(0)).is_err());
    }

    #[test]
    fn real_literal_witness_preserves_exact_decimal_value() {
        for value in ["0.0000009", "0.1234567", "9007199254740993.25", "0.5"] {
            assert_eq!(
                real_witness_value(value.parse().unwrap()),
                WitnessValue::Real(value.to_owned())
            );
        }
    }

    #[test]
    fn eval_binop_float_arithmetic_is_ieee_binary64() {
        use WitnessValue::{Bool, Float};
        let f = |s: &str| Float(s.to_owned());
        // DDR-059: `float` is host f64 (binary64), matching the SMT FP backend
        // — NOT the exact-rational `real` path. 0.1 + 0.2 is 0.30000000000000004,
        // so it is NOT equal to 0.3 (which exact `real` arithmetic would give).
        let sum = eval_binop("OpAdd", &f("0.1"), &f("0.2")).unwrap();
        assert_eq!(sum, f("0.30000000000000004"));
        assert_eq!(eval_binop("OpEq", &sum, &f("0.3")), Ok(Bool(false)));
        assert_eq!(eval_binop("OpDiv", &f("1"), &f("2")), Ok(f("0.5")));
        assert_eq!(eval_binop("OpLt", &f("0.1"), &f("0.2")), Ok(Bool(true)));
        assert_eq!(eval_unop("OpNeg", &f("0.5")), Ok(f("-0.5")));
    }

    #[test]
    fn eval_binop_float_modulo_is_euclidean_binary64() {
        use WitnessValue::Float;
        let f = |s: &str| Float(s.to_owned());
        // Exact Euclidean remainder rounded once, matching `smt::float_rem`.
        // Rounding can reach |b|; this ordinary case is exactly 1.5.
        assert_eq!(eval_binop("OpMod", &f("5.5"), &f("2")), Ok(f("1.5")));
        // Negative dividend still yields a non-negative remainder: -5.5 % 2 = 0.5.
        assert_eq!(eval_binop("OpMod", &f("-5.5"), &f("2")), Ok(f("0.5")));
        // Negative divisor uses |b|: 5.5 % -2 = 1.5.
        assert_eq!(eval_binop("OpMod", &f("5.5"), &f("-2")), Ok(f("1.5")));
        // Modulo by either signed zero is rejected, never silently rendered NaN.
        assert!(eval_binop("OpMod", &f("5.5"), &f("0")).is_err());
        assert!(eval_binop("OpMod", &f("5.5"), &f("-0")).is_err());
    }

    #[test]
    fn float_remainder_rounds_once_without_quotient_overflow() {
        for (a, b, expected) in [
            (1e308, 1e-308, f64::from_bits(708_093_261_633_040)),
            (-1e308, 1e-308, f64::from_bits(1_315_929_271_440_066)),
            (f64::MAX, 3.0, 2.0),
            (-f64::EPSILON / 4.0, 1.0, 1.0),
            (
                -3.0 * f64::EPSILON / 4.0,
                1.0,
                f64::from_bits(4_607_182_418_800_017_406),
            ),
            (-0.0, 2.0, 0.0),
            (-4.0, 2.0, 0.0),
        ] {
            assert_eq!(
                eval_binop("OpMod", &float_witness(a), &float_witness(b)),
                Ok(float_witness(expected)),
                "{a} % {b}"
            );
        }
        for (a, b) in [
            (f64::INFINITY, 1.0),
            (1.0, f64::INFINITY),
            (f64::NAN, 1.0),
            (1.0, f64::NAN),
        ] {
            assert_eq!(
                eval_binop("OpMod", &float_witness(a), &float_witness(b)),
                Ok(float_witness(f64::NAN))
            );
        }
        assert!(eval_binop("OpMod", &float_witness(f64::NAN), &float_witness(-0.0)).is_err());
    }

    #[test]
    fn mixed_real_simulation_division_is_exact_in_both_orders() {
        use super::WitnessValue::{Int, Real};
        assert_eq!(
            super::eval_binop("OpDiv", &Real("1".into()), &Int(3)),
            Ok(Real("1/3".into()))
        );
        assert_eq!(
            super::eval_binop("OpDiv", &Int(1), &Real("3".into())),
            Ok(Real("1/3".into()))
        );
        assert!(super::eval_binop("OpDiv", &Real("1".into()), &Int(0)).is_err());
    }

    #[test]
    fn eval_binop_real_arithmetic_is_exact_not_rounded() {
        use WitnessValue::{Bool, Real};
        let r = |s: &str| Real(s.to_owned());
        // Exact division: 1 / 3 stays 1/3 (an f64 simulation would round to
        // 0.333333 and diverge from the SMT backend's exact rational).
        assert_eq!(eval_binop("OpDiv", &r("1"), &r("3")), Ok(r("1/3")));
        // 1/3 + 1/3 + 1/3 == 1 exactly.
        let third = eval_binop("OpDiv", &r("1"), &r("3")).unwrap();
        let two_thirds = eval_binop("OpAdd", &third, &third).unwrap();
        assert_eq!(eval_binop("OpAdd", &two_thirds, &third), Ok(r("1")));
        // Terminating results render as decimals.
        assert_eq!(eval_binop("OpAdd", &r("0.5"), &r("0.25")), Ok(r("0.75")));
        assert_eq!(eval_binop("OpMul", &r("0.5"), &r("0.5")), Ok(r("0.25")));
        assert_eq!(eval_binop("OpSub", &r("1"), &r("0.25")), Ok(r("0.75")));
        // Ordering and equality compare exact values, not text: 0.5 == 1/2.
        assert_eq!(eval_binop("OpLt", &third, &r("0.5")), Ok(Bool(true)));
        assert_eq!(eval_binop("OpEq", &r("0.5"), &r("1/2")), Ok(Bool(true)));
        assert_eq!(eval_binop("OpEq", &third, &r("1/2")), Ok(Bool(false)));
        // Division by zero is rejected, never a panic.
        assert!(eval_binop("OpDiv", &r("1"), &r("0")).is_err());
        // Euclidean `%` is exact and non-negative: 15/2 % 2 = 3/2 (rendered 1.5).
        assert_eq!(eval_binop("OpMod", &r("15/2"), &r("2")), Ok(r("1.5")));
        assert_eq!(eval_binop("OpMod", &r("-15/2"), &r("2")), Ok(r("0.5")));
        assert_eq!(eval_binop("OpMod", &r("15/2"), &r("-2")), Ok(r("1.5")));
        // A non-terminating exact remainder stays a fraction: 1/3 % 1/4 = 1/12.
        assert_eq!(eval_binop("OpMod", &r("1/3"), &r("1/4")), Ok(r("1/12")));
        // Modulo by zero is rejected, never a panic.
        assert!(eval_binop("OpMod", &r("1"), &r("0")).is_err());
    }

    #[test]
    fn eval_unop_real_negation_is_exact() {
        use WitnessValue::Real;
        assert_eq!(
            eval_unop("OpNeg", &Real("0.5".to_owned())),
            Ok(Real("-0.5".to_owned()))
        );
        assert_eq!(
            eval_unop("OpNeg", &Real("1/3".to_owned())),
            Ok(Real("-1/3".to_owned()))
        );
    }

    #[test]
    fn simulate_deep_chain_can_spawn_initial_entity() {
        let lowered = driver::lower_files(&[std::path::PathBuf::from(
            "tests/fixtures/deep_dead_state.ab",
        )])
        .expect("lower fixture");
        let result = simulate_program(
            &lowered.ir_program,
            &SimulateConfig {
                steps: 1,
                seed: 0,
                slots_per_entity: 1,
                entity_slot_overrides: BTreeMap::new(),
                system: Some("DeepChain".to_owned()),
            },
        )
        .expect("simulate");

        assert_eq!(result.steps_executed, 1, "expected initial spawn step");
        assert!(matches!(
            result.termination,
            SimulationTermination::StepLimit
        ));
        let final_state = result
            .behavior
            .states()
            .last()
            .expect("final state should exist");
        let slot = final_state
            .entity_slots()
            .get(&EntitySlotRef::new("E", 0))
            .expect("spawned entity slot");
        assert_eq!(
            slot.fields().get("state"),
            Some(&WitnessValue::EnumVariant {
                enum_name: "Chain".to_owned(),
                variant: "S0".to_owned(),
                fields: std::collections::BTreeMap::new(),
            })
        );
    }

    #[test]
    fn simulate_nondet_defaults_can_finish_task() {
        let lowered = driver::lower_files(&[std::path::PathBuf::from(
            "tests/fixtures/nondet_defaults.ab",
        )])
        .expect("lower fixture");
        let result = simulate_program(
            &lowered.ir_program,
            &SimulateConfig {
                steps: 4,
                seed: 1,
                slots_per_entity: 2,
                entity_slot_overrides: BTreeMap::new(),
                system: Some("TaskManager".to_owned()),
            },
        )
        .expect("simulate");

        assert!(
            result.steps_executed > 0,
            "expected at least one simulated step"
        );
    }

    #[test]
    fn sampled_store_assertions_visit_only_live_members_of_each_binder() {
        let lowered = lower_source(
            "entity Cell { value: int = 0; }
             system Caller(a: Store<Cell>, b: Store<Cell>) {
                 n: int = 0;
                 command next_cell() when n < 2 = { create Cell { value = n; } n' = n + 1; }
             }
             verify isolated [depth: 2] {
                 assume { store left: Cell[0..1]; store right: Cell[0..1]; let c = Caller { a: left, b: right }; }
                 assert always (n == 2 implies (exists x: Cell in left | one y: Cell in right | y.value == x.value + 1));
                 assert always lone x: Cell in left | true;
                 assert always (exists x: Cell in right | true);
                 assert always all x: Cell in right | 1 / x.value == 1;
             }",
        );
        assert!(lowered.diagnostics.is_empty(), "{:?}", lowered.diagnostics);
        let result = simulate_program(
            &lowered.ir_program,
            &SimulateConfig {
                system: Some("Caller".into()),
                steps: 2,
                slots_per_entity: 2,
                ..Default::default()
            },
        )
        .unwrap();
        assert_eq!(result.steps_executed, 2);
        assert_eq!(
            result
                .violations
                .iter()
                .map(|v| (v.assert_index, v.step))
                .collect::<Vec<_>>(),
            [(2, 0), (2, 1)]
        );
    }

    #[test]
    fn finite_set_image_filters_before_projection_and_keeps_errors() {
        let sample = |expr: &str| {
            let lowered = lower_source(&format!(
                "system S {{ x:int=7; command stay() = {{ x' = x; }} }}
                verify v {{ assume {{ let s = S {{}}; }} assert {expr}; }}"
            ));
            assert!(lowered.diagnostics.is_empty(), "{:?}", lowered.diagnostics);
            simulate_program(
                &lowered.ir_program,
                &SimulateConfig {
                    steps: 1,
                    ..SimulateConfig::default()
                },
            )
        };
        for expr in [
            "{ 12 / x | x in Set(0,2) where x > 0 } == Set(6) and x == 7",
            "#{ x % 2 | x in Set(1,2,3,4) where true } == 2",
            "#{ x | x in Set(1,2) where x > 2 } == 0",
            "2 in { x | x in Set(1,2) where x > 1 }",
        ] {
            assert!(sample(expr).unwrap().violations.is_empty(), "{expr}");
        }
        for expr in [
            "{ 12 / x | x in Set(0,2) where true } == Set(6)",
            "{ x | x in Set(0,2) where 12 / x > 0 } == Set(2)",
        ] {
            let error = sample(expr).unwrap_err();
            assert!(error.contains("division by zero"), "{error}");
        }
    }

    #[test]
    fn sampled_set_values_are_extensional_but_sequences_are_ordered() {
        use WitnessValue::{Int, Seq, Set};
        let a = Set(vec![Int(1), Int(2)]);
        let b = Set(vec![Int(2), Int(1), Int(2)]);
        assert!(witness_values_equal(&a, &b));
        assert!(witness_values_equal(&b, &a));
        assert!(!witness_values_equal(&a, &Set(vec![Int(1), Int(3)])));
        assert!(!witness_values_equal(
            &Seq(vec![Int(1), Int(2)]),
            &Seq(vec![Int(2), Int(1)])
        ));
    }

    #[test]
    fn simulate_records_sampled_assertion_violations() {
        let lowered = lower_source(
            r"module T;

enum AccountStatus = Open;

entity Account {
  status: AccountStatus = @Open;
  balance: int = 0;

  action overdraw() = { balance' = 0 - 1; }
}

system Bank(accounts: Store<Account>) {
  command open_account() = { create Account {} }

  command overdraw_account() = {
    choose a: Account where a.balance == 0 { a.overdraw(); }
  }
}

verify no_negative_balances {
  assume {
    store accounts: Account[0..1];
    let bank = Bank { accounts: accounts };
  }
  assert always all a: Account | a.balance >= 0;
}
",
        );

        let result = simulate_program(
            &lowered.ir_program,
            &SimulateConfig {
                steps: 2,
                seed: 0,
                slots_per_entity: 1,
                entity_slot_overrides: BTreeMap::new(),
                system: Some("Bank".to_owned()),
            },
        )
        .expect("simulate");

        assert_eq!(result.violations.len(), 1);
        assert_eq!(result.violations[0].verify, "no_negative_balances");
        assert_eq!(result.violations[0].step, 2);
        assert!(result
            .render_text()
            .contains("sampled assertions: violation found"));
    }

    #[test]
    fn simulate_scope_override_can_enable_single_entity_pool() {
        let lowered = driver::lower_files(&[std::path::PathBuf::from(
            "tests/fixtures/deep_dead_state.ab",
        )])
        .expect("lower fixture");
        let mut overrides = BTreeMap::new();
        overrides.insert("E".to_owned(), 1);
        let result = simulate_program(
            &lowered.ir_program,
            &SimulateConfig {
                steps: 1,
                seed: 0,
                slots_per_entity: 0,
                entity_slot_overrides: overrides,
                system: Some("DeepChain".to_owned()),
            },
        )
        .expect("simulate");

        assert_eq!(
            result.steps_executed, 1,
            "expected overridden entity scope to allow spawn"
        );
    }

    #[test]
    fn simulate_rejects_unknown_scope_override_entity() {
        let lowered = driver::lower_files(&[std::path::PathBuf::from(
            "tests/fixtures/deep_dead_state.ab",
        )])
        .expect("lower fixture");
        let mut overrides = BTreeMap::new();
        overrides.insert("Missing".to_owned(), 1);
        let err = simulate_program(
            &lowered.ir_program,
            &SimulateConfig {
                steps: 1,
                seed: 0,
                slots_per_entity: 0,
                entity_slot_overrides: overrides,
                system: Some("DeepChain".to_owned()),
            },
        )
        .expect_err("unknown scope override should fail");

        assert!(
            err.contains("unknown or unused entity `Missing`"),
            "unexpected error: {err}"
        );
    }

    #[test]
    fn simulate_macro_step_let_cross_call_binds_result() {
        let lowered = lower_source(
            r"module T;

enum Outcome = ok { value: int } | err;

system Provider {
  command charge(x: int) -> Outcome = {
    return @ok { value: x };
  }
}

system Billing {
  charged: bool = false;

  command submit() = {
    let result = Provider::charge(1);
    match result {
      ok { value: id } => { charged' = id == 1; }
      err => { charged' = false; }
    }
  }
}
",
        );
        let result = simulate_program(
            &lowered.ir_program,
            &SimulateConfig {
                steps: 1,
                seed: 0,
                slots_per_entity: 0,
                entity_slot_overrides: BTreeMap::new(),
                system: Some("Billing".to_owned()),
            },
        )
        .expect("simulate");

        let final_state = result
            .behavior
            .states()
            .last()
            .expect("final state should exist");
        let billing_fields = final_state
            .system_fields()
            .get("Billing")
            .expect("billing system fields");
        assert_eq!(
            billing_fields.get("charged"),
            Some(&WitnessValue::Bool(true)),
            "expected let-bound cross-call result to update charged"
        );
    }

    #[test]
    fn simulate_macro_step_match_cross_call_updates_state() {
        let lowered = lower_source(
            r"module T;

enum Outcome = ok | err;

system Provider {
  command charge() -> Outcome = { return @ok; }
}

system Billing {
  charged: bool = false;

  command submit() = {
    match Provider::charge() {
      ok => { charged' = true; }
      err => { charged' = false; }
    }
  }
}
",
        );
        let result = simulate_program(
            &lowered.ir_program,
            &SimulateConfig {
                steps: 1,
                seed: 0,
                slots_per_entity: 0,
                entity_slot_overrides: BTreeMap::new(),
                system: Some("Billing".to_owned()),
            },
        )
        .expect("simulate");

        let final_state = result
            .behavior
            .states()
            .last()
            .expect("final state should exist");
        let billing_fields = final_state
            .system_fields()
            .get("Billing")
            .expect("billing system fields");
        assert_eq!(
            billing_fields.get("charged"),
            Some(&WitnessValue::Bool(true)),
            "expected cross-call scrutinee match to update charged"
        );
    }

    #[test]
    fn simulate_extern_cross_call_samples_all_may_outcomes_across_seeds() {
        let lowered = lower_source(
            r"module T;

enum AuthorizationResult = Authorized | Denied;

extern InsuranceGateway {
  command authorize() -> AuthorizationResult;

  may authorize {
    return @Authorized;
    return @Denied;
  }
}

system Client {
  dep InsuranceGateway;
  authorized: bool = false;
  denied: bool = false;

  command request() = {
    match InsuranceGateway::authorize() {
      Authorized => { authorized' = true; }
      Denied => { denied' = true; }
    }
  }
}
",
        );

        let mut saw_authorized = false;
        let mut saw_denied = false;
        for seed in 0..12 {
            let result = simulate_program(
                &lowered.ir_program,
                &SimulateConfig {
                    steps: 1,
                    seed,
                    slots_per_entity: 0,
                    entity_slot_overrides: BTreeMap::new(),
                    system: Some("Client".to_owned()),
                },
            )
            .expect("simulate");
            let final_state = result
                .behavior
                .states()
                .last()
                .expect("final state should exist");
            let fields = final_state
                .system_fields()
                .get("Client")
                .expect("client system fields");
            saw_authorized |= matches!(fields.get("authorized"), Some(WitnessValue::Bool(true)));
            saw_denied |= matches!(fields.get("denied"), Some(WitnessValue::Bool(true)));
        }

        assert!(
            saw_authorized && saw_denied,
            "simulation should sample every finite extern may outcome across deterministic seeds"
        );
    }

    #[test]
    fn simulate_rejects_unsatisfied_reachable_extern_assume_expr() {
        let lowered = lower_source(
            r"module T;

enum AuthorizationResult = Authorized | Denied;

extern InsuranceGateway {
  command authorize() -> AuthorizationResult;

  may authorize {
    return @Authorized;
    return @Denied;
  }

  assume {
    false;
  }
}

system Client {
  dep InsuranceGateway;
  authorized: bool = false;
  denied: bool = false;

  command request() = {
    match InsuranceGateway::authorize() {
      Authorized => { authorized' = true; }
      Denied => { denied' = true; }
    }
  }
}
",
        );

        let err = simulate_program(
            &lowered.ir_program,
            &SimulateConfig {
                steps: 1,
                seed: 0,
                slots_per_entity: 0,
                entity_slot_overrides: BTreeMap::new(),
                system: Some("Client".to_owned()),
            },
        )
        .expect_err("unsatisfied extern assumption should reject simulation");

        assert!(
            err.contains("extern assume"),
            "expected extern assume diagnostic, got: {err}"
        );
    }

    #[test]
    fn simulate_default_selection_excludes_extern_systems() {
        let lowered = lower_source(
            r"module T;

enum AuthorizationResult = Authorized;

extern InsuranceGateway {
  command authorize() -> AuthorizationResult;

  may authorize {
    return @Authorized;
  }
}

system Client {
  dep InsuranceGateway;

  command request() = {
    InsuranceGateway::authorize();
  }
}
",
        );

        let result = simulate_program(
            &lowered.ir_program,
            &SimulateConfig {
                steps: 1,
                seed: 0,
                slots_per_entity: 0,
                entity_slot_overrides: BTreeMap::new(),
                system: None,
            },
        )
        .expect("simulate");

        assert_eq!(
            result.systems,
            vec!["Client".to_owned()],
            "extern systems should be dependencies, not default simulation roots"
        );
    }

    #[test]
    fn simulate_pure_choose_expression_can_synthesize_int_witness() {
        let lowered = lower_source(
            r"module T;

system Counter {
  picked: int = 0;

  command choose_number() = {
    picked' = choose n: int where n > 0 and n < 3;
  }
}
",
        );
        let result = simulate_program(
            &lowered.ir_program,
            &SimulateConfig {
                steps: 1,
                seed: 0,
                slots_per_entity: 0,
                entity_slot_overrides: BTreeMap::new(),
                system: Some("Counter".to_owned()),
            },
        )
        .expect("simulate");

        let final_state = result
            .behavior
            .states()
            .last()
            .expect("final state should exist");
        let fields = final_state
            .system_fields()
            .get("Counter")
            .expect("counter system fields");
        assert_eq!(
            fields.get("picked"),
            Some(&WitnessValue::Int(1)),
            "expected deterministic first matching int witness"
        );
    }

    #[test]
    fn simulate_entity_transition_refs_can_drive_guarded_apply() {
        let lowered = lower_source(
            r"module T;

enum Status = Active | Frozen;

entity Account {
  key: int;
  status: Status = @Active;
  balance: int = 0;

  action transfer_out[to: Account](amount: int)
    when status == @Active
    when to.status == @Active
    when balance >= amount = {
    balance' = balance - amount;
  }
}

system Bank(accounts: Store<Account>) {
  command seed_accounts() = {
    create Account {
      key = 1;
      balance = 10;
    }
    create Account {
      key = 2;
      balance = 0;
    }
  }

  command settle() = {
    choose from: Account where from.key == 1 {
      choose to: Account where to.key == 2 {
        from.transfer_out[to](3);
      }
    }
  }
}
",
        );
        let result = simulate_program(
            &lowered.ir_program,
            &SimulateConfig {
                steps: 2,
                seed: 0,
                slots_per_entity: 2,
                entity_slot_overrides: BTreeMap::new(),
                system: Some("Bank".to_owned()),
            },
        )
        .expect("simulate");

        let final_state = result
            .behavior
            .states()
            .last()
            .expect("final state should exist");
        let accounts = final_state
            .entity_slots()
            .iter()
            .filter(|(slot, state)| slot.entity() == "Account" && state.active())
            .map(|(_, state)| {
                let id = match state.fields().get("key") {
                    Some(WitnessValue::Int(value)) => *value,
                    other => panic!("expected account key field, found {other:?}"),
                };
                let balance = match state.fields().get("balance") {
                    Some(WitnessValue::Int(value)) => *value,
                    other => panic!("expected account balance field, found {other:?}"),
                };
                (id, balance)
            })
            .collect::<BTreeMap<_, _>>();

        assert_eq!(accounts.get(&1), Some(&7));
        assert_eq!(accounts.get(&2), Some(&0));
    }

    #[test]
    fn simulate_next_step_choose_can_apply_to_created_members() {
        let lowered = lower_source(
            r"module T;

enum Status = Active | Frozen;

entity Account {
  key: int;
  status: Status = @Active;
  balance: int = 0;

  action transfer_out[to: Account](amount: int)
    when status == @Active
    when to.status == @Active
    when balance >= amount = {
    balance' = balance - amount;
  }
}

system Bank(accounts: Store<Account>) {
  ready: bool = false;
  command initialize() when not ready = {
    create Account {
      key = 1;
      balance = 10;
    }
    create Account {
      key = 2;
      balance = 0;
    }
    ready' = true;
  }
  command settle() when ready = {
    choose from: Account where from.key == 1 {
      choose to: Account where to.key == 2 {
        from.transfer_out[to](3);
      }
    }
  }
}
",
        );
        let result = simulate_program(
            &lowered.ir_program,
            &SimulateConfig {
                steps: 2,
                seed: 0,
                slots_per_entity: 2,
                entity_slot_overrides: BTreeMap::new(),
                system: Some("Bank".to_owned()),
            },
        )
        .expect("simulate");

        let final_state = result
            .behavior
            .states()
            .last()
            .expect("final state should exist");
        let accounts = final_state
            .entity_slots()
            .iter()
            .filter(|(slot, state)| slot.entity() == "Account" && state.active())
            .map(|(_, state)| {
                let key = match state.fields().get("key") {
                    Some(WitnessValue::Int(value)) => *value,
                    other => panic!("expected account key field, found {other:?}"),
                };
                let balance = match state.fields().get("balance") {
                    Some(WitnessValue::Int(value)) => *value,
                    other => panic!("expected account balance field, found {other:?}"),
                };
                (key, balance)
            })
            .collect::<BTreeMap<_, _>>();

        assert_eq!(accounts.get(&1), Some(&7));
        assert_eq!(accounts.get(&2), Some(&0));
    }

    #[test]
    fn simulate_imperative_function_with_while_executes() {
        let lowered = lower_source(
            r"module T;

fn sum_to(n: int): int {
  var total = 0;
  var i = 0;
  while i <= n {
    total = total + i;
    i = i + 1;
  }
  total
}

system Counter {
  total: int = 0;

  command run() = {
    total' = sum_to(3);
  }
}
",
        );
        let result = simulate_program(
            &lowered.ir_program,
            &SimulateConfig {
                steps: 1,
                seed: 0,
                slots_per_entity: 0,
                entity_slot_overrides: BTreeMap::new(),
                system: Some("Counter".to_owned()),
            },
        )
        .expect("simulate");

        let final_state = result
            .behavior
            .states()
            .last()
            .expect("final state should exist");
        let fields = final_state
            .system_fields()
            .get("Counter")
            .expect("counter system fields");
        assert_eq!(
            fields.get("total"),
            Some(&WitnessValue::Int(6)),
            "expected imperative while-based function to evaluate under simulation"
        );
    }
}

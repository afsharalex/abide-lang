//! Narrow explicit-state backend for finite transition fragments.

#![allow(clippy::type_complexity)]

pub mod process;

mod collection_forall;
mod persistent;
pub(super) use persistent::guarded_integer_forall;

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::time::Instant;

use abide_witness::{
    op::{self, AtomicStepId, Binding},
    EvidenceEnvelope, WitnessEnvelope,
};
use serde::{Deserialize, Serialize};

use crate::ir::types::{
    IRAction, IRAtomicUpdateReceiver, IRCreateField, IREntity, IRExpr, IRField, IRFsm, IRProgram,
    IRSystem, IRSystemAction, IRTransParam, IRTransition, IRType, IRVariant, IRVerify, LitVal,
};

use super::context::{EntityInfo, VerifyContext};
use super::defenv;
use super::scope::{allocate_initial_activations, VerifyStoreRange};
use super::transition;
use super::{
    build_assumptions_for_system_scope, verification_timeout_hint, CounterexampleReplayReport,
    DeadlockEventDiag, FairnessEventAnalysis, FairnessKind, FairnessStatus, VerificationResult,
};

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum ExplicitValue {
    Int(i64),
    BigInt(abide_core::integer::LargeInt),
    IntDomain(ExplicitIntDomain),
    Real(String),
    // Stored identity distinguishes signed zeros and canonicalizes NaNs.
    // Source comparisons use IEEE operations in float_binop instead.
    Float(u64),
    Bool(bool),
    Str(String),
    Enum {
        enum_name: String,
        variant: String,
        fields: Vec<(String, ExplicitValue)>,
    },
    Set(BTreeSet<ExplicitValue>),
    Map(BTreeMap<ExplicitValue, ExplicitValue>),
    Record(BTreeMap<String, ExplicitValue>),
    Tuple(Vec<ExplicitValue>),
    Seq(Vec<ExplicitValue>),
    Identity(String),
    SlotRef(op::EntitySlotRef),
}

impl ExplicitValue {
    fn float(value: f64) -> Self {
        Self::Float(if value.is_nan() { f64::NAN } else { value }.to_bits())
    }

    fn parse_float(text: &str) -> Option<Self> {
        let value = text.parse::<f64>().ok()?;
        // Reject range errors masquerading as special values or zero.
        if !value.is_finite() && !matches!(text, "inf" | "-inf" | "NaN") {
            return None;
        }
        if value == 0.0
            && text
                .split(['e', 'E'])
                .next()?
                .contains(['1', '2', '3', '4', '5', '6', '7', '8', '9'])
        {
            return None;
        }
        Some(Self::float(value))
    }

    fn has_abstract_integer(&self) -> bool {
        match self {
            Self::IntDomain(_) => true,
            Self::Set(values) => values.iter().any(Self::has_abstract_integer),
            Self::Map(values) => values
                .iter()
                .any(|(k, v)| k.has_abstract_integer() || v.has_abstract_integer()),
            Self::Record(fields) => fields.values().any(Self::has_abstract_integer),
            Self::Tuple(values) | Self::Seq(values) => {
                values.iter().any(Self::has_abstract_integer)
            }
            Self::Enum { fields, .. } => {
                fields.iter().any(|(_, value)| value.has_abstract_integer())
            }
            _ => false,
        }
    }

    /// Collection equality compares whole values, including named constructor
    /// fields. Never use a representative of an abstract integer as a concrete key.
    fn concrete_member(mut self) -> Result<Self, String> {
        fn normalize(value: &mut ExplicitValue) -> Result<(), String> {
            match value {
                ExplicitValue::IntDomain(_) => {
                    return Err("collection member requires a concrete integer".into())
                }
                ExplicitValue::Real(text) => *text = parse_replay_real(text)?.to_string(),
                ExplicitValue::Enum { fields, .. } => {
                    fields.sort_by(|a, b| a.0.cmp(&b.0));
                    for (_, field) in fields {
                        normalize(field)?;
                    }
                }
                ExplicitValue::Record(fields) => {
                    for field in fields.values_mut() {
                        normalize(field)?;
                    }
                }
                ExplicitValue::Seq(values) | ExplicitValue::Tuple(values) => {
                    for element in values {
                        normalize(element)?;
                    }
                }
                // Nested collections already normalized their members at construction.
                _ => {}
            }
            Ok(())
        }
        normalize(&mut self)?;
        Ok(self)
    }

    fn as_integer(&self) -> Option<abide_core::integer::BigInt> {
        match self {
            Self::Int(value) => Some((*value).into()),
            Self::BigInt(value) => Some(value.as_bigint().clone()),
            _ => None,
        }
    }
    fn from_integer(value: abide_core::integer::BigInt) -> Self {
        match i64::try_from(&value) {
            Ok(value) => Self::Int(value),
            Err(_) => Self::BigInt(value.try_into().expect("outside compact integer range")),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct ExplicitIntDomain {
    lower: Option<ExplicitIntBound>,
    upper: Option<ExplicitIntBound>,
    representative: i64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct ExplicitIntBound {
    value: i64,
    inclusive: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct ExplicitEntitySlotState {
    active: bool,
    values: Vec<ExplicitValue>,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct ExplicitState {
    completions: process::CompletionHistory,
    system_values: Vec<ExplicitValue>,
    entity_slots: Vec<Vec<ExplicitEntitySlotState>>,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum MonitorStatus {
    Idle,
    Pending,
    Done,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct ExplicitProductState {
    armed: Vec<bool>,
    state: ExplicitState,
    monitors: Vec<MonitorStatus>,
}

#[derive(Clone)]
struct ExplicitFieldRef {
    system: String,
    field: String,
    ty: IRType,
}

#[derive(Clone)]
struct ExplicitEntitySpec<'a> {
    name: String,
    slot_count: usize,
    fields: Vec<IRField>,
    field_indices: HashMap<String, usize>,
    transitions: HashMap<String, Cow<'a, IRTransition>>,
    fsm_decls: Vec<IRFsm>,
}

#[derive(Clone)]
struct ExplicitStepRef<'a> {
    system: String,
    external: bool,
    store_param_count: usize,
    return_type: Option<IRType>,
    step: Cow<'a, IRSystemAction>,
}

#[derive(Clone)]
struct ExplicitParamBinding {
    name: String,
    value: ExplicitValue,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct ExplicitChoiceBinding {
    binder: String,
    selected: op::EntitySlotRef,
}

#[derive(Clone, Copy)]
struct ExplicitSlotBinding {
    entity_index: usize,
    slot: usize,
}

type ExplicitActionState = (
    ExplicitState,
    HashMap<String, ExplicitValue>,
    ExplicitActionEvidence,
);

#[derive(Clone, Debug, Default)]
struct ExplicitActionEvidence {
    choices: Vec<op::Choice>,
    observations: Vec<op::TransitionObservation>,
}

impl ExplicitActionEvidence {
    fn append(&mut self, other: &mut Self) {
        self.choices.append(&mut other.choices);
        self.observations.append(&mut other.observations);
    }
}

impl From<Vec<op::Choice>> for ExplicitActionEvidence {
    fn from(choices: Vec<op::Choice>) -> Self {
        Self {
            choices,
            observations: vec![],
        }
    }
}

const EXPLICIT_INITIAL_STATE_LIMIT: usize = 50_000;

#[derive(Clone)]
enum ExplicitEdge {
    Step {
        system: String,
        step_name: String,
        params: Vec<ExplicitParamBinding>,
        choices: Vec<op::Choice>,
        observations: Vec<op::TransitionObservation>,
    },
    Stutter,
}

#[derive(Clone)]
struct ExplicitLivenessMonitor {
    domains: Vec<(String, IRExpr)>,
    trigger: IRExpr,
    response: IRExpr,
    oneshot: bool,
    persistence: bool,
    initial_scope: bool,
    slot_binding: Option<(String, ExplicitSlotBinding)>,
}

#[derive(Debug)]
enum MonitorError {
    Evaluation,
    OutsideDomain(String),
}

impl From<String> for MonitorError {
    fn from(_: String) -> Self {
        Self::Evaluation
    }
}

/// One store bound used in an explicit-state exploration: `entity_type`
/// pooled under `name` with `slots` slots.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ExplicitStateSpaceStoreBound {
    pub name: String,
    pub entity_type: String,
    pub slots: usize,
}

/// One edge in an [`ExplicitStateSpace`] graph: from state index `from`
/// to state index `to`, labeled with the firing command/action name.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ExplicitStateSpaceTransition {
    pub from: usize,
    pub to: usize,
    pub label: String,
}

/// Result of an explicit-state exploration: the full set of reachable
/// states plus the directed transition graph between them.
///
/// `states[initial_state]` is the initial state. State indices are
/// stable within one exploration and form the edge endpoints in
/// `transitions`. Produced by [`explore_verify_state_space`] and
/// consumed by QA's `explore` block and the state-graph queries.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ExplicitStateSpace {
    pub systems: Vec<String>,
    pub stutter: bool,
    pub depth_bound: Option<usize>,
    pub store_bounds: Vec<ExplicitStateSpaceStoreBound>,
    pub states: Vec<op::State>,
    pub initial_state: usize,
    pub transitions: Vec<ExplicitStateSpaceTransition>,
}

#[derive(Clone)]
struct ExplicitModel<'a> {
    roots: Vec<String>,
    system_fields: Vec<ExplicitFieldRef>,
    system_field_indices: HashMap<String, usize>,
    entity_specs: Vec<ExplicitEntitySpec<'a>>,
    entity_indices: HashMap<String, usize>,
    steps: Vec<ExplicitStepRef<'a>>,
    step_indices: HashMap<(String, String), usize>,
    safety_properties: Vec<IRExpr>,
    persistent_responses: Vec<persistent::PersistentResponse>,
    liveness_monitors: Vec<ExplicitLivenessMonitor>,
    extern_assume_exprs: Vec<IRExpr>,
    initial_constraints: Vec<IRExpr>,
    initial_slot_locals: HashMap<String, ExplicitSlotBinding>,
    store_ranges: HashMap<String, VerifyStoreRange>,
    callee_store_ranges: HashMap<String, VerifyStoreRange>,
    stutter: bool,
    weak_fair: Vec<(String, String)>,
    strong_fair: Vec<(String, String)>,
    per_tuple_fair: Vec<(String, String)>,
}

struct ExplicitValidationCtx<'a, 'spec> {
    current_system: &'a str,
    system_fields: &'a HashMap<String, usize>,
    entity_specs: &'a [ExplicitEntitySpec<'spec>],
    steps: &'a [ExplicitStepRef<'spec>],
    step_indices: &'a HashMap<(String, String), usize>,
}

struct ExplicitValidationScope<'a> {
    system_field_types: &'a HashMap<String, IRType>,
    value_locals: &'a HashSet<String>,
    slot_locals: &'a HashMap<String, usize>,
}

#[derive(Clone, Copy)]
struct ExplicitEvalCtx<'a, 'spec> {
    state: &'a ExplicitState,
    /// Present only while replaying a matched pair of witness states.
    successor: Option<&'a ExplicitState>,
    current_system: Option<&'a str>,
    system_fields: &'a HashMap<String, usize>,
    entity_specs: &'a [ExplicitEntitySpec<'spec>],
    store_ranges: &'a HashMap<String, VerifyStoreRange>,
    value_locals: &'a HashMap<String, ExplicitValue>,
    slot_locals: &'a HashMap<String, ExplicitSlotBinding>,
}

#[derive(Clone, Copy)]
struct ExplicitCrossCall<'a> {
    system: &'a str,
    command: &'a str,
    refs: &'a [String],
    args: &'a [IRExpr],
    caller_system: Option<&'a str>,
}

/// An unqualified store formal denotes an unambiguous range when the entity
/// type has only one allocated store. Leave other ranges unresolved in calls.
fn unique_callee_store_ranges(
    ranges: &HashMap<String, VerifyStoreRange>,
) -> HashMap<String, VerifyStoreRange> {
    let mut counts = HashMap::new();
    for range in ranges.values() {
        *counts.entry(&range.entity_type).or_insert(0usize) += 1;
    }
    ranges
        .iter()
        .filter(|(_, range)| counts.get(&range.entity_type) == Some(&1))
        .map(|(name, range)| (name.clone(), range.clone()))
        .collect()
}

pub(super) use abide_core::operation::qualified_system_field_name;

fn resolve_system_field_index(
    name: &str,
    current_system: Option<&str>,
    system_fields: &HashMap<String, usize>,
) -> Option<usize> {
    if let Some(system) = current_system {
        let qualified = qualified_system_field_name(system, name);
        if let Some(index) = system_fields.get(&qualified) {
            return Some(*index);
        }
    }
    system_fields.get(name).copied()
}

fn resolve_system_field_type<'a>(
    name: &str,
    current_system: Option<&str>,
    system_field_types: &'a HashMap<String, IRType>,
) -> Option<&'a IRType> {
    if let Some(system) = current_system {
        let qualified = qualified_system_field_name(system, name);
        if let Some(ty) = system_field_types.get(&qualified) {
            return Some(ty);
        }
    }
    system_field_types.get(name)
}

fn field_types_with_params(
    base: &HashMap<String, IRType>,
    params: &[IRTransParam],
) -> HashMap<String, IRType> {
    let mut out = base.clone();
    out.extend(
        params
            .iter()
            .map(|param| (param.name.clone(), param.ty.clone())),
    );
    out
}

fn entity_action_value_types(
    params: &[IRTransParam],
    fields: &[IRField],
) -> HashMap<String, IRType> {
    params
        .iter()
        .map(|param| (param.name.clone(), param.ty.clone()))
        .chain(
            fields
                .iter()
                .map(|field| (field.name.clone(), field.ty.clone())),
        )
        .collect()
}

fn infer_fieldless_enum_return_type(expr: Option<&IRExpr>, vctx: &VerifyContext) -> Option<IRType> {
    let Some(IRExpr::Ctor { enum_name, .. }) = expr else {
        return None;
    };
    let mut variants = vctx
        .variants
        .to_id
        .iter()
        // abide-audit: allow-silent-fallback -- iterator intentionally projects supported variants and drops nonmatching shapes
        .filter_map(|((candidate_enum, variant), id)| {
            (candidate_enum == enum_name).then_some((*id, IRVariant::simple(variant.clone())))
        })
        .collect::<Vec<_>>();
    if variants.is_empty() || !vctx.enum_ranges.contains_key(enum_name) {
        return None;
    }
    variants.sort_by_key(|(id, _)| *id);
    Some(IRType::Enum {
        name: enum_name.clone(),
        variants: variants
            .into_iter()
            .map(|(_, variant)| variant)
            .collect::<Vec<_>>(),
    })
}

fn infer_fieldless_enum_return_type_from_entity_specs(
    expr: Option<&IRExpr>,
    entity_specs: &[ExplicitEntitySpec<'_>],
) -> Option<IRType> {
    let Some(IRExpr::Ctor { enum_name, .. }) = expr else {
        return None;
    };
    entity_specs
        .iter()
        .flat_map(|spec| spec.fields.iter())
        .find_map(|field| {
            let IRType::Enum { name, variants } = &field.ty else {
                return None;
            };
            (name == enum_name && variants.iter().all(|variant| variant.fields.is_empty()))
                .then(|| field.ty.clone())
        })
}

fn is_extern_boundary_system(system: &IRSystem) -> bool {
    system
        .preds
        .iter()
        .any(|pred| pred.name == "__abide_extern__marker")
}

impl<'a> ExplicitModel<'a> {
    fn system_is_scheduled(&self, system: &str) -> bool {
        self.roots.iter().any(|root| root == system)
    }

    fn from_obligation(
        obligation: &'a transition::TransitionVerifyObligation<'a>,
        vctx: &VerifyContext,
    ) -> Result<Option<(Self, Vec<ExplicitState>)>, String> {
        // Replaying supplied values does not make the input domain enumerable.
        // A scalar binary64 default, however, gives one concrete starting value.
        let system = obligation.system();
        if system
            .relevant_systems()
            .iter()
            .flat_map(|s| &s.fields)
            .chain(system.relevant_entities().iter().flat_map(|e| &e.fields))
            .any(|field| {
                contains_real_type(&field.ty)
                    || (super::float_route::ty_uses_float(&field.ty)
                        && !(field.ty == IRType::Float && field.default.is_some()))
            })
        {
            return Ok(None);
        }
        Self::build_with_extern_calls(obligation, vctx, false, None, None)
    }

    fn build_with_extern_calls(
        obligation: &'a transition::TransitionVerifyObligation<'a>,
        vctx: &VerifyContext,
        include_extern_calls: bool,
        initial_witness: Option<&op::State>,
        replay_operations: Option<&BTreeSet<(String, String)>>,
    ) -> Result<Option<(Self, Vec<ExplicitState>)>, String> {
        let system = obligation.system();
        // Verify dispatch discharges caller contracts before this route runs.
        system.ir.require_atomic_operation_bodies()?;
        let defs = defenv::DefEnv::from_ir(system.ir);

        let mut system_fields = Vec::new();
        let mut system_field_indices = HashMap::new();
        let mut system_field_types = HashMap::new();
        let mut initial_system_values = vec![Vec::new()];
        let mut entity_specs = Vec::new();
        let mut entity_indices = HashMap::new();
        for entity in system.relevant_entities() {
            let Some(&slot_count) = system.slots_per_entity().get(entity.name.as_str()) else {
                continue;
            };
            let built = build_entity_spec(
                entity,
                slot_count,
                vctx.entities.get(&entity.name),
                &defs,
                initial_witness.is_some(),
            );
            let mut spec = match built {
                Ok(spec) => spec,
                Err(err) if err.contains("unsupported explicit-state unconstrained int field") => {
                    return Ok(None);
                }
                Err(err) => return Err(err),
            };
            for (name, transition) in &mut spec.transitions {
                if replay_operations.is_some_and(|ops| {
                    !ops.contains(&(format!("entity {}", spec.name), name.clone()))
                }) {
                    continue;
                }
                let transition = transition.to_mut();
                expand_entity_state_expr(&mut transition.guard, &defs)?;
                for requirement in &mut transition.preconditions {
                    expand_entity_state_expr(requirement, &defs)?;
                }
                for update in &mut transition.updates {
                    expand_entity_state_expr(&mut update.value, &defs)?;
                }
                if let Some(postcondition) = &mut transition.postcondition {
                    expand_entity_state_expr(postcondition, &defs)?;
                }
            }
            entity_indices.insert(spec.name.clone(), entity_specs.len());
            entity_specs.push(spec);
        }

        let mut steps = Vec::new();
        let mut ambiguous_field_names = HashSet::new();
        for sys in system.relevant_systems() {
            // Proc declarations and instance bindings are lowered to ordinary
            // commands, calls and explicit instance entities. Validate those
            // operations below; their source metadata is not a replay limit.
            // Keep automatic state-space exploration's admission unchanged:
            // this extension validates a supplied bounded trace.
            // Derived reads have been lowered inside each command. A supplied
            // trace can replay those commands without enumerating derived state.
            if initial_witness.is_none()
                && (!sys.derived_fields.is_empty()
                    || !sys.let_bindings.is_empty()
                    || !sys.procs.is_empty())
            {
                return Ok(None);
            }
            for field in &sys.fields {
                // Enumeration and replay must compare against the same
                // checked, closed initializer as the slot encoder.
                let resolved;
                let field = if let Some(value) = defs.expanded_constant_default(field)? {
                    resolved = IRField {
                        default: Some(value),
                        ..field.clone()
                    };
                    &resolved
                } else if let Some(name) = field.default.as_ref().and_then(IRExpr::nullary_callee) {
                    let value = defs.nullary_data_value(name).ok_or_else(|| {
                        format!("unsupported explicit-state initializer `{name}`")
                    })?;
                    resolved = IRField {
                        default: Some(value),
                        ..field.clone()
                    };
                    &resolved
                } else {
                    field
                };
                let idx = system_fields.len();
                system_fields.push(ExplicitFieldRef {
                    system: sys.name.clone(),
                    field: field.name.clone(),
                    ty: field.ty.clone(),
                });
                system_field_indices
                    .insert(qualified_system_field_name(&sys.name, &field.name), idx);
                system_field_types.insert(
                    qualified_system_field_name(&sys.name, &field.name),
                    field.ty.clone(),
                );
                if !ambiguous_field_names.contains(&field.name) {
                    if system_field_indices.contains_key(&field.name) {
                        system_field_indices.remove(&field.name);
                        system_field_types.remove(&field.name);
                        ambiguous_field_names.insert(field.name.clone());
                    } else {
                        system_field_indices.insert(field.name.clone(), idx);
                        system_field_types.insert(field.name.clone(), field.ty.clone());
                    }
                }
                // A trace supplies one integer, not a finite domain. Validate
                // its type here and check all block assumptions on the complete
                // state below. Exploration still requires an enumerable domain.
                let candidates = if let Some(witness) = initial_witness.filter(|_| {
                    supplied_replay_field(field)
                        || (field.ty == IRType::Int
                            && field.default.is_none()
                            && field.initial_constraint.is_none())
                }) {
                    replay_initial_values(
                        field,
                        witness
                            .system_fields()
                            .get(&sys.name)
                            .and_then(|fields| fields.get(&field.name)),
                    )
                    .map(|values| values.into_iter().map(|value| vec![value]).collect())
                } else {
                    enumerate_system_initial_values(std::slice::from_ref(field))
                };
                let values = match candidates {
                    Ok(values) => values,
                    Err(err)
                        if err.contains("unsupported explicit-state unconstrained int field") =>
                    {
                        return Ok(None);
                    }
                    Err(err) => return Err(err),
                };
                let mut next_initial_system_values = Vec::new();
                for prefix in &initial_system_values {
                    for value_vector in &values {
                        let mut extended = prefix.clone();
                        extended.extend(value_vector.clone());
                        next_initial_system_values.push(extended);
                    }
                }
                initial_system_values = next_initial_system_values;
            }
            let external = is_extern_boundary_system(sys);
            if external && !include_extern_calls {
                continue;
            }
            for step in &sys.actions {
                if replay_operations
                    .is_some_and(|ops| !ops.contains(&(sys.name.clone(), step.name.clone())))
                {
                    continue;
                }
                for param in &step.params {
                    if initial_witness.is_some()
                        && replay_operations.is_some()
                        && (param.ty == IRType::Int || recursive_replay_type(&param.ty))
                    {
                        continue;
                    }
                    if !((external && matches!(explicit_runtime_type(&param.ty), IRType::Int))
                        || (include_extern_calls
                            && (matches!(
                                explicit_runtime_type(&param.ty),
                                IRType::Real | IRType::Float
                            ) || initial_witness.is_some() && param.ty == IRType::String)))
                    {
                        ensure_supported_explicit_param_type(&param.ty)?;
                    }
                }
                let return_type = sys
                    .commands
                    .iter()
                    .find(|command| command.name == step.name)
                    .and_then(|command| command.return_type.clone())
                    .or_else(|| infer_fieldless_enum_return_type(step.return_expr.as_ref(), vctx))
                    .or_else(|| {
                        infer_fieldless_enum_return_type_from_entity_specs(
                            step.return_expr.as_ref(),
                            &entity_specs,
                        )
                    });
                let mut expanded = step.clone();
                expand_entity_state_expr(&mut expanded.guard, &defs)?;
                for requirement in &mut expanded.preconditions {
                    expand_entity_state_expr(requirement, &defs)?;
                }
                expand_step_computations(&mut expanded.body, &defs)?;
                if let Some(result) = &mut expanded.return_expr {
                    expand_entity_state_expr(result, &defs)?;
                }
                if let Some(postcondition) = &mut expanded.postcondition {
                    expand_entity_state_expr(postcondition, &defs)?;
                }
                steps.push(ExplicitStepRef {
                    system: sys.name.clone(),
                    external,
                    store_param_count: sys.store_params.len(),
                    return_type,
                    step: Cow::Owned(expanded),
                });
            }
        }
        let step_indices = steps
            .iter()
            .enumerate()
            .map(|(index, step)| ((step.system.clone(), step.step.name.clone()), index))
            .collect::<HashMap<_, _>>();
        for step in &steps {
            let mut active_calls = HashSet::new();
            active_calls.insert((step.system.clone(), step.step.name.clone()));
            let param_locals = step
                .step
                .params
                .iter()
                .map(|param| param.name.clone())
                .collect::<HashSet<_>>();
            let step_field_types = field_types_with_params(&system_field_types, &step.step.params);
            let validation = ExplicitValidationCtx {
                current_system: &step.system,
                system_fields: &system_field_indices,
                entity_specs: &entity_specs,
                steps: &steps,
                step_indices: &step_indices,
            };
            let final_locals = validate_actions(
                &step.step.body,
                &validation,
                ExplicitValidationScope {
                    system_field_types: &step_field_types,
                    value_locals: &param_locals,
                    slot_locals: &HashMap::new(),
                },
                &mut active_calls,
            )?;
            if let Some(return_expr) = &step.step.return_expr {
                if !supports_state_expr(
                    return_expr,
                    Some(&step.system),
                    &system_field_indices,
                    &step_field_types,
                    &entity_specs,
                    &final_locals,
                    &HashMap::new(),
                ) {
                    return Ok(None);
                }
            }
        }

        // Initial activations bind identities throughout the verification
        // block. Command bodies keep their own parameter scope.
        let initial_bindings =
            allocate_initial_activations(system.store_ranges(), system.activations())?;
        let mut initial_validation_slots = HashMap::new();
        let mut initial_slot_locals = HashMap::new();
        let mut initial_active_slots = HashSet::new();
        for (name, (entity, slot)) in &initial_bindings.bindings {
            let Some(&entity_index) = entity_indices.get(entity) else {
                return Err(format!(
                    "activated instance `{name}` references unknown entity `{entity}`"
                ));
            };
            initial_validation_slots.insert(name.clone(), entity_index);
            initial_slot_locals.insert(
                name.clone(),
                ExplicitSlotBinding {
                    entity_index,
                    slot: *slot,
                },
            );
            initial_active_slots.insert((entity_index, *slot));
        }

        let (properties, liveness_monitors) = if obligation.has_liveness() {
            let Some(liveness) = obligation.liveness() else {
                return Ok(None);
            };
            let true_lit = IRExpr::Lit {
                ty: IRType::Bool,
                value: LitVal::Bool { value: true },
                span: None,
            };
            let mut monitors = Vec::new();
            for recipe in liveness.recipes() {
                let mut slot_local_names = HashSet::new();
                let mut static_slot_locals = initial_validation_slots.clone();
                let bindings = if recipe.is_quantified() {
                    let (Some(var), Some(entity_name)) = recipe.quantified_binding() else {
                        return Ok(None);
                    };
                    let Some((entity_index, spec)) = entity_specs
                        .iter()
                        .enumerate()
                        .find(|(_, spec)| spec.name == entity_name)
                    else {
                        return Ok(None);
                    };
                    slot_local_names.insert(var.to_owned());
                    static_slot_locals.insert(var.to_owned(), entity_index);
                    (0..spec.slot_count)
                        .map(|slot| {
                            Some((var.to_owned(), ExplicitSlotBinding { entity_index, slot }))
                        })
                        .collect::<Vec<_>>()
                } else {
                    vec![None]
                };
                let trigger = recipe.trigger(&true_lit).clone();
                let response = recipe.response().clone();
                if !supports_state_expr(
                    &trigger,
                    None,
                    &system_field_indices,
                    &system_field_types,
                    &entity_specs,
                    &HashSet::new(),
                    &static_slot_locals,
                ) || !supports_state_expr(
                    &response,
                    None,
                    &system_field_indices,
                    &system_field_types,
                    &entity_specs,
                    &HashSet::new(),
                    &static_slot_locals,
                ) {
                    return Ok(None);
                }
                for slot_binding in bindings {
                    monitors.push(ExplicitLivenessMonitor {
                        domains: obligation.verify().compiled_asserts()[recipe.assert_index()]
                            .response_domains()?
                            .to_vec(),
                        trigger: trigger.clone(),
                        response: response.clone(),
                        oneshot: recipe.is_oneshot(),
                        persistence: recipe.is_persistence(),
                        initial_scope: recipe.has_initial_scope(),
                        slot_binding,
                    });
                }
            }
            // The graph visits every reachable state, so an invariant G(P)
            // contributes P to each state's safety check. Keep other temporal
            // forms intact: the state-expression validator must reject them.
            let safety = liveness
                .safety_obligations()
                .iter()
                .map(|expr| match expr {
                    IRExpr::Always { body, .. } => body.as_ref().clone(),
                    other => other.clone(),
                })
                .collect();
            (safety, monitors)
        } else {
            (obligation.safety().step_properties().to_vec(), Vec::new())
        };

        let mut safety_properties = Vec::new();
        let mut persistent_responses = Vec::new();
        for mut property in properties {
            if let Some(mut responses) =
                persistent::PersistentResponse::for_property(&property, &entity_specs)
            {
                persistent_responses.append(&mut responses);
                continue;
            }
            // Property expansion can leave a declared call in a conditional
            // branch. Use the checked execution expansion before evaluating it.
            expand_entity_state_expr(&mut property, &defs)?;
            if property.contains_prime() {
                // The graph checker evaluates predicates at nodes. Only replay
                // has an independently matched successor for this evaluation.
                if initial_witness.is_none() {
                    return Ok(None);
                }
                safety_properties.push(property);
                continue;
            }
            if !supports_state_expr(
                &property,
                None,
                &system_field_indices,
                &system_field_types,
                &entity_specs,
                &HashSet::new(),
                &initial_validation_slots,
            ) {
                return Ok(None);
            }
            safety_properties.push(property);
        }
        let extern_assume_exprs = system.assumptions().extern_assume_exprs().to_vec();
        for expr in &extern_assume_exprs {
            if !supports_state_expr(
                expr,
                None,
                &system_field_indices,
                &system_field_types,
                &entity_specs,
                &HashSet::new(),
                &HashMap::new(),
            ) {
                return Ok(None);
            }
        }
        // In an initial-predicate position, `assume P` asserts the same
        // initialization constraint as bare `P`. Keep and evaluate P; do not
        // erase assumptions inside general executable expressions.
        let initial_constraints = system
            .initial_constraints()
            .iter()
            .map(|expr| {
                let mut predicate = expr;
                while let IRExpr::Assume { expr, .. } = predicate {
                    predicate = expr;
                }
                predicate.clone()
            })
            .collect::<Vec<_>>();
        for expr in &initial_constraints {
            if !supports_state_expr(
                expr,
                None,
                &system_field_indices,
                &system_field_types,
                &entity_specs,
                &HashSet::new(),
                &initial_validation_slots,
            ) {
                return Ok(None);
            }
        }
        for step in &steps {
            let value_locals: HashSet<String> = step
                .step
                .params
                .iter()
                .map(|param| param.name.clone())
                .collect();
            let step_field_types = field_types_with_params(&system_field_types, &step.step.params);
            if !supports_state_expr(
                &step.step.guard,
                Some(&step.system),
                &system_field_indices,
                &step_field_types,
                &entity_specs,
                &value_locals,
                &HashMap::new(),
            ) {
                return Ok(None);
            }
            let validation = ExplicitValidationCtx {
                current_system: &step.system,
                system_fields: &system_field_indices,
                entity_specs: &entity_specs,
                steps: &steps,
                step_indices: &step_indices,
            };
            let mut active_calls = HashSet::new();
            let final_locals = validate_actions(
                &step.step.body,
                &validation,
                ExplicitValidationScope {
                    system_field_types: &step_field_types,
                    value_locals: &value_locals,
                    slot_locals: &HashMap::new(),
                },
                &mut active_calls,
            )?;
            if let Some(return_expr) = &step.step.return_expr {
                if !supports_state_expr(
                    return_expr,
                    Some(&step.system),
                    &system_field_indices,
                    &step_field_types,
                    &entity_specs,
                    &final_locals,
                    &HashMap::new(),
                ) {
                    return Ok(None);
                }
            }
        }

        let model = Self {
            roots: system.selected_system_names().to_vec(),
            system_fields,
            system_field_indices,
            entity_specs,
            entity_indices,
            steps,
            step_indices,
            safety_properties,
            persistent_responses,
            liveness_monitors,
            extern_assume_exprs,
            initial_constraints,
            initial_slot_locals,
            store_ranges: system.store_ranges().clone(),
            callee_store_ranges: unique_callee_store_ranges(system.store_ranges()),
            stutter: system.assumptions().stutter(),
            weak_fair: system.assumptions().weak_fair_event_keys().to_vec(),
            strong_fair: system.assumptions().strong_fair_event_keys().to_vec(),
            per_tuple_fair: system.assumptions().per_tuple_fair_event_keys().to_vec(),
        };
        let active_slot_options = enumerate_initial_active_slot_options(
            system.store_ranges(),
            &model.entity_indices,
            &initial_active_slots,
        )?;
        let initial_int_candidates = collect_initial_int_candidates(&model.initial_constraints);
        let mut initial_states = Vec::new();
        for active_slots in active_slot_options {
            initial_states.extend(enumerate_initial_states(
                &model.entity_specs,
                &active_slots,
                initial_system_values.clone(),
                &initial_int_candidates,
                initial_witness,
            )?);
        }
        initial_states.retain(|state| {
            model
                .state_satisfies_initial_constraints(state)
                // abide-audit: allow-silent-fallback -- missing optional predicate metadata intentionally uses this boolean default
                .unwrap_or(false)
        });
        initial_states.retain(|state| {
            model
                .state_satisfies_extern_assumptions(state)
                // abide-audit: allow-silent-fallback -- missing optional predicate metadata intentionally uses this boolean default
                .unwrap_or(false)
        });
        if initial_states.is_empty() {
            return Ok(None);
        }

        Ok(Some((model, initial_states)))
    }

    fn has_liveness(&self) -> bool {
        !self.liveness_monitors.is_empty()
    }

    fn has_potentially_unbounded_state(&self) -> bool {
        if self.steps.is_empty() {
            return false;
        }
        self.system_fields
            .iter()
            .any(|field| potentially_unbounded_type(&field.ty))
            || self.entity_specs.iter().any(|spec| {
                spec.fields
                    .iter()
                    .any(|field| potentially_unbounded_type(&field.ty))
            })
    }

    fn state_satisfies_extern_assumptions(&self, state: &ExplicitState) -> Result<bool, String> {
        for expr in &self.extern_assume_exprs {
            if !self.eval_bool(state, expr, &HashMap::new())? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn state_satisfies_initial_constraints(&self, state: &ExplicitState) -> Result<bool, String> {
        for expr in &self.initial_constraints {
            if !eval_bool_with_store_ranges(
                ExplicitEvalCtx {
                    state,
                    successor: None,
                    current_system: None,
                    system_fields: &self.system_field_indices,
                    entity_specs: &self.entity_specs,
                    store_ranges: &self.store_ranges,
                    value_locals: &HashMap::new(),
                    slot_locals: &self.initial_slot_locals,
                },
                expr,
            )? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn eval_bool(
        &self,
        state: &ExplicitState,
        expr: &IRExpr,
        slot_locals: &HashMap<String, ExplicitSlotBinding>,
    ) -> Result<bool, String> {
        match eval_expr_with_store_ranges(
            ExplicitEvalCtx {
                state,
                successor: None,
                current_system: None,
                system_fields: &self.system_field_indices,
                entity_specs: &self.entity_specs,
                store_ranges: &self.store_ranges,
                value_locals: &HashMap::new(),
                slot_locals,
            },
            expr,
        )? {
            ExplicitValue::Bool(value) => Ok(value),
            other => Err(format!("expected bool expression, found {other:?}")),
        }
    }

    fn property_holds(&self, state: &ExplicitState, armed: &mut [bool]) -> Result<bool, String> {
        if self.persistent_responses.len() != armed.len() {
            return Err("persistent assertion state has the wrong size".into());
        }
        for (response, bit) in self.persistent_responses.iter().zip(armed) {
            if !response.check(self, state, bit)? {
                return Ok(false);
            }
        }
        for property in &self.safety_properties {
            if !self.eval_bool(state, property, &self.initial_slot_locals)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn step_successors(
        &self,
        state: &ExplicitState,
    ) -> Result<Vec<(ExplicitState, ExplicitEdge)>, String> {
        let mut out = Vec::new();
        for step in &self.steps {
            if step.external || !self.system_is_scheduled(&step.system) {
                continue;
            }
            for bindings in
                enumerate_param_bindings_for_state(&step.step.params, state, &self.entity_specs)?
            {
                out.extend(self.bound_step_successors(state, step, &bindings)?);
            }
        }
        Ok(out)
    }

    fn bound_step_successors(
        &self,
        state: &ExplicitState,
        step: &ExplicitStepRef<'_>,
        bindings: &HashMap<String, ExplicitValue>,
    ) -> Result<Vec<(ExplicitState, ExplicitEdge)>, String> {
        let mut out = Vec::new();
        for (next, choices) in self.execute_step_with_bindings(state, step, bindings)? {
            if !self.state_satisfies_extern_assumptions(&next)? {
                continue;
            }
            out.push((
                next,
                ExplicitEdge::Step {
                    system: step.system.clone(),
                    step_name: step.step.name.clone(),
                    params: step
                        .step
                        .params
                        .iter()
                        .map(|param| ExplicitParamBinding {
                            name: param.name.clone(),
                            value: bindings[&param.name].clone(),
                        })
                        .collect(),
                    choices: choices.choices,
                    observations: choices.observations,
                },
            ));
        }
        Ok(out)
    }

    fn witness_successors(
        &self,
        state: &ExplicitState,
        transition: &op::Transition,
    ) -> Result<Vec<(ExplicitState, ExplicitEdge)>, String> {
        if transition.atomic_steps().is_empty() {
            return Ok(if self.stutter {
                vec![(state.clone(), ExplicitEdge::Stutter)]
            } else {
                vec![]
            });
        }
        let [atomic] = transition.atomic_steps() else {
            return Err("replay requires one atomic command per transition".to_owned());
        };
        let step = self
            .step_indices
            .get(&(atomic.system().to_owned(), atomic.command().to_owned()))
            .map(|index| &self.steps[*index])
            .filter(|step| !step.external && self.system_is_scheduled(&step.system))
            .ok_or_else(|| "witness command is unknown or not scheduled".to_owned())?;
        if atomic.params().len() != step.step.params.len() {
            return Err("witness command parameter count mismatch".to_owned());
        }
        let mut bindings = HashMap::new();
        for param in &step.step.params {
            let supplied = atomic
                .params()
                .iter()
                .filter(|binding| binding.name() == param.name)
                .collect::<Vec<_>>();
            let [binding] = supplied.as_slice() else {
                return Err(format!(
                    "missing or duplicate witness parameter `{}`",
                    param.name
                ));
            };
            let value = match (explicit_runtime_type(&param.ty), binding.value()) {
                (IRType::Float, op::WitnessValue::Float(text)) => ExplicitValue::parse_float(text)
                    .ok_or_else(|| format!("invalid float witness parameter `{}`", param.name))?,
                (IRType::Float, _) => {
                    return Err(format!("expected float witness parameter `{}`", param.name))
                }
                (IRType::Real, op::WitnessValue::Real(value)) => {
                    ExplicitValue::Real(parse_replay_real(value)?.to_string())
                }
                (IRType::Real, _) => {
                    return Err(format!("expected real witness parameter `{}`", param.name))
                }
                (IRType::String, op::WitnessValue::String(value)) if param.ty == IRType::String => {
                    ExplicitValue::Str(value.clone())
                }
                _ => {
                    let value = witness_to_explicit_value(binding.value())
                        .ok_or_else(|| format!("unsupported witness parameter `{}`", param.name))?;
                    let admitted = if recursive_replay_type(&param.ty) {
                        recursive_member(&param.ty, &value)?
                    } else if param.ty == IRType::Int {
                        replay_value_has_type(&value, &param.ty)
                    } else {
                        finite_values_for_param(&param.ty, state, &self.entity_specs)?
                            .contains(&value)
                    };
                    if !admitted {
                        return Err(format!(
                            "witness parameter `{}` is outside its typed active domain",
                            param.name
                        ));
                    }
                    value
                }
            };
            bindings.insert(param.name.clone(), value);
        }
        // A trace claims a concrete successful transition. Check its caller
        // contract before the ordinary enabledness guard and body, even when
        // the witness was supplied independently of the solver.
        for requirement in &step.step.preconditions {
            if !eval_bool_with_store_ranges(
                ExplicitEvalCtx {
                    state,
                    successor: None,
                    current_system: Some(&step.system),
                    system_fields: &self.system_field_indices,
                    entity_specs: &self.entity_specs,
                    store_ranges: &self.store_ranges,
                    value_locals: &bindings,
                    slot_locals: &HashMap::new(),
                },
                requirement,
            )? {
                return Err(format!(
                    "precondition of '{}::{}' failed during replay",
                    step.system, step.step.name
                ));
            }
        }
        self.bound_step_successors(state, step, &bindings)
    }

    fn execute_step_with_bindings(
        &self,
        state: &ExplicitState,
        step: &ExplicitStepRef<'_>,
        bindings: &HashMap<String, ExplicitValue>,
    ) -> Result<Vec<(ExplicitState, ExplicitActionEvidence)>, String> {
        if !eval_bool_with_store_ranges(
            ExplicitEvalCtx {
                state,
                successor: None,
                current_system: Some(&step.system),
                system_fields: &self.system_field_indices,
                entity_specs: &self.entity_specs,
                store_ranges: &self.store_ranges,
                value_locals: bindings,
                slot_locals: &HashMap::new(),
            },
            &step.step.guard,
        )? {
            return Ok(Vec::new());
        }
        let outcomes = execute_actions(
            self,
            state.clone(),
            &step.system,
            &step.step.body,
            bindings,
            &HashMap::new(),
        )?;
        let mut successors = Vec::with_capacity(outcomes.len());
        for (next, locals, choices) in outcomes {
            if step.step.postcondition.is_some() {
                let result = step
                    .step
                    .return_expr
                    .as_ref()
                    .map(|expr| {
                        eval_expr(
                            &next,
                            expr,
                            Some(&step.system),
                            &self.system_field_indices,
                            &self.entity_specs,
                            &locals,
                            &HashMap::new(),
                        )
                    })
                    .transpose()?;
                check_command_postcondition(self, step, state, &next, &locals, result.as_ref())?;
            }
            successors.push((next, choices));
        }
        Ok(successors)
    }

    fn initial_monitors(&self, state: &ExplicitState) -> Vec<MonitorStatus> {
        self.liveness_monitors
            .iter()
            .map(|monitor| {
                if monitor.initial_scope
                    && monitor.slot_binding.as_ref().is_some_and(|(_, binding)| {
                        !state.entity_slots[binding.entity_index][binding.slot].active
                    })
                {
                    MonitorStatus::Done
                } else {
                    MonitorStatus::Idle
                }
            })
            .collect()
    }

    fn advance_monitors(
        &self,
        monitors: &[MonitorStatus],
        state: &ExplicitState,
    ) -> Result<Vec<MonitorStatus>, MonitorError> {
        let mut out = Vec::with_capacity(monitors.len());
        for (status, monitor) in monitors.iter().zip(&self.liveness_monitors) {
            let mut slot_locals = self.initial_slot_locals.clone();
            let mut slot_active = true;
            if let Some((var, binding)) = &monitor.slot_binding {
                slot_locals.insert(var.clone(), *binding);
                slot_active = state.entity_slots[binding.entity_index][binding.slot].active;
            }
            if *status == MonitorStatus::Done {
                out.push(MonitorStatus::Done);
                continue;
            }
            let (trigger, response) = if slot_active {
                let value_locals = HashMap::new();
                let ctx = ExplicitEvalCtx {
                    state,
                    successor: None,
                    current_system: None,
                    system_fields: &self.system_field_indices,
                    entity_specs: &self.entity_specs,
                    store_ranges: &self.store_ranges,
                    value_locals: &value_locals,
                    slot_locals: &slot_locals,
                };
                let trigger = eval_bool_with_store_ranges(ctx, &monitor.trigger)?;
                let used = monitor.oneshot || trigger || *status == MonitorStatus::Pending;
                if used {
                    for (helper, domain) in &monitor.domains {
                        if !eval_bool_with_store_ranges(ctx, domain)? {
                            return Err(MonitorError::OutsideDomain(helper.clone()));
                        }
                    }
                }
                (
                    trigger,
                    used && eval_bool_with_store_ranges(ctx, &monitor.response)?,
                )
            } else {
                (false, true)
            };
            let next = match status {
                MonitorStatus::Done => MonitorStatus::Done,
                _ if monitor.oneshot && response => MonitorStatus::Done,
                MonitorStatus::Pending if response => {
                    if monitor.oneshot {
                        MonitorStatus::Done
                    } else {
                        MonitorStatus::Idle
                    }
                }
                MonitorStatus::Pending => MonitorStatus::Pending,
                MonitorStatus::Idle if trigger && !response => MonitorStatus::Pending,
                MonitorStatus::Idle => MonitorStatus::Idle,
            };
            out.push(next);
        }
        Ok(out)
    }

    fn step_enabled_by_key(
        &self,
        state: &ExplicitState,
        system: &str,
        command: &str,
    ) -> Result<bool, String> {
        if !self.system_is_scheduled(system) {
            return Ok(false);
        }
        for step in &self.steps {
            if step.system != system || step.step.name != command {
                continue;
            }
            let bindings =
                enumerate_param_bindings_for_state(&step.step.params, state, &self.entity_specs)?;
            for binding in bindings {
                if !self
                    .execute_step_with_bindings(state, step, &binding)?
                    .is_empty()
                {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    fn deadlock_diagnostics(&self, state: &ExplicitState) -> Vec<DeadlockEventDiag> {
        let mut diagnostics = Vec::new();
        let mut seen = HashSet::new();
        for step in &self.steps {
            let key = (step.system.clone(), step.step.name.clone());
            if !seen.insert(key) {
                continue;
            }
            let enabled = self
                .step_enabled_by_key(state, &step.system, &step.step.name)
                // abide-audit: allow-silent-fallback -- missing optional predicate metadata intentionally uses this boolean default
                .unwrap_or(false);
            if !enabled {
                diagnostics.push(DeadlockEventDiag {
                    system: step.system.clone(),
                    event: step.step.name.clone(),
                    reason: "not enabled in explicit-state fragment".to_owned(),
                });
            }
        }
        diagnostics
    }

    fn step_enabled_by_binding(
        &self,
        state: &ExplicitState,
        system: &str,
        command: &str,
        binding: &HashMap<String, ExplicitValue>,
    ) -> Result<bool, String> {
        if !self.system_is_scheduled(system) {
            return Ok(false);
        }
        for step in &self.steps {
            if step.system != system || step.step.name != command {
                continue;
            }
            if !self
                .execute_step_with_bindings(state, step, binding)?
                .is_empty()
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn fair_param_tuples(
        &self,
        system: &str,
        command: &str,
    ) -> Result<Option<Vec<HashMap<String, ExplicitValue>>>, String> {
        if !self
            .per_tuple_fair
            .iter()
            .any(|(fair_system, fair_command)| fair_system == system && fair_command == command)
        {
            return Ok(None);
        }
        let Some(step) = self
            .steps
            .iter()
            .find(|step| step.system == system && step.step.name == command)
        else {
            return Ok(None);
        };
        if step.step.params.is_empty() {
            return Ok(None);
        }
        Ok(Some(enumerate_fair_param_bindings(
            &step.step.params,
            &self.entity_specs,
        )?))
    }

    fn edge_fired_tuple(
        &self,
        edge: &ExplicitEdge,
        system: &str,
        command: &str,
        tuple: &HashMap<String, ExplicitValue>,
    ) -> bool {
        let ExplicitEdge::Step {
            system: edge_system,
            step_name,
            params,
            ..
        } = edge
        else {
            return false;
        };
        if edge_system != system || step_name != command || params.len() != tuple.len() {
            return false;
        }
        params
            .iter()
            .all(|binding| tuple.get(&binding.name) == Some(&binding.value))
    }

    fn edge_choice_tuple(
        &self,
        edge: &ExplicitEdge,
        system: &str,
        command: &str,
    ) -> Option<Vec<ExplicitChoiceBinding>> {
        let ExplicitEdge::Step {
            system: edge_system,
            step_name,
            choices,
            ..
        } = edge
        else {
            return None;
        };
        if edge_system != system || step_name != command {
            return None;
        }
        let tuple: Vec<_> = choices
            .iter()
            // abide-audit: allow-silent-fallback -- iterator intentionally projects supported variants and drops nonmatching shapes
            .filter_map(|choice| match choice {
                op::Choice::Choose { binder, selected } => Some(ExplicitChoiceBinding {
                    binder: binder.clone(),
                    selected: selected.clone(),
                }),
                op::Choice::ForAll { .. } | op::Choice::Create { .. } => None,
            })
            .collect();
        (!tuple.is_empty()).then_some(tuple)
    }

    fn fair_choice_tuples_in_cycle(
        &self,
        adjacency: &[Vec<(usize, ExplicitEdge)>],
        cycle_nodes: &[usize],
        system: &str,
        command: &str,
    ) -> HashSet<Vec<ExplicitChoiceBinding>> {
        cycle_nodes
            .iter()
            .flat_map(|node_index| adjacency[*node_index].iter())
            // abide-audit: allow-silent-fallback -- iterator intentionally projects supported variants and drops nonmatching shapes
            .filter_map(|(_, edge)| self.edge_choice_tuple(edge, system, command))
            .collect()
    }

    fn edge_fired_choice_tuple(
        &self,
        edge: &ExplicitEdge,
        system: &str,
        command: &str,
        tuple: &[ExplicitChoiceBinding],
    ) -> bool {
        self.edge_choice_tuple(edge, system, command)
            .is_some_and(|edge_tuple| edge_tuple == tuple)
    }

    fn build_behavior(
        &self,
        trace_states: &[ExplicitState],
        trace_edges: &[ExplicitEdge],
    ) -> Result<op::Behavior, String> {
        let mut behavior = op::Behavior::builder();
        for state in trace_states {
            behavior = behavior.state(self.witness_state(state));
        }

        for (index, edge) in trace_edges.iter().enumerate() {
            let mut transition = op::Transition::builder();
            match edge {
                ExplicitEdge::Step {
                    system,
                    step_name,
                    params,
                    choices,
                    observations,
                } => {
                    let mut atomic_step = op::AtomicStep::builder(
                        AtomicStepId::new(format!("{system}::{step_name}#{index}"))
                            .map_err(|err| err.to_string())?,
                        system.clone(),
                        step_name.clone(),
                    )
                    .step_name(step_name.clone());
                    for binding in params {
                        atomic_step = atomic_step.param(
                            Binding::new(binding.name.clone(), witness_value(&binding.value))
                                .map_err(|err| err.to_string())?,
                        );
                    }
                    for choice in choices {
                        atomic_step = atomic_step.choice(choice.clone());
                    }
                    transition =
                        transition.atomic_step(atomic_step.build().map_err(|err| err.to_string())?);
                    for observation in observations {
                        transition = transition.observation(observation.clone());
                    }
                }
                ExplicitEdge::Stutter => {
                    transition = transition.observation(
                        op::TransitionObservation::new("stutter", op::WitnessValue::Bool(true))
                            .map_err(|err| err.to_string())?,
                    );
                }
            }
            behavior =
                behavior.transition(transition.build().map_err(|err| {
                    format!("explicit-state transition validation failed: {err}")
                })?);
        }

        behavior
            .build()
            .map_err(|err| format!("explicit-state behavior validation failed: {err}"))
    }

    fn build_prefix_trace(
        &self,
        nodes: &[ExplicitProductState],
        parents: &[Option<(usize, ExplicitEdge)>],
        mut leaf: usize,
    ) -> Result<(Vec<ExplicitState>, Vec<ExplicitEdge>), String> {
        let mut path = vec![leaf];
        while let Some((parent, _)) = &parents[leaf] {
            leaf = *parent;
            path.push(leaf);
        }
        path.reverse();

        let mut states = Vec::with_capacity(path.len());
        let mut edges = Vec::with_capacity(path.len().saturating_sub(1));
        for (pos, node_index) in path.iter().enumerate() {
            states.push(nodes[*node_index].state.clone());
            if pos > 0 {
                let edge = parents[*node_index]
                    .as_ref()
                    .ok_or_else(|| "missing explicit-state parent edge".to_owned())?
                    .1
                    .clone();
                edges.push(edge);
            }
        }
        Ok((states, edges))
    }

    fn build_liveness_trace(
        &self,
        nodes: &[ExplicitProductState],
        parents: &[Option<(usize, ExplicitEdge)>],
        cycle_nodes: &[usize],
        cycle_edges: &[ExplicitEdge],
    ) -> Result<(op::Behavior, usize), String> {
        let start = *cycle_nodes
            .first()
            .ok_or_else(|| "explicit-state liveness cycle is empty".to_owned())?;
        let (mut states, mut edges) = self.build_prefix_trace(nodes, parents, start)?;
        let loop_start = states
            .len()
            .checked_sub(1)
            .ok_or_else(|| "explicit-state liveness trace is missing its loop start".to_owned())?;

        if cycle_nodes.len() == 1 {
            states.push(nodes[start].state.clone());
            edges.push(
                cycle_edges
                    .first()
                    .cloned()
                    .ok_or_else(|| "explicit-state self-loop is missing its edge".to_owned())?,
            );
        } else {
            for node_index in cycle_nodes.iter().skip(1) {
                states.push(nodes[*node_index].state.clone());
            }
            for edge in cycle_edges.iter().take(cycle_nodes.len() - 1) {
                edges.push(edge.clone());
            }
        }

        let behavior = self.build_behavior(&states, &edges)?;
        Ok((behavior, loop_start))
    }

    fn evaluate_fair_cycle(
        &self,
        nodes: &[ExplicitProductState],
        adjacency: &[Vec<(usize, ExplicitEdge)>],
        cycle_nodes: &[usize],
        cycle_edges: &[ExplicitEdge],
    ) -> Result<Option<Vec<FairnessEventAnalysis>>, String> {
        self.evaluate_fair_cycle_kind(nodes, adjacency, cycle_nodes, cycle_edges, None)
    }

    fn evaluate_fair_cycle_kind(
        &self,
        nodes: &[ExplicitProductState],
        adjacency: &[Vec<(usize, ExplicitEdge)>],
        cycle_nodes: &[usize],
        cycle_edges: &[ExplicitEdge],
        kind: Option<FairnessKind>,
    ) -> Result<Option<Vec<FairnessEventAnalysis>>, String> {
        let mut analyses = Vec::new();

        for (system, command) in self
            .weak_fair
            .iter()
            .filter(|_| !matches!(kind, Some(FairnessKind::Strong)))
        {
            if let Some(tuples) = self.fair_param_tuples(system, command)? {
                for tuple in &tuples {
                    let mut enabled_everywhere = true;
                    for node_index in cycle_nodes {
                        let enabled = self.step_enabled_by_binding(
                            &nodes[*node_index].state,
                            system,
                            command,
                            tuple,
                        )?;
                        enabled_everywhere &= enabled;
                    }
                    let fired = cycle_edges
                        .iter()
                        .any(|edge| self.edge_fired_tuple(edge, system, command, tuple));
                    let fairness_premise_met = enabled_everywhere;
                    if !fired && fairness_premise_met {
                        return Ok(None);
                    }
                    analyses.push(FairnessEventAnalysis {
                        system: system.clone(),
                        event: format!("{command}{}", render_tuple_suffix(tuple)),
                        kind: FairnessKind::Weak,
                        status: if fired {
                            FairnessStatus::EnabledAndFired
                        } else {
                            FairnessStatus::NeverEnabled
                        },
                    });
                }
                continue;
            }

            let choice_tuples =
                self.fair_choice_tuples_in_cycle(adjacency, cycle_nodes, system, command);
            if !choice_tuples.is_empty() {
                for tuple in &choice_tuples {
                    let mut enabled_somewhere = false;
                    let mut enabled_everywhere = true;
                    for node_index in cycle_nodes {
                        let enabled = adjacency[*node_index].iter().any(|(_, edge)| {
                            self.edge_fired_choice_tuple(edge, system, command, tuple)
                        });
                        enabled_somewhere |= enabled;
                        enabled_everywhere &= enabled;
                    }
                    let fired = cycle_edges
                        .iter()
                        .any(|edge| self.edge_fired_choice_tuple(edge, system, command, tuple));
                    let fairness_premise_met = enabled_everywhere;
                    if !fired && fairness_premise_met {
                        return Ok(None);
                    }
                    analyses.push(FairnessEventAnalysis {
                        system: system.clone(),
                        event: format!("{command}{}", render_choice_suffix(tuple)),
                        kind: FairnessKind::Weak,
                        status: if fired {
                            FairnessStatus::EnabledAndFired
                        } else if enabled_somewhere {
                            FairnessStatus::EnabledButStarved
                        } else {
                            FairnessStatus::NeverEnabled
                        },
                    });
                }
                continue;
            }

            let mut enabled_somewhere = false;
            let mut enabled_everywhere = true;
            for node_index in cycle_nodes {
                let enabled =
                    self.step_enabled_by_key(&nodes[*node_index].state, system, command)?;
                enabled_somewhere |= enabled;
                enabled_everywhere &= enabled;
            }
            let fired = cycle_edges.iter().any(|edge| {
                matches!(
                    edge,
                    ExplicitEdge::Step {
                        system: edge_system,
                        step_name,
                        ..
                    } if edge_system == system && step_name == command
                )
            });
            let fairness_premise_met = enabled_everywhere;
            if !fired && fairness_premise_met {
                return Ok(None);
            }
            analyses.push(FairnessEventAnalysis {
                system: system.clone(),
                event: command.clone(),
                kind: FairnessKind::Weak,
                status: if fired {
                    FairnessStatus::EnabledAndFired
                } else if enabled_somewhere {
                    FairnessStatus::EnabledButStarved
                } else {
                    FairnessStatus::NeverEnabled
                },
            });
        }

        for (system, command) in self
            .strong_fair
            .iter()
            .filter(|_| !matches!(kind, Some(FairnessKind::Weak)))
        {
            if let Some(tuples) = self.fair_param_tuples(system, command)? {
                for tuple in &tuples {
                    let mut enabled_somewhere = false;
                    for node_index in cycle_nodes {
                        enabled_somewhere |= self.step_enabled_by_binding(
                            &nodes[*node_index].state,
                            system,
                            command,
                            tuple,
                        )?;
                    }
                    let fired = cycle_edges
                        .iter()
                        .any(|edge| self.edge_fired_tuple(edge, system, command, tuple));
                    let fairness_premise_met = enabled_somewhere;
                    if !fired && fairness_premise_met {
                        return Ok(None);
                    }
                    analyses.push(FairnessEventAnalysis {
                        system: system.clone(),
                        event: format!("{command}{}", render_tuple_suffix(tuple)),
                        kind: FairnessKind::Strong,
                        status: if fired {
                            FairnessStatus::EnabledAndFired
                        } else {
                            FairnessStatus::NeverEnabled
                        },
                    });
                }
                continue;
            }

            let choice_tuples =
                self.fair_choice_tuples_in_cycle(adjacency, cycle_nodes, system, command);
            if !choice_tuples.is_empty() {
                for tuple in &choice_tuples {
                    let mut enabled_somewhere = false;
                    for node_index in cycle_nodes {
                        enabled_somewhere |= adjacency[*node_index].iter().any(|(_, edge)| {
                            self.edge_fired_choice_tuple(edge, system, command, tuple)
                        });
                    }
                    let fired = cycle_edges
                        .iter()
                        .any(|edge| self.edge_fired_choice_tuple(edge, system, command, tuple));
                    let fairness_premise_met = enabled_somewhere;
                    if !fired && fairness_premise_met {
                        return Ok(None);
                    }
                    analyses.push(FairnessEventAnalysis {
                        system: system.clone(),
                        event: format!("{command}{}", render_choice_suffix(tuple)),
                        kind: FairnessKind::Strong,
                        status: if fired {
                            FairnessStatus::EnabledAndFired
                        } else if enabled_somewhere {
                            FairnessStatus::EnabledButStarved
                        } else {
                            FairnessStatus::NeverEnabled
                        },
                    });
                }
                continue;
            }

            let mut enabled_somewhere = false;
            for node_index in cycle_nodes {
                enabled_somewhere |=
                    self.step_enabled_by_key(&nodes[*node_index].state, system, command)?;
            }
            let fired = cycle_edges.iter().any(|edge| {
                matches!(
                    edge,
                    ExplicitEdge::Step {
                        system: edge_system,
                        step_name,
                        ..
                    } if edge_system == system && step_name == command
                )
            });
            let fairness_premise_met = enabled_somewhere;
            if !fired && fairness_premise_met {
                return Ok(None);
            }
            analyses.push(FairnessEventAnalysis {
                system: system.clone(),
                event: command.clone(),
                kind: FairnessKind::Strong,
                status: if fired {
                    FairnessStatus::EnabledAndFired
                } else if enabled_somewhere {
                    FairnessStatus::EnabledButStarved
                } else {
                    FairnessStatus::NeverEnabled
                },
            });
        }

        Ok(Some(analyses))
    }

    fn find_liveness_violation(
        &self,
        nodes: &[ExplicitProductState],
        adjacency: &[Vec<(usize, ExplicitEdge)>],
        parents: &[Option<(usize, ExplicitEdge)>],
        verify_block: &IRVerify,
        assumptions: Vec<super::TrustedAssumption>,
    ) -> Result<Option<VerificationResult>, String> {
        if !self.has_liveness() {
            return Ok(None);
        }

        for monitor_index in 0..self.liveness_monitors.len() {
            let pending_nodes: HashSet<usize> = nodes
                .iter()
                .enumerate()
                // abide-audit: allow-silent-fallback -- iterator intentionally projects supported variants and drops nonmatching shapes
                .filter_map(|(index, node)| {
                    (node.monitors[monitor_index] == MonitorStatus::Pending).then_some(index)
                })
                .collect();
            if pending_nodes.is_empty() {
                continue;
            }

            // G F response is violated by a cycle that stays pending. F G
            // response is violated by a cycle visiting pending infinitely often,
            // even if it also visits response states. Keep those criteria distinct.
            let allowed = if self.liveness_monitors[monitor_index].persistence {
                (0..nodes.len()).collect()
            } else {
                pending_nodes.clone()
            };
            for scc in strongly_connected_components(adjacency, &allowed) {
                let has_cycle = scc.len() > 1
                    || scc.iter().any(|node| {
                        adjacency[*node]
                            .iter()
                            .any(|(next, _)| *next == *node && allowed.contains(next))
                    });
                if !has_cycle {
                    continue;
                }

                if let Some((cycle_nodes, cycle_edges, fairness_analysis)) =
                    self.find_fair_cycle_in_scc(nodes, adjacency, &scc, &pending_nodes)?
                {
                    let (behavior, loop_start) =
                        self.build_liveness_trace(nodes, parents, &cycle_nodes, &cycle_edges)?;
                    let evidence = operational_evidence_from_behavior(
                        behavior,
                        WitnessKind::Liveness { loop_start },
                    )
                    .ok();
                    return Ok(Some(VerificationResult::LivenessViolation {
                        name: verify_block.name.clone(),
                        evidence,
                        evidence_extraction_error: None,
                        loop_start,
                        fairness_analysis,
                        pending_invocation: None,
                        assumptions,
                        span: verify_block.span,
                        file: verify_block.file.clone(),
                    }));
                }
            }
        }

        Ok(None)
    }

    fn find_fair_cycle_in_scc(
        &self,
        nodes: &[ExplicitProductState],
        adjacency: &[Vec<(usize, ExplicitEdge)>],
        scc: &HashSet<usize>,
        required: &HashSet<usize>,
    ) -> Result<Option<(Vec<usize>, Vec<ExplicitEdge>, Vec<FairnessEventAnalysis>)>, String> {
        let mut candidates = vec![scc.clone()];
        while let Some(candidate) = candidates.pop() {
            let Some(start) = candidate.intersection(required).copied().min() else {
                continue;
            };
            let mut vertices: Vec<_> = candidate.iter().copied().collect();
            vertices.sort_unstable();
            let internal_edges: Vec<_> = vertices
                .iter()
                .flat_map(|from| {
                    adjacency[*from]
                        .iter()
                        .filter(|(to, _)| candidate.contains(to))
                        .map(|(_, edge)| edge.clone())
                })
                .collect();
            if internal_edges.is_empty() {
                continue;
            }

            // A strongly connected component has a closed walk covering every
            // internal edge. Unlike a simple cycle, that walk can satisfy several
            // fairness obligations whose cycles share a vertex.
            if self
                .evaluate_fair_cycle(nodes, adjacency, &vertices, &internal_edges)?
                .is_some()
            {
                let (walk_nodes, walk_edges) =
                    closed_walk_covering_scc(adjacency, &candidate, start)?;
                let analysis = self
                    .evaluate_fair_cycle(nodes, adjacency, &walk_nodes, &walk_edges)?
                    .ok_or_else(|| {
                        "constructed closed walk does not satisfy its SCC fairness obligations"
                            .to_owned()
                    })?;
                return Ok(Some((walk_nodes, walk_edges, analysis)));
            }

            // If an unfired weak-fair command is enabled everywhere in this
            // component, no subcycle can be fair. For strong fairness, every
            // node enabling an unfired command must be absent from a fair
            // subcycle. Remove exactly those nodes and recompute SCCs; removing
            // nodes may remove firing edges and expose another obligation.
            if self
                .evaluate_fair_cycle_kind(
                    nodes,
                    adjacency,
                    &vertices,
                    &internal_edges,
                    Some(FairnessKind::Weak),
                )?
                .is_none()
            {
                continue;
            }
            let mut eligible = HashSet::new();
            for node in &vertices {
                if self
                    .evaluate_fair_cycle_kind(
                        nodes,
                        adjacency,
                        &[*node],
                        &internal_edges,
                        Some(FairnessKind::Strong),
                    )?
                    .is_some()
                {
                    eligible.insert(*node);
                }
            }
            if eligible.len() == candidate.len() {
                return Err("fair SCC rejection made no progress".to_owned());
            }
            candidates.extend(strongly_connected_components(adjacency, &eligible));
        }
        Ok(None)
    }

    fn witness_state(&self, state: &ExplicitState) -> op::State {
        let mut builder = op::State::builder();
        for (index, field) in self.system_fields.iter().enumerate() {
            builder = builder.system_field(
                field.system.clone(),
                field.field.clone(),
                witness_value(&state.system_values[index]),
            );
        }
        for (entity_index, entity_spec) in self.entity_specs.iter().enumerate() {
            for (slot, slot_state) in state.entity_slots[entity_index].iter().enumerate() {
                let mut entity_builder = op::EntityState::builder(slot_state.active);
                for (field_index, field) in entity_spec.fields.iter().enumerate() {
                    entity_builder = entity_builder.field(
                        field.name.clone(),
                        witness_value(&slot_state.values[field_index]),
                    );
                }
                builder = builder.entity_slot(
                    op::EntitySlotRef::new(entity_spec.name.clone(), slot),
                    entity_builder.build(),
                );
            }
        }
        builder.build()
    }

    fn step_by_key(&self, system: &str, command: &str) -> Option<&ExplicitStepRef<'a>> {
        self.step_indices
            .get(&(system.to_owned(), command.to_owned()))
            .and_then(|index| self.steps.get(*index))
    }

    fn steps_by_key(&self, system: &str, command: &str) -> Vec<&ExplicitStepRef<'a>> {
        self.steps
            .iter()
            .filter(|step| step.system == system && step.step.name == command)
            .collect()
    }
}

/// Runs the explicit-state model checker over `verify_block`'s system
/// scope, returning the fully enumerated [`ExplicitStateSpace`].
///
/// Returns `Ok(None)` when the verify block does not have a finite
/// transition fragment the explicit backend can handle (the caller
/// then falls back to a symbolic backend). Returns `Err(reason)` on
/// internal failure.
pub fn explore_verify_state_space(
    ir: &IRProgram,
    verify_block: &IRVerify,
    config: &super::VerifyConfig,
) -> Result<Option<ExplicitStateSpace>, String> {
    let vctx = VerifyContext::try_from_ir(ir)?;
    let defs = defenv::DefEnv::from_ir(ir);
    let obligation =
        match transition::TransitionVerifyObligation::for_verify(ir, &vctx, verify_block, &defs) {
            Some(obligation) => obligation,
            None => return Ok(None),
        };
    let (model, initial_states) = match ExplicitModel::from_obligation(&obligation, &vctx)? {
        Some(pair) => pair,
        None => return Ok(None),
    };

    let deadline = super::verification_deadline(config);
    let depth_bound = verify_block.depth;
    let mut nodes = initial_states;
    let mut depths = vec![0usize; nodes.len()];
    let mut seen: HashMap<ExplicitState, usize> = nodes
        .iter()
        .cloned()
        .enumerate()
        .map(|(index, state)| (state, index))
        .collect();
    let mut queue = (0..nodes.len()).collect::<VecDeque<_>>();
    let mut transitions = Vec::new();

    while let Some(index) = queue.pop_front() {
        if deadline.is_some_and(|deadline| Instant::now() >= deadline) {
            return Err(super::verification_timeout_hint(config));
        }

        if depth_bound.is_some_and(|bound| depths[index] >= bound) {
            continue;
        }

        let state = nodes[index].clone();
        let step_successors = model.step_successors(&state)?;
        let all_successors = if model.stutter {
            let mut out = step_successors;
            out.push((state.clone(), ExplicitEdge::Stutter));
            out
        } else {
            step_successors
        };

        for (next_state, edge) in all_successors {
            let next_index = if let Some(existing) = seen.get(&next_state).copied() {
                existing
            } else {
                let next_index = nodes.len();
                seen.insert(next_state.clone(), next_index);
                nodes.push(next_state);
                depths.push(depths[index] + 1);
                queue.push_back(next_index);
                next_index
            };
            transitions.push(ExplicitStateSpaceTransition {
                from: index,
                to: next_index,
                label: render_explicit_edge_label(&edge),
            });
        }
    }

    Ok(Some(ExplicitStateSpace {
        systems: model.roots.clone(),
        stutter: model.stutter,
        depth_bound,
        store_bounds: verify_block
            .stores
            .iter()
            .map(|store| ExplicitStateSpaceStoreBound {
                name: store.name.clone(),
                entity_type: store.entity_type.clone(),
                // abide-audit: allow-silent-fallback -- bounded count or slot conversion intentionally collapses invalid capacity to zero
                slots: usize::try_from(store.hi.max(0)).unwrap_or(0),
            })
            .collect(),
        states: nodes
            .iter()
            .map(|state| model.witness_state(state))
            .collect(),
        initial_state: 0,
        transitions,
    }))
}

pub(super) fn complete_counterexample_choices(
    ir: &IRProgram,
    verify_block: &IRVerify,
    witness: op::OperationalWitness,
) -> op::OperationalWitness {
    // The symbolic encoder records state snapshots and command parameters but
    // not slot selections. Recover an operational execution with those exact
    // snapshots before publishing the witness. This is generation, not replay:
    // the public replay entry point still requires supplied choose bindings.
    let mut transitions = Vec::new();
    let report = visit_counterexample_witness(ir, verify_block, &witness, |edge, transition| {
        let Some(completed) = complete_transition_choices(edge, transition) else {
            return false;
        };
        transitions.push(completed);
        true
    });
    if !report.checked {
        // Preserve unsupported or inconsistent evidence for the strict replay
        // report; never publish a partially reconstructed execution.
        return witness;
    }
    let behavior = op::Behavior::from_parts(witness.behavior().states().to_vec(), transitions)
        .expect("choice completion preserves validated behavior topology");
    op::OperationalWitness::counterexample(behavior)
        .expect("choice completion preserves the counterexample envelope")
}

fn complete_transition_choices(
    edge: &ExplicitEdge,
    transition: &op::Transition,
) -> Option<op::Transition> {
    if edge_matches_transition(edge, transition) {
        return Some(transition.clone());
    }
    let [atomic] = transition.atomic_steps() else {
        return None;
    };
    // Existing bindings are evidence to validate, never annotations to replace.
    if !atomic.choices().is_empty() {
        return None;
    }
    let ExplicitEdge::Step { choices, .. } = edge else {
        return None;
    };
    let mut completed =
        op::AtomicStep::builder(atomic.id().clone(), atomic.system(), atomic.command());
    if let Some(name) = atomic.step_name() {
        completed = completed.step_name(name);
    }
    for param in atomic.params() {
        completed = completed.param(param.clone());
    }
    for choice in choices {
        completed = completed.choice(choice.clone());
    }
    if let Some(result) = atomic.result() {
        completed = completed.result(result.clone());
    }
    let mut rebuilt = op::Transition::builder()
        .atomic_step(completed.build().expect("preserved valid atomic step"));
    for relation in transition.relations() {
        rebuilt = rebuilt.relation(relation.clone());
    }
    for observation in transition.observations() {
        rebuilt = rebuilt.observation(observation.clone());
    }
    let rebuilt = rebuilt.build().expect("preserved valid transition");
    // Check command identity and parameters as well as the recovered choices.
    edge_matches_transition(edge, &rebuilt).then_some(rebuilt)
}

pub(super) fn replay_counterexample_witness(
    ir: &IRProgram,
    verify_block: &IRVerify,
    witness: &op::OperationalWitness,
) -> CounterexampleReplayReport {
    visit_counterexample_witness(ir, verify_block, witness, edge_matches_transition)
}

fn visit_counterexample_witness(
    ir: &IRProgram,
    verify_block: &IRVerify,
    witness: &op::OperationalWitness,
    mut accept_transition: impl FnMut(&ExplicitEdge, &op::Transition) -> bool,
) -> CounterexampleReplayReport {
    let behavior = match witness {
        op::OperationalWitness::Counterexample { behavior } => behavior,
        _ => {
            return CounterexampleReplayReport::failed(
                0,
                "explicit-state",
                "only counterexample operational witnesses can be replayed here",
            );
        }
    };
    let steps = behavior.transitions().len();
    let vctx = match VerifyContext::try_from_ir(ir) {
        Ok(vctx) => vctx,
        Err(reason) => return CounterexampleReplayReport::failed(steps, "explicit-state", &reason),
    };
    let defs = defenv::DefEnv::from_ir(ir);
    let Some(obligation) =
        transition::TransitionVerifyObligation::for_verify(ir, &vctx, verify_block, &defs)
    else {
        return CounterexampleReplayReport::failed(
            steps,
            "explicit-state",
            "verify block does not lower to a transition obligation",
        );
    };
    // Replay checks one concrete trace. Compile its named operations and all
    // callees, retaining the entire original store layout, initial constraints,
    // scheduling restrictions, state snapshots and property.
    let operations = ir.reachable_operations(behavior.transitions().iter().flat_map(|t| {
        t.atomic_steps()
            .iter()
            .map(|step| (step.system().to_owned(), step.command().to_owned()))
    }));
    let (mut model, initial_states) = match ExplicitModel::build_with_extern_calls(
        &obligation,
        &vctx,
        true,
        behavior.states().first(),
        Some(&operations),
    ) {
        Ok(Some(pair)) => pair,
        Ok(None) => {
            return CounterexampleReplayReport::failed(
                steps,
                "explicit-state",
                "counterexample replay is not supported for this fragment",
            );
        }
        Err(err) => {
            return CounterexampleReplayReport::failed(
                steps,
                "explicit-state",
                format!("counterexample replay setup failed: {err}"),
            );
        }
    };

    let Some(first_witness_state) = behavior.states().first() else {
        return CounterexampleReplayReport::failed(0, "explicit-state", "witness has no states");
    };
    let Some(mut current_state) = initial_states
        .into_iter()
        .find(|state| witness_states_match(&model.witness_state(state), first_witness_state))
    else {
        return CounterexampleReplayReport::failed(
            steps,
            "explicit-state",
            "initial witness state is not an allowed initial state",
        );
    };

    let (edge_properties, state_properties): (Vec<_>, Vec<_>) = model
        .safety_properties
        .into_iter()
        .partition(IRExpr::contains_prime);
    model.safety_properties = state_properties;
    let mut armed = vec![false; model.persistent_responses.len()];
    let mut property_violated = match model.property_holds(&current_state, &mut armed) {
        Ok(holds) => !holds,
        Err(err) => {
            return CounterexampleReplayReport::failed(
                steps,
                "explicit-state",
                format!("could not evaluate property in initial witness state: {err}"),
            )
        }
    };
    for (index, transition) in behavior.transitions().iter().enumerate() {
        let Some(expected_next) = behavior.state(index + 1) else {
            return CounterexampleReplayReport::failed(
                steps,
                "explicit-state",
                format!("missing witness state after transition {index}"),
            );
        };

        let successors = match model.witness_successors(&current_state, transition) {
            Ok(successors) => successors,
            Err(err) => {
                return CounterexampleReplayReport::failed(
                    steps,
                    "explicit-state",
                    format!("could not execute witness transition {index}: {err}"),
                );
            }
        };
        let Some((next_state, _edge)) = successors.into_iter().find(|(next, edge)| {
            witness_states_match(&model.witness_state(next), expected_next)
                && accept_transition(edge, transition)
        }) else {
            return CounterexampleReplayReport::failed(
                steps,
                "explicit-state",
                format!("no matching operational successor for witness transition {index}"),
            );
        };
        for expr in &edge_properties {
            let ctx = ExplicitEvalCtx {
                state: &current_state,
                successor: Some(&next_state),
                current_system: None,
                system_fields: &model.system_field_indices,
                entity_specs: &model.entity_specs,
                store_ranges: &model.store_ranges,
                value_locals: &HashMap::new(),
                slot_locals: &model.initial_slot_locals,
            };
            match eval_bool_with_store_ranges(ctx, expr) {
                Ok(holds) => property_violated |= !holds,
                Err(err) => {
                    return CounterexampleReplayReport::failed(
                        steps,
                        "explicit-state",
                        format!("could not evaluate witness transition {index}: {err}"),
                    )
                }
            }
        }
        current_state = next_state;
        match model.property_holds(&current_state, &mut armed) {
            Ok(holds) => property_violated |= !holds,
            Err(err) => {
                return CounterexampleReplayReport::failed(
                    steps,
                    "explicit-state",
                    format!("could not evaluate property after witness transition {index}: {err}"),
                )
            }
        }
    }

    CounterexampleReplayReport::checked(steps, property_violated, "explicit-state")
}

fn witness_states_match(expected: &op::State, actual: &op::State) -> bool {
    // Inactive slots do not denote existing entities. Their stored placeholders
    // may differ between the symbolic model and explicit evaluator. Preserve
    // schema/identity/membership checks, and compare all observable values.
    expected.system_fields().len() == actual.system_fields().len()
        && expected.system_fields().iter().all(|(system, fields)| {
            actual
                .system_fields()
                .get(system)
                .is_some_and(|actual| witness_fields_match(fields, actual))
        })
        && expected.entity_slots().len() == actual.entity_slots().len()
        && expected
            .entity_slots()
            .iter()
            .zip(actual.entity_slots())
            .all(
                |((expected_ref, expected_slot), (actual_ref, actual_slot))| {
                    expected_ref == actual_ref
                        && expected_slot.active() == actual_slot.active()
                        && expected_slot
                            .fields()
                            .keys()
                            .eq(actual_slot.fields().keys())
                        && (!expected_slot.active()
                            || witness_fields_match(expected_slot.fields(), actual_slot.fields()))
                },
            )
}

fn witness_fields_match(
    expected: &BTreeMap<String, op::WitnessValue>,
    actual: &BTreeMap<String, op::WitnessValue>,
) -> bool {
    expected.len() == actual.len()
        && expected.iter().all(|(name, value)| {
            actual
                .get(name)
                .is_some_and(|actual| witness_values_match(value, actual))
        })
}

fn witness_values_match(expected: &op::WitnessValue, actual: &op::WitnessValue) -> bool {
    match (expected, actual) {
        (op::WitnessValue::Float(_), op::WitnessValue::Float(_))
        | (op::WitnessValue::Map(_), op::WitnessValue::Map(_))
        | (op::WitnessValue::Set(_), op::WitnessValue::Set(_)) => {
            witness_to_explicit_value(expected)
                .is_some_and(|v| witness_to_explicit_value(actual) == Some(v))
        }

        (op::WitnessValue::Real(left), op::WitnessValue::Real(right)) => {
            match (parse_replay_real(left), parse_replay_real(right)) {
                (Ok(left), Ok(right)) => left == right,
                _ => false,
            }
        }
        (op::WitnessValue::Seq(left), op::WitnessValue::Seq(right))
        | (op::WitnessValue::Tuple(left), op::WitnessValue::Tuple(right)) => {
            left.len() == right.len()
                && left
                    .iter()
                    .zip(right)
                    .all(|(l, r)| witness_values_match(l, r))
        }
        (op::WitnessValue::Record(left), op::WitnessValue::Record(right)) => {
            witness_fields_match(left, right)
        }
        (
            op::WitnessValue::EnumVariant {
                enum_name: ln,
                variant: lv,
                fields: lf,
            },
            op::WitnessValue::EnumVariant {
                enum_name: rn,
                variant: rv,
                fields: rf,
            },
        ) => ln == rn && lv == rv && witness_fields_match(lf, rf),
        _ => expected == actual,
    }
}

fn edge_matches_transition(edge: &ExplicitEdge, transition: &op::Transition) -> bool {
    match edge {
        ExplicitEdge::Stutter => {
            transition.atomic_steps().is_empty()
                && call_observations_match(&[], transition.observations())
                && transition
                    .observations()
                    .iter()
                    .any(|observation| observation.name() == "stutter")
        }
        ExplicitEdge::Step {
            system,
            step_name,
            params,
            choices,
            observations,
        } => {
            let [atomic] = transition.atomic_steps() else {
                return false;
            };
            atomic.system() == system
                && atomic.command() == step_name
                && params_match(params, atomic.params())
                && replay_choices_match(choices, atomic.choices())
                && call_observations_match(observations, transition.observations())
        }
    }
}

fn call_observations_match(
    expected: &[op::TransitionObservation],
    actual: &[op::TransitionObservation],
) -> bool {
    // Symbolic extraction orders calls by declaration; execution orders them by
    // invocation. Compare multisets so missing, changed and duplicate calls fail.
    let mut remaining: Vec<_> = actual.iter().filter(|item| item.name() == "saw").collect();
    for observation in expected {
        let Some(index) = remaining.iter().position(|item| *item == observation) else {
            return false;
        };
        remaining.swap_remove(index);
    }
    remaining.is_empty()
}

fn replay_choices_match(expected: &[op::Choice], actual: &[op::Choice]) -> bool {
    // Symbolic witnesses can omit allocation annotations. Replay separately
    // checks the complete successor, including which slots become active and
    // their initialized fields. Supplied allocation annotations must still
    // match exactly; choose/forall bindings are never optional.
    expected == actual
        || (!actual
            .iter()
            .any(|choice| matches!(choice, op::Choice::Create { .. }))
            && expected
                .iter()
                .filter(|choice| !matches!(choice, op::Choice::Create { .. }))
                .eq(actual.iter()))
}

fn params_match(expected: &[ExplicitParamBinding], actual: &[op::Binding]) -> bool {
    expected.len() == actual.len()
        && expected.iter().all(|expected| {
            actual.iter().any(|actual| {
                actual.name() == expected.name
                    && witness_to_explicit_value(actual.value())
                        .is_some_and(|actual| actual == expected.value)
            })
        })
}

fn witness_to_explicit_value(value: &op::WitnessValue) -> Option<ExplicitValue> {
    match value {
        op::WitnessValue::Set(values) => values
            .iter()
            .map(|v| witness_to_explicit_value(v)?.concrete_member().ok())
            .collect::<Option<_>>()
            .map(ExplicitValue::Set),
        op::WitnessValue::Map(entries) => {
            let mut map = BTreeMap::new();
            for (k, v) in entries {
                if map
                    .insert(
                        witness_to_explicit_value(k)?.concrete_member().ok()?,
                        witness_to_explicit_value(v)?.concrete_member().ok()?,
                    )
                    .is_some()
                {
                    return None;
                }
            }
            Some(ExplicitValue::Map(map))
        }
        op::WitnessValue::Record(fields) => fields
            .iter()
            .map(|(name, value)| Some((name.clone(), witness_to_explicit_value(value)?)))
            .collect::<Option<BTreeMap<_, _>>>()
            .map(ExplicitValue::Record),
        op::WitnessValue::Tuple(values) => values
            .iter()
            .map(witness_to_explicit_value)
            .collect::<Option<Vec<_>>>()
            .map(ExplicitValue::Tuple),
        op::WitnessValue::String(value) => Some(ExplicitValue::Str(value.clone())),
        op::WitnessValue::Seq(values) => values
            .iter()
            .map(witness_to_explicit_value)
            .collect::<Option<Vec<_>>>()
            .map(ExplicitValue::Seq),
        op::WitnessValue::Int(value) => Some(ExplicitValue::Int(*value)),
        op::WitnessValue::BigInt(value) => Some(ExplicitValue::BigInt(value.clone())),
        op::WitnessValue::Float(text) => ExplicitValue::parse_float(text),
        op::WitnessValue::Real(value) => parse_replay_real(value)
            .ok()
            .map(|value| ExplicitValue::Real(value.to_string())),
        op::WitnessValue::Bool(value) => Some(ExplicitValue::Bool(*value)),
        op::WitnessValue::Identity(value) => Some(ExplicitValue::Identity(value.clone())),
        op::WitnessValue::SlotRef(slot) => Some(ExplicitValue::SlotRef(slot.clone())),
        op::WitnessValue::EnumVariant {
            enum_name,
            variant,
            fields,
        } => {
            let fields = fields
                .iter()
                .map(|(name, value)| Some((name.clone(), witness_to_explicit_value(value)?)))
                .collect::<Option<Vec<_>>>()?;
            Some(ExplicitValue::Enum {
                enum_name: enum_name.clone(),
                variant: variant.clone(),
                fields,
            })
        }
        _ => None,
    }
}

pub(super) fn try_check_verify_block_explicit(
    ir: &IRProgram,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    verify_block: &IRVerify,
    config: &super::VerifyConfig,
    deadline: Option<Instant>,
) -> Option<VerificationResult> {
    // Only transfer exhaustive proofs. Replay and refutations retain every
    // field from the original model, even when a property does not read it.
    if !config.bounded_only {
        if let Some(projected) = super::unused_reference::project(ir, verify_block) {
            let ctx = VerifyContext::try_from_ir(&projected).ok()?;
            let result = try_check_verify_block_explicit(
                &projected,
                &ctx,
                &defenv::DefEnv::from_ir(&projected),
                verify_block,
                config,
                deadline,
            );
            if matches!(result, Some(VerificationResult::Proved { .. })) {
                return result;
            }
        }
    }
    let obligation =
        transition::TransitionVerifyObligation::for_verify(ir, vctx, verify_block, defs)?;
    let bounded_depth = obligation.system().bound();
    let limit_depth =
        config.bounded_only || (verify_block.depth.is_some() && !config.proof_search_enabled());
    let (model, initial_states) = match ExplicitModel::from_obligation(&obligation, vctx) {
        Ok(Some(model)) => model,
        Ok(None) => return None,
        Err(err) if err.contains("unsupported explicit-state finite enum payload expression") => {
            return Some(VerificationResult::Unprovable {
                assumptions: Vec::new(),
                name: verify_block.name.clone(),
                hint: err,
                span: verify_block.span,
                file: verify_block.file.clone(),
            });
        }
        Err(_) => return None,
    };
    let requested_temporal_depth =
        !model.persistent_responses.is_empty() && verify_block.depth.is_some();
    let limit_depth = limit_depth || requested_temporal_depth;
    let speculative_search = !limit_depth && model.has_potentially_unbounded_state();
    // A work budget, not a semantic bound: only a closed graph can prove the
    // obligation. Growing integer graphs are delegated to symbolic verification.
    const EXPLICIT_SEARCH_STATE_LIMIT: usize = 4096;

    let started = Instant::now();
    let assumptions =
        build_assumptions_for_system_scope(ir, &model.roots, &verify_block.assumption_set, &[]);

    let mut nodes = initial_states
        .into_iter()
        .map(|state| {
            let monitors = model.initial_monitors(&state);
            ExplicitProductState {
                state,
                monitors,
                armed: vec![false; model.persistent_responses.len()],
            }
        })
        .collect::<Vec<_>>();
    let mut parents: Vec<Option<(usize, ExplicitEdge)>> = vec![None; nodes.len()];
    let mut adjacency: Vec<Vec<(usize, ExplicitEdge)>> = vec![Vec::new(); nodes.len()];
    let mut depths: Vec<usize> = vec![0; nodes.len()];
    let mut seen: HashMap<ExplicitProductState, usize> = nodes
        .iter()
        .cloned()
        .enumerate()
        .map(|(index, state)| (state, index))
        .collect();
    let mut queue = (0..nodes.len()).collect::<VecDeque<_>>();
    let mut truncated = false;

    while let Some(index) = queue.pop_front() {
        if deadline.is_some_and(|deadline| Instant::now() >= deadline) {
            return Some(VerificationResult::Unprovable {
                assumptions: Vec::new(),
                name: verify_block.name.clone(),
                hint: verification_timeout_hint(config),
                span: verify_block.span,
                file: verify_block.file.clone(),
            });
        }

        let node = nodes[index].clone();
        // A finite graph of representative ranges is not an enumeration of
        // concrete states. Keep those obligations on the symbolic path.
        if speculative_search
            && node
                .state
                .system_values
                .iter()
                .chain(
                    node.state
                        .entity_slots
                        .iter()
                        .flatten()
                        .flat_map(|slot| &slot.values),
                )
                .any(ExplicitValue::has_abstract_integer)
        {
            return None;
        }
        let mut armed = node.armed.clone();
        let safe = match model.property_holds(&node.state, &mut armed) {
            Ok(value) => value,
            Err(_) => return None,
        };
        if !safe {
            let (trace_states, trace_edges) =
                model.build_prefix_trace(&nodes, &parents, index).ok()?;
            let evidence = model
                .build_behavior(&trace_states, &trace_edges)
                .ok()
                .and_then(|behavior| {
                    operational_evidence_from_behavior(behavior, WitnessKind::Counterexample).ok()
                });
            return Some(VerificationResult::Counterexample {
                name: verify_block.name.clone(),
                evidence,
                replay: Some(CounterexampleReplayReport::checked(
                    trace_edges.len(),
                    true,
                    "explicit-state",
                )),
                evidence_extraction_error: None,
                assumptions,
                span: verify_block.span,
                file: verify_block.file.clone(),
            });
        }
        let next_monitors = match model.advance_monitors(&node.monitors, &node.state) {
            Ok(next) => next,
            Err(MonitorError::OutsideDomain(helper)) => {
                let hint = match crate::ir::word_constructor_width(&helper) {
                    Some(width) => format!("input outside the range of bv<{width}> at a reached temporal response at depth {}", depths[index]),
                    None => format!("precondition of '{helper}' does not hold at a reached temporal response at depth {}", depths[index]),
                };
                return Some(VerificationResult::Unprovable {
                    assumptions,
                    name: verify_block.name.clone(),
                    hint,
                    span: verify_block.span,
                    file: verify_block.file.clone(),
                });
            }
            Err(MonitorError::Evaluation) => return None,
        };
        if limit_depth && depths[index] >= bounded_depth {
            // Check safety at the frontier, but do not require or explore a
            // successor beyond the requested transition horizon.
            truncated = true;
            continue;
        }

        let step_successors = match model.step_successors(&node.state) {
            Ok(successors) => successors,
            Err(error) if error.starts_with(crate::messages::OPERATION_POSTCONDITION_FAILED) => {
                return Some(VerificationResult::Unprovable {
                    assumptions: Vec::new(),
                    name: verify_block.name.clone(),
                    hint: format!(
                        "{error} on a transition from a reachable state at depth {}; \
                         the contract is violated and its transition is not discarded",
                        depths[index]
                    ),
                    span: verify_block.span,
                    file: verify_block.file.clone(),
                });
            }
            Err(_) => return None,
        };

        if step_successors.is_empty() && !model.stutter {
            let (trace_states, trace_edges) =
                model.build_prefix_trace(&nodes, &parents, index).ok()?;
            let evidence = model
                .build_behavior(&trace_states, &trace_edges)
                .ok()
                .and_then(|behavior| {
                    operational_evidence_from_behavior(behavior, WitnessKind::Deadlock).ok()
                });
            return Some(VerificationResult::Deadlock {
                name: verify_block.name.clone(),
                evidence,
                evidence_extraction_error: None,
                step: depths[index],
                reason: "no enabled step in the explicit-state fragment and stutter is opted out"
                    .to_owned(),
                event_diagnostics: model.deadlock_diagnostics(&node.state),
                assumptions,
                span: verify_block.span,
                file: verify_block.file.clone(),
            });
        }

        let all_successors = if model.stutter {
            let mut out = step_successors;
            out.push((node.state.clone(), ExplicitEdge::Stutter));
            out
        } else {
            step_successors
        };

        for (next_state, edge) in all_successors {
            let next_product = ExplicitProductState {
                armed: armed.clone(),
                state: next_state,
                monitors: next_monitors.clone(),
            };
            let next_index = if let Some(existing) = seen.get(&next_product).copied() {
                existing
            } else {
                if speculative_search && nodes.len() >= EXPLICIT_SEARCH_STATE_LIMIT {
                    return None;
                }
                let next_index = nodes.len();
                seen.insert(next_product.clone(), next_index);
                nodes.push(next_product);
                parents.push(Some((index, edge.clone())));
                adjacency.push(Vec::new());
                depths.push(depths[index] + 1);
                queue.push_back(next_index);
                next_index
            };
            adjacency[index].push((next_index, edge));
        }
    }

    match model.find_liveness_violation(
        &nodes,
        &adjacency,
        &parents,
        verify_block,
        assumptions.clone(),
    ) {
        Ok(Some(result)) => return Some(result),
        Ok(None) => {}
        Err(err) => {
            return Some(VerificationResult::Unprovable {
                assumptions: Vec::new(),
                name: verify_block.name.clone(),
                hint: format!("explicit-state liveness search failed: {err}"),
                span: verify_block.span,
                file: verify_block.file.clone(),
            });
        }
    }

    if config.bounded_only || truncated || requested_temporal_depth {
        return Some(VerificationResult::Checked {
            name: verify_block.name.clone(),
            depth: bounded_depth,
            method: Some("explicit-state bounded search".to_owned()),
            time_ms: started.elapsed().as_millis() as u64,
            assumptions,
            backend_diagnostics: vec![],
            span: verify_block.span,
            file: verify_block.file.clone(),
        });
    }

    Some(
        VerificationResult::Proved {
            name: verify_block.name.clone(),
            method: "explicit-state exhaustive search".to_owned(),
            time_ms: started.elapsed().as_millis() as u64,
            assumptions,
            span: verify_block.span,
            file: verify_block.file.clone(),
        }
        .with_finite_entity_scope(obligation.system().slots_per_entity()),
    )
}

#[derive(Clone, Copy)]
enum WitnessKind {
    Counterexample,
    Deadlock,
    Liveness { loop_start: usize },
}

fn operational_evidence_from_behavior(
    behavior: op::Behavior,
    kind: WitnessKind,
) -> Result<EvidenceEnvelope, String> {
    let witness = match kind {
        WitnessKind::Counterexample => op::OperationalWitness::counterexample(behavior),
        WitnessKind::Deadlock => op::OperationalWitness::deadlock(behavior),
        WitnessKind::Liveness { loop_start } => {
            op::OperationalWitness::liveness(behavior, loop_start)
        }
    }
    .map_err(|err| format!("explicit-state witness validation failed: {err}"))?;
    let witness = WitnessEnvelope::operational(witness)
        .map_err(|err| format!("explicit-state witness envelope validation failed: {err}"))?;
    EvidenceEnvelope::witness(witness)
        .map_err(|err| format!("explicit-state evidence validation failed: {err}"))
}

// Return a real edge-by-edge closed walk, with the final duplicate start
// omitted from `nodes` (the same representation used by lasso witnesses).
fn closed_walk_covering_scc(
    adjacency: &[Vec<(usize, ExplicitEdge)>],
    scc: &HashSet<usize>,
    start: usize,
) -> Result<(Vec<usize>, Vec<ExplicitEdge>), String> {
    let mut nodes = vec![start];
    let mut edges = Vec::new();
    let mut vertices: Vec<_> = scc.iter().copied().collect();
    vertices.sort_unstable();
    for from in vertices {
        for (to, edge) in &adjacency[from] {
            if scc.contains(to) {
                append_scc_path(adjacency, scc, from, &mut nodes, &mut edges)?;
                edges.push(edge.clone());
                nodes.push(*to);
            }
        }
    }
    append_scc_path(adjacency, scc, start, &mut nodes, &mut edges)?;
    if edges.is_empty() || nodes.pop() != Some(start) {
        return Err("SCC has no nonempty closed walk".to_owned());
    }
    Ok((nodes, edges))
}

fn append_scc_path(
    adjacency: &[Vec<(usize, ExplicitEdge)>],
    scc: &HashSet<usize>,
    target: usize,
    nodes: &mut Vec<usize>,
    edges: &mut Vec<ExplicitEdge>,
) -> Result<(), String> {
    let start = *nodes
        .last()
        .ok_or_else(|| "closed walk is empty".to_owned())?;
    let mut queue = VecDeque::from([start]);
    let mut seen = HashSet::from([start]);
    let mut parents = HashMap::new();
    while let Some(from) = queue.pop_front() {
        if from == target {
            let mut reversed = Vec::new();
            let mut at = target;
            while at != start {
                let (previous, edge): &(usize, ExplicitEdge) = parents
                    .get(&at)
                    .ok_or_else(|| "missing closed-walk path predecessor".to_owned())?;
                reversed.push((at, edge.clone()));
                at = *previous;
            }
            for (to, edge) in reversed.into_iter().rev() {
                nodes.push(to);
                edges.push(edge);
            }
            return Ok(());
        }
        for (to, edge) in &adjacency[from] {
            if scc.contains(to) && seen.insert(*to) {
                parents.insert(*to, (from, edge.clone()));
                queue.push_back(*to);
            }
        }
    }
    Err("SCC is missing a path needed by its closed walk".to_owned())
}

fn strongly_connected_components(
    adjacency: &[Vec<(usize, ExplicitEdge)>],
    subset: &HashSet<usize>,
) -> Vec<HashSet<usize>> {
    struct Tarjan<'a> {
        adjacency: &'a [Vec<(usize, ExplicitEdge)>],
        subset: &'a HashSet<usize>,
        index: usize,
        indices: HashMap<usize, usize>,
        lowlinks: HashMap<usize, usize>,
        stack: Vec<usize>,
        on_stack: HashSet<usize>,
        components: Vec<HashSet<usize>>,
    }

    impl<'a> Tarjan<'a> {
        fn visit(&mut self, node: usize) {
            self.indices.insert(node, self.index);
            self.lowlinks.insert(node, self.index);
            self.index += 1;
            self.stack.push(node);
            self.on_stack.insert(node);

            for (next, _) in &self.adjacency[node] {
                if !self.subset.contains(next) {
                    continue;
                }
                if !self.indices.contains_key(next) {
                    self.visit(*next);
                    let low = self.lowlinks[&node].min(self.lowlinks[next]);
                    self.lowlinks.insert(node, low);
                } else if self.on_stack.contains(next) {
                    let low = self.lowlinks[&node].min(self.indices[next]);
                    self.lowlinks.insert(node, low);
                }
            }

            if self.lowlinks[&node] == self.indices[&node] {
                let mut component = HashSet::new();
                while let Some(popped) = self.stack.pop() {
                    self.on_stack.remove(&popped);
                    component.insert(popped);
                    if popped == node {
                        break;
                    }
                }
                self.components.push(component);
            }
        }
    }

    let mut tarjan = Tarjan {
        adjacency,
        subset,
        index: 0,
        indices: HashMap::new(),
        lowlinks: HashMap::new(),
        stack: Vec::new(),
        on_stack: HashSet::new(),
        components: Vec::new(),
    };

    for node in subset {
        if !tarjan.indices.contains_key(node) {
            tarjan.visit(*node);
        }
    }

    tarjan.components
}

fn enumerate_initial_active_slot_options(
    store_ranges: &HashMap<String, super::scope::VerifyStoreRange>,
    entity_indices: &HashMap<String, usize>,
    required_active_slots: &HashSet<(usize, usize)>,
) -> Result<Vec<HashSet<(usize, usize)>>, String> {
    let mut active_slots = required_active_slots.clone();
    let mut ranges = store_ranges.iter().collect::<Vec<_>>();
    ranges.sort_by_key(|(left, _)| *left);

    for (store_name, range) in ranges {
        let Some(&entity_index) = entity_indices.get(&range.entity_type) else {
            return Err(format!(
                "store `{store_name}` references unknown explicit-state entity `{}`",
                range.entity_type
            ));
        };
        if range.min_active > range.slot_count {
            return Err(format!(
                "store `{store_name}` cannot satisfy minimum active bound {}",
                range.min_active
            ));
        }
        for slot in range.start_slot..range.start_slot + range.min_active {
            active_slots.insert((entity_index, slot));
        }
    }

    Ok(vec![active_slots])
}

fn enumerate_initial_states(
    entity_specs: &[ExplicitEntitySpec<'_>],
    active_slots: &HashSet<(usize, usize)>,
    system_value_options: Vec<Vec<ExplicitValue>>,
    initial_int_candidates: &HashMap<(String, String), Vec<i64>>,
    witness: Option<&op::State>,
) -> Result<Vec<ExplicitState>, String> {
    let mut states = system_value_options
        .into_iter()
        .map(|system_values| ExplicitState {
            completions: Default::default(),
            system_values,
            entity_slots: vec![Vec::new(); entity_specs.len()],
        })
        .collect::<Vec<_>>();

    for (entity_index, spec) in entity_specs.iter().enumerate() {
        for slot in 0..spec.slot_count {
            let active = active_slots.contains(&(entity_index, slot));
            let slot_options = if active {
                enumerate_slot_initial_values(spec, slot, initial_int_candidates, witness)?
            } else {
                vec![inactive_slot_placeholder_values(spec, slot)?]
            };
            let mut next_states = Vec::new();
            for state in &states {
                for values in &slot_options {
                    let mut next = state.clone();
                    next.entity_slots[entity_index].push(ExplicitEntitySlotState {
                        active,
                        values: values.clone(),
                    });
                    next_states.push(next);
                    if next_states.len() > EXPLICIT_INITIAL_STATE_LIMIT {
                        return Err(format!(
                            "explicit-state initial state space exceeds {EXPLICIT_INITIAL_STATE_LIMIT} states"
                        ));
                    }
                }
            }
            states = next_states;
        }
    }

    Ok(states)
}

fn enumerate_system_initial_values(fields: &[IRField]) -> Result<Vec<Vec<ExplicitValue>>, String> {
    let mut out = vec![Vec::new()];
    for field in fields {
        let values = system_field_initial_values(field)?;
        let mut next = Vec::new();
        for prefix in &out {
            for value in &values {
                let mut extended = prefix.clone();
                extended.push(value.clone());
                next.push(extended);
            }
        }
        out = next;
    }
    Ok(out)
}

fn system_field_initial_values(field: &IRField) -> Result<Vec<ExplicitValue>, String> {
    let Some(initial_constraint) = &field.initial_constraint else {
        if let Some(values) = unconstrained_finite_initial_values(field)? {
            return Ok(values);
        }
        if has_unconstrained_int_initial_value(
            &field.ty,
            field.default.as_ref(),
            field.initial_constraint.as_ref(),
        ) {
            return Err(format!(
                "unsupported explicit-state unconstrained int field `{}`",
                field.name
            ));
        }
        return Ok(vec![finite_default_value(field)?]);
    };
    let candidates = constrained_initial_candidates(field, initial_constraint)?;
    let accepted = field_values_satisfying_constraint(initial_constraint, candidates)?;
    if accepted.is_empty() && !matches!(explicit_runtime_type(&field.ty), IRType::Int) {
        return Err(format!(
            "explicit-state initial constraint for field `{}` has no finite values",
            field.name
        ));
    }
    Ok(accepted)
}

fn enumerate_slot_initial_values(
    spec: &ExplicitEntitySpec<'_>,
    slot: usize,
    initial_int_candidates: &HashMap<(String, String), Vec<i64>>,
    witness: Option<&op::State>,
) -> Result<Vec<Vec<ExplicitValue>>, String> {
    let mut out = vec![Vec::new()];
    for field in &spec.fields {
        let values = if let Some(witness) = witness.filter(|_| supplied_replay_field(field)) {
            replay_initial_values(
                field,
                witness
                    .entity_slots()
                    .get(&op::EntitySlotRef::new(&spec.name, slot))
                    .and_then(|state| state.fields().get(&field.name)),
            )?
        } else {
            field_initial_values_with_initial_candidates(
                field,
                &spec.name,
                slot,
                initial_int_candidates,
            )?
        };
        let mut next = Vec::new();
        for prefix in &out {
            for value in &values {
                let mut extended = prefix.clone();
                extended.push(value.clone());
                next.push(extended);
            }
        }
        out = next;
    }
    Ok(out)
}

fn inactive_slot_placeholder_values(
    spec: &ExplicitEntitySpec<'_>,
    slot: usize,
) -> Result<Vec<ExplicitValue>, String> {
    spec.fields
        .iter()
        .map(|field| inactive_field_placeholder_value(field, &spec.name, slot))
        .collect()
}

fn inactive_field_placeholder_value(
    field: &IRField,
    entity_name: &str,
    slot: usize,
) -> Result<ExplicitValue, String> {
    match explicit_runtime_type(&field.ty) {
        IRType::Entity { name } => Ok(ExplicitValue::SlotRef(op::EntitySlotRef::new(name, 0))),
        IRType::Real => Ok(ExplicitValue::Real("0.0".to_owned())),
        IRType::Float => Ok(ExplicitValue::float(0.0)),
        IRType::Int => Ok(ExplicitValue::Int(0)),
        IRType::String => Ok(ExplicitValue::Str(String::new())),
        IRType::Bool => Ok(ExplicitValue::Bool(false)),
        IRType::Identity => Ok(ExplicitValue::Identity(format!("{entity_name}#{slot}"))),
        IRType::Enum { name, variants } => {
            let variant = variants
                .iter()
                .find(|variant| variant.fields.is_empty())
                .or_else(|| variants.first())
                .ok_or_else(|| format!("enum `{name}` has no variants"))?;
            let fields = variant
                .fields
                .iter()
                .map(|field| {
                    Ok((
                        field.name.clone(),
                        inactive_field_placeholder_for_type(&field.ty)?,
                    ))
                })
                .collect::<Result<Vec<_>, String>>()?;
            Ok(ExplicitValue::Enum {
                enum_name: name.clone(),
                variant: variant.name.clone(),
                fields,
            })
        }
        _ => entity_field_default_value(field, entity_name, slot),
    }
}

fn inactive_field_placeholder_for_type(ty: &IRType) -> Result<ExplicitValue, String> {
    match explicit_runtime_type(ty) {
        IRType::Seq { .. } => Ok(ExplicitValue::Seq(vec![])),
        IRType::Int => Ok(ExplicitValue::Int(0)),
        IRType::String => Ok(ExplicitValue::Str(String::new())),
        IRType::Bool => Ok(ExplicitValue::Bool(false)),
        IRType::Identity => Ok(ExplicitValue::Identity("__inactive_identity__".to_owned())),
        IRType::Enum { name, variants } => {
            let variant = variants
                .iter()
                .find(|variant| variant.fields.is_empty())
                .or_else(|| variants.first())
                .ok_or_else(|| format!("enum `{name}` has no variants"))?;
            let fields = variant
                .fields
                .iter()
                .map(|field| {
                    Ok((
                        field.name.clone(),
                        inactive_field_placeholder_for_type(&field.ty)?,
                    ))
                })
                .collect::<Result<Vec<_>, String>>()?;
            Ok(ExplicitValue::Enum {
                enum_name: name.clone(),
                variant: variant.name.clone(),
                fields,
            })
        }
        _ => Err("unsupported inactive explicit-state placeholder type".to_owned()),
    }
}

fn field_initial_values(
    field: &IRField,
    entity_name: &str,
    slot: usize,
) -> Result<Vec<ExplicitValue>, String> {
    let Some(initial_constraint) = &field.initial_constraint else {
        if let Some(values) = unconstrained_finite_initial_values(field)? {
            return Ok(values);
        }
        if has_unconstrained_int_initial_value(
            &field.ty,
            field.default.as_ref(),
            field.initial_constraint.as_ref(),
        ) {
            return Err(format!(
                "unsupported explicit-state unconstrained int field `{}`",
                field.name
            ));
        }
        return Ok(vec![entity_field_default_value(field, entity_name, slot)?]);
    };
    let candidates = constrained_initial_candidates(field, initial_constraint)?;
    let accepted = field_values_satisfying_constraint(initial_constraint, candidates)?;
    if accepted.is_empty() && !matches!(explicit_runtime_type(&field.ty), IRType::Int) {
        return Err(format!(
            "explicit-state initial constraint for field `{}` has no finite values",
            field.name
        ));
    }
    Ok(accepted)
}

fn field_initial_values_with_initial_candidates(
    field: &IRField,
    entity_name: &str,
    slot: usize,
    initial_int_candidates: &HashMap<(String, String), Vec<i64>>,
) -> Result<Vec<ExplicitValue>, String> {
    let mut values = field_initial_values(field, entity_name, slot)?;
    if field.default.is_none()
        && field.initial_constraint.is_none()
        && matches!(explicit_runtime_type(&field.ty), IRType::Int)
    {
        if let Some(candidates) =
            initial_int_candidates.get(&(entity_name.to_owned(), field.name.clone()))
        {
            for candidate in candidates {
                let value = ExplicitValue::Int(*candidate);
                if !values.contains(&value) {
                    values.push(value);
                }
            }
        }
    }
    Ok(values)
}

fn constrained_initial_candidates(
    field: &IRField,
    initial_constraint: &IRExpr,
) -> Result<Vec<ExplicitValue>, String> {
    if matches!(explicit_runtime_type(&field.ty), IRType::Int) {
        if let Some(default) = field.default.as_ref() {
            return Ok(vec![eval_static_finite_expr_for_type(default, &field.ty)?]);
        }
        if matches!(
            initial_constraint,
            IRExpr::Lit {
                value: LitVal::Bool { value: false },
                ..
            }
        ) {
            return Ok(Vec::new());
        }
        return match int_domain_from_constraint(initial_constraint)? {
            Some(domain) => Ok(vec![ExplicitValue::IntDomain(domain)]),
            None => Ok(Vec::new()),
        };
    }
    finite_values_for_type(explicit_runtime_type(&field.ty))
}

fn field_create_values(
    field: &IRField,
    entity_name: &str,
    slot: usize,
    provided: Option<ExplicitValue>,
) -> Result<Vec<ExplicitValue>, String> {
    let candidates = match provided {
        Some(value) => vec![value],
        None => field_initial_values(field, entity_name, slot)?,
    };
    let Some(initial_constraint) = &field.initial_constraint else {
        return Ok(candidates);
    };
    field_values_satisfying_constraint(initial_constraint, candidates)
}

fn field_values_satisfying_constraint(
    initial_constraint: &IRExpr,
    candidates: Vec<ExplicitValue>,
) -> Result<Vec<ExplicitValue>, String> {
    let empty_state = ExplicitState {
        completions: Default::default(),
        system_values: vec![],
        entity_slots: vec![],
    };
    let mut accepted = Vec::new();
    for candidate in candidates {
        let value_locals = HashMap::from([("$".to_owned(), candidate.clone())]);
        if eval_bool_with_locals(
            &empty_state,
            initial_constraint,
            None,
            &HashMap::new(),
            &[],
            &value_locals,
            &HashMap::new(),
        )? {
            accepted.push(candidate);
        }
    }
    Ok(accepted)
}

// Only use supplied values for data whose concrete shape can be checked without
// enumerating its domain. Entity slots and their activity use the pool checks.
// A supplied reference can have any identity value. Never initialize an
// intrinsic identity from the witness: the slot determines it independently.
fn supplied_replay_field(field: &IRField) -> bool {
    replay_data_type(&field.ty) || (!field.is_identity && field.ty == IRType::Identity)
}

fn replay_data_type(ty: &IRType) -> bool {
    match explicit_runtime_type(ty) {
        IRType::String
        | IRType::Real
        | IRType::Float
        | IRType::Set { .. }
        | IRType::Map { .. }
        | IRType::Record { .. } => true,
        IRType::Enum { variants, .. } => variants.iter().any(|v| !v.fields.is_empty()),
        _ => false,
    }
}

// A supplied finite tree does not require enumeration. Only direct recursive
// edges can reuse this root declaration. Do not treat a nominal back-reference
// (which has no payload descriptions) as a collection of nullary constructors.
fn recursive_replay_type(ty: &IRType) -> bool {
    let IRType::Enum { name, variants } = ty else {
        return false;
    };
    let mut recursive = false;
    for field in variants.iter().flat_map(|v| &v.fields) {
        match &field.ty {
            IRType::Enum { name: child, .. } if child == name => recursive = true,
            IRType::Enum { variants, .. }
                if !variants.is_empty() && variants.iter().all(|v| v.fields.is_empty()) => {}
            IRType::Bool | IRType::Int => {}
            IRType::Refinement { .. }
                if matches!(explicit_runtime_type(&field.ty), IRType::Int) => {}
            _ => return false,
        }
    }
    recursive
}

fn recursive_member(root: &IRType, value: &ExplicitValue) -> Result<bool, String> {
    let IRType::Enum { name, variants } = root else {
        return Err("expected recursive enum".into());
    };
    let mut pending = vec![value];
    while let Some(node) = pending.pop() {
        let ExplicitValue::Enum {
            enum_name,
            variant,
            fields,
        } = node
        else {
            return Ok(false);
        };
        let Some(tag) = variants.iter().find(|v| v.name == *variant) else {
            return Ok(false);
        };
        if name != enum_name || fields.len() != tag.fields.len() {
            return Ok(false);
        }
        for field in &tag.fields {
            let Some((_, child)) = fields.iter().find(|(n, _)| n == &field.name) else {
                return Ok(false);
            };
            if matches!(&field.ty, IRType::Enum {name:n,..} if n==name) {
                pending.push(child);
                continue;
            }
            if !replay_value_has_type(child, explicit_runtime_type(&field.ty)) {
                return Ok(false);
            }
            let mut ty = &field.ty;
            while let IRType::Refinement { base, predicate } = ty {
                if field_values_satisfying_constraint(predicate, vec![child.clone()])?.is_empty() {
                    return Ok(false);
                }
                ty = base;
            }
        }
    }
    Ok(true)
}

// Lowering generates this private predicate in the command guard. Evaluate it
// on the actual subtree instead of recursively inlining an infinite definition.
fn recursive_domain_call(expr: &IRExpr) -> Option<(&IRType, &IRExpr)> {
    let IRExpr::App {
        func,
        arg: Some(arg),
        ..
    } = expr
    else {
        return None;
    };
    let IRExpr::Var {
        name,
        ty: IRType::Fn { param, result },
        ..
    } = func.as_ref()
    else {
        return None;
    };
    let IRType::Enum { name: owner, .. } = param.as_ref() else {
        return None;
    };
    (name == &format!("$domain_{owner}")
        && **result == IRType::Bool
        && recursive_replay_type(param))
    .then_some((param.as_ref(), arg.as_ref()))
}

fn replay_value_has_type(value: &ExplicitValue, ty: &IRType) -> bool {
    if recursive_replay_type(ty) {
        return matches!(recursive_member(ty, value), Ok(true));
    }
    match (value, ty) {
        (ExplicitValue::Bool(_), IRType::Bool)
        | (ExplicitValue::Int(_) | ExplicitValue::BigInt(_), IRType::Int)
        | (ExplicitValue::Identity(_), IRType::Identity)
        | (ExplicitValue::Str(_), IRType::String)
        | (ExplicitValue::Float(_), IRType::Float)
        | (ExplicitValue::Real(_), IRType::Real) => true,
        (ExplicitValue::Record(values), IRType::Record { fields, .. }) => {
            fields.len() == values.len()
                && fields.iter().all(|f| {
                    values
                        .get(&f.name)
                        .is_some_and(|v| replay_value_has_type(v, &f.ty))
                })
        }
        (
            ExplicitValue::Enum {
                enum_name,
                variant,
                fields,
            },
            IRType::Enum { name, variants },
        ) => {
            name == enum_name
                && variants.iter().any(|v| {
                    v.name == *variant
                        && v.fields.len() == fields.len()
                        && v.fields.iter().all(|f| {
                            fields
                                .iter()
                                .any(|(n, x)| n == &f.name && replay_value_has_type(x, &f.ty))
                        })
                })
        }
        (ExplicitValue::Map(entries), IRType::Map { key, value }) => entries
            .iter()
            .all(|(k, v)| replay_value_has_type(k, key) && replay_value_has_type(v, value)),
        (ExplicitValue::Set(values), IRType::Set { element }) => {
            values.iter().all(|v| replay_value_has_type(v, element))
        }
        (ExplicitValue::Seq(values), IRType::Seq { element }) => {
            values.iter().all(|v| replay_value_has_type(v, element))
        }
        (ExplicitValue::Tuple(values), IRType::Tuple { elements }) => {
            values.len() == elements.len()
                && values
                    .iter()
                    .zip(elements)
                    .all(|(v, t)| replay_value_has_type(v, t))
        }
        _ => false,
    }
}

fn replay_initial_values(
    field: &IRField,
    supplied: Option<&op::WitnessValue>,
) -> Result<Vec<ExplicitValue>, String> {
    let value = match (explicit_runtime_type(&field.ty), supplied) {
        (IRType::Real, Some(op::WitnessValue::Real(text))) => {
            ExplicitValue::Real(parse_replay_real(text)?.to_string())
        }
        (IRType::Float, Some(op::WitnessValue::Float(text))) => ExplicitValue::parse_float(text)
            .ok_or_else(|| format!("invalid initial float witness field `{}`", field.name))?,
        _ => supplied
            .and_then(witness_to_explicit_value)
            .filter(|v| replay_value_has_type(v, &field.ty))
            .ok_or_else(|| {
                format!(
                    "missing or ill-typed initial witness field `{}`",
                    field.name
                )
            })?,
    };
    if let Some(default) = &field.default {
        if !expect_bool(eval_eq(
            value.clone(),
            eval_static_finite_expr_for_type(default, &field.ty)?,
        )?)? {
            return Ok(vec![]);
        }
    }
    if let Some(constraint) = &field.initial_constraint {
        field_values_satisfying_constraint(constraint, vec![value])
    } else {
        Ok(vec![value])
    }
}

fn int_domain_from_constraint(expr: &IRExpr) -> Result<Option<ExplicitIntDomain>, String> {
    let mut bounds = ExplicitIntBounds::default();
    collect_int_domain_bounds(expr, &mut bounds, "$")?;
    bounds.into_domain()
}

#[derive(Default)]
struct ExplicitIntBounds {
    lower: Option<ExplicitIntBound>,
    upper: Option<ExplicitIntBound>,
    saw_bound: bool,
    unsat: bool,
}

impl ExplicitIntBounds {
    fn into_domain(self) -> Result<Option<ExplicitIntDomain>, String> {
        if self.unsat {
            return Ok(None);
        }
        if !self.saw_bound {
            return Err("unsupported explicit-state unbounded int constraint".to_owned());
        }
        let representative = int_domain_representative(self.lower, self.upper)?;
        Ok(representative.map(|representative| ExplicitIntDomain {
            lower: self.lower,
            upper: self.upper,
            representative,
        }))
    }

    fn apply_lower(&mut self, bound: ExplicitIntBound) {
        self.saw_bound = true;
        self.lower = Some(match self.lower {
            Some(existing) if stronger_lower_bound(existing, bound) == existing => existing,
            _ => bound,
        });
    }

    fn apply_upper(&mut self, bound: ExplicitIntBound) {
        self.saw_bound = true;
        self.upper = Some(match self.upper {
            Some(existing) if stronger_upper_bound(existing, bound) == existing => existing,
            _ => bound,
        });
    }
}

fn collect_int_domain_bounds(
    expr: &IRExpr,
    bounds: &mut ExplicitIntBounds,
    var: &str,
) -> Result<(), String> {
    match expr {
        IRExpr::Lit {
            value: LitVal::Bool { value: false },
            ..
        } => {
            bounds.unsat = true;
            Ok(())
        }
        IRExpr::Lit {
            value: LitVal::Bool { value: true },
            ..
        } => Ok(()),
        IRExpr::BinOp {
            op, left, right, ..
        } if op == "OpAnd" || op == "and" || op == "&&" => {
            collect_int_domain_bounds(left, bounds, var)?;
            collect_int_domain_bounds(right, bounds, var)
        }
        IRExpr::BinOp {
            op, left, right, ..
        } => apply_int_domain_comparison(bounds, op, left, right, var),
        _ => Err("unsupported explicit-state unbounded int constraint".to_owned()),
    }
}

fn apply_int_domain_comparison(
    bounds: &mut ExplicitIntBounds,
    op: &str,
    left: &IRExpr,
    right: &IRExpr,
    var: &str,
) -> Result<(), String> {
    if matches!(left,IRExpr::Var{name,..} if name==var) {
        let Some(value) = int_literal(right) else {
            return Err("unsupported explicit-state unbounded int constraint".to_owned());
        };
        apply_int_domain_bound(bounds, op, value)
    } else if matches!(right,IRExpr::Var{name,..} if name==var) {
        let Some(value) = int_literal(left) else {
            return Err("unsupported explicit-state unbounded int constraint".to_owned());
        };
        apply_int_domain_bound(bounds, invert_int_comparison(op), value)
    } else {
        Err("unsupported explicit-state unbounded int constraint".to_owned())
    }
}

fn apply_int_domain_bound(
    bounds: &mut ExplicitIntBounds,
    op: &str,
    value: i64,
) -> Result<(), String> {
    match op {
        ">" | "OpGt" => bounds.apply_lower(ExplicitIntBound {
            value,
            inclusive: false,
        }),
        ">=" | "OpGe" => bounds.apply_lower(ExplicitIntBound {
            value,
            inclusive: true,
        }),
        "<" | "OpLt" => bounds.apply_upper(ExplicitIntBound {
            value,
            inclusive: false,
        }),
        "<=" | "OpLe" => bounds.apply_upper(ExplicitIntBound {
            value,
            inclusive: true,
        }),
        "==" | "OpEq" => {
            bounds.apply_lower(ExplicitIntBound {
                value,
                inclusive: true,
            });
            bounds.apply_upper(ExplicitIntBound {
                value,
                inclusive: true,
            });
        }
        _ => return Err("unsupported explicit-state unbounded int constraint".to_owned()),
    }
    Ok(())
}

fn stronger_lower_bound(left: ExplicitIntBound, right: ExplicitIntBound) -> ExplicitIntBound {
    match left.value.cmp(&right.value) {
        std::cmp::Ordering::Greater => left,
        std::cmp::Ordering::Less => right,
        std::cmp::Ordering::Equal if !left.inclusive => left,
        std::cmp::Ordering::Equal => right,
    }
}

fn stronger_upper_bound(left: ExplicitIntBound, right: ExplicitIntBound) -> ExplicitIntBound {
    match left.value.cmp(&right.value) {
        std::cmp::Ordering::Less => left,
        std::cmp::Ordering::Greater => right,
        std::cmp::Ordering::Equal if !left.inclusive => left,
        std::cmp::Ordering::Equal => right,
    }
}

fn int_domain_representative(
    lower: Option<ExplicitIntBound>,
    upper: Option<ExplicitIntBound>,
) -> Result<Option<i64>, String> {
    let min = match lower {
        Some(bound) if bound.inclusive => Some(bound.value),
        Some(bound) => match bound.value.checked_add(1) {
            Some(value) => Some(value),
            None => return Ok(None),
        },
        None => None,
    };
    let max = match upper {
        Some(bound) if bound.inclusive => Some(bound.value),
        Some(bound) => match bound.value.checked_sub(1) {
            Some(value) => Some(value),
            None => return Ok(None),
        },
        None => None,
    };
    // abide-audit: allow-silent-fallback -- bounded count or slot conversion intentionally collapses invalid capacity to zero
    let candidate = min.or_else(|| max.map(|max| max.min(0))).unwrap_or(0);
    if let Some(max) = max {
        if candidate > max {
            return Ok(None);
        }
    }
    Ok(Some(candidate))
}

fn int_literal(expr: &IRExpr) -> Option<i64> {
    match expr {
        IRExpr::Lit {
            value: LitVal::Int { value },
            ..
        } => Some(*value),
        _ => None,
    }
}

fn invert_int_comparison(op: &str) -> &str {
    match op {
        ">" => "<",
        "OpGt" => "OpLt",
        ">=" => "<=",
        "OpGe" => "OpLe",
        "<" => ">",
        "OpLt" => "OpGt",
        "<=" => ">=",
        "OpLe" => "OpGe",
        other => other,
    }
}

fn collect_initial_int_candidates(exprs: &[IRExpr]) -> HashMap<(String, String), Vec<i64>> {
    let mut out: HashMap<(String, String), Vec<i64>> = HashMap::new();
    for expr in exprs {
        collect_initial_int_candidates_from_expr(expr, &mut HashMap::new(), &mut out);
    }
    out
}

fn collect_initial_int_candidates_from_expr(
    expr: &IRExpr,
    entity_vars: &mut HashMap<String, String>,
    out: &mut HashMap<(String, String), Vec<i64>>,
) {
    match expr {
        IRExpr::Forall {
            var,
            domain: IRType::Entity { name },
            body,
            ..
        } => {
            entity_vars.insert(var.clone(), name.clone());
            collect_initial_int_candidates_from_expr(body, entity_vars, out);
            entity_vars.remove(var);
        }
        IRExpr::BinOp {
            op, left, right, ..
        } if op == "OpAnd" || op == "and" || op == "&&" => {
            collect_initial_int_candidates_from_expr(left, entity_vars, out);
            collect_initial_int_candidates_from_expr(right, entity_vars, out);
        }
        IRExpr::BinOp {
            op, left, right, ..
        } if op == "OpEq" || op == "==" => {
            collect_initial_int_equality_candidate(left, right, entity_vars, out);
            collect_initial_int_equality_candidate(right, left, entity_vars, out);
        }
        _ => {}
    }
}

fn collect_initial_int_equality_candidate(
    field_expr: &IRExpr,
    value_expr: &IRExpr,
    entity_vars: &HashMap<String, String>,
    out: &mut HashMap<(String, String), Vec<i64>>,
) {
    let IRExpr::Field { expr, field, .. } = field_expr else {
        return;
    };
    let IRExpr::Var { name: var, .. } = expr.as_ref() else {
        return;
    };
    let (Some(entity), Some(value)) = (entity_vars.get(var), int_literal(value_expr)) else {
        return;
    };
    let values = out.entry((entity.clone(), field.clone())).or_default();
    if !values.contains(&value) {
        values.push(value);
    }
}

/// Expand actual pure bodies, without the property normalizer's assert/assume
/// erasure. Pure calls retain the raw unsupported-body precheck; imperative
/// calls must normalize their complete executable body and runtime obligations.
/// Only finite recursive expansion is allowed. Admitted or incomplete
/// execution remains unsupported.
fn expand_entity_state_expr(expr: &mut IRExpr, defs: &defenv::DefEnv) -> Result<(), String> {
    expand_entity_state_expr_at(expr, defs, 0)
}

fn expand_step_computations(actions: &mut [IRAction], defs: &defenv::DefEnv) -> Result<(), String> {
    for action in actions {
        match action {
            IRAction::ExprStmt { expr } => expand_entity_state_expr(expr, defs)?,
            IRAction::Choose { filter, ops, .. } => {
                expand_entity_state_expr(filter, defs)?;
                expand_step_computations(ops, defs)?;
            }
            IRAction::ForAll { ops, .. } | IRAction::UpdateGroup { ops } => {
                expand_step_computations(ops, defs)?
            }
            IRAction::Create { fields, .. } => {
                for field in fields {
                    expand_entity_state_expr(&mut field.value, defs)?;
                }
            }
            IRAction::Apply { args, .. }
            | IRAction::CrossCall { args, .. }
            | IRAction::LetCrossCall { args, .. } => {
                for arg in args {
                    expand_entity_state_expr(arg, defs)?;
                }
            }
            IRAction::Match { scrutinee, arms } => {
                if let crate::ir::types::IRActionMatchScrutinee::CrossCall { args, .. } = scrutinee
                {
                    for arg in args {
                        expand_entity_state_expr(arg, defs)?;
                    }
                }
                for arm in arms {
                    if let Some(guard) = &mut arm.guard {
                        expand_entity_state_expr(guard, defs)?;
                    }
                    expand_step_computations(&mut arm.body, defs)?;
                }
            }
        }
    }
    Ok(())
}

fn expand_entity_state_expr_at(
    expr: &mut IRExpr,
    defs: &defenv::DefEnv,
    depth: usize,
) -> Result<(), String> {
    if recursive_domain_call(expr).is_some() {
        return Ok(());
    }
    if let IRExpr::Var { name, .. } = expr {
        if let Some(body) = defs.execution_constant(name)? {
            if depth >= 64 {
                return Err("unsupported explicit-state constant expansion depth".into());
            }
            *expr = body.clone();
            return expand_entity_state_expr_at(expr, defs, depth + 1);
        }
    }
    if matches!(expr, IRExpr::App { .. }) {
        if depth >= 64 {
            return Err(
                "unsupported explicit-state helper: recursive or excessively deep expansion".into(),
            );
        }
        let imperative = defenv::decompose_app_chain_public(expr)
            .and_then(|(name, _)| defs.get(&name))
            .is_some_and(|entry| super::walkers::contains_imperative(&entry.body));
        if !imperative {
            if let Some(reason) = super::walkers::find_unsupported_transition_expr(expr, defs) {
                return Err(format!("unsupported explicit-state helper: {reason}"));
            }
        }
        if let Some(expanded) = defs.expand_app_for_execution(expr)? {
            *expr = expanded;
            return expand_entity_state_expr_at(expr, defs, depth + 1);
        }
    }
    let expand = |expr: &mut IRExpr| expand_entity_state_expr_at(expr, defs, depth);
    match expr {
        IRExpr::BinOp { left, right, .. }
        | IRExpr::Index {
            map: left,
            key: right,
            ..
        } => {
            expand(left)?;
            expand(right)?;
        }
        IRExpr::Assert { expr: inner, .. }
        | IRExpr::UnOp { operand: inner, .. }
        | IRExpr::Field { expr: inner, .. }
        | IRExpr::Card { expr: inner, .. }
        | IRExpr::Prime { expr: inner, .. }
        | IRExpr::Forall { body: inner, .. }
        | IRExpr::Exists { body: inner, .. }
        | IRExpr::One { body: inner, .. }
        | IRExpr::Lone { body: inner, .. } => expand(inner)?,
        IRExpr::IfElse {
            cond,
            then_body,
            else_body,
            ..
        } => {
            expand(cond)?;
            expand(then_body)?;
            if let Some(body) = else_body {
                expand(body)?;
            }
        }
        IRExpr::Let { bindings, body, .. } => {
            for binding in bindings {
                expand(&mut binding.expr)?;
            }
            expand(body)?;
        }
        IRExpr::Match {
            scrutinee, arms, ..
        } => {
            expand(scrutinee)?;
            for arm in arms {
                if let Some(guard) = &mut arm.guard {
                    expand(guard)?;
                }
                expand(&mut arm.body)?;
            }
        }
        IRExpr::SeqLit { elements, .. }
        | IRExpr::SetLit { elements, .. }
        | IRExpr::Tuple { elements, .. } => {
            for element in elements {
                expand(element)?;
            }
        }
        IRExpr::Ctor { args, .. } => {
            for (_, arg) in args {
                expand(arg)?;
            }
        }
        IRExpr::MapLit { entries, .. } => {
            for (key, value) in entries {
                expand(key)?;
                expand(value)?;
            }
        }
        IRExpr::MapUpdate {
            map, key, value, ..
        } => {
            expand(map)?;
            expand(key)?;
            expand(value)?;
        }
        IRExpr::Choose {
            predicate: Some(predicate),
            ..
        } => expand(predicate)?,
        IRExpr::SetComp {
            source,
            filter,
            projection,
            ..
        } => {
            if let Some(source) = source {
                expand(source)?;
            }
            expand(filter)?;
            if let Some(projection) = projection {
                expand(projection)?;
            }
        }
        IRExpr::Aggregate {
            body, in_filter, ..
        } => {
            expand(body)?;
            if let Some(filter) = in_filter {
                expand(filter)?;
            }
        }
        // Leave other forms intact for the existing explicit-state support
        // validator. In particular, never erase statement/admission nodes.
        _ => {}
    }
    Ok(())
}

impl defenv::DefEnv {
    fn expanded_constant_default(&self, field: &IRField) -> Result<Option<IRExpr>, String> {
        let Some(IRExpr::Var { name, .. }) = &field.default else {
            return Ok(None);
        };
        let Some(value) = self.execution_constant(name)? else {
            return Ok(None);
        };
        let mut value = value.clone();
        expand_entity_state_expr(&mut value, self)?;
        Ok(Some(value))
    }

    /// Use the same concrete initializer for simulation and trace replay.
    pub fn constant_field_value(
        &self,
        field: &IRField,
    ) -> Result<Option<op::WitnessValue>, String> {
        self.expanded_constant_default(field)?
            .map(|value| {
                eval_static_finite_expr_for_type(&value, &field.ty).map(|v| witness_value(&v))
            })
            .transpose()
    }
}

fn build_entity_spec<'a>(
    entity: &'a IREntity,
    slot_count: usize,
    entity_info: Option<&EntityInfo>,
    defs: &defenv::DefEnv,
    replay: bool,
) -> Result<ExplicitEntitySpec<'a>, String> {
    let fields = entity
        .fields
        .iter()
        .map(|field| {
            let mut field = field.clone();
            if let Some(default) = entity_info
                .and_then(|info| info.fields.iter().find(|item| item.name == field.name))
                .and_then(|info| info.default_expr())
            {
                field.default = Some(default.clone());
            }
            // A declared default must be evaluated before either enumeration
            // or replay. Only replay may supply otherwise unspecified values.
            if let Some(value) = defs.expanded_constant_default(&field)? {
                field.default = Some(value);
            } else if let Some(value) = field
                .default
                .as_ref()
                .and_then(|expr| defs.data_initializer_name(expr))
                .and_then(|name| defs.nullary_data_value(name))
            {
                field.default = Some(value);
            }
            Ok(field)
        })
        .collect::<Result<Vec<_>, String>>()?;
    let mut field_indices = HashMap::new();
    for (index, field) in fields.iter().enumerate() {
        let supplied = replay && supplied_replay_field(field);
        if let Some(initial_constraint) = &field.initial_constraint {
            let value_locals = HashSet::from(["$".to_owned()]);
            let initial_constraint_field_types =
                HashMap::from([("$".to_owned(), field.ty.clone())]);
            if !supplied {
                constrained_initial_candidates(field, initial_constraint)?;
            }
            if !supports_state_expr(
                initial_constraint,
                None,
                &HashMap::new(),
                &initial_constraint_field_types,
                &[],
                &value_locals,
                &HashMap::new(),
            ) {
                return Err(format!(
                    "unsupported explicit-state initial constraint for entity field `{}`",
                    field.name
                ));
            }
        } else if !supplied
            && !(replay && matches!(explicit_runtime_type(&field.ty), IRType::Entity { .. }))
        {
            // Replay initializes active slots below. A reference in an inactive
            // workflow slot only acquires its value when the invocation starts.
            field_initial_values(field, &entity.name, 0)?;
        }
        field_indices.insert(field.name.clone(), index);
    }
    let mut transitions = HashMap::new();
    for transition in &entity.transitions {
        for param in &transition.params {
            if !supports_explicit_argument_type(&param.ty) {
                ensure_supported_explicit_param_type(&param.ty)?;
            }
        }
        transitions.insert(transition.name.clone(), Cow::Borrowed(transition));
    }
    Ok(ExplicitEntitySpec {
        name: entity.name.clone(),
        slot_count,
        fields,
        field_indices,
        transitions,
        fsm_decls: entity.fsm_decls.clone(),
    })
}

fn validate_actions(
    actions: &[IRAction],
    validation: &ExplicitValidationCtx<'_, '_>,
    scope: ExplicitValidationScope<'_>,
    active_calls: &mut HashSet<(String, String)>,
) -> Result<HashSet<String>, String> {
    let mut current_locals = scope.value_locals.clone();
    let mut current_field_types = scope.system_field_types.clone();
    for action in actions {
        let field_types_snapshot = current_field_types.clone();
        let action_scope = ExplicitValidationScope {
            system_field_types: &field_types_snapshot,
            value_locals: &current_locals,
            slot_locals: scope.slot_locals,
        };
        current_locals = validate_action(
            action,
            &mut current_field_types,
            validation,
            action_scope,
            active_calls,
        )?;
    }
    Ok(current_locals)
}

fn validate_action(
    action: &IRAction,
    system_field_types: &mut HashMap<String, IRType>,
    validation: &ExplicitValidationCtx<'_, '_>,
    scope: ExplicitValidationScope<'_>,
    active_calls: &mut HashSet<(String, String)>,
) -> Result<HashSet<String>, String> {
    let current_system = validation.current_system;
    let system_fields = validation.system_fields;
    let entity_specs = validation.entity_specs;
    let step_indices = validation.step_indices;
    let value_locals = scope.value_locals;
    let slot_locals = scope.slot_locals;

    match action {
        IRAction::UpdateGroup { ops } => {
            if !IRAction::valid_update_group(ops) {
                return Err("invalid atomic update group".into());
            }
            validate_actions(ops, validation, scope, active_calls)
        }

        IRAction::ExprStmt {
            expr: IRExpr::Let { bindings, body, .. },
        } => {
            if !matches!(body.as_ref(), IRExpr::Tuple { elements, .. } if elements.is_empty()) {
                return Err("operational let must not discard an expression body".into());
            }
            let mut locals = value_locals.clone();
            for binding in bindings {
                if !supports_state_expr(
                    &binding.expr,
                    Some(current_system),
                    system_fields,
                    system_field_types,
                    entity_specs,
                    &locals,
                    slot_locals,
                ) {
                    return Err("unsupported atomic let initializer".into());
                }
                locals.insert(binding.name.clone());
                system_field_types.insert(binding.name.clone(), binding.ty.clone());
            }
            Ok(locals)
        }
        IRAction::ExprStmt {
            expr:
                IRExpr::VarDecl {
                    name,
                    ty,
                    init,
                    rest,
                    ..
                },
        } => {
            if !matches!(rest.as_ref(), IRExpr::Tuple { elements, .. } if elements.is_empty()) {
                return Err("operational local declaration has an expression continuation".into());
            }
            if !supports_state_expr(
                init,
                Some(current_system),
                system_fields,
                system_field_types,
                entity_specs,
                value_locals,
                slot_locals,
            ) {
                return Err("unsupported atomic local initializer".into());
            }
            let mut locals = value_locals.clone();
            locals.insert(name.clone());
            system_field_types.insert(name.clone(), ty.clone());
            Ok(locals)
        }
        IRAction::ExprStmt {
            expr: IRExpr::BinOp {
                op, left, right, ..
            },
        } if op == "OpAssign" => {
            let IRExpr::Var { name, .. } = left.as_ref() else {
                return Err("atomic local assignment needs a variable".into());
            };
            if !value_locals.contains(name)
                || !supports_state_expr(
                    right,
                    Some(current_system),
                    system_fields,
                    system_field_types,
                    entity_specs,
                    value_locals,
                    slot_locals,
                )
            {
                return Err("invalid atomic local assignment".into());
            }
            Ok(value_locals.clone())
        }
        IRAction::ExprStmt { expr } => {
            let IRExpr::BinOp {
                op, left, right, ..
            } = expr
            else {
                return Err("explicit-state step action must be an assignment equality".to_owned());
            };
            if op != "OpEq" && op != "==" {
                return Err("explicit-state step action must use equality assignment".to_owned());
            }
            if !supports_assignment_target(
                left,
                Some(current_system),
                system_fields,
                entity_specs,
                value_locals,
                slot_locals,
            ) || !supports_state_expr(
                right,
                Some(current_system),
                system_fields,
                system_field_types,
                entity_specs,
                value_locals,
                slot_locals,
            ) {
                return Err("unsupported assignment in explicit-state fragment".to_owned());
            }
            Ok(value_locals.clone())
        }
        IRAction::Create { entity, fields, .. } => {
            let Some(spec) = entity_specs.iter().find(|spec| spec.name == *entity) else {
                return Err(format!("unknown explicit-state entity `{entity}`"));
            };
            for IRCreateField { name, value } in fields {
                if !spec.field_indices.contains_key(name)
                    || !supports_state_expr(
                        value,
                        Some(current_system),
                        system_fields,
                        system_field_types,
                        entity_specs,
                        value_locals,
                        slot_locals,
                    )
                {
                    return Err("unsupported create field in explicit-state fragment".to_owned());
                }
            }
            Ok(value_locals.clone())
        }
        IRAction::Choose {
            var,
            entity,
            filter,
            ops,
        } => {
            let Some((entity_index, _)) = entity_specs
                .iter()
                .enumerate()
                .find(|(_, candidate)| candidate.name == *entity)
            else {
                return Err(format!("unknown explicit-state entity `{entity}`"));
            };
            let mut nested_slot_locals = slot_locals.clone();
            nested_slot_locals.insert(var.clone(), entity_index);
            if !supports_state_expr(
                filter,
                Some(current_system),
                system_fields,
                system_field_types,
                entity_specs,
                value_locals,
                &nested_slot_locals,
            ) {
                return Err("unsupported choose filter in explicit-state fragment".to_owned());
            }
            validate_actions(
                ops,
                validation,
                ExplicitValidationScope {
                    system_field_types,
                    value_locals,
                    slot_locals: &nested_slot_locals,
                },
                active_calls,
            )?;
            Ok(value_locals.clone())
        }
        IRAction::ForAll { var, entity, ops } => {
            let Some((entity_index, _)) = entity_specs
                .iter()
                .enumerate()
                .find(|(_, candidate)| candidate.name == *entity)
            else {
                return Err(format!("unknown explicit-state entity `{entity}`"));
            };
            let mut nested_slot_locals = slot_locals.clone();
            nested_slot_locals.insert(var.clone(), entity_index);
            validate_actions(
                ops,
                validation,
                ExplicitValidationScope {
                    system_field_types,
                    value_locals,
                    slot_locals: &nested_slot_locals,
                },
                active_calls,
            )?;
            Ok(value_locals.clone())
        }
        IRAction::LetCrossCall {
            name,
            system,
            command,
            args,
        } => {
            let Some(return_ty) = validate_cross_call_like(
                system,
                command,
                &[],
                args,
                validation,
                ExplicitValidationScope {
                    system_field_types,
                    value_locals,
                    slot_locals,
                },
                active_calls,
            )?
            else {
                return Err("unsupported LetCrossCall in explicit-state fragment".to_owned());
            };
            let mut locals = value_locals.clone();
            locals.insert(name.clone());
            system_field_types.insert(name.clone(), return_ty);
            Ok(locals)
        }
        IRAction::Apply {
            target,
            transition,
            refs,
            args,
        } => {
            if !slot_locals.contains_key(target)
                && step_indices.contains_key(&(target.clone(), transition.clone()))
            {
                validate_cross_call_like(
                    target,
                    transition,
                    refs,
                    args,
                    validation,
                    ExplicitValidationScope {
                        system_field_types,
                        value_locals,
                        slot_locals,
                    },
                    active_calls,
                )?;
                return Ok(value_locals.clone());
            };
            let Some(spec) = entity_spec_for_binding_or_value_local(
                entity_specs,
                slot_locals,
                system_field_types,
                value_locals,
                target,
            )
            .or_else(|| {
                entity_specs
                    .iter()
                    .find(|candidate| candidate.name == *target)
            }) else {
                return Err("unsupported apply in explicit-state fragment".to_owned());
            };
            let Some(trans) = spec.transitions.get(transition) else {
                return Err(format!(
                    "unknown explicit-state transition `{}::{transition}`",
                    spec.name
                ));
            };
            let transition_field_types = entity_action_value_types(&trans.params, &spec.fields);
            let transition_value_locals: HashSet<_> =
                transition_field_types.keys().cloned().collect();
            if args.len() != trans.params.len() || refs.len() != trans.refs.len() {
                return Err("unsupported apply in explicit-state fragment".to_owned());
            }
            // As at execution: actual arguments are checked in the caller's
            // scope, and the action's scope holds only its reference formals.
            let mut transition_slot_locals = HashMap::new();
            for (ref_name, decl) in refs.iter().zip(&trans.refs) {
                let Some(entity_index) = entity_index_for_binding_or_value_local(
                    entity_specs,
                    slot_locals,
                    system_field_types,
                    value_locals,
                    ref_name,
                ) else {
                    return Err("unsupported apply in explicit-state fragment".to_owned());
                };
                let Some((decl_entity_index, _)) = entity_specs
                    .iter()
                    .enumerate()
                    .find(|(_, candidate)| candidate.name == decl.entity)
                else {
                    return Err("unsupported apply in explicit-state fragment".to_owned());
                };
                if entity_index != decl_entity_index {
                    return Err("unsupported apply in explicit-state fragment".to_owned());
                }
                transition_slot_locals.insert(decl.name.clone(), entity_index);
            }
            for (arg, param) in args.iter().zip(&trans.params) {
                if !supports_explicit_argument_type(&param.ty)
                    || !supports_state_expr(
                        arg,
                        Some(current_system),
                        system_fields,
                        system_field_types,
                        entity_specs,
                        value_locals,
                        slot_locals,
                    )
                {
                    return Err("unsupported apply in explicit-state fragment".to_owned());
                }
            }
            if !supports_state_expr(
                &trans.guard,
                Some(current_system),
                system_fields,
                &transition_field_types,
                entity_specs,
                &transition_value_locals,
                &transition_slot_locals,
            ) {
                return Err("unsupported transition guard in explicit-state fragment".to_owned());
            }
            for update in &trans.updates {
                if !spec.field_indices.contains_key(&update.field)
                    || !supports_state_expr(
                        &update.value,
                        Some(current_system),
                        system_fields,
                        &transition_field_types,
                        entity_specs,
                        &transition_value_locals,
                        &transition_slot_locals,
                    )
                {
                    return Err(
                        "unsupported transition update in explicit-state fragment".to_owned()
                    );
                }
            }
            if let Some(postcondition) = &trans.postcondition {
                // Validate the two-state form: `field'` is a completion local.
                let (postcondition, primed) = super::postconditions::split_states(postcondition)?;
                let mut post_value_locals = transition_value_locals.clone();
                let mut post_field_types = transition_field_types.clone();
                for field in primed {
                    let local = super::postconditions::post_local(&field);
                    if let Some(ty) = transition_field_types.get(&field) {
                        post_field_types.insert(local.clone(), ty.clone());
                    }
                    post_value_locals.insert(local);
                }
                if !supports_state_expr(
                    &postcondition,
                    Some(current_system),
                    system_fields,
                    &post_field_types,
                    entity_specs,
                    &post_value_locals,
                    &transition_slot_locals,
                ) {
                    return Err(
                        "unsupported transition postcondition in explicit-state fragment"
                            .to_owned(),
                    );
                }
            }
            Ok(value_locals.clone())
        }
        IRAction::CrossCall {
            system,
            command,
            args,
        } => {
            validate_cross_call_like(
                system,
                command,
                &[],
                args,
                validation,
                ExplicitValidationScope {
                    system_field_types,
                    value_locals,
                    slot_locals,
                },
                active_calls,
            )?;
            Ok(value_locals.clone())
        }
        IRAction::Match { scrutinee, arms } => {
            match scrutinee {
                crate::ir::types::IRActionMatchScrutinee::Var { name } => {
                    if !value_locals.contains(name) {
                        return Err("unsupported match in explicit-state fragment".to_owned());
                    }
                }
                crate::ir::types::IRActionMatchScrutinee::CrossCall {
                    system,
                    command,
                    args,
                } => {
                    if validate_cross_call_like(
                        system,
                        command,
                        &[],
                        args,
                        validation,
                        ExplicitValidationScope {
                            system_field_types,
                            value_locals,
                            slot_locals,
                        },
                        active_calls,
                    )?
                    .is_none()
                    {
                        return Err("unsupported match in explicit-state fragment".to_owned());
                    }
                }
            }
            for arm in arms {
                let arm_value_locals = pattern_value_local_names(value_locals, &arm.pattern);
                if let Some(guard) = &arm.guard {
                    if !supports_state_expr(
                        guard,
                        Some(current_system),
                        system_fields,
                        system_field_types,
                        entity_specs,
                        &arm_value_locals,
                        slot_locals,
                    ) {
                        return Err("unsupported match guard in explicit-state fragment".to_owned());
                    }
                }
                validate_actions(
                    &arm.body,
                    validation,
                    ExplicitValidationScope {
                        system_field_types,
                        value_locals: &arm_value_locals,
                        slot_locals,
                    },
                    active_calls,
                )?;
            }
            Ok(value_locals.clone())
        }
    }
}

fn validate_cross_call_like(
    system: &str,
    command: &str,
    refs: &[String],
    args: &[IRExpr],
    validation: &ExplicitValidationCtx<'_, '_>,
    scope: ExplicitValidationScope<'_>,
    active_calls: &mut HashSet<(String, String)>,
) -> Result<Option<IRType>, String> {
    let caller_system = Some(validation.current_system);
    let system_fields = validation.system_fields;
    let system_field_types = scope.system_field_types;
    let entity_specs = validation.entity_specs;
    let steps = validation.steps;
    let step_indices = validation.step_indices;
    let value_locals = scope.value_locals;
    let slot_locals = scope.slot_locals;

    let Some(step_index) = step_indices.get(&(system.to_owned(), command.to_owned())) else {
        return Err("unsupported cross-call in explicit-state fragment".to_owned());
    };
    let callee = &steps[*step_index];
    if args.len() != callee.step.params.len()
        || (!refs.is_empty() && refs.len() != callee.store_param_count)
    {
        return Err("unsupported cross-call in explicit-state fragment".to_owned());
    }
    let call_key = (system.to_owned(), command.to_owned());
    if !active_calls.insert(call_key.clone()) {
        return Err("unsupported recursive cross-call in explicit-state fragment".to_owned());
    }
    let mut callee_value_locals = HashSet::new();
    let callee_field_types = field_types_with_params(system_field_types, &callee.step.params);
    for (arg, param) in args.iter().zip(&callee.step.params) {
        if !(supports_explicit_argument_type(&param.ty)
            || (callee.external && matches!(explicit_runtime_type(&param.ty), IRType::Int)))
            || !supports_state_expr(
                arg,
                caller_system,
                system_fields,
                system_field_types,
                entity_specs,
                value_locals,
                slot_locals,
            )
        {
            active_calls.remove(&call_key);
            return Err("unsupported cross-call in explicit-state fragment".to_owned());
        }
        callee_value_locals.insert(param.name.clone());
    }
    if !supports_state_expr(
        &callee.step.guard,
        Some(&callee.system),
        system_fields,
        &callee_field_types,
        entity_specs,
        &callee_value_locals,
        &HashMap::new(),
    ) {
        active_calls.remove(&call_key);
        return Err("unsupported cross-call in explicit-state fragment".to_owned());
    }
    let final_locals = match validate_actions(
        &callee.step.body,
        &ExplicitValidationCtx {
            current_system: &callee.system,
            system_fields,
            entity_specs,
            steps,
            step_indices,
        },
        ExplicitValidationScope {
            system_field_types: &callee_field_types,
            value_locals: &callee_value_locals,
            slot_locals: &HashMap::new(),
        },
        active_calls,
    ) {
        Ok(locals) => locals,
        Err(err) => {
            active_calls.remove(&call_key);
            return Err(err);
        }
    };
    let return_ty = if let Some(return_expr) = &callee.step.return_expr {
        if !supports_state_expr(
            return_expr,
            Some(&callee.system),
            system_fields,
            &callee_field_types,
            entity_specs,
            &final_locals,
            &HashMap::new(),
        ) {
            active_calls.remove(&call_key);
            return Err("unsupported cross-call return in explicit-state fragment".to_owned());
        }
        let Some(return_ty) = explicit_expr_type(return_expr)
            .cloned()
            .or_else(|| callee.return_type.clone())
        else {
            active_calls.remove(&call_key);
            return Err("unsupported cross-call return in explicit-state fragment".to_owned());
        };
        Some(return_ty)
    } else {
        None
    };
    active_calls.remove(&call_key);
    Ok(return_ty)
}

fn entity_index_for_binding_or_value_local(
    entity_specs: &[ExplicitEntitySpec<'_>],
    slot_locals: &HashMap<String, usize>,
    system_field_types: &HashMap<String, IRType>,
    value_locals: &HashSet<String>,
    target: &str,
) -> Option<usize> {
    slot_locals.get(target).copied().or_else(|| {
        if !value_locals.contains(target) {
            return None;
        }
        let Some(IRType::Entity { name }) = system_field_types.get(target) else {
            return None;
        };
        entity_specs
            .iter()
            .position(|candidate| candidate.name == *name)
    })
}

fn entity_spec_for_binding_or_value_local<'a>(
    entity_specs: &'a [ExplicitEntitySpec<'a>],
    slot_locals: &HashMap<String, usize>,
    system_field_types: &HashMap<String, IRType>,
    value_locals: &HashSet<String>,
    target: &str,
) -> Option<&'a ExplicitEntitySpec<'a>> {
    entity_index_for_binding_or_value_local(
        entity_specs,
        slot_locals,
        system_field_types,
        value_locals,
        target,
    )
    .and_then(|entity_index| entity_specs.get(entity_index))
}

/// One alternative of an operational action: the successor it reaches, or
/// the error raised while computing that alternative. Once evaluation has
/// branched, a failure belongs to the alternative that raised it, so a caller
/// selecting one alternative never inherits a sibling's fault.
type ExplicitBranch<T = ExplicitActionState> = Result<T, ExplicitError>;
/// The alternatives of an action, in their stable order. The outer error is a
/// failure before the action branched; it is common to every alternative.
type ExplicitBranches<T = ExplicitActionState> = Result<Vec<ExplicitBranch<T>>, ExplicitError>;

/// Append the alternatives computed inside one branch. A failure before they
/// branched becomes a single failing alternative at this position.
fn push_branches<T>(out: &mut Vec<ExplicitBranch<T>>, branches: ExplicitBranches<T>) {
    match branches {
        Ok(branches) => out.extend(branches),
        Err(error) => out.push(Err(error)),
    }
}

/// Prefix each successful alternative's evidence with `prefix`.
fn prefixed_branches(
    prefix: &ExplicitActionEvidence,
    branches: ExplicitBranches,
) -> ExplicitBranches {
    branches.map(|branches| {
        branches
            .into_iter()
            .map(|branch| {
                branch.map(|(next, locals, mut later)| {
                    let mut choices = prefix.clone();
                    choices.append(&mut later);
                    (next, locals, choices)
                })
            })
            .collect()
    })
}

/// Every successor of `actions`, or the first failing alternative in order.
/// Routes that need all alternatives (system verification, atomic callees
/// inside a single branch) keep this all-or-nothing view.
fn execute_actions(
    model: &ExplicitModel<'_>,
    state: ExplicitState,
    current_system: &str,
    actions: &[IRAction],
    value_locals: &HashMap<String, ExplicitValue>,
    slot_locals: &HashMap<String, ExplicitSlotBinding>,
) -> Result<Vec<ExplicitActionState>, ExplicitError> {
    execute_actions_branches(
        model,
        state,
        current_system,
        actions,
        value_locals,
        slot_locals,
    )?
    .into_iter()
    .collect()
}

/// The alternatives of `actions`, each with its own successor or failure.
fn execute_actions_branches(
    model: &ExplicitModel<'_>,
    state: ExplicitState,
    current_system: &str,
    actions: &[IRAction],
    value_locals: &HashMap<String, ExplicitValue>,
    slot_locals: &HashMap<String, ExplicitSlotBinding>,
) -> ExplicitBranches {
    if actions.is_empty() {
        return Ok(vec![Ok((
            state,
            value_locals.clone(),
            ExplicitActionEvidence::default(),
        ))]);
    }
    if let Some(receiver) = actions[0].atomic_update_receiver() {
        let count = actions
            .iter()
            .take_while(|action| action.atomic_update_receiver() == Some(receiver))
            .count();
        let next = match receiver {
            IRAtomicUpdateReceiver::Entity(_) => execute_selected_update_group(
                model,
                &state,
                current_system,
                &actions[..count],
                value_locals,
                slot_locals,
            ),
            IRAtomicUpdateReceiver::System => execute_flat_update_group(
                model,
                &state,
                current_system,
                &actions[..count],
                value_locals,
                slot_locals,
            ),
        }?;
        let Some(next) = next else {
            return Ok(Vec::new());
        };
        return execute_actions_branches(
            model,
            next,
            current_system,
            &actions[count..],
            value_locals,
            slot_locals,
        );
    }
    let mut out = Vec::new();
    for branch in execute_action(
        model,
        state,
        current_system,
        &actions[0],
        value_locals,
        slot_locals,
    )? {
        let (next_state, next_locals, choices) = match branch {
            Ok(branch) => branch,
            Err(error) => {
                out.push(Err(error));
                continue;
            }
        };
        let later = execute_actions_branches(
            model,
            next_state,
            current_system,
            &actions[1..],
            &next_locals,
            slot_locals,
        );
        push_branches(&mut out, prefixed_branches(&choices, later));
    }
    Ok(out)
}

fn execute_flat_update_group(
    model: &ExplicitModel<'_>,
    state: &ExplicitState,
    current_system: &str,
    actions: &[IRAction],
    value_locals: &HashMap<String, ExplicitValue>,
    slot_locals: &HashMap<String, ExplicitSlotBinding>,
) -> Result<Option<ExplicitState>, String> {
    let mut updates = Vec::new();
    for action in actions {
        let IRAction::ExprStmt {
            expr: IRExpr::BinOp { left, right, .. },
        } = action
        else {
            return Err("atomic update group contains a non-update".to_owned());
        };
        let AssignmentTarget::SystemField(index) = assignment_target(
            left,
            Some(current_system),
            &model.system_field_indices,
            &model.entity_specs,
            value_locals,
            slot_locals,
        )?
        else {
            return Err("flat update must target a system field".to_owned());
        };
        let value = eval_expr(
            state,
            right,
            Some(current_system),
            &model.system_field_indices,
            &model.entity_specs,
            value_locals,
            slot_locals,
        )?;
        if updates
            .iter()
            .any(|(prior, previous)| *prior == index && *previous != value)
        {
            return Ok(None);
        }
        updates.push((index, value));
    }
    let mut next = state.clone();
    for (index, value) in updates {
        next.system_values[index] = value;
    }
    Ok(Some(next))
}

/// A contiguous selected-entity update block is a simultaneous relation, not
/// a sequence of local assignments. Calls separate these blocks. Evaluate all
/// RHS values before writing, reject contradictory equalities, and enforce the
/// same FSM constraint as an entity action.
fn execute_selected_update_group(
    model: &ExplicitModel<'_>,
    state: &ExplicitState,
    current_system: &str,
    actions: &[IRAction],
    value_locals: &HashMap<String, ExplicitValue>,
    slot_locals: &HashMap<String, ExplicitSlotBinding>,
) -> Result<Option<ExplicitState>, String> {
    let mut target_slot = None;
    let mut updates = Vec::new();
    for action in actions {
        let IRAction::ExprStmt {
            expr: IRExpr::BinOp { left, right, .. },
        } = action
        else {
            unreachable!()
        };
        let AssignmentTarget::EntityField {
            binding,
            field_index,
        } = assignment_target(
            left,
            Some(current_system),
            &model.system_field_indices,
            &model.entity_specs,
            value_locals,
            slot_locals,
        )?
        else {
            return Err("selected update must target an entity field".to_owned());
        };
        let key = (binding.entity_index, binding.slot);
        if target_slot.is_some_and(|previous| previous != key) {
            return Err("selected update block must target one entity slot".to_owned());
        }
        target_slot = Some(key);
        let value = eval_expr(
            state,
            right,
            Some(current_system),
            &model.system_field_indices,
            &model.entity_specs,
            value_locals,
            slot_locals,
        )?;
        if updates
            .iter()
            .any(|(index, previous)| *index == field_index && *previous != value)
        {
            return Ok(None);
        }
        updates.push((field_index, value));
    }
    let (entity, slot) = target_slot.ok_or_else(|| "empty selected update block".to_owned())?;
    let original = &state.entity_slots[entity][slot];
    if !original.active
        || !fsm_updates_are_allowed(&model.entity_specs[entity], &original.values, &updates)
    {
        return Ok(None);
    }
    let mut next = state.clone();
    for (index, value) in updates {
        next.entity_slots[entity][slot].values[index] = value;
    }
    Ok(Some(next))
}

/// Contract fault raised by exact operation semantics. Faults are typed at
/// the site that detects them so a diagnostic's wording (or a user-chosen
/// operation name inside it) can never change how a verdict is classified.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ContractFault {
    ArgumentDomain,
    Precondition,
    ResultDomain,
    Postcondition,
    LocalRefinement,
    Assertion,
    LoopInvariant,
    LoopMeasure,
    Footprint,
    InactiveReference,
}

/// Error of exact operation execution. `fault` is `Some` only for a contract
/// fault detected by operation semantics; every other error (an unsupported
/// construct, a partial evaluation) carries `None` and is never a refutation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ExplicitError {
    pub(crate) message: String,
    pub(crate) fault: Option<ContractFault>,
}

impl ExplicitError {
    pub(crate) fn fault(kind: ContractFault, message: impl Into<String>) -> Self {
        Self {
            message: message.into(),
            fault: Some(kind),
        }
    }
}

impl From<String> for ExplicitError {
    fn from(message: String) -> Self {
        Self {
            message,
            fault: None,
        }
    }
}

impl From<&str> for ExplicitError {
    fn from(message: &str) -> Self {
        message.to_owned().into()
    }
}

impl From<ExplicitError> for String {
    fn from(error: ExplicitError) -> Self {
        error.message
    }
}

impl std::ops::Deref for ExplicitError {
    type Target = str;
    fn deref(&self) -> &str {
        &self.message
    }
}

impl std::fmt::Display for ExplicitError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.message)
    }
}

fn check_operational_local_refinement(
    ctx: ExplicitEvalCtx<'_, '_>,
    name: &str,
    mut ty: &IRType,
    value: &ExplicitValue,
) -> Result<(), ExplicitError> {
    let mut locals = ctx.value_locals.clone();
    locals.insert("$".into(), value.clone());
    locals.insert(name.into(), value.clone());
    while let IRType::Refinement { base, predicate } = ty {
        if !eval_bool_with_store_ranges(
            ExplicitEvalCtx {
                value_locals: &locals,
                ..ctx
            },
            predicate,
        )? {
            return Err(ExplicitError::fault(
                ContractFault::LocalRefinement,
                "local refinement is not satisfied",
            ));
        }
        ty = base;
    }
    Ok(())
}

/// Check a call argument against its declared (refined) parameter type before
/// the callee's `requires` or `when` is evaluated. Shared by process admission
/// and nested atomic calls so one domain-before-contract policy applies.
/// `holds` evaluates a refinement predicate with `$` bound to the value.
fn check_argument_domain(
    name: &str,
    ty: &IRType,
    value: &ExplicitValue,
    holds: &mut dyn FnMut(&IRExpr, &ExplicitValue) -> Result<bool, String>,
) -> Result<(), ExplicitError> {
    if let IRType::Refinement { base, predicate } = ty {
        check_argument_domain(name, base, value, holds)?;
        if !holds(predicate, value)? {
            return Err(ExplicitError::fault(
                ContractFault::ArgumentDomain,
                format!("argument `{name}` is outside its declared domain"),
            ));
        }
        return Ok(());
    }
    match (ty, value) {
        (IRType::Set { element }, ExplicitValue::Set(values)) => {
            for value in values {
                check_argument_domain(name, element, value, holds)?;
            }
        }
        (
            IRType::Map {
                key,
                value: value_ty,
            },
            ExplicitValue::Map(entries),
        ) => {
            for (k, v) in entries {
                check_argument_domain(name, key, k, holds)?;
                check_argument_domain(name, value_ty, v, holds)?;
            }
        }
        (IRType::Seq { element }, ExplicitValue::Seq(values)) => {
            for value in values {
                check_argument_domain(name, element, value, holds)?;
            }
        }
        (IRType::Tuple { elements }, ExplicitValue::Tuple(values)) => {
            for (ty, value) in elements.iter().zip(values) {
                check_argument_domain(name, ty, value, holds)?;
            }
        }
        (IRType::Record { fields, .. }, ExplicitValue::Record(values)) => {
            for field in fields {
                let value = values
                    .get(&field.name)
                    .ok_or("record argument is missing a declared field")?;
                check_argument_domain(name, &field.ty, value, holds)?;
            }
        }
        (
            IRType::Enum { variants, .. },
            ExplicitValue::Enum {
                variant, fields, ..
            },
        ) => {
            let variant = variants
                .iter()
                .find(|v| v.name == *variant)
                .ok_or("unknown argument variant")?;
            for field in &variant.fields {
                let value = fields
                    .iter()
                    .find(|(n, _)| n == &field.name)
                    .ok_or("enum argument is missing a declared payload")?;
                check_argument_domain(name, &field.ty, &value.1, holds)?;
            }
        }
        _ => {}
    }
    Ok(())
}

/// Validate an operation outcome against its declared result type and domain.
/// Shared by process completion and nested atomic calls, so an invalid result
/// cannot be published merely because an atomic wrapper discards it.
fn check_operation_result(
    return_type: Option<&IRType>,
    value: Option<&ExplicitValue>,
    holds: &mut dyn FnMut(&IRExpr, &ExplicitValue) -> Result<bool, String>,
) -> Result<(), ExplicitError> {
    match (return_type, value) {
        // Nothing is declared, so there is no result domain to violate.
        (None, _) => Ok(()),
        (Some(ty), Some(value)) if process::process_value_has_type(value, ty)? => {
            check_argument_domain("result", ty, value, holds)
        }
        (Some(_), _) => Err(ExplicitError::fault(
            ContractFault::ResultDomain,
            "operation completion is outside its declared result domain \
                             or is missing a required outcome",
        )),
    }
}

fn execute_action(
    model: &ExplicitModel<'_>,
    state: ExplicitState,
    current_system: &str,
    action: &IRAction,
    value_locals: &HashMap<String, ExplicitValue>,
    slot_locals: &HashMap<String, ExplicitSlotBinding>,
) -> ExplicitBranches {
    let local_ctx = ExplicitEvalCtx {
        state: &state,
        successor: None,
        current_system: Some(current_system),
        system_fields: &model.system_field_indices,
        entity_specs: &model.entity_specs,
        store_ranges: &HashMap::new(),
        value_locals,
        slot_locals,
    };
    match action {
        IRAction::UpdateGroup { ops } => {
            if !IRAction::valid_update_group(ops) {
                return Err("invalid atomic update group".into());
            }
            execute_actions_branches(model, state, current_system, ops, value_locals, slot_locals)
        }

        IRAction::ExprStmt {
            expr: IRExpr::Let { bindings, body, .. },
        } => {
            if !matches!(body.as_ref(), IRExpr::Tuple { elements, .. } if elements.is_empty()) {
                return Err("operational let must not discard an expression body".into());
            }
            let mut locals = value_locals.clone();
            for binding in bindings {
                let value = eval_expr(
                    &state,
                    &binding.expr,
                    Some(current_system),
                    &model.system_field_indices,
                    &model.entity_specs,
                    &locals,
                    slot_locals,
                )?;
                check_operational_local_refinement(
                    ExplicitEvalCtx {
                        value_locals: &locals,
                        ..local_ctx
                    },
                    &binding.name,
                    &binding.ty,
                    &value,
                )?;
                locals.insert(binding.name.clone(), value);
            }
            Ok(vec![Ok((state, locals, ExplicitActionEvidence::default()))])
        }
        IRAction::ExprStmt {
            expr: IRExpr::VarDecl { name, ty, init, .. },
        } => {
            let value = eval_expr(
                &state,
                init,
                Some(current_system),
                &model.system_field_indices,
                &model.entity_specs,
                value_locals,
                slot_locals,
            )?;
            check_operational_local_refinement(local_ctx, name, ty, &value)?;
            let mut locals = value_locals.clone();
            locals.insert(name.clone(), value);
            Ok(vec![Ok((state, locals, ExplicitActionEvidence::default()))])
        }
        IRAction::ExprStmt {
            expr: IRExpr::BinOp {
                op, left, right, ..
            },
        } if op == "OpAssign" => {
            let IRExpr::Var { name, ty, .. } = left.as_ref() else {
                return Err("atomic local assignment needs a variable".into());
            };
            if !value_locals.contains_key(name) {
                return Err("unprimed assignment is not an atomic local".into());
            }
            let value = eval_expr(
                &state,
                right,
                Some(current_system),
                &model.system_field_indices,
                &model.entity_specs,
                value_locals,
                slot_locals,
            )?;
            check_operational_local_refinement(local_ctx, name, ty, &value)?;
            let mut locals = value_locals.clone();
            locals.insert(name.clone(), value);
            Ok(vec![Ok((state, locals, ExplicitActionEvidence::default()))])
        }
        IRAction::ExprStmt { expr } => {
            let mut next = state;
            apply_assignment(
                &mut next,
                expr,
                Some(current_system),
                &model.system_field_indices,
                &model.entity_specs,
                value_locals,
                slot_locals,
            )?;
            Ok(vec![Ok((
                next,
                value_locals.clone(),
                ExplicitActionEvidence::default(),
            ))])
        }
        IRAction::Create { entity, fields, .. } => {
            let Some(&entity_index) = model.entity_indices.get(entity) else {
                return Err(ExplicitError::from(format!(
                    "unknown explicit-state entity `{entity}`"
                )));
            };
            let spec = &model.entity_specs[entity_index];
            for field in fields {
                if !spec.field_indices.contains_key(&field.name) {
                    return Err(ExplicitError::from(format!(
                        "unknown explicit-state field `{}`",
                        field.name
                    )));
                }
            }
            let mut out = Vec::new();
            for slot in 0..spec.slot_count {
                if state.entity_slots[entity_index][slot].active {
                    continue;
                }
                let mut value_options = vec![Vec::new()];
                for spec_field in &spec.fields {
                    let provided = fields
                        .iter()
                        .find(|field| field.name == spec_field.name)
                        .map(|field| {
                            eval_expr(
                                &state,
                                &field.value,
                                Some(current_system),
                                &model.system_field_indices,
                                &model.entity_specs,
                                value_locals,
                                slot_locals,
                            )
                        })
                        .transpose()?;
                    let values = field_create_values(spec_field, &spec.name, slot, provided)?;
                    let mut next_options = Vec::new();
                    for prefix in &value_options {
                        for value in &values {
                            let mut extended = prefix.clone();
                            extended.push(value.clone());
                            next_options.push(extended);
                        }
                    }
                    value_options = next_options;
                    if value_options.is_empty() {
                        break;
                    }
                }
                for values in value_options {
                    let mut next = state.clone();
                    next.entity_slots[entity_index][slot] = ExplicitEntitySlotState {
                        active: true,
                        values,
                    };
                    out.push(Ok((
                        next,
                        value_locals.clone(),
                        vec![op::Choice::Create {
                            created: op::EntitySlotRef::new(entity.clone(), slot),
                        }]
                        .into(),
                    )));
                }
            }
            Ok(out)
        }
        IRAction::Choose {
            var,
            entity,
            filter,
            ops,
        } => {
            let Some(&entity_index) = model.entity_indices.get(entity) else {
                return Err(ExplicitError::from(format!(
                    "unknown explicit-state entity `{entity}`"
                )));
            };
            let mut out = Vec::new();
            for slot in 0..model.entity_specs[entity_index].slot_count {
                if !state.entity_slots[entity_index][slot].active {
                    continue;
                }
                let mut nested_slots = slot_locals.clone();
                nested_slots.insert(var.clone(), ExplicitSlotBinding { entity_index, slot });
                // Each selectable slot is its own alternative.
                match eval_bool_with_locals(
                    &state,
                    filter,
                    Some(current_system),
                    &model.system_field_indices,
                    &model.entity_specs,
                    value_locals,
                    &nested_slots,
                ) {
                    Ok(true) => {}
                    Ok(false) => continue,
                    Err(error) => {
                        out.push(Err(error.into()));
                        continue;
                    }
                }
                let selected = ExplicitActionEvidence::from(vec![op::Choice::Choose {
                    binder: var.clone(),
                    selected: op::EntitySlotRef::new(entity.clone(), slot),
                }]);
                push_branches(
                    &mut out,
                    prefixed_branches(
                        &selected,
                        execute_actions_branches(
                            model,
                            state.clone(),
                            current_system,
                            ops,
                            value_locals,
                            &nested_slots,
                        ),
                    ),
                );
            }
            Ok(out)
        }
        IRAction::ForAll { var, entity, ops } => {
            let Some(&entity_index) = model.entity_indices.get(entity) else {
                return Err(ExplicitError::from(format!(
                    "unknown explicit-state entity `{entity}`"
                )));
            };
            let iterated = (0..model.entity_specs[entity_index].slot_count)
                .filter(|slot| state.entity_slots[entity_index][*slot].active)
                .map(|slot| op::EntitySlotRef::new(entity.clone(), slot))
                .collect::<Vec<_>>();
            let mut frontier: Vec<ExplicitBranch> = vec![Ok((
                state,
                value_locals.clone(),
                ExplicitActionEvidence::default(),
            ))];
            for selected in &iterated {
                let mut next_frontier = Vec::new();
                for branch in frontier {
                    let (frontier_state, frontier_locals, frontier_choices) = match branch {
                        Ok(branch) => branch,
                        Err(error) => {
                            next_frontier.push(Err(error));
                            continue;
                        }
                    };
                    let mut nested_slots = slot_locals.clone();
                    nested_slots.insert(
                        var.clone(),
                        ExplicitSlotBinding {
                            entity_index,
                            slot: selected.slot(),
                        },
                    );
                    push_branches(
                        &mut next_frontier,
                        prefixed_branches(
                            &frontier_choices,
                            execute_actions_branches(
                                model,
                                frontier_state,
                                current_system,
                                ops,
                                &frontier_locals,
                                &nested_slots,
                            ),
                        ),
                    );
                }
                frontier = next_frontier;
                if frontier.is_empty() {
                    return Ok(Vec::new());
                }
            }
            let iterated = ExplicitActionEvidence::from(vec![op::Choice::ForAll {
                binder: var.clone(),
                iterated,
            }]);
            prefixed_branches(&iterated, Ok(frontier))
        }
        IRAction::LetCrossCall {
            name,
            system,
            command,
            args,
        } => Ok(execute_cross_call_like_result(
            model,
            state,
            ExplicitCrossCall {
                system,
                command,
                refs: &[],
                args,
                caller_system: Some(current_system),
            },
            value_locals,
            slot_locals,
        )?
        .into_iter()
        .map(|branch| {
            let (next, result, choices) = branch?;
            let Some(result) = result else {
                return Err("unsupported LetCrossCall in explicit-state fragment".into());
            };
            let mut locals = value_locals.clone();
            locals.insert(name.clone(), result);
            Ok((next, locals, choices))
        })
        .collect()),
        IRAction::Apply {
            target,
            transition,
            refs,
            args,
        } => {
            if !slot_locals.contains_key(target) && model.step_by_key(target, transition).is_some()
            {
                return execute_cross_call_like(
                    model,
                    state,
                    ExplicitCrossCall {
                        system: target,
                        command: transition,
                        refs,
                        args,
                        caller_system: Some(current_system),
                    },
                    value_locals,
                    slot_locals,
                );
            }
            let target_bindings = if let Some(binding) = slot_locals.get(target) {
                vec![(*binding, Vec::new())]
            } else if let Some(ExplicitValue::SlotRef(selected)) = value_locals.get(target) {
                vec![(
                    explicit_slot_binding_for_ref(&model.entity_specs, selected)?,
                    Vec::new(),
                )]
            } else if let Some(&entity_index) = model.entity_indices.get(target) {
                let spec = &model.entity_specs[entity_index];
                (0..spec.slot_count)
                    .filter(|slot| state.entity_slots[entity_index][*slot].active)
                    .map(|slot| {
                        (
                            ExplicitSlotBinding { entity_index, slot },
                            vec![op::Choice::Choose {
                                binder: target.clone(),
                                selected: op::EntitySlotRef::new(target.clone(), slot),
                            }],
                        )
                    })
                    .collect::<Vec<_>>()
            } else {
                return Err("unsupported apply in explicit-state fragment".into());
            };

            let mut out = Vec::new();
            for (binding, choices) in target_bindings {
                // Each receiver binding is its own alternative.
                let fired = (|| -> Result<Option<ExplicitActionState>, ExplicitError> {
                    let spec = &model.entity_specs[binding.entity_index];
                    let Some(trans) = spec.transitions.get(transition) else {
                        return Err(ExplicitError::from(format!(
                            "unknown explicit-state transition `{}::{transition}`",
                            spec.name
                        )));
                    };
                    if args.len() != trans.params.len() || refs.len() != trans.refs.len() {
                        return Err("unsupported apply in explicit-state fragment".into());
                    }
                    // Actual references and arguments resolve against the
                    // caller's unchanged bindings; the action's scope holds
                    // only its own reference formals, so a formal never
                    // captures a same-named caller binding.
                    let mut transition_slot_locals = HashMap::new();
                    for (ref_name, decl) in refs.iter().zip(&trans.refs) {
                        let Some(ref_binding) = slot_locals.get(ref_name) else {
                            let Some(ExplicitValue::SlotRef(selected)) = value_locals.get(ref_name)
                            else {
                                return Err("unsupported apply in explicit-state fragment".into());
                            };
                            let ref_binding =
                                explicit_slot_binding_for_ref(&model.entity_specs, selected)?;
                            if model.entity_specs[ref_binding.entity_index].name != decl.entity {
                                return Err("unsupported apply in explicit-state fragment".into());
                            }
                            transition_slot_locals.insert(decl.name.clone(), ref_binding);
                            continue;
                        };
                        if model.entity_specs[ref_binding.entity_index].name != decl.entity {
                            return Err("unsupported apply in explicit-state fragment".into());
                        }
                        transition_slot_locals.insert(decl.name.clone(), *ref_binding);
                    }
                    let transition_args = trans
                        .params
                        .iter()
                        .zip(args.iter())
                        .map(|(param, arg)| {
                            Ok::<_, String>((
                                param.name.clone(),
                                eval_expr(
                                    &state,
                                    arg,
                                    Some(current_system),
                                    &model.system_field_indices,
                                    &model.entity_specs,
                                    value_locals,
                                    slot_locals,
                                )?,
                            ))
                        })
                        .collect::<Result<HashMap<_, _>, _>>()?;
                    let transition_locals = transition_value_locals(
                        state.entity_slots[binding.entity_index][binding.slot]
                            .values
                            .as_slice(),
                        spec,
                        &transition_args,
                    );
                    // The selected action's caller obligations precede its
                    // guard, on this receiver: declared domains, then
                    // `requires` in order. A failure is a fault of this
                    // alternative, never a filtered successor.
                    for param in &trans.params {
                        check_argument_domain(
                            &param.name,
                            &param.ty,
                            &transition_args[&param.name],
                            &mut |predicate, value| {
                                let mut bindings = transition_locals.clone();
                                bindings.insert("$".into(), value.clone());
                                eval_bool_with_locals(
                                    &state,
                                    predicate,
                                    Some(current_system),
                                    &model.system_field_indices,
                                    &model.entity_specs,
                                    &bindings,
                                    &transition_slot_locals,
                                )
                            },
                        )?;
                    }
                    for requirement in &trans.preconditions {
                        if !eval_bool_with_locals(
                            &state,
                            requirement,
                            Some(current_system),
                            &model.system_field_indices,
                            &model.entity_specs,
                            &transition_locals,
                            &transition_slot_locals,
                        )? {
                            return Err(ExplicitError::fault(
                                ContractFault::Precondition,
                                format!(
                                    "operation precondition failed: {}::{}",
                                    spec.name, trans.name
                                ),
                            ));
                        }
                    }
                    if !eval_bool_with_locals(
                        &state,
                        &trans.guard,
                        Some(current_system),
                        &model.system_field_indices,
                        &model.entity_specs,
                        &transition_locals,
                        &transition_slot_locals,
                    )? {
                        return Ok(None);
                    }
                    let mut next = state.clone();
                    let update_values = trans
                        .updates
                        .iter()
                        .map(|update| {
                            let index =
                                *spec.field_indices.get(&update.field).ok_or_else(|| {
                                    format!("unknown explicit-state field `{}`", update.field)
                                })?;
                            let value = eval_expr(
                                &next,
                                &update.value,
                                Some(current_system),
                                &model.system_field_indices,
                                &model.entity_specs,
                                &transition_locals,
                                &transition_slot_locals,
                            )?;
                            Ok::<_, String>((index, value))
                        })
                        .collect::<Result<Vec<_>, _>>()?;
                    if !fsm_updates_are_allowed(
                        spec,
                        next.entity_slots[binding.entity_index][binding.slot]
                            .values
                            .as_slice(),
                        &update_values,
                    ) {
                        return Ok(None);
                    }
                    for (index, value) in update_values {
                        next.entity_slots[binding.entity_index][binding.slot].values[index] = value;
                    }
                    if let Some(postcondition) = &trans.postcondition {
                        // Two-state: bare fields read admission (`state`), primed
                        // fields read this action's completion (`next`).
                        let (postcondition, primed) =
                            super::postconditions::split_states(postcondition)?;
                        let mut post_locals = transition_locals.clone();
                        let completion =
                            &next.entity_slots[binding.entity_index][binding.slot].values;
                        for field in primed {
                            let index = *spec
                                .field_indices
                                .get(&field)
                                .ok_or_else(|| format!("unknown explicit-state field `{field}`"))?;
                            post_locals.insert(
                                super::postconditions::post_local(&field),
                                completion[index].clone(),
                            );
                        }
                        if !eval_bool_with_locals(
                            &state,
                            &postcondition,
                            Some(current_system),
                            &model.system_field_indices,
                            &model.entity_specs,
                            &post_locals,
                            &transition_slot_locals,
                        )? {
                            // A fired transition violating its postcondition is a
                            // contract failure, never a filtered successor.
                            return Err(ExplicitError::fault(
                                ContractFault::Postcondition,
                                format!(
                                    "{}: {}::{}",
                                    crate::messages::OPERATION_POSTCONDITION_FAILED,
                                    spec.name,
                                    trans.name
                                ),
                            ));
                        }
                    }
                    Ok(Some((next, value_locals.clone(), choices.into())))
                })();
                match fired {
                    Ok(Some(successor)) => out.push(Ok(successor)),
                    Ok(None) => {}
                    Err(error) => out.push(Err(error)),
                }
            }
            Ok(out)
        }
        IRAction::CrossCall {
            system,
            command,
            args,
        } => execute_cross_call_like(
            model,
            state,
            ExplicitCrossCall {
                system,
                command,
                refs: &[],
                args,
                caller_system: Some(current_system),
            },
            value_locals,
            slot_locals,
        ),
        IRAction::Match { scrutinee, arms } => {
            let mut branches = Vec::new();
            match scrutinee {
                crate::ir::types::IRActionMatchScrutinee::Var { name } => {
                    let Some(value) = value_locals.get(name) else {
                        return Err("unsupported match in explicit-state fragment".into());
                    };
                    branches.push(Ok((
                        state,
                        value.clone(),
                        ExplicitActionEvidence::default(),
                    )));
                }
                crate::ir::types::IRActionMatchScrutinee::CrossCall {
                    system,
                    command,
                    args,
                } => {
                    for branch in execute_cross_call_like_result(
                        model,
                        state,
                        ExplicitCrossCall {
                            system,
                            command,
                            refs: &[],
                            args,
                            caller_system: Some(current_system),
                        },
                        value_locals,
                        slot_locals,
                    )? {
                        branches.push(branch.and_then(|(next, result, choices)| {
                            let Some(result) = result else {
                                return Err("unsupported match in explicit-state fragment".into());
                            };
                            Ok((next, result, choices))
                        }));
                    }
                }
            }
            let mut out = Vec::new();
            for branch in branches {
                let (branch_state, scrutinee_value, branch_choices) = match branch {
                    Ok(branch) => branch,
                    Err(error) => {
                        out.push(Err(error));
                        continue;
                    }
                };
                // Each selectable arm is its own alternative.
                for arm in arms {
                    if !pattern_matches(&scrutinee_value, &arm.pattern) {
                        continue;
                    }
                    let arm_value_locals =
                        pattern_value_locals(value_locals, &arm.pattern, &scrutinee_value);
                    if let Some(guard) = &arm.guard {
                        match eval_bool_with_locals(
                            &branch_state,
                            guard,
                            Some(current_system),
                            &model.system_field_indices,
                            &model.entity_specs,
                            &arm_value_locals,
                            slot_locals,
                        ) {
                            Ok(true) => {}
                            Ok(false) => continue,
                            Err(error) => {
                                out.push(Err(error.into()));
                                continue;
                            }
                        }
                    }
                    let arm_branches = prefixed_branches(
                        &branch_choices,
                        execute_actions_branches(
                            model,
                            branch_state.clone(),
                            current_system,
                            &arm.body,
                            &arm_value_locals,
                            slot_locals,
                        ),
                    )
                    .map(|branches| {
                        branches
                            .into_iter()
                            .map(|branch| {
                                branch.map(|(next, mut locals, choices)| {
                                    restore_pattern_value_locals(
                                        value_locals,
                                        &arm.pattern,
                                        &mut locals,
                                    );
                                    (next, locals, choices)
                                })
                            })
                            .collect()
                    });
                    push_branches(&mut out, arm_branches);
                }
            }
            Ok(out)
        }
    }
}

fn execute_cross_call_like(
    model: &ExplicitModel<'_>,
    state: ExplicitState,
    call: ExplicitCrossCall<'_>,
    value_locals: &HashMap<String, ExplicitValue>,
    slot_locals: &HashMap<String, ExplicitSlotBinding>,
) -> ExplicitBranches {
    Ok(
        execute_cross_call_like_result(model, state, call, value_locals, slot_locals)?
            .into_iter()
            .map(|branch| branch.map(|(state, _, choices)| (state, value_locals.clone(), choices)))
            .collect(),
    )
}

/// Check a command's two-state postcondition: bare names read `admission`
/// (and the invocation's locals), `field'` reads `completion`, `result` the
/// returned value. A violation is a contract failure, never a filtered outcome.
fn check_command_postcondition(
    model: &ExplicitModel<'_>,
    step: &ExplicitStepRef<'_>,
    admission: &ExplicitState,
    completion: &ExplicitState,
    locals: &HashMap<String, ExplicitValue>,
    result: Option<&ExplicitValue>,
) -> Result<(), ExplicitError> {
    let Some(postcondition) = &step.step.postcondition else {
        return Ok(());
    };
    let (postcondition, primed) = super::postconditions::split_states(postcondition)?;
    let mut bindings = locals.clone();
    if let Some(value) = result {
        bindings.insert("result".to_owned(), value.clone());
    }
    for field in primed {
        let index = *model
            .system_field_indices
            .get(&qualified_system_field_name(&step.system, &field))
            .ok_or_else(|| format!("unknown explicit-state system field `{field}`"))?;
        bindings.insert(
            super::postconditions::post_local(&field),
            completion.system_values[index].clone(),
        );
    }
    if eval_bool_with_locals(
        admission,
        &postcondition,
        Some(&step.system),
        &model.system_field_indices,
        &model.entity_specs,
        &bindings,
        &HashMap::new(),
    )? {
        Ok(())
    } else {
        Err(ExplicitError::fault(
            ContractFault::Postcondition,
            format!(
                "{}: {}::{}",
                crate::messages::OPERATION_POSTCONDITION_FAILED,
                step.system,
                step.step.name
            ),
        ))
    }
}

fn execute_cross_call_like_result(
    model: &ExplicitModel<'_>,
    state: ExplicitState,
    call: ExplicitCrossCall<'_>,
    value_locals: &HashMap<String, ExplicitValue>,
    slot_locals: &HashMap<String, ExplicitSlotBinding>,
) -> ExplicitBranches<(ExplicitState, Option<ExplicitValue>, ExplicitActionEvidence)> {
    let system = call.system;
    let command = call.command;
    let refs = call.refs;
    let args = call.args;
    let caller_system = call.caller_system;
    let callees = model.steps_by_key(system, command);
    if callees.is_empty() {
        return Err("unsupported cross-call in explicit-state fragment".into());
    }
    let mut out = Vec::new();
    for callee in callees {
        if args.len() != callee.step.params.len()
            || (!refs.is_empty() && refs.len() != callee.store_param_count)
        {
            return Err("unsupported cross-call in explicit-state fragment".into());
        }
        // Each callee is its own alternative: an admission failure belongs
        // to the callee that raised it.
        let slots = HashMap::new();
        let check = |expr: &IRExpr, locals: &HashMap<String, ExplicitValue>| {
            eval_bool_with_store_ranges(
                ExplicitEvalCtx {
                    state: &state,
                    successor: None,
                    current_system: Some(&callee.system),
                    system_fields: &model.system_field_indices,
                    entity_specs: &model.entity_specs,
                    store_ranges: &model.callee_store_ranges,
                    value_locals: locals,
                    slot_locals: &slots,
                },
                expr,
            )
        };
        let admitted = (|| -> Result<Option<HashMap<String, ExplicitValue>>, ExplicitError> {
            let callee_bindings = callee
                .step
                .params
                .iter()
                .zip(args.iter())
                .map(|(param, arg)| {
                    Ok::<_, String>((
                        param.name.clone(),
                        eval_expr(
                            &state,
                            arg,
                            caller_system,
                            &model.system_field_indices,
                            &model.entity_specs,
                            value_locals,
                            slot_locals,
                        )?,
                    ))
                })
                .collect::<Result<HashMap<_, _>, _>>()?;
            for param in &callee.step.params {
                check_argument_domain(
                    &param.name,
                    &param.ty,
                    &callee_bindings[&param.name],
                    &mut |predicate, value| {
                        let mut bindings = callee_bindings.clone();
                        bindings.insert("$".into(), value.clone());
                        check(predicate, &bindings)
                    },
                )?;
            }
            for requirement in &callee.step.preconditions {
                if !check(requirement, &callee_bindings)? {
                    return Err(ExplicitError::fault(
                        ContractFault::Precondition,
                        format!("operation precondition failed: {system}::{command}"),
                    ));
                }
            }
            if !check(&callee.step.guard, &callee_bindings)? {
                return Ok(None);
            }
            Ok(Some(callee_bindings))
        })();
        let callee_bindings = match admitted {
            Ok(Some(bindings)) => bindings,
            Ok(None) => continue,
            Err(error) => {
                out.push(Err(error));
                continue;
            }
        };
        let outcomes = match execute_actions_branches(
            model,
            state.clone(),
            &callee.system,
            &callee.step.body,
            &callee_bindings,
            &HashMap::new(),
        ) {
            Ok(outcomes) => outcomes,
            Err(error) => {
                out.push(Err(error));
                continue;
            }
        };
        for branch in outcomes {
            let completed = branch.and_then(|(mut next, callee_locals, mut choices)| {
                let result = callee
                    .step
                    .return_expr
                    .as_ref()
                    .map(|expr| {
                        match eval_expr(
                            &next,
                            expr,
                            Some(&callee.system),
                            &model.system_field_indices,
                            &model.entity_specs,
                            &callee_locals,
                            &HashMap::new(),
                        ) {
                            Ok(value) => Ok(Some(value)),
                            Err(err) if err == "empty explicit-state choose domain" => Ok(None),
                            Err(err) => Err(err),
                        }
                    })
                    .transpose()?
                    .flatten();
                if callee.step.return_expr.is_some() && result.is_none() {
                    return Ok(None);
                }
                check_operation_result(
                    callee.return_type.as_ref(),
                    result.as_ref(),
                    &mut |predicate, candidate| {
                        let mut bindings = callee_locals.clone();
                        bindings.insert("$".into(), candidate.clone());
                        bindings.insert("result".into(), candidate.clone());
                        eval_bool_with_locals(
                            &next,
                            predicate,
                            Some(&callee.system),
                            &model.system_field_indices,
                            &model.entity_specs,
                            &bindings,
                            &HashMap::new(),
                        )
                    },
                )?;
                check_command_postcondition(
                    model,
                    callee,
                    &state,
                    &next,
                    &callee_locals,
                    result.as_ref(),
                )?;
                next.completions.record_call(system, command, || {
                    callee
                        .step
                        .params
                        .iter()
                        .map(|p| {
                            callee_bindings
                                .get(&p.name)
                                .cloned()
                                .ok_or_else(|| format!("missing observed argument {}", p.name))
                        })
                        .collect()
                })?;
                if callee.external {
                    let args = callee
                        .step
                        .params
                        .iter()
                        .map(|param| witness_value(&callee_bindings[&param.name]))
                        .collect::<Vec<_>>();
                    choices
                        .observations
                        .push(super::walkers::extern_call_observation(
                            system, command, &args,
                        ));
                }
                Ok(Some((next, result, choices)))
            });
            match completed {
                Ok(Some(successor)) => out.push(Ok(successor)),
                Ok(None) => {}
                Err(error) => out.push(Err(error)),
            }
        }
    }
    Ok(out)
}
fn pattern_matches(value: &ExplicitValue, pattern: &crate::ir::types::IRPattern) -> bool {
    match pattern {
        crate::ir::types::IRPattern::PWild | crate::ir::types::IRPattern::PVar { .. } => true,
        crate::ir::types::IRPattern::PCtor { name, fields } => {
            let ExplicitValue::Enum {
                variant,
                fields: value_fields,
                ..
            } = value
            else {
                return false;
            };
            variant == name
                && fields.iter().all(|field_pat| {
                    value_fields
                        .iter()
                        .find(|(field_name, _)| field_name == &field_pat.name)
                        .is_some_and(|(_, field_value)| {
                            pattern_matches(field_value, &field_pat.pattern)
                        })
                })
        }
        crate::ir::types::IRPattern::POr { left, right } => {
            pattern_matches(value, left) || pattern_matches(value, right)
        }
    }
}

fn pattern_value_local_names(
    value_locals: &HashSet<String>,
    pattern: &crate::ir::types::IRPattern,
) -> HashSet<String> {
    let mut out = value_locals.clone();
    collect_pattern_value_local_names(pattern, &mut out);
    out
}

fn collect_pattern_value_local_names(
    pattern: &crate::ir::types::IRPattern,
    out: &mut HashSet<String>,
) {
    match pattern {
        crate::ir::types::IRPattern::PVar { name } => {
            out.insert(name.clone());
        }
        crate::ir::types::IRPattern::POr { left, right } => {
            collect_pattern_value_local_names(left, out);
            collect_pattern_value_local_names(right, out);
        }
        crate::ir::types::IRPattern::PCtor { fields, .. } => {
            for field in fields {
                collect_pattern_value_local_names(&field.pattern, out);
            }
        }
        crate::ir::types::IRPattern::PWild => {}
    }
}

fn restore_pattern_value_locals(
    previous: &HashMap<String, ExplicitValue>,
    pattern: &crate::ir::types::IRPattern,
    current: &mut HashMap<String, ExplicitValue>,
) {
    super::encode::restore_pattern_bindings(previous, pattern, current);
}

fn pattern_value_locals(
    value_locals: &HashMap<String, ExplicitValue>,
    pattern: &crate::ir::types::IRPattern,
    value: &ExplicitValue,
) -> HashMap<String, ExplicitValue> {
    let mut out = value_locals.clone();
    bind_pattern_value_locals(pattern, value, &mut out);
    out
}

fn bind_pattern_value_locals(
    pattern: &crate::ir::types::IRPattern,
    value: &ExplicitValue,
    out: &mut HashMap<String, ExplicitValue>,
) {
    match pattern {
        crate::ir::types::IRPattern::PVar { name } => {
            out.insert(name.clone(), value.clone());
        }
        crate::ir::types::IRPattern::POr { left, right } => {
            bind_pattern_value_locals(left, value, out);
            bind_pattern_value_locals(right, value, out);
        }
        crate::ir::types::IRPattern::PCtor { fields, .. } => {
            let ExplicitValue::Enum {
                fields: value_fields,
                ..
            } = value
            else {
                return;
            };
            for field in fields {
                if let Some((_, field_value)) = value_fields
                    .iter()
                    .find(|(field_name, _)| field_name == &field.name)
                {
                    bind_pattern_value_locals(&field.pattern, field_value, out);
                }
            }
        }
        crate::ir::types::IRPattern::PWild => {}
    }
}

fn fsm_updates_are_allowed(
    spec: &ExplicitEntitySpec<'_>,
    old_values: &[ExplicitValue],
    update_values: &[(usize, ExplicitValue)],
) -> bool {
    for fsm in &spec.fsm_decls {
        let Some(&field_index) = spec.field_indices.get(&fsm.field) else {
            continue;
        };
        let Some((_, new_value)) = update_values
            .iter()
            .find(|(index, _)| *index == field_index)
        else {
            continue;
        };
        let Some(old_value) = old_values.get(field_index) else {
            continue;
        };
        if old_value == new_value {
            continue;
        }
        let (
            ExplicitValue::Enum {
                enum_name: old_enum,
                variant: old_variant,
                ..
            },
            ExplicitValue::Enum {
                enum_name: new_enum,
                variant: new_variant,
                ..
            },
        ) = (old_value, new_value)
        else {
            return false;
        };
        if old_enum != &fsm.enum_name || new_enum != &fsm.enum_name {
            return false;
        }
        if !fsm
            .transitions
            .iter()
            .any(|transition| transition.from == *old_variant && transition.to == *new_variant)
        {
            return false;
        }
    }
    true
}

fn transition_value_locals(
    slot_values: &[ExplicitValue],
    spec: &ExplicitEntitySpec<'_>,
    transition_args: &HashMap<String, ExplicitValue>,
) -> HashMap<String, ExplicitValue> {
    let mut locals = transition_args.clone();
    for (field, value) in spec.fields.iter().zip(slot_values.iter()) {
        locals.insert(field.name.clone(), value.clone());
    }
    locals
}

fn apply_assignment(
    state: &mut ExplicitState,
    expr: &IRExpr,
    current_system: Option<&str>,
    system_fields: &HashMap<String, usize>,
    entity_specs: &[ExplicitEntitySpec<'_>],
    value_locals: &HashMap<String, ExplicitValue>,
    slot_locals: &HashMap<String, ExplicitSlotBinding>,
) -> Result<(), String> {
    let IRExpr::BinOp { left, right, .. } = expr else {
        return Err("explicit-state step action must be an assignment equality".to_owned());
    };
    let value = eval_expr(
        state,
        right,
        current_system,
        system_fields,
        entity_specs,
        value_locals,
        slot_locals,
    )?;
    match assignment_target(
        left,
        current_system,
        system_fields,
        entity_specs,
        value_locals,
        slot_locals,
    )? {
        AssignmentTarget::SystemField(index) => {
            state.system_values[index] = value;
        }
        AssignmentTarget::EntityField {
            binding,
            field_index,
        } => {
            state.entity_slots[binding.entity_index][binding.slot].values[field_index] = value;
        }
    }
    Ok(())
}

enum AssignmentTarget {
    SystemField(usize),
    EntityField {
        binding: ExplicitSlotBinding,
        field_index: usize,
    },
}

fn assignment_target(
    expr: &IRExpr,
    current_system: Option<&str>,
    system_fields: &HashMap<String, usize>,
    entity_specs: &[ExplicitEntitySpec<'_>],
    value_locals: &HashMap<String, ExplicitValue>,
    slot_locals: &HashMap<String, ExplicitSlotBinding>,
) -> Result<AssignmentTarget, String> {
    let IRExpr::Prime { expr, .. } = expr else {
        return Err(
            "explicit-state assignment target must be a primed system or entity field".to_owned(),
        );
    };

    match expr.as_ref() {
        IRExpr::Var { name, .. } => {
            let index = resolve_system_field_index(name, current_system, system_fields)
                .ok_or_else(|| format!("unknown explicit-state field `{name}`"))?;
            Ok(AssignmentTarget::SystemField(index))
        }
        IRExpr::Field {
            expr: owner, field, ..
        } => {
            let IRExpr::Var { name, .. } = owner.as_ref() else {
                return Err(
                    "explicit-state assignment target must be a primed system or entity field"
                        .to_owned(),
                );
            };
            let binding = if let Some(binding) = slot_locals.get(name) {
                *binding
            } else if let Some(ExplicitValue::SlotRef(selected)) = value_locals.get(name) {
                explicit_slot_binding_for_ref(entity_specs, selected)?
            } else {
                return Err(format!("unknown explicit-state slot binding `{name}`"));
            };
            let spec = &entity_specs[binding.entity_index];
            let field_index = *spec
                .field_indices
                .get(field)
                .ok_or_else(|| format!("unknown explicit-state field `{field}`"))?;
            Ok(AssignmentTarget::EntityField {
                binding,
                field_index,
            })
        }
        _ => Err(
            "explicit-state assignment target must be a primed system or entity field".to_owned(),
        ),
    }
}

fn supports_assignment_target(
    expr: &IRExpr,
    current_system: Option<&str>,
    system_fields: &HashMap<String, usize>,
    entity_specs: &[ExplicitEntitySpec<'_>],
    value_locals: &HashSet<String>,
    slot_locals: &HashMap<String, usize>,
) -> bool {
    let IRExpr::Prime { expr, .. } = expr else {
        return false;
    };
    match expr.as_ref() {
        IRExpr::Var { name, .. } => {
            resolve_system_field_index(name, current_system, system_fields).is_some()
        }
        IRExpr::Field {
            expr: owner, field, ..
        } => {
            let IRExpr::Var { name, .. } = owner.as_ref() else {
                return false;
            };
            if let Some(entity_index) = slot_locals.get(name) {
                return entity_specs
                    .get(*entity_index)
                    .is_some_and(|spec| spec.field_indices.contains_key(field));
            }
            value_locals.contains(name)
        }
        _ => false,
    }
}

fn explicit_expr_type(expr: &IRExpr) -> Option<&IRType> {
    match expr {
        IRExpr::Lit { ty, .. }
        | IRExpr::Var { ty, .. }
        | IRExpr::BinOp { ty, .. }
        | IRExpr::UnOp { ty, .. }
        | IRExpr::Field { ty, .. }
        | IRExpr::App { ty, .. }
        | IRExpr::Tuple { ty, .. }
        | IRExpr::MapLit { ty, .. }
        | IRExpr::MapUpdate { ty, .. }
        | IRExpr::SetLit { ty, .. }
        | IRExpr::SeqLit { ty, .. }
        | IRExpr::Index { ty, .. }
        | IRExpr::Choose { ty, .. }
        | IRExpr::Lam { param_type: ty, .. } => Some(ty),
        IRExpr::Card { .. } => Some(&IRType::Int),
        IRExpr::IfElse {
            then_body: body, ..
        }
        | IRExpr::Let { body, .. }
        | IRExpr::Prime { expr: body, .. } => explicit_expr_type(body),
        IRExpr::Match { arms, .. } => arms.first().and_then(|arm| explicit_expr_type(&arm.body)),
        IRExpr::Ctor { .. } => None,
        _ => None,
    }
}

fn product_type_has_field(ty: &IRType, field: &str) -> bool {
    match ty {
        IRType::Tuple { elements } => {
            crate::ir::types::tuple_field_index(field).is_some_and(|i| i < elements.len())
        }
        IRType::Record { fields, .. } => fields.iter().any(|item| item.name == field),
        IRType::Enum { variants, .. } => variants
            .iter()
            .any(|variant| variant.fields.iter().any(|item| item.name == field)),
        _ => false,
    }
}

fn fieldless_enum_variant_value(
    variant_name: &str,
    entity_specs: &[ExplicitEntitySpec<'_>],
) -> Option<ExplicitValue> {
    let mut matches = entity_specs
        .iter()
        .flat_map(|spec| spec.fields.iter())
        // abide-audit: allow-silent-fallback -- iterator intentionally projects supported variants and drops nonmatching shapes
        .filter_map(|field| {
            let IRType::Enum { name, variants } = &field.ty else {
                return None;
            };
            variants
                .iter()
                .find(|variant| variant.name == variant_name && variant.fields.is_empty())
                .map(|variant| ExplicitValue::Enum {
                    enum_name: name.clone(),
                    variant: variant.name.clone(),
                    fields: vec![],
                })
        });
    let first = matches.next()?;
    matches.next().is_none().then_some(first)
}

fn fieldless_enum_variant_value_for_type(
    variant_name: &str,
    expected_ty: Option<&IRType>,
) -> Option<ExplicitValue> {
    let Some(IRType::Enum { name, variants }) = expected_ty else {
        return None;
    };
    variants
        .iter()
        .find(|variant| variant.name == variant_name && variant.fields.is_empty())
        .map(|variant| ExplicitValue::Enum {
            enum_name: name.clone(),
            variant: variant.name.clone(),
            fields: vec![],
        })
}

fn supports_state_expr(
    expr: &IRExpr,
    current_system: Option<&str>,
    system_fields: &HashMap<String, usize>,
    system_field_types: &HashMap<String, IRType>,
    entity_specs: &[ExplicitEntitySpec<'_>],
    value_locals: &HashSet<String>,
    slot_locals: &HashMap<String, usize>,
) -> bool {
    let supported = |e: &IRExpr| {
        supports_state_expr(
            e,
            current_system,
            system_fields,
            system_field_types,
            entity_specs,
            value_locals,
            slot_locals,
        )
    };
    if let Some((_, arg)) = recursive_domain_call(expr) {
        return supported(arg);
    }
    match expr {
        IRExpr::SetLit { elements, .. } => elements.iter().all(supported),
        IRExpr::MapLit { entries, .. } => entries.iter().all(|(k, v)| supported(k) && supported(v)),
        IRExpr::MapUpdate {
            map, key, value, ..
        } => supported(map) && supported(key) && supported(value),
        IRExpr::BinOp {
            op, left, right, ..
        } if op == "OpMapHas" => supported(left) && supported(right),
        IRExpr::UnOp { op, operand, .. } if op == "OpMapDomain" => supported(operand),
        IRExpr::Assert { expr, .. } => supports_state_expr(
            expr,
            current_system,
            system_fields,
            system_field_types,
            entity_specs,
            value_locals,
            slot_locals,
        ),
        IRExpr::Lit { value, .. } => {
            matches!(
                value,
                LitVal::Bool { .. }
                    | LitVal::Int { .. }
                    | LitVal::BigInt { .. }
                    | LitVal::Real { .. }
                    | LitVal::Float { .. }
                    | LitVal::Str { .. }
            )
        }
        IRExpr::Ctor { args, .. } => args.iter().all(|(_, arg)| {
            supports_state_expr(
                arg,
                current_system,
                system_fields,
                system_field_types,
                entity_specs,
                value_locals,
                slot_locals,
            )
        }),
        IRExpr::Tuple { elements, .. } | IRExpr::SeqLit { elements, .. } => {
            elements.iter().all(|element| {
                supports_state_expr(
                    element,
                    current_system,
                    system_fields,
                    system_field_types,
                    entity_specs,
                    value_locals,
                    slot_locals,
                )
            })
        }
        IRExpr::Var { name, .. } => {
            resolve_system_field_index(name, current_system, system_fields).is_some()
                || value_locals.contains(name)
                || slot_locals.contains_key(name)
                || fieldless_enum_variant_value(name, entity_specs).is_some()
                || fieldless_enum_variant_value_for_type(name, explicit_expr_type(expr)).is_some()
        }
        IRExpr::Field { expr, field, .. } => match expr.as_ref() {
            IRExpr::Var { name, .. } => {
                slot_locals
                    .get(name)
                    .and_then(|entity_index| entity_specs.get(*entity_index))
                    .is_some_and(|spec| spec.field_indices.contains_key(field))
                    || (value_locals.contains(name)
                        && entity_specs
                            .iter()
                            .any(|spec| spec.field_indices.contains_key(field)))
                    || resolve_system_field_type(name, current_system, system_field_types)
                        .is_some_and(|ty| product_type_has_field(ty, field))
                    || explicit_expr_type(expr).is_some_and(|ty| product_type_has_field(ty, field))
            }
            _ => {
                explicit_expr_type(expr).is_some_and(|ty| product_type_has_field(ty, field))
                    && supports_state_expr(
                        expr,
                        current_system,
                        system_fields,
                        system_field_types,
                        entity_specs,
                        value_locals,
                        slot_locals,
                    )
            }
        },
        IRExpr::Index { map, key, .. } if is_sequence_expr(map) => {
            supports_state_expr(
                map,
                current_system,
                system_fields,
                system_field_types,
                entity_specs,
                value_locals,
                slot_locals,
            ) && supports_state_expr(
                key,
                current_system,
                system_fields,
                system_field_types,
                entity_specs,
                value_locals,
                slot_locals,
            )
        }
        IRExpr::Index { map, key, .. } => match map.as_ref() {
            IRExpr::Var {
                ty: IRType::Set { element },
                ..
            } if matches!(element.as_ref(), IRType::Entity { .. }) => {
                // Store membership survives Boolean simplification independently
                // of a quantifier guard. Evaluation requires an actual named range.
                explicit_expr_type(key) == Some(element.as_ref())
                    && supports_state_expr(
                        key,
                        current_system,
                        system_fields,
                        system_field_types,
                        entity_specs,
                        value_locals,
                        slot_locals,
                    )
            }
            IRExpr::SetLit { elements, .. } => {
                supports_state_expr(
                    key,
                    current_system,
                    system_fields,
                    system_field_types,
                    entity_specs,
                    value_locals,
                    slot_locals,
                ) && elements.iter().all(|element| {
                    supports_state_expr(
                        element,
                        current_system,
                        system_fields,
                        system_field_types,
                        entity_specs,
                        value_locals,
                        slot_locals,
                    )
                })
            }
            IRExpr::MapLit { entries, .. } => {
                supports_state_expr(
                    key,
                    current_system,
                    system_fields,
                    system_field_types,
                    entity_specs,
                    value_locals,
                    slot_locals,
                ) && entries.iter().all(|(entry_key, entry_value)| {
                    supports_state_expr(
                        entry_key,
                        current_system,
                        system_fields,
                        system_field_types,
                        entity_specs,
                        value_locals,
                        slot_locals,
                    ) && supports_state_expr(
                        entry_value,
                        current_system,
                        system_fields,
                        system_field_types,
                        entity_specs,
                        value_locals,
                        slot_locals,
                    )
                })
            }
            IRExpr::SetComp { .. } => {
                supports_state_expr(
                    key,
                    current_system,
                    system_fields,
                    system_field_types,
                    entity_specs,
                    value_locals,
                    slot_locals,
                ) && supports_cardinality_expr(
                    map,
                    current_system,
                    system_fields,
                    system_field_types,
                    entity_specs,
                    value_locals,
                    slot_locals,
                )
            }
            _ if matches!(
                explicit_expr_type(map),
                Some(IRType::Map { .. } | IRType::Set { .. })
            ) =>
            {
                supported(map) && supported(key)
            }
            _ => false,
        },
        IRExpr::BinOp {
            op, left, right, ..
        } => {
            if matches!(op.as_str(), "==" | "OpEq" | "!=" | "OpNEq")
                && supports_finite_set_expr(
                    left,
                    current_system,
                    system_fields,
                    system_field_types,
                    entity_specs,
                    value_locals,
                    slot_locals,
                )
                && supports_finite_set_expr(
                    right,
                    current_system,
                    system_fields,
                    system_field_types,
                    entity_specs,
                    value_locals,
                    slot_locals,
                )
            {
                return true;
            }
            if matches!(op.as_str(), "OpSetSubset" | "OpDisjoint") {
                if [left, right]
                    .iter()
                    .all(|side| matches!(explicit_expr_type(side), Some(IRType::Set { .. })))
                {
                    return supported(left) && supported(right);
                }
                return supports_finite_set_literal_expr(
                    left,
                    current_system,
                    system_fields,
                    system_field_types,
                    entity_specs,
                    value_locals,
                    slot_locals,
                ) && supports_finite_set_literal_expr(
                    right,
                    current_system,
                    system_fields,
                    system_field_types,
                    entity_specs,
                    value_locals,
                    slot_locals,
                );
            }
            if matches!(op.as_str(), "==" | "OpEq" | "!=" | "OpNEq")
                && supports_finite_set_expr(
                    left,
                    current_system,
                    system_fields,
                    system_field_types,
                    entity_specs,
                    value_locals,
                    slot_locals,
                )
                && supports_finite_set_expr(
                    right,
                    current_system,
                    system_fields,
                    system_field_types,
                    entity_specs,
                    value_locals,
                    slot_locals,
                )
            {
                return true;
            }
            matches!(
                op.as_str(),
                "==" | "OpEq"
                    | "!="
                    | "OpNEq"
                    | "<"
                    | "OpLt"
                    | "<="
                    | "OpLe"
                    | ">"
                    | "OpGt"
                    | ">="
                    | "OpGe"
                    | "+"
                    | "OpAdd"
                    | "OpSeqConcat"
                    | "OpSeqPrefix"
                    | "OpSeqSuffix"
                    | "OpSeqContains"
                    | "-"
                    | "OpSub"
                    | "*"
                    | "OpMul"
                    | "/"
                    | "OpDiv"
                    | "%"
                    | "OpMod"
                    | "and"
                    | "&&"
                    | "OpAnd"
                    | "or"
                    | "||"
                    | "OpOr"
                    | "implies"
                    | "=>"
                    | "OpImplies"
            ) && supports_state_expr(
                left,
                current_system,
                system_fields,
                system_field_types,
                entity_specs,
                value_locals,
                slot_locals,
            ) && supports_state_expr(
                right,
                current_system,
                system_fields,
                system_field_types,
                entity_specs,
                value_locals,
                slot_locals,
            )
        }
        IRExpr::UnOp { op, operand, .. } => {
            matches!(
                op.as_str(),
                "not" | "!" | "OpNot" | "-" | "OpNeg" | "OpSeqHead" | "OpSeqTail"
            ) && supports_state_expr(
                operand,
                current_system,
                system_fields,
                system_field_types,
                entity_specs,
                value_locals,
                slot_locals,
            )
        }
        IRExpr::Card { expr, .. } => supports_cardinality_expr(
            expr,
            current_system,
            system_fields,
            system_field_types,
            entity_specs,
            value_locals,
            slot_locals,
        ),
        IRExpr::Let { bindings, body, .. } => {
            let mut nested_value_locals = value_locals.clone();
            for binding in bindings {
                if !supports_state_expr(
                    &binding.expr,
                    current_system,
                    system_fields,
                    system_field_types,
                    entity_specs,
                    &nested_value_locals,
                    slot_locals,
                ) {
                    return false;
                }
                nested_value_locals.insert(binding.name.clone());
            }
            supports_state_expr(
                body,
                current_system,
                system_fields,
                system_field_types,
                entity_specs,
                &nested_value_locals,
                slot_locals,
            )
        }
        IRExpr::IfElse {
            cond,
            then_body,
            else_body: Some(else_body),
            ..
        } => {
            supports_state_expr(
                cond,
                current_system,
                system_fields,
                system_field_types,
                entity_specs,
                value_locals,
                slot_locals,
            ) && supports_state_expr(
                then_body,
                current_system,
                system_fields,
                system_field_types,
                entity_specs,
                value_locals,
                slot_locals,
            ) && supports_state_expr(
                else_body,
                current_system,
                system_fields,
                system_field_types,
                entity_specs,
                value_locals,
                slot_locals,
            )
        }
        IRExpr::Aggregate {
            var,
            domain,
            body,
            in_filter,
            ..
        } if matches!(explicit_expr_type(body), Some(IRType::Float)) => {
            let mut locals = value_locals.clone();
            let mut slots = slot_locals.clone();
            if let IRType::Entity { name } = domain {
                let Some(index) = entity_specs.iter().position(|spec| spec.name == *name) else {
                    return false;
                };
                locals.remove(var);
                slots.insert(var.clone(), index);
            } else if finite_values_for_type(domain).is_ok() {
                slots.remove(var);
                locals.insert(var.clone());
            } else {
                return false;
            }
            std::iter::once(body).chain(in_filter).all(|term| {
                supports_state_expr(
                    term,
                    current_system,
                    system_fields,
                    system_field_types,
                    entity_specs,
                    &locals,
                    &slots,
                )
            })
        }
        IRExpr::Aggregate {
            kind: crate::ir::types::IRAggKind::Sum,
            var,
            domain: IRType::Entity { name },
            body,
            in_filter: None,
            ..
        } if matches!(
            super::property::expr_type(body).map(explicit_runtime_type),
            Some(IRType::Int)
        ) =>
        {
            let Some(index) = entity_specs.iter().position(|spec| &spec.name == name) else {
                return false;
            };
            let mut slots = slot_locals.clone();
            slots.insert(var.clone(), index);
            supports_state_expr(
                body,
                current_system,
                system_fields,
                system_field_types,
                entity_specs,
                value_locals,
                &slots,
            )
        }
        IRExpr::Forall {
            var,
            domain: IRType::Int,
            body,
            ..
        } if guarded_integer_forall(var, body).is_some()
            || collection_forall::domain(var, body).is_some() =>
        {
            let mut values = value_locals.clone();
            values.insert(var.clone());
            let mut slots = slot_locals.clone();
            slots.remove(var);
            supports_state_expr(
                body,
                current_system,
                system_fields,
                system_field_types,
                entity_specs,
                &values,
                &slots,
            )
        }
        IRExpr::Forall {
            var, domain, body, ..
        }
        | IRExpr::Exists {
            var, domain, body, ..
        }
        | IRExpr::One {
            var, domain, body, ..
        }
        | IRExpr::Lone {
            var, domain, body, ..
        } => match domain {
            IRType::Entity { name } if entity_specs.iter().any(|spec| spec.name == *name) => {
                let Some((entity_index, _)) = entity_specs
                    .iter()
                    .enumerate()
                    .find(|(_, spec)| spec.name == *name)
                else {
                    return false;
                };
                let mut nested_slot_locals = slot_locals.clone();
                nested_slot_locals.insert(var.clone(), entity_index);
                supports_state_expr(
                    body,
                    current_system,
                    system_fields,
                    system_field_types,
                    entity_specs,
                    value_locals,
                    &nested_slot_locals,
                )
            }
            _ if finite_values_for_type(domain).is_ok() => {
                let mut nested_value_locals = value_locals.clone();
                nested_value_locals.insert(var.clone());
                supports_state_expr(
                    body,
                    current_system,
                    system_fields,
                    system_field_types,
                    entity_specs,
                    &nested_value_locals,
                    slot_locals,
                )
            }
            _ => false,
        },
        IRExpr::Choose {
            var,
            domain,
            predicate,
            ..
        } => match domain {
            IRType::Entity { name } if entity_specs.iter().any(|spec| spec.name == *name) => {
                let Some((entity_index, _)) = entity_specs
                    .iter()
                    .enumerate()
                    .find(|(_, spec)| spec.name == *name)
                else {
                    return false;
                };
                let mut nested_slot_locals = slot_locals.clone();
                nested_slot_locals.insert(var.clone(), entity_index);
                predicate.as_ref().is_none_or(|pred| {
                    supports_state_expr(
                        pred,
                        current_system,
                        system_fields,
                        system_field_types,
                        entity_specs,
                        value_locals,
                        &nested_slot_locals,
                    )
                })
            }
            _ if finite_values_for_type(domain).is_ok() => {
                let mut nested_value_locals = value_locals.clone();
                nested_value_locals.insert(var.clone());
                predicate.as_ref().is_none_or(|pred| {
                    supports_state_expr(
                        pred,
                        current_system,
                        system_fields,
                        system_field_types,
                        entity_specs,
                        &nested_value_locals,
                        slot_locals,
                    )
                })
            }
            _ => false,
        },
        IRExpr::Match {
            scrutinee, arms, ..
        } => {
            supports_state_expr(
                scrutinee,
                current_system,
                system_fields,
                system_field_types,
                entity_specs,
                value_locals,
                slot_locals,
            ) && arms.iter().all(|arm| {
                let arm_value_locals = pattern_value_local_names(value_locals, &arm.pattern);
                arm.guard.as_ref().is_none_or(|guard| {
                    supports_state_expr(
                        guard,
                        current_system,
                        system_fields,
                        system_field_types,
                        entity_specs,
                        &arm_value_locals,
                        slot_locals,
                    )
                }) && supports_state_expr(
                    &arm.body,
                    current_system,
                    system_fields,
                    system_field_types,
                    entity_specs,
                    &arm_value_locals,
                    slot_locals,
                )
            })
        }
        _ => false,
    }
}

fn supports_finite_set_literal_expr(
    expr: &IRExpr,
    current_system: Option<&str>,
    system_fields: &HashMap<String, usize>,
    system_field_types: &HashMap<String, IRType>,
    entity_specs: &[ExplicitEntitySpec<'_>],
    value_locals: &HashSet<String>,
    slot_locals: &HashMap<String, usize>,
) -> bool {
    match expr {
        IRExpr::SetLit { elements, .. } | IRExpr::SeqLit { elements, .. } => {
            elements.iter().all(|element| {
                supports_state_expr(
                    element,
                    current_system,
                    system_fields,
                    system_field_types,
                    entity_specs,
                    value_locals,
                    slot_locals,
                )
            })
        }
        _ => false,
    }
}

fn supports_finite_set_expr(
    expr: &IRExpr,
    current_system: Option<&str>,
    system_fields: &HashMap<String, usize>,
    system_field_types: &HashMap<String, IRType>,
    entity_specs: &[ExplicitEntitySpec<'_>],
    value_locals: &HashSet<String>,
    slot_locals: &HashMap<String, usize>,
) -> bool {
    supports_finite_set_literal_expr(
        expr,
        current_system,
        system_fields,
        system_field_types,
        entity_specs,
        value_locals,
        slot_locals,
    ) || supports_cardinality_expr(
        expr,
        current_system,
        system_fields,
        system_field_types,
        entity_specs,
        value_locals,
        slot_locals,
    )
}

fn supports_cardinality_expr(
    expr: &IRExpr,
    current_system: Option<&str>,
    system_fields: &HashMap<String, usize>,
    system_field_types: &HashMap<String, IRType>,
    entity_specs: &[ExplicitEntitySpec<'_>],
    value_locals: &HashSet<String>,
    slot_locals: &HashMap<String, usize>,
) -> bool {
    if is_sequence_expr(expr) {
        return supports_state_expr(
            expr,
            current_system,
            system_fields,
            system_field_types,
            entity_specs,
            value_locals,
            slot_locals,
        );
    }
    match expr {
        IRExpr::SetLit { elements, .. } | IRExpr::SeqLit { elements, .. } => {
            elements.iter().all(|element| {
                supports_state_expr(
                    element,
                    current_system,
                    system_fields,
                    system_field_types,
                    entity_specs,
                    value_locals,
                    slot_locals,
                )
            })
        }
        IRExpr::UnOp { op, operand, .. }
            if op == "OpMapDomain" && matches!(operand.as_ref(), IRExpr::MapLit { .. }) =>
        {
            let IRExpr::MapLit { entries, .. } = operand.as_ref() else {
                unreachable!("guard checked MapLit")
            };
            entries.iter().all(|(key, value)| {
                supports_state_expr(
                    key,
                    current_system,
                    system_fields,
                    system_field_types,
                    entity_specs,
                    value_locals,
                    slot_locals,
                ) && supports_state_expr(
                    value,
                    current_system,
                    system_fields,
                    system_field_types,
                    entity_specs,
                    value_locals,
                    slot_locals,
                )
            })
        }
        IRExpr::MapLit { entries, .. } => entries.iter().all(|(key, value)| {
            supports_state_expr(
                key,
                current_system,
                system_fields,
                system_field_types,
                entity_specs,
                value_locals,
                slot_locals,
            ) && supports_state_expr(
                value,
                current_system,
                system_fields,
                system_field_types,
                entity_specs,
                value_locals,
                slot_locals,
            )
        }),
        IRExpr::SetComp {
            var,
            domain,
            source,
            filter,
            projection,
            ..
        } => {
            let mut nested_value_locals = value_locals.clone();
            let mut nested_slot_locals = slot_locals.clone();
            let domain_supported = match (domain, source.as_deref()) {
                (_, Some(source)) if is_finite_set_expr(source) => {
                    nested_value_locals.insert(var.clone());
                    supports_cardinality_expr(
                        source,
                        current_system,
                        system_fields,
                        system_field_types,
                        entity_specs,
                        value_locals,
                        slot_locals,
                    )
                }
                (IRType::Entity { name }, None) => {
                    let Some((entity_index, _)) = entity_specs
                        .iter()
                        .enumerate()
                        .find(|(_, spec)| spec.name == *name)
                    else {
                        return false;
                    };
                    nested_slot_locals.insert(var.clone(), entity_index);
                    true
                }
                (_, None) if finite_values_for_type(domain).is_ok() => {
                    nested_value_locals.insert(var.clone());
                    true
                }
                _ => false,
            };
            domain_supported
                && supports_state_expr(
                    filter,
                    current_system,
                    system_fields,
                    system_field_types,
                    entity_specs,
                    &nested_value_locals,
                    &nested_slot_locals,
                )
                && projection.as_ref().is_none_or(|projection| {
                    supports_state_expr(
                        projection,
                        current_system,
                        system_fields,
                        system_field_types,
                        entity_specs,
                        &nested_value_locals,
                        &nested_slot_locals,
                    )
                })
        }
        _ => false,
    }
}

fn eval_expr(
    state: &ExplicitState,
    expr: &IRExpr,
    current_system: Option<&str>,
    system_fields: &HashMap<String, usize>,
    entity_specs: &[ExplicitEntitySpec<'_>],
    value_locals: &HashMap<String, ExplicitValue>,
    slot_locals: &HashMap<String, ExplicitSlotBinding>,
) -> Result<ExplicitValue, String> {
    eval_expr_with_store_ranges(
        ExplicitEvalCtx {
            state,
            successor: None,
            current_system,
            system_fields,
            entity_specs,
            store_ranges: &HashMap::new(),
            value_locals,
            slot_locals,
        },
        expr,
    )
}

fn eval_expr_with_store_ranges(
    ctx: ExplicitEvalCtx<'_, '_>,
    expr: &IRExpr,
) -> Result<ExplicitValue, String> {
    let state = ctx.state;
    let current_system = ctx.current_system;
    let system_fields = ctx.system_fields;
    let entity_specs = ctx.entity_specs;
    let value_locals = ctx.value_locals;
    let slot_locals = ctx.slot_locals;
    if let Some((root, arg)) = recursive_domain_call(expr) {
        let value = eval_expr_with_store_ranges(ctx, arg)?;
        return recursive_member(root, &value).map(ExplicitValue::Bool);
    }
    match expr {
        IRExpr::Prime { expr, .. } => eval_expr_with_store_ranges(
            ExplicitEvalCtx {
                state: ctx
                    .successor
                    .ok_or_else(|| "primed expression needs a successor".to_owned())?,
                successor: None,
                ..ctx
            },
            expr,
        ),
        IRExpr::SetLit { elements, .. } => elements
            .iter()
            .map(|e| eval_expr_with_store_ranges(ctx, e)?.concrete_member())
            .collect::<Result<_, _>>()
            .map(ExplicitValue::Set),
        IRExpr::MapLit { entries, .. } => Ok(ExplicitValue::Map(eval_map_entries(ctx, entries)?)),
        IRExpr::MapUpdate {
            map,
            key,
            value,
            ty: IRType::Seq { .. },
            ..
        } => {
            let ExplicitValue::Seq(mut values) = eval_expr_with_store_ranges(ctx, map)? else {
                return Err("expected sequence for update".into());
            };
            let index = eval_expr_with_store_ranges(ctx, key)?
                .as_integer()
                .and_then(|n| usize::try_from(n).ok())
                .ok_or_else(|| "sequence update index must be a nonnegative integer".to_owned())?;
            *values
                .get_mut(index)
                .ok_or_else(|| "sequence update index out of bounds".to_owned())? =
                eval_expr_with_store_ranges(ctx, value)?;
            Ok(ExplicitValue::Seq(values))
        }
        IRExpr::MapUpdate {
            map, key, value, ..
        } => {
            let ExplicitValue::Map(mut entries) = eval_expr_with_store_ranges(ctx, map)? else {
                return Err("expected map for update".into());
            };
            entries.insert(
                eval_expr_with_store_ranges(ctx, key)?.concrete_member()?,
                eval_expr_with_store_ranges(ctx, value)?.concrete_member()?,
            );
            Ok(ExplicitValue::Map(entries))
        }
        IRExpr::BinOp {
            op, left, right, ..
        } if op == "OpMapHas" => {
            let ExplicitValue::Map(entries) = eval_expr_with_store_ranges(ctx, left)? else {
                return Err("expected map for membership".into());
            };
            Ok(ExplicitValue::Bool(entries.contains_key(
                &eval_expr_with_store_ranges(ctx, right)?.concrete_member()?,
            )))
        }
        IRExpr::UnOp { op, operand, .. } if op == "OpMapDomain" => {
            let ExplicitValue::Map(entries) = eval_expr_with_store_ranges(ctx, operand)? else {
                return Err("expected map for domain".into());
            };
            Ok(ExplicitValue::Set(entries.into_keys().collect()))
        }

        IRExpr::Saw {
            instance: Some(alias),
            event_name,
            args,
            ..
        } => state.completions.matches(ctx, alias, event_name, args),
        IRExpr::Assert { expr, .. } => {
            if !expect_bool(eval_expr_with_store_ranges(ctx, expr)?)? {
                return Err("explicit computation contract/assertion check failed".into());
            }
            Ok(ExplicitValue::Tuple(vec![]))
        }
        IRExpr::SeqLit { elements, .. } => elements
            .iter()
            .map(|e| eval_expr_with_store_ranges(ctx, e))
            .collect::<Result<Vec<_>, _>>()
            .map(ExplicitValue::Seq),
        IRExpr::Index { map, key, .. } if is_sequence_expr(map) => sequence_index(
            eval_expr_with_store_ranges(ctx, map)?,
            eval_expr_with_store_ranges(ctx, key)?,
        ),
        IRExpr::Lit { value, .. } => match value {
            LitVal::Int { value } => Ok(ExplicitValue::Int(*value)),
            LitVal::Real { value } => Ok(ExplicitValue::Real(value.to_string())),
            LitVal::Float { value } => Ok(ExplicitValue::float(*value)),
            LitVal::Bool { value } => Ok(ExplicitValue::Bool(*value)),
            LitVal::BigInt { value } => Ok(ExplicitValue::BigInt(value.clone())),
            LitVal::Str { value } => Ok(ExplicitValue::Str(value.clone())),
        },
        IRExpr::Ctor {
            enum_name,
            ctor,
            args,
            ..
        } => eval_ctor_value(ctx, enum_name, ctor, args),
        IRExpr::Var { name, .. } => {
            if let Some(value) = value_locals.get(name) {
                return Ok(value.clone());
            }
            if let Some(binding) = slot_locals.get(name) {
                return Ok(ExplicitValue::SlotRef(op::EntitySlotRef::new(
                    entity_specs[binding.entity_index].name.clone(),
                    binding.slot,
                )));
            }
            if let Some(index) = resolve_system_field_index(name, current_system, system_fields) {
                return Ok(state.system_values[index].clone());
            }
            fieldless_enum_variant_value(name, entity_specs)
                .or_else(|| fieldless_enum_variant_value_for_type(name, explicit_expr_type(expr)))
                .ok_or_else(|| format!("unknown explicit-state field `{name}`"))
        }
        IRExpr::Field { expr, field, .. } => {
            if let IRExpr::Var { name, .. } = expr.as_ref() {
                if let Some(binding) = slot_locals.get(name) {
                    let spec = &entity_specs[binding.entity_index];
                    let field_index = *spec
                        .field_indices
                        .get(field)
                        .ok_or_else(|| format!("unknown explicit-state field `{field}`"))?;
                    return Ok(
                        state.entity_slots[binding.entity_index][binding.slot].values[field_index]
                            .clone(),
                    );
                }
                if let Some(ExplicitValue::SlotRef(selected)) = value_locals.get(name) {
                    let binding = explicit_slot_binding_for_ref(entity_specs, selected)?;
                    let spec = &entity_specs[binding.entity_index];
                    let field_index = *spec
                        .field_indices
                        .get(field)
                        .ok_or_else(|| format!("unknown explicit-state field `{field}`"))?;
                    return Ok(
                        state.entity_slots[binding.entity_index][binding.slot].values[field_index]
                            .clone(),
                    );
                }
            }
            match eval_expr_with_store_ranges(ctx, expr)? {
                ExplicitValue::Tuple(values) => crate::ir::types::tuple_field_index(field)
                    .and_then(|i| values.get(i))
                    .cloned()
                    .ok_or_else(|| format!("unknown tuple component `{field}`")),
                ExplicitValue::Record(fields) => fields
                    .get(field)
                    .cloned()
                    .ok_or_else(|| format!("unknown explicit-state record field `{field}`")),
                ExplicitValue::Enum { fields, .. } => fields
                    .into_iter()
                    .find_map(|(name, value)| (name == *field).then_some(value))
                    .ok_or_else(|| format!("unknown explicit-state enum payload field `{field}`")),
                _ => Err("unsupported field projection in explicit-state fragment".to_owned()),
            }
        }
        IRExpr::Index { map, key, .. } => match map.as_ref() {
            IRExpr::Var { .. } if store_reference(map).is_some() => {
                eval_store_membership(ctx, map, key).map(ExplicitValue::Bool)
            }
            IRExpr::SetLit { elements, .. } => {
                let key = eval_expr_with_store_ranges(ctx, key)?;
                for element in elements {
                    let value = eval_expr_with_store_ranges(ctx, element)?;
                    if value == key {
                        return Ok(ExplicitValue::Bool(true));
                    }
                }
                Ok(ExplicitValue::Bool(false))
            }
            IRExpr::MapLit { entries, .. } => {
                let mut values = eval_map_entries(ctx, entries)?;
                let key = eval_expr_with_store_ranges(ctx, key)?.concrete_member()?;
                values
                    .remove(&key)
                    .ok_or_else(|| "map key not present in explicit-state Map literal".to_owned())
            }
            IRExpr::SetComp { .. } => {
                Ok(ExplicitValue::Bool(eval_setcomp_membership(ctx, map, key)?))
            }
            _ if matches!(
                explicit_expr_type(map),
                Some(IRType::Map { .. } | IRType::Set { .. })
            ) =>
            {
                let collection = eval_expr_with_store_ranges(ctx, map)?;
                let key = eval_expr_with_store_ranges(ctx, key)?.concrete_member()?;
                match collection {
                    ExplicitValue::Map(mut entries) => entries
                        .remove(&key)
                        .ok_or_else(|| "map key not present in explicit-state Map".into()),
                    ExplicitValue::Set(values) => Ok(ExplicitValue::Bool(values.contains(&key))),
                    _ => Err("expected map or set for index".into()),
                }
            }
            _ => Err("unsupported expression in explicit-state fragment".to_owned()),
        },
        IRExpr::BinOp {
            op, left, right, ..
        } => {
            if matches!(op.as_str(), "==" | "OpEq" | "!=" | "OpNEq")
                && !is_sequence_expr(left)
                && !is_sequence_expr(right)
                && is_finite_set_expr(left)
                && is_finite_set_expr(right)
            {
                let left = eval_finite_set_values(ctx, left)?;
                let right = eval_finite_set_values(ctx, right)?;
                let equal = left == right;
                return Ok(ExplicitValue::Bool(
                    if matches!(op.as_str(), "!=" | "OpNEq") {
                        !equal
                    } else {
                        equal
                    },
                ));
            }
            if matches!(op.as_str(), "OpSetSubset" | "OpDisjoint") {
                let operand = |expr: &IRExpr| {
                    if matches!(explicit_expr_type(expr), Some(IRType::Set { .. })) {
                        let ExplicitValue::Set(values) = eval_expr_with_store_ranges(ctx, expr)?
                        else {
                            return Err("expected a concrete set".to_owned());
                        };
                        Ok(values.into_iter().collect::<HashSet<_>>())
                    } else {
                        eval_finite_set_literal_values(ctx, expr)
                    }
                };
                let left = operand(left)?;
                let right = operand(right)?;
                let result = match op.as_str() {
                    "OpSetSubset" => left.is_subset(&right),
                    "OpDisjoint" => left.is_disjoint(&right),
                    _ => unreachable!("guard restricts set boolean operators"),
                };
                return Ok(ExplicitValue::Bool(result));
            }
            let left = eval_expr_with_store_ranges(ctx, left)?;
            match (op.as_str(), &left) {
                ("and" | "&&" | "OpAnd", ExplicitValue::Bool(false)) => {
                    return Ok(ExplicitValue::Bool(false))
                }
                ("or" | "||" | "OpOr", ExplicitValue::Bool(true))
                | ("implies" | "=>" | "OpImplies", ExplicitValue::Bool(false)) => {
                    return Ok(ExplicitValue::Bool(true))
                }
                _ => {}
            }
            let right = eval_expr_with_store_ranges(ctx, right)?;
            eval_binop(op, left, right)
        }
        IRExpr::UnOp { op, operand, .. } => {
            let value = eval_expr_with_store_ranges(ctx, operand)?;
            eval_unop(op, value)
        }
        IRExpr::Let { bindings, body, .. } => {
            let mut nested_value_locals = value_locals.clone();
            for binding in bindings {
                let value = eval_expr_with_store_ranges(
                    ExplicitEvalCtx {
                        value_locals: &nested_value_locals,
                        slot_locals,
                        ..ctx
                    },
                    &binding.expr,
                )?;
                nested_value_locals.insert(binding.name.clone(), value);
            }
            eval_expr_with_store_ranges(
                ExplicitEvalCtx {
                    value_locals: &nested_value_locals,
                    slot_locals,
                    ..ctx
                },
                body,
            )
        }
        IRExpr::Tuple { elements, ty, .. } => explicit_product_value(
            ty,
            elements
                .iter()
                .map(|element| eval_expr_with_store_ranges(ctx, element))
                .collect::<Result<Vec<_>, _>>()?,
        ),
        IRExpr::IfElse {
            cond,
            then_body,
            else_body,
            ..
        } => {
            let condition = eval_expr_with_store_ranges(ctx, cond)?;
            let selected = if expect_bool(condition)? {
                then_body
            } else {
                else_body
                    .as_ref()
                    .ok_or_else(|| "unsupported expression in explicit-state fragment".to_owned())?
            };
            eval_expr_with_store_ranges(ctx, selected)
        }
        IRExpr::Aggregate {
            kind,
            var,
            domain,
            body,
            in_filter,
            ..
        } if matches!(explicit_expr_type(body), Some(IRType::Float)) => {
            use crate::ir::types::IRAggKind::{Count, Max, Min, Product, Sum};
            let mut acc = match kind {
                Sum => Some(0.0),
                Product => Some(1.0),
                Min | Max => None,
                Count => return Err("count requires a boolean predicate".into()),
            };
            for (values, slots) in
                quantifier_bindings(state, var, domain, entity_specs, value_locals, slot_locals)?
            {
                let inner = ExplicitEvalCtx {
                    value_locals: &values,
                    slot_locals: &slots,
                    ..ctx
                };
                if let Some(filter) = in_filter {
                    if !eval_bool_with_store_ranges(inner, filter)? {
                        continue;
                    }
                }
                let ExplicitValue::Float(bits) = eval_expr_with_store_ranges(inner, body)? else {
                    return Err("float aggregate requires binary64 values".into());
                };
                let b = f64::from_bits(bits);
                acc = Some(match (*kind, acc) {
                    (_, None) => b,
                    (Sum, Some(a)) => a + b,
                    (Product, Some(a)) => a * b,
                    (Min | Max, Some(a)) if a.is_nan() || b.is_nan() => f64::NAN,
                    (Min, Some(a)) => {
                        if a.total_cmp(&b).is_lt() {
                            a
                        } else {
                            b
                        }
                    }
                    (Max, Some(a)) => {
                        if a.total_cmp(&b).is_gt() {
                            a
                        } else {
                            b
                        }
                    }
                    (Count, _) => return Err("count requires a boolean predicate".into()),
                });
            }
            acc.map(ExplicitValue::float)
                .ok_or_else(|| format!("float {kind:?} requires a nonempty domain"))
        }
        IRExpr::Aggregate {
            kind: crate::ir::types::IRAggKind::Sum,
            var,
            domain: domain @ IRType::Entity { .. },
            body,
            in_filter: None,
            ..
        } if matches!(
            super::property::expr_type(body).map(explicit_runtime_type),
            Some(IRType::Int)
        ) =>
        {
            let mut sum = abide_core::integer::BigInt::from(0);
            for (values, slots) in
                quantifier_bindings(state, var, domain, entity_specs, value_locals, slot_locals)?
            {
                let value = eval_expr_with_store_ranges(
                    ExplicitEvalCtx {
                        value_locals: &values,
                        slot_locals: &slots,
                        ..ctx
                    },
                    body,
                )?;
                sum += value
                    .as_integer()
                    .ok_or("entity sum needs a concrete integer")?;
            }
            Ok(ExplicitValue::from_integer(sum))
        }
        IRExpr::Forall {
            var, domain, body, ..
        } => eval_quantifier(ctx, var, domain, body, QuantifierMode::Forall),
        IRExpr::Exists {
            var, domain, body, ..
        } => eval_quantifier(ctx, var, domain, body, QuantifierMode::Exists),
        IRExpr::One {
            var, domain, body, ..
        } => eval_quantifier(ctx, var, domain, body, QuantifierMode::One),
        IRExpr::Lone {
            var, domain, body, ..
        } => eval_quantifier(ctx, var, domain, body, QuantifierMode::Lone),
        IRExpr::Choose {
            var,
            domain,
            predicate,
            ..
        } => eval_choose(ctx, var, domain, predicate.as_deref()),
        IRExpr::Card { expr, .. } => Ok(ExplicitValue::Int(eval_cardinality_expr(ctx, expr)?)),
        IRExpr::Match {
            scrutinee, arms, ..
        } => {
            let scrutinee_value = eval_expr_with_store_ranges(ctx, scrutinee)?;
            for arm in arms {
                if !pattern_matches(&scrutinee_value, &arm.pattern) {
                    continue;
                }
                let arm_value_locals =
                    pattern_value_locals(value_locals, &arm.pattern, &scrutinee_value);
                if let Some(guard) = &arm.guard {
                    if !eval_bool_with_store_ranges(
                        ExplicitEvalCtx {
                            value_locals: &arm_value_locals,
                            slot_locals,
                            ..ctx
                        },
                        guard,
                    )? {
                        continue;
                    }
                }
                return eval_expr_with_store_ranges(
                    ExplicitEvalCtx {
                        value_locals: &arm_value_locals,
                        slot_locals,
                        ..ctx
                    },
                    &arm.body,
                );
            }
            Err("non-exhaustive match in explicit-state fragment".to_owned())
        }
        _ => Err("unsupported expression in explicit-state fragment".to_owned()),
    }
}

fn store_reference(expr: &IRExpr) -> Option<(&str, &str)> {
    let IRExpr::Var {
        name,
        ty: IRType::Set { element },
        ..
    } = expr
    else {
        return None;
    };
    let IRType::Entity { name: entity } = element.as_ref() else {
        return None;
    };
    Some((name, entity))
}

fn eval_store_membership(
    ctx: ExplicitEvalCtx<'_, '_>,
    store: &IRExpr,
    key: &IRExpr,
) -> Result<bool, String> {
    let (name, entity) = store_reference(store)
        .ok_or_else(|| "unsupported store reference in explicit-state fragment".to_owned())?;
    let range = ctx
        .store_ranges
        .get(name)
        .ok_or_else(|| format!("unknown explicit-state store `{name}`"))?;
    let ExplicitValue::SlotRef(reference) = eval_expr_with_store_ranges(ctx, key)? else {
        return Err("store membership requires an entity reference".to_owned());
    };
    if range.entity_type != entity || reference.entity() != entity {
        return Err("store membership entity type mismatch".to_owned());
    }
    let entity_index = ctx
        .entity_specs
        .iter()
        .position(|spec| spec.name == entity)
        .ok_or_else(|| format!("unknown explicit-state entity `{entity}`"))?;
    let slot = ctx
        .state
        .entity_slots
        .get(entity_index)
        .and_then(|slots| slots.get(reference.slot()))
        .ok_or_else(|| "store membership reference is outside the entity pool".to_owned())?;
    Ok(slot.active
        && reference
            .slot()
            .checked_sub(range.start_slot)
            .is_some_and(|offset| offset < range.slot_count))
}

fn eval_finite_set_literal_values(
    ctx: ExplicitEvalCtx<'_, '_>,
    expr: &IRExpr,
) -> Result<HashSet<ExplicitValue>, String> {
    let elements = match expr {
        IRExpr::SetLit { elements, .. } | IRExpr::SeqLit { elements, .. } => elements,
        _ => return Err("unsupported expression in explicit-state fragment".to_owned()),
    };
    let mut values = HashSet::new();
    for element in elements {
        values.insert(eval_expr_with_store_ranges(ctx, element)?);
    }
    Ok(values)
}

fn eval_map_entries(
    ctx: ExplicitEvalCtx<'_, '_>,
    entries: &[(IRExpr, IRExpr)],
) -> Result<BTreeMap<ExplicitValue, ExplicitValue>, String> {
    let mut map = BTreeMap::new();
    for (key, value) in entries {
        map.insert(
            eval_expr_with_store_ranges(ctx, key)?.concrete_member()?,
            eval_expr_with_store_ranges(ctx, value)?.concrete_member()?,
        );
    }
    Ok(map)
}

fn is_finite_set_expr(expr: &IRExpr) -> bool {
    matches!(
        expr,
        IRExpr::SetLit { .. } | IRExpr::SeqLit { .. } | IRExpr::SetComp { .. }
    ) || matches!(
        expr,
        IRExpr::UnOp {
            op,
            operand,
            ..
        } if op == "OpMapDomain" && matches!(operand.as_ref(), IRExpr::MapLit { .. })
    )
}

fn eval_finite_set_values(
    ctx: ExplicitEvalCtx<'_, '_>,
    expr: &IRExpr,
) -> Result<HashSet<ExplicitValue>, String> {
    let value_locals = ctx.value_locals;
    let slot_locals = ctx.slot_locals;
    match expr {
        IRExpr::SetLit { .. } | IRExpr::SeqLit { .. } => eval_finite_set_literal_values(ctx, expr),
        IRExpr::UnOp { op, operand, .. }
            if op == "OpMapDomain" && matches!(operand.as_ref(), IRExpr::MapLit { .. }) =>
        {
            let IRExpr::MapLit { entries, .. } = operand.as_ref() else {
                unreachable!("guard checked MapLit")
            };
            Ok(eval_map_entries(ctx, entries)?.into_keys().collect())
        }
        IRExpr::SetComp {
            var,
            domain,
            source,
            filter,
            projection,
            ..
        } => {
            let mut values = HashSet::new();
            match (domain, source.as_deref()) {
                (_, Some(source)) if is_finite_set_expr(source) => {
                    for value in eval_finite_set_values(ctx, source)? {
                        let mut nested_values = value_locals.clone();
                        nested_values.insert(var.clone(), value.clone());
                        if eval_bool_with_store_ranges(
                            ExplicitEvalCtx {
                                value_locals: &nested_values,
                                slot_locals,
                                ..ctx
                            },
                            filter,
                        )? {
                            let projected = if let Some(projection) = projection {
                                eval_expr_with_store_ranges(
                                    ExplicitEvalCtx {
                                        value_locals: &nested_values,
                                        slot_locals,
                                        ..ctx
                                    },
                                    projection,
                                )?
                            } else {
                                value
                            };
                            values.insert(projected);
                        }
                    }
                }
                _ => return Err("unsupported set expression in explicit-state fragment".to_owned()),
            }
            Ok(values)
        }
        _ => Err("unsupported set expression in explicit-state fragment".to_owned()),
    }
}

fn eval_setcomp_membership(
    ctx: ExplicitEvalCtx<'_, '_>,
    setcomp: &IRExpr,
    key: &IRExpr,
) -> Result<bool, String> {
    let state = ctx.state;
    let entity_specs = ctx.entity_specs;
    let value_locals = ctx.value_locals;
    let slot_locals = ctx.slot_locals;
    let IRExpr::SetComp {
        var,
        domain,
        source,
        filter,
        projection,
        ..
    } = setcomp
    else {
        return Err("unsupported expression in explicit-state fragment".to_owned());
    };
    let key = eval_expr_with_store_ranges(ctx, key)?;

    match (domain, source.as_deref()) {
        (_, Some(source)) if is_finite_set_expr(source) => {
            for value in eval_finite_set_values(ctx, source)? {
                let mut nested_values = value_locals.clone();
                nested_values.insert(var.clone(), value.clone());
                if eval_bool_with_store_ranges(
                    ExplicitEvalCtx {
                        value_locals: &nested_values,
                        slot_locals,
                        ..ctx
                    },
                    filter,
                )? {
                    let member = if let Some(projection) = projection {
                        eval_expr_with_store_ranges(
                            ExplicitEvalCtx {
                                value_locals: &nested_values,
                                slot_locals,
                                ..ctx
                            },
                            projection,
                        )?
                    } else {
                        value
                    };
                    if member == key {
                        return Ok(true);
                    }
                }
            }
        }
        (IRType::Entity { name }, None) => {
            let Some((entity_index, spec)) = entity_specs
                .iter()
                .enumerate()
                .find(|(_, spec)| spec.name == *name)
            else {
                return Err("unknown explicit-state set-comprehension entity".to_owned());
            };
            for slot in 0..spec.slot_count {
                if !state.entity_slots[entity_index][slot].active {
                    continue;
                }
                let mut nested_slots = slot_locals.clone();
                nested_slots.insert(var.clone(), ExplicitSlotBinding { entity_index, slot });
                if eval_bool_with_store_ranges(
                    ExplicitEvalCtx {
                        value_locals,
                        slot_locals: &nested_slots,
                        ..ctx
                    },
                    filter,
                )? {
                    let member = if let Some(projection) = projection {
                        eval_expr_with_store_ranges(
                            ExplicitEvalCtx {
                                value_locals,
                                slot_locals: &nested_slots,
                                ..ctx
                            },
                            projection,
                        )?
                    } else {
                        ExplicitValue::SlotRef(op::EntitySlotRef::new(name.clone(), slot))
                    };
                    if member == key {
                        return Ok(true);
                    }
                }
            }
        }
        (_, None) => {
            for value in finite_values_for_type(domain)
                .map_err(|_| "unsupported expression in explicit-state fragment".to_owned())?
            {
                let mut nested_values = value_locals.clone();
                nested_values.insert(var.clone(), value.clone());
                if eval_bool_with_store_ranges(
                    ExplicitEvalCtx {
                        value_locals: &nested_values,
                        slot_locals,
                        ..ctx
                    },
                    filter,
                )? {
                    let member = if let Some(projection) = projection {
                        eval_expr_with_store_ranges(
                            ExplicitEvalCtx {
                                value_locals: &nested_values,
                                slot_locals,
                                ..ctx
                            },
                            projection,
                        )?
                    } else {
                        value
                    };
                    if member == key {
                        return Ok(true);
                    }
                }
            }
        }
        _ => return Err("unsupported expression in explicit-state fragment".to_owned()),
    }

    Ok(false)
}

fn eval_cardinality_expr(ctx: ExplicitEvalCtx<'_, '_>, expr: &IRExpr) -> Result<i64, String> {
    let state = ctx.state;
    let entity_specs = ctx.entity_specs;
    let value_locals = ctx.value_locals;
    let slot_locals = ctx.slot_locals;
    if is_sequence_expr(expr) {
        let ExplicitValue::Seq(values) = eval_expr_with_store_ranges(ctx, expr)? else {
            return Err("expected sequence for cardinality".to_owned());
        };
        return i64::try_from(values.len())
            .map_err(|_| "sequence length exceeds host capacity".to_owned());
    }
    match expr {
        IRExpr::SetLit { elements, .. } => {
            let mut unique = HashSet::new();
            for element in elements {
                unique.insert(eval_expr_with_store_ranges(ctx, element)?);
            }
            // abide-audit: allow-silent-fallback -- bounded count or slot conversion intentionally collapses invalid capacity to zero
            Ok(i64::try_from(unique.len()).unwrap_or(0))
        }
        // abide-audit: allow-silent-fallback -- bounded count or slot conversion intentionally collapses invalid capacity to zero
        IRExpr::SeqLit { elements, .. } => Ok(i64::try_from(elements.len()).unwrap_or(0)),
        IRExpr::MapLit { entries, .. } => i64::try_from(eval_map_entries(ctx, entries)?.len())
            .map_err(|_| "map cardinality exceeds the execution range".to_owned()),
        IRExpr::SetComp {
            var,
            domain,
            source,
            filter,
            projection,
            ..
        } => {
            let mut unique = HashSet::new();
            match (domain, source.as_deref()) {
                (_, Some(source)) if is_finite_set_expr(source) => {
                    for value in eval_finite_set_values(ctx, source)? {
                        let mut nested_values = value_locals.clone();
                        nested_values.insert(var.clone(), value.clone());
                        if eval_bool_with_store_ranges(
                            ExplicitEvalCtx {
                                value_locals: &nested_values,
                                slot_locals,
                                ..ctx
                            },
                            filter,
                        )? {
                            let key = if let Some(projection) = projection {
                                eval_expr_with_store_ranges(
                                    ExplicitEvalCtx {
                                        value_locals: &nested_values,
                                        slot_locals,
                                        ..ctx
                                    },
                                    projection,
                                )?
                            } else {
                                value
                            };
                            unique.insert(key);
                        }
                    }
                }
                (IRType::Entity { name }, None) => {
                    let Some((entity_index, spec)) = entity_specs
                        .iter()
                        .enumerate()
                        .find(|(_, spec)| spec.name == *name)
                    else {
                        return Err("unknown explicit-state cardinality entity".to_owned());
                    };
                    for slot in 0..spec.slot_count {
                        if !state.entity_slots[entity_index][slot].active {
                            continue;
                        }
                        let mut nested_slots = slot_locals.clone();
                        nested_slots
                            .insert(var.clone(), ExplicitSlotBinding { entity_index, slot });
                        if eval_bool_with_store_ranges(
                            ExplicitEvalCtx {
                                value_locals,
                                slot_locals: &nested_slots,
                                ..ctx
                            },
                            filter,
                        )? {
                            let key = if let Some(projection) = projection {
                                eval_expr_with_store_ranges(
                                    ExplicitEvalCtx {
                                        value_locals,
                                        slot_locals: &nested_slots,
                                        ..ctx
                                    },
                                    projection,
                                )?
                            } else {
                                ExplicitValue::SlotRef(op::EntitySlotRef::new(name.clone(), slot))
                            };
                            unique.insert(key);
                        }
                    }
                }
                (_, None) => {
                    for value in finite_values_for_type(domain).map_err(|_| {
                        "unsupported cardinality expression in explicit-state fragment".to_owned()
                    })? {
                        let mut nested_values = value_locals.clone();
                        nested_values.insert(var.clone(), value.clone());
                        if eval_bool_with_store_ranges(
                            ExplicitEvalCtx {
                                value_locals: &nested_values,
                                slot_locals,
                                ..ctx
                            },
                            filter,
                        )? {
                            let key = if let Some(projection) = projection {
                                eval_expr_with_store_ranges(
                                    ExplicitEvalCtx {
                                        value_locals: &nested_values,
                                        slot_locals,
                                        ..ctx
                                    },
                                    projection,
                                )?
                            } else {
                                value
                            };
                            unique.insert(key);
                        }
                    }
                }
                _ => {
                    return Err(
                        "unsupported cardinality expression in explicit-state fragment".to_owned(),
                    )
                }
            }
            // abide-audit: allow-silent-fallback -- bounded count or slot conversion intentionally collapses invalid capacity to zero
            Ok(i64::try_from(unique.len()).unwrap_or(0))
        }
        _ => Err("unsupported cardinality expression in explicit-state fragment".to_owned()),
    }
}

fn explicit_product_value(
    ty: &IRType,
    elements: Vec<ExplicitValue>,
) -> Result<ExplicitValue, String> {
    match ty {
        IRType::Record { fields, .. } if fields.len() == elements.len() => {
            Ok(ExplicitValue::Record(
                fields
                    .iter()
                    .map(|field| field.name.clone())
                    .zip(elements)
                    .collect(),
            ))
        }
        IRType::Tuple { elements: types } if types.len() == elements.len() => {
            Ok(ExplicitValue::Tuple(elements))
        }
        _ => Err("explicit-state product shape does not match its type".to_owned()),
    }
}

fn eval_ctor_value(
    ctx: ExplicitEvalCtx<'_, '_>,
    enum_name: &str,
    ctor: &str,
    args: &[(String, IRExpr)],
) -> Result<ExplicitValue, String> {
    let fields = args
        .iter()
        .map(|(name, expr)| {
            eval_expr_with_store_ranges(ctx, expr).map(|value| (name.clone(), value))
        })
        .collect::<Result<Vec<_>, _>>()?;
    Ok(ExplicitValue::Enum {
        enum_name: enum_name.to_owned(),
        variant: ctor.to_owned(),
        fields,
    })
}

#[derive(Clone, Copy)]
enum QuantifierMode {
    Forall,
    Exists,
    One,
    Lone,
}

fn eval_quantifier(
    ctx: ExplicitEvalCtx<'_, '_>,
    var: &str,
    domain: &IRType,
    body: &IRExpr,
    mode: QuantifierMode,
) -> Result<ExplicitValue, String> {
    let state = ctx.state;
    let current_system = ctx.current_system;
    let system_fields = ctx.system_fields;
    let entity_specs = ctx.entity_specs;
    let (bindings, body) = quantifier_bindings_for_body(ctx, var, domain, body, mode)?;
    let mut matches = 0usize;
    for (nested_values, nested_slots) in bindings {
        if eval_bool_with_store_ranges(
            ExplicitEvalCtx {
                state,
                successor: ctx.successor,
                current_system,
                system_fields,
                entity_specs,
                store_ranges: ctx.store_ranges,
                value_locals: &nested_values,
                slot_locals: &nested_slots,
            },
            body,
        )? {
            matches += 1;
            if matches > 1 && matches!(mode, QuantifierMode::Lone | QuantifierMode::One) {
                return Ok(ExplicitValue::Bool(false));
            }
            if matches == 1 && matches!(mode, QuantifierMode::Exists) {
                return Ok(ExplicitValue::Bool(true));
            }
        } else if matches!(mode, QuantifierMode::Forall) {
            return Ok(ExplicitValue::Bool(false));
        }
    }

    let result = match mode {
        QuantifierMode::Forall => true,
        QuantifierMode::Exists => false,
        QuantifierMode::One => matches == 1,
        QuantifierMode::Lone => true,
    };
    Ok(ExplicitValue::Bool(result))
}

fn quantifier_bindings_for_body<'a>(
    ctx: ExplicitEvalCtx<'_, '_>,
    var: &str,
    domain: &IRType,
    body: &'a IRExpr,
    mode: QuantifierMode,
) -> Result<
    (
        Vec<(
            HashMap<String, ExplicitValue>,
            HashMap<String, ExplicitSlotBinding>,
        )>,
        &'a IRExpr,
    ),
    String,
> {
    if matches!(mode, QuantifierMode::Forall) && matches!(domain, IRType::Int) {
        if let Some((range, consequent)) = guarded_integer_forall(var, body) {
            let mut slots = ctx.slot_locals.clone();
            slots.remove(var);
            let bindings = range
                .map(|i| {
                    let mut values = ctx.value_locals.clone();
                    values.insert(var.to_owned(), ExplicitValue::Int(i));
                    (values, slots.clone())
                })
                .collect();
            return Ok((bindings, consequent));
        }
        if let Some(domain) = collection_forall::domain(var, body) {
            let mut slots = ctx.slot_locals.clone();
            slots.remove(var);
            let bindings = domain
                .values(ctx)?
                .into_iter()
                .map(|value| {
                    let mut values = ctx.value_locals.clone();
                    values.insert(var.to_owned(), value);
                    (values, slots.clone())
                })
                .collect();
            return Ok((bindings, body));
        }
    }
    let IRType::Entity { name: entity_name } = domain else {
        return quantifier_bindings(
            ctx.state,
            var,
            domain,
            ctx.entity_specs,
            ctx.value_locals,
            ctx.slot_locals,
        )
        .map(|bindings| (bindings, body));
    };
    let guard_op = match mode {
        QuantifierMode::Forall => "OpImplies",
        QuantifierMode::Exists | QuantifierMode::One | QuantifierMode::Lone => "OpAnd",
    };
    let Some((range, guarded_body)) =
        explicit_store_scoped_quantifier_body(ctx.store_ranges, var, entity_name, body, guard_op)
    else {
        return quantifier_bindings(
            ctx.state,
            var,
            domain,
            ctx.entity_specs,
            ctx.value_locals,
            ctx.slot_locals,
        )
        .map(|bindings| (bindings, body));
    };
    let Some((entity_index, spec)) = ctx
        .entity_specs
        .iter()
        .enumerate()
        .find(|(_, spec)| spec.name == *entity_name)
    else {
        return Err("unknown explicit-state quantifier entity".to_owned());
    };
    let mut bindings = Vec::new();
    for slot in range.start.min(spec.slot_count)..range.end.min(spec.slot_count) {
        if !ctx.state.entity_slots[entity_index][slot].active {
            continue;
        }
        let mut nested_slots = ctx.slot_locals.clone();
        nested_slots.insert(var.to_owned(), ExplicitSlotBinding { entity_index, slot });
        bindings.push((ctx.value_locals.clone(), nested_slots));
    }
    Ok((bindings, guarded_body))
}

/// Recognize only the typed membership guard emitted by a store-qualified
/// binder. Other predicates retain their ordinary expression validation.
fn store_scoped_quantifier_body<'a>(
    var: &str,
    entity_name: &str,
    body: &'a IRExpr,
    guard_op: &str,
) -> Option<(&'a str, &'a IRExpr)> {
    let IRExpr::BinOp {
        op, left, right, ..
    } = body
    else {
        return None;
    };
    if op != guard_op {
        return None;
    }
    let IRExpr::Index { map, key, .. } = left.as_ref() else {
        return None;
    };
    let IRExpr::Var {
        name: store_name,
        ty: IRType::Set { element },
        ..
    } = map.as_ref()
    else {
        return None;
    };
    if !matches!(element.as_ref(), IRType::Entity { name } if name == entity_name) {
        return None;
    }
    let IRExpr::Var {
        name: key_var,
        ty: IRType::Entity { name: key_entity },
        ..
    } = key.as_ref()
    else {
        return None;
    };
    if key_var != var || key_entity != entity_name {
        return None;
    }
    Some((store_name, right.as_ref()))
}

pub(super) fn explicit_store_scoped_quantifier_body<'a>(
    stores: &HashMap<String, VerifyStoreRange>,
    var: &str,
    entity_name: &str,
    body: &'a IRExpr,
    guard_op: &str,
) -> Option<(std::ops::Range<usize>, &'a IRExpr)> {
    let (store_name, guarded_body) =
        store_scoped_quantifier_body(var, entity_name, body, guard_op)?;
    let range = stores.get(store_name)?;
    if range.entity_type != entity_name {
        return None;
    }
    Some((
        range.start_slot..range.start_slot.saturating_add(range.slot_count),
        guarded_body,
    ))
}

fn eval_choose(
    ctx: ExplicitEvalCtx<'_, '_>,
    var: &str,
    domain: &IRType,
    predicate: Option<&IRExpr>,
) -> Result<ExplicitValue, String> {
    let state = ctx.state;
    let entity_specs = ctx.entity_specs;
    let value_locals = ctx.value_locals;
    let slot_locals = ctx.slot_locals;
    for (nested_values, nested_slots) in
        quantifier_bindings(state, var, domain, entity_specs, value_locals, slot_locals)?
    {
        let selected = nested_values.get(var).cloned().or_else(|| {
            nested_slots.get(var).map(|binding| {
                ExplicitValue::SlotRef(op::EntitySlotRef::new(
                    entity_specs[binding.entity_index].name.clone(),
                    binding.slot,
                ))
            })
        });
        let predicate_holds = match predicate {
            Some(pred) => eval_bool_with_store_ranges(
                ExplicitEvalCtx {
                    value_locals: &nested_values,
                    slot_locals: &nested_slots,
                    ..ctx
                },
                pred,
            )?,
            None => true,
        };
        if predicate_holds {
            return selected
                .ok_or_else(|| format!("unknown explicit-state choose binding `{var}`"));
        }
    }
    Err("empty explicit-state choose domain".to_owned())
}

fn quantifier_bindings(
    state: &ExplicitState,
    var: &str,
    domain: &IRType,
    entity_specs: &[ExplicitEntitySpec<'_>],
    value_locals: &HashMap<String, ExplicitValue>,
    slot_locals: &HashMap<String, ExplicitSlotBinding>,
) -> Result<
    Vec<(
        HashMap<String, ExplicitValue>,
        HashMap<String, ExplicitSlotBinding>,
    )>,
    String,
> {
    if let IRType::Entity { name } = domain {
        let Some((entity_index, spec)) = entity_specs
            .iter()
            .enumerate()
            .find(|(_, spec)| spec.name == *name)
        else {
            return Err("unknown explicit-state quantifier entity".to_owned());
        };
        let mut bindings = Vec::new();
        for slot in 0..spec.slot_count {
            if !state.entity_slots[entity_index][slot].active {
                continue;
            }
            let mut nested_slots = slot_locals.clone();
            nested_slots.insert(var.to_owned(), ExplicitSlotBinding { entity_index, slot });
            bindings.push((value_locals.clone(), nested_slots));
        }
        return Ok(bindings);
    }

    finite_values_for_type(domain)
        .map_err(|_| "unsupported quantifier domain in explicit-state fragment".to_owned())
        .map(|values| {
            values
                .into_iter()
                .map(|value| {
                    let mut nested_values = value_locals.clone();
                    nested_values.insert(var.to_owned(), value);
                    (nested_values, slot_locals.clone())
                })
                .collect()
        })
}

fn eval_bool_with_locals(
    state: &ExplicitState,
    expr: &IRExpr,
    current_system: Option<&str>,
    system_fields: &HashMap<String, usize>,
    entity_specs: &[ExplicitEntitySpec<'_>],
    value_locals: &HashMap<String, ExplicitValue>,
    slot_locals: &HashMap<String, ExplicitSlotBinding>,
) -> Result<bool, String> {
    eval_bool_with_store_ranges(
        ExplicitEvalCtx {
            state,
            successor: None,
            current_system,
            system_fields,
            entity_specs,
            store_ranges: &HashMap::new(),
            value_locals,
            slot_locals,
        },
        expr,
    )
}

fn eval_bool_with_store_ranges(
    eval_ctx: ExplicitEvalCtx<'_, '_>,
    expr: &IRExpr,
) -> Result<bool, String> {
    match eval_expr_with_store_ranges(eval_ctx, expr)? {
        ExplicitValue::Bool(value) => Ok(value),
        other => Err(format!("expected bool expression, found {other:?}")),
    }
}

fn eval_binop(
    op: &str,
    left: ExplicitValue,
    right: ExplicitValue,
) -> Result<ExplicitValue, String> {
    use ExplicitValue::{BigInt, Float, Int, Real};
    match (&left, &right) {
        (Float(a), Float(b)) => return float_binop(op, f64::from_bits(*a), f64::from_bits(*b)),
        (Float(_), _) | (_, Float(_)) => return Err("expected two float operands".into()),
        _ => {}
    }
    if matches!(
        (&left, &right),
        (Real(_), Real(_) | Int(_) | BigInt(_)) | (Int(_) | BigInt(_), Real(_))
    ) {
        let operand = |value: &ExplicitValue| match value {
            ExplicitValue::Real(text) => parse_replay_real(text),
            _ => abide_core::real::Real::from_integer(
                value.as_integer().ok_or("expected mathematical number")?,
            )
            .map_err(|err| err.to_string()),
        };
        let l = operand(&left)?;
        let r = operand(&right)?;
        let result = match op {
            "+" | "OpAdd" => l.checked_add(r),
            "-" | "OpSub" => l.checked_sub(r),
            "*" | "OpMul" => l.checked_mul(r),
            "/" | "OpDiv" => l.checked_div(r),
            "%" | "OpMod" => l.checked_rem_euclid(r),
            "==" | "OpEq" => return Ok(ExplicitValue::Bool(l == r)),
            "!=" | "OpNEq" => return Ok(ExplicitValue::Bool(l != r)),
            "<" | "OpLt" => return Ok(ExplicitValue::Bool(l < r)),
            "<=" | "OpLe" => return Ok(ExplicitValue::Bool(l <= r)),
            ">" | "OpGt" => return Ok(ExplicitValue::Bool(l > r)),
            ">=" | "OpGe" => return Ok(ExplicitValue::Bool(l >= r)),
            _ => return Err(format!("unsupported explicit-state real operator `{op}`")),
        };
        return result
            .map(|value| ExplicitValue::Real(value.to_string()))
            .map_err(|err| err.to_string());
    }
    if let (Some(l), Some(r)) = (left.as_integer(), right.as_integer()) {
        let value = ExplicitValue::from_integer;
        return match op {
            "+" | "OpAdd" => Ok(value(l + r)),
            "-" | "OpSub" => Ok(value(l - r)),
            "*" | "OpMul" => Ok(value(l * r)),
            "/" | "OpDiv" => abide_core::integer::div_rem_euclid(&l, &r)
                .map(|(q, _)| value(q))
                .map_err(|err| err.to_string()),
            "%" | "OpMod" => abide_core::integer::div_rem_euclid(&l, &r)
                .map(|(_, r)| value(r))
                .map_err(|_| "modulo by zero".to_owned()),
            "==" | "OpEq" => Ok(ExplicitValue::Bool(l == r)),
            "!=" | "OpNEq" => Ok(ExplicitValue::Bool(l != r)),
            "<" | "OpLt" => Ok(ExplicitValue::Bool(l < r)),
            "<=" | "OpLe" => Ok(ExplicitValue::Bool(l <= r)),
            ">" | "OpGt" => Ok(ExplicitValue::Bool(l > r)),
            ">=" | "OpGe" => Ok(ExplicitValue::Bool(l >= r)),
            _ => Err(format!(
                "unsupported explicit-state integer operator `{op}`"
            )),
        };
    }
    match op {
        "OpSeqPrefix" | "OpSeqSuffix" | "OpSeqContains" => {
            let ExplicitValue::Seq(mut values) = left else {
                return Err("expected a sequence".into());
            };
            if op == "OpSeqContains" {
                for value in values {
                    if expect_bool(eval_eq(value, right.clone())?)? {
                        return Ok(ExplicitValue::Bool(true));
                    }
                }
                return Ok(ExplicitValue::Bool(false));
            }
            let cut = right
                .as_integer()
                .and_then(|n| usize::try_from(n).ok())
                .filter(|n| *n <= values.len())
                .ok_or_else(|| "sequence slice out of bounds".to_owned())?;
            if op == "OpSeqPrefix" {
                values.truncate(cut);
            } else {
                values = values.split_off(cut);
            }
            Ok(ExplicitValue::Seq(values))
        }
        "OpSeqConcat" => match (left, right) {
            (ExplicitValue::Seq(mut left), ExplicitValue::Seq(right)) => {
                left.extend(right);
                Ok(ExplicitValue::Seq(left))
            }
            _ => Err("sequence concat requires sequences".to_owned()),
        },
        "==" | "OpEq" => eval_eq(left, right),
        "!=" | "OpNEq" => eval_neq(left, right),
        "<" | "OpLt" | "<=" | "OpLe" | ">" | "OpGt" | ">=" | "OpGe" => {
            eval_int_comparison(op, left, right)
        }
        "and" | "&&" | "OpAnd" => Ok(ExplicitValue::Bool(
            expect_bool(left)? && expect_bool(right)?,
        )),
        "or" | "||" | "OpOr" => Ok(ExplicitValue::Bool(
            expect_bool(left)? || expect_bool(right)?,
        )),
        "implies" | "=>" | "OpImplies" => Ok(ExplicitValue::Bool(
            !expect_bool(left)? || expect_bool(right)?,
        )),
        _ => Err(format!("unsupported explicit-state operator `{op}`")),
    }
}

// Evaluate independently of SMT. IEEE equality here intentionally differs
// from the stored identity used by frame and initial-default checks.
#[allow(clippy::float_cmp)]
fn float_binop(op: &str, a: f64, b: f64) -> Result<ExplicitValue, String> {
    use ExplicitValue::Bool;
    let float = ExplicitValue::float;
    Ok(match op {
        "+" | "OpAdd" => float(a + b),
        "-" | "OpSub" => float(a - b),
        "*" | "OpMul" => float(a * b),
        "/" | "OpDiv" => float(a / b),
        "%" | "OpMod" => {
            if b == 0.0 {
                return Err("float modulo by zero".into());
            }
            let r = if a.is_finite() && b.is_finite() {
                a.rem_euclid(b)
            } else {
                f64::NAN
            };
            float(if r == 0.0 { 0.0 } else { r })
        }
        "==" | "OpEq" => Bool(a == b),
        "!=" | "OpNEq" => Bool(a != b),
        "<" | "OpLt" => Bool(a < b),
        "<=" | "OpLe" => Bool(a <= b),
        ">" | "OpGt" => Bool(a > b),
        ">=" | "OpGe" => Bool(a >= b),
        _ => return Err(format!("unsupported float operator `{op}`")),
    })
}

fn eval_eq(left: ExplicitValue, right: ExplicitValue) -> Result<ExplicitValue, String> {
    match (left, right) {
        (ExplicitValue::Real(left), ExplicitValue::Real(right)) => Ok(ExplicitValue::Bool(
            parse_replay_real(&left)? == parse_replay_real(&right)?,
        )),
        (ExplicitValue::IntDomain(_), ExplicitValue::BigInt(_))
        | (ExplicitValue::BigInt(_), ExplicitValue::IntDomain(_)) => {
            Err("explicit-state abstract integer equality needs symbolic reasoning".to_owned())
        }

        (ExplicitValue::IntDomain(domain), ExplicitValue::Int(value))
        | (ExplicitValue::Int(value), ExplicitValue::IntDomain(domain)) => {
            let result = if int_domain_is_singleton_value(&domain, value) {
                true
            } else if !int_domain_contains(&domain, value) {
                false
            } else {
                return Err("explicit-state int domain equality is not determined".to_owned());
            };
            Ok(ExplicitValue::Bool(result))
        }
        (left, right) => Ok(ExplicitValue::Bool(left == right)),
    }
}

fn eval_neq(left: ExplicitValue, right: ExplicitValue) -> Result<ExplicitValue, String> {
    match eval_eq(left, right)? {
        ExplicitValue::Bool(value) => Ok(ExplicitValue::Bool(!value)),
        other => Err(format!("expected bool expression, found {other:?}")),
    }
}

fn eval_int_comparison(
    op: &str,
    left: ExplicitValue,
    right: ExplicitValue,
) -> Result<ExplicitValue, String> {
    match (left, right) {
        (ExplicitValue::Int(left), ExplicitValue::Int(right)) => {
            Ok(ExplicitValue::Bool(compare_ints(op, left, right)?))
        }
        (ExplicitValue::Real(left), ExplicitValue::Real(right)) => {
            Ok(ExplicitValue::Bool(compare_reals(op, &left, &right)?))
        }
        (ExplicitValue::IntDomain(domain), ExplicitValue::Int(value)) => {
            eval_domain_literal_comparison(&domain, op, value).map(ExplicitValue::Bool)
        }
        (ExplicitValue::Int(value), ExplicitValue::IntDomain(domain)) => {
            eval_domain_literal_comparison(&domain, invert_int_comparison(op), value)
                .map(ExplicitValue::Bool)
        }
        (left, right) => Err(format!(
            "expected int comparison, found {left:?} and {right:?}"
        )),
    }
}

fn compare_ints(op: &str, left: i64, right: i64) -> Result<bool, String> {
    match op {
        "<" | "OpLt" => Ok(left < right),
        "<=" | "OpLe" => Ok(left <= right),
        ">" | "OpGt" => Ok(left > right),
        ">=" | "OpGe" => Ok(left >= right),
        _ => Err(format!("unsupported explicit-state int comparison `{op}`")),
    }
}

fn compare_reals(op: &str, left: &str, right: &str) -> Result<bool, String> {
    let left = parse_replay_real(left)?;
    let right = parse_replay_real(right)?;
    match op {
        "<" | "OpLt" => Ok(left < right),
        "<=" | "OpLe" => Ok(left <= right),
        ">" | "OpGt" => Ok(left > right),
        ">=" | "OpGe" => Ok(left >= right),
        _ => Err(format!("unsupported explicit-state real comparison `{op}`")),
    }
}

/// Accept exact rational atoms and the rational forms emitted by SMT models.
/// Algebraic roots and approximate decimals are deliberately not evaluated.
pub(super) fn parse_replay_real(text: &str) -> Result<abide_core::real::Real, String> {
    use abide_core::real::{Real, RealArithError};
    fn expr(
        tokens: &mut std::collections::VecDeque<&str>,
        depth: usize,
    ) -> Result<Real, RealArithError> {
        if depth > 32 {
            return Err(RealArithError::Parse);
        }
        let token = tokens.pop_front().ok_or(RealArithError::Parse)?;
        if token != "(" {
            return token.parse();
        }
        let op = tokens.pop_front().ok_or(RealArithError::Parse)?;
        let left = expr(tokens, depth + 1)?;
        let result = match op {
            "-" => left.checked_neg()?,
            "/" => left.checked_div(expr(tokens, depth + 1)?)?,
            _ => return Err(RealArithError::Parse),
        };
        if tokens.pop_front() != Some(")") {
            return Err(RealArithError::Parse);
        }
        Ok(result)
    }
    let spaced = text.replace('(', " ( ").replace(')', " ) ");
    let mut tokens = spaced.split_whitespace().collect();
    let value = expr(&mut tokens, 0)
        .map_err(|err| format!("cannot replay real value `{text}` exactly: {err}"))?;
    if !tokens.is_empty() {
        return Err(format!("unsupported exact real representation `{text}`"));
    }
    Ok(value)
}

fn eval_domain_literal_comparison(
    domain: &ExplicitIntDomain,
    op: &str,
    value: i64,
) -> Result<bool, String> {
    match op {
        ">" | "OpGt" if int_domain_entails_gt(domain, value) => Ok(true),
        ">" | "OpGt" if int_domain_entails_le(domain, value) => Ok(false),
        ">=" | "OpGe" if int_domain_entails_ge(domain, value) => Ok(true),
        ">=" | "OpGe" if int_domain_entails_lt(domain, value) => Ok(false),
        "<" | "OpLt" if int_domain_entails_lt(domain, value) => Ok(true),
        "<" | "OpLt" if int_domain_entails_ge(domain, value) => Ok(false),
        "<=" | "OpLe" if int_domain_entails_le(domain, value) => Ok(true),
        "<=" | "OpLe" if int_domain_entails_gt(domain, value) => Ok(false),
        _ => Err("explicit-state int domain comparison is not determined".to_owned()),
    }
}

fn int_domain_entails_gt(domain: &ExplicitIntDomain, value: i64) -> bool {
    domain.lower.is_some_and(|bound| {
        if bound.inclusive {
            bound.value > value
        } else {
            bound.value >= value
        }
    })
}

fn int_domain_entails_ge(domain: &ExplicitIntDomain, value: i64) -> bool {
    domain.lower.is_some_and(|bound| bound.value >= value)
}

fn int_domain_entails_lt(domain: &ExplicitIntDomain, value: i64) -> bool {
    domain.upper.is_some_and(|bound| {
        if bound.inclusive {
            bound.value < value
        } else {
            bound.value <= value
        }
    })
}

fn int_domain_entails_le(domain: &ExplicitIntDomain, value: i64) -> bool {
    domain.upper.is_some_and(|bound| bound.value <= value)
}

fn int_domain_contains(domain: &ExplicitIntDomain, value: i64) -> bool {
    !int_domain_entails_gt(domain, value) && !int_domain_entails_lt(domain, value)
}

fn int_domain_is_singleton_value(domain: &ExplicitIntDomain, value: i64) -> bool {
    int_domain_entails_ge(domain, value)
        && int_domain_entails_le(domain, value)
        && int_domain_contains(domain, value)
}

fn eval_unop(op: &str, value: ExplicitValue) -> Result<ExplicitValue, String> {
    if matches!(op, "-" | "OpNeg") {
        if let ExplicitValue::Float(bits) = value {
            return Ok(ExplicitValue::float(-f64::from_bits(bits)));
        }
        if let ExplicitValue::Real(value) = &value {
            return parse_replay_real(value)?
                .checked_neg()
                .map(|value| ExplicitValue::Real(value.to_string()))
                .map_err(|err| err.to_string());
        }
    }
    match op {
        "OpSeqHead" => match value {
            ExplicitValue::Seq(values) => values
                .first()
                .cloned()
                .ok_or_else(|| "head of empty sequence".to_owned()),
            _ => Err("sequence head requires a sequence".to_owned()),
        },
        "OpSeqTail" => match value {
            ExplicitValue::Seq(values) => {
                Ok(ExplicitValue::Seq(values.into_iter().skip(1).collect()))
            }
            _ => Err("sequence tail requires a sequence".to_owned()),
        },
        "not" | "!" | "OpNot" => Ok(ExplicitValue::Bool(!expect_bool(value)?)),
        "-" | "OpNeg" => value
            .as_integer()
            .map(|v| ExplicitValue::from_integer(-v))
            .ok_or_else(|| format!("expected int, found {value:?}")),
        _ => Err(format!("unsupported explicit-state unary operator `{op}`")),
    }
}

fn expect_bool(value: ExplicitValue) -> Result<bool, String> {
    match value {
        ExplicitValue::Bool(value) => Ok(value),
        other => Err(format!("expected bool, found {other:?}")),
    }
}

fn finite_default_value(field: &IRField) -> Result<ExplicitValue, String> {
    let runtime_ty = explicit_runtime_type(&field.ty);
    match (runtime_ty, field.default.as_ref()) {
        (IRType::Float, Some(default)) => match eval_static_finite_expr_for_type(default, &field.ty)? {
            value @ ExplicitValue::Float(_) => Ok(value),
            _ => Err(format!("float field `{}` requires a float default", field.name)),
        },
        (IRType::Real, Some(default)) => match eval_static_finite_expr_for_type(default, &field.ty)? {
            value @ ExplicitValue::Real(_) => Ok(value),
            _ => Err(format!("unsupported explicit-state field `{}`; real default must evaluate to real", field.name)),
        },
        (IRType::Seq { .. } | IRType::Record { .. } | IRType::Set { .. } | IRType::Map { .. }, Some(default)) => eval_static_finite_expr_for_type(default, &field.ty),
        (IRType::Int, Some(default)) => match eval_static_finite_expr_for_type(default, &field.ty)?
        {
            value @ (ExplicitValue::Int(_) | ExplicitValue::BigInt(_)) => Ok(value),
            _ => Err(format!(
                "unsupported explicit-state field `{}`; int default must evaluate to int",
                field.name
            )),
        },
        (IRType::Int, None) => Ok(ExplicitValue::Int(0)),
        (IRType::String, Some(default)) => {
            match eval_static_finite_expr_for_type(default, &field.ty)? {
                ExplicitValue::Str(value) => Ok(ExplicitValue::Str(value)),
                _ => Err(format!(
                    "unsupported explicit-state field `{}`; string default must evaluate to string",
                    field.name
                )),
            }
        }
        (IRType::Bool, Some(default)) => match eval_static_finite_expr_for_type(default, &field.ty)?
        {
            ExplicitValue::Bool(value) => Ok(ExplicitValue::Bool(value)),
            _ => Err(format!(
                "unsupported explicit-state field `{}`; bool default must evaluate to bool",
                field.name
            )),
        },
        (IRType::Bool, None) => Ok(ExplicitValue::Bool(false)),
        (IRType::Enum { variants, .. }, Some(default))
            if variants.iter().all(|variant| {
                variant
                    .fields
                    .iter()
                    .all(|field| finite_values_for_type(&field.ty).is_ok())
            }) =>
        {
            match eval_static_finite_expr_for_type(default, &field.ty)? {
                value @ ExplicitValue::Enum { .. } => Ok(value),
                _ => Err(format!(
                    "unsupported explicit-state field `{}`; enum default must evaluate to enum",
                    field.name
                )),
            }
        }
        (IRType::Enum { name, variants }, None)
            if variants.iter().all(|variant| variant.fields.is_empty()) =>
        {
            let first = variants
                .first()
                .ok_or_else(|| format!("enum `{name}` has no variants"))?;
            Ok(ExplicitValue::Enum {
                enum_name: name.clone(),
                variant: first.name.clone(),
                fields: vec![],
            })
        }
        (IRType::Identity, None) => Err("unsupported explicit-state unconstrained identity reference".to_owned()),
        _ => Err(format!(
            "unsupported explicit-state field `{}`; only Bool, Int, String with deterministic defaults, identity, and finite enums are supported",
            field.name
        )),
    }
}

fn entity_field_default_value(
    field: &IRField,
    entity_name: &str,
    slot: usize,
) -> Result<ExplicitValue, String> {
    match (&field.ty, field.default.as_ref()) {
        (IRType::Identity, None) if field.is_identity => {
            Ok(ExplicitValue::Identity(format!("{entity_name}#{slot}")))
        }
        _ => finite_default_value(field),
    }
}

fn unconstrained_finite_initial_values(
    field: &IRField,
) -> Result<Option<Vec<ExplicitValue>>, String> {
    if field.default.is_some() {
        return Ok(None);
    }
    finite_values_for_type(&field.ty).map(Some).or(Ok(None))
}

fn enum_field_reaches(ty: &IRType, owner: &str) -> bool {
    matches!(explicit_runtime_type(ty), IRType::Enum { name, variants } if name == owner ||
        variants.iter().flat_map(|v| &v.fields).any(|f| enum_field_reaches(&f.ty, owner)))
}

fn finite_values_for_type(ty: &IRType) -> Result<Vec<ExplicitValue>, String> {
    match explicit_runtime_type(ty) {
        IRType::Bool => Ok(vec![ExplicitValue::Bool(false), ExplicitValue::Bool(true)]),
        // A nominal reference at a recursive edge omits its declaration's
        // variants. Enumerating it as empty drops every recursive constructor.
        IRType::Enum { name, variants }
            if variants.is_empty()
                || variants
                    .iter()
                    .flat_map(|v| &v.fields)
                    .any(|f| enum_field_reaches(&f.ty, name)) =>
        {
            Err(format!(
                "cannot enumerate recursive or nominal enum `{name}`"
            ))
        }
        IRType::Enum { name, variants }
            if variants.iter().all(|variant| {
                variant
                    .fields
                    .iter()
                    .all(|field| finite_values_for_type(&field.ty).is_ok())
            }) =>
        {
            let mut values = Vec::new();
            for variant in variants {
                for fields in enumerate_variant_field_values(&variant.fields)? {
                    values.push(ExplicitValue::Enum {
                        enum_name: name.clone(),
                        variant: variant.name.clone(),
                        fields,
                    });
                }
            }
            Ok(values)
        }
        _ => Err("explicit-state only supports Bool and finite-enum step parameters".to_owned()),
    }
}

fn enumerate_variant_field_values(
    fields: &[crate::ir::types::IRVariantField],
) -> Result<Vec<Vec<(String, ExplicitValue)>>, String> {
    let mut out = vec![Vec::new()];
    for field in fields {
        let values = finite_values_for_type(&field.ty)?;
        let mut next = Vec::new();
        for prefix in &out {
            for value in &values {
                let mut extended = prefix.clone();
                extended.push((field.name.clone(), value.clone()));
                next.push(extended);
            }
        }
        out = next;
    }
    Ok(out)
}

#[cfg(test)]
fn eval_static_finite_expr(expr: &IRExpr) -> Result<ExplicitValue, String> {
    eval_static_finite_expr_with_locals(expr, &HashMap::new(), None)
}

fn eval_static_finite_expr_for_type(
    expr: &IRExpr,
    expected_ty: &IRType,
) -> Result<ExplicitValue, String> {
    eval_static_finite_expr_with_locals(expr, &HashMap::new(), Some(expected_ty))
}

fn eval_static_bool_expr_with_locals(
    expr: &IRExpr,
    value_locals: &HashMap<String, ExplicitValue>,
) -> Result<bool, String> {
    match eval_static_finite_expr_with_locals(expr, value_locals, Some(&IRType::Bool))? {
        ExplicitValue::Bool(value) => Ok(value),
        _ => Err("explicit-state static finite expression must be bool".to_owned()),
    }
}

fn eval_static_finite_expr_with_locals(
    expr: &IRExpr,
    value_locals: &HashMap<String, ExplicitValue>,
    expected_ty: Option<&IRType>,
) -> Result<ExplicitValue, String> {
    match expr {
        IRExpr::MapUpdate {
            map,
            key,
            value,
            ty:
                ty @ IRType::Map {
                    key: key_ty,
                    value: value_ty,
                },
            ..
        } => {
            // Evaluate every write in source order, including overwritten
            // entries. Match the runtime map update's concrete key semantics.
            let ExplicitValue::Map(mut entries) =
                eval_static_finite_expr_with_locals(map, value_locals, Some(ty))?
            else {
                return Err("expected map for update".into());
            };
            let key = eval_static_finite_expr_with_locals(key, value_locals, Some(key_ty))?
                .concrete_member()?;
            let value = eval_static_finite_expr_with_locals(value, value_locals, Some(value_ty))?
                .concrete_member()?;
            entries.insert(key, value);
            Ok(ExplicitValue::Map(entries))
        }
        IRExpr::MapLit { entries, .. } => entries
            .iter()
            .map(|(k, v)| {
                Ok((
                    eval_static_finite_expr_with_locals(k, value_locals, explicit_expr_type(k))?
                        .concrete_member()?,
                    eval_static_finite_expr_with_locals(v, value_locals, explicit_expr_type(v))?
                        .concrete_member()?,
                ))
            })
            .collect::<Result<_, _>>()
            .map(ExplicitValue::Map),
        IRExpr::SetLit { elements, .. } => elements
            .iter()
            .map(|v| {
                eval_static_finite_expr_with_locals(v, value_locals, explicit_expr_type(v))?
                    .concrete_member()
            })
            .collect::<Result<_, _>>()
            .map(ExplicitValue::Set),
        IRExpr::Tuple { elements, ty, .. } => explicit_product_value(
            ty,
            elements
                .iter()
                .map(|element| {
                    eval_static_finite_expr_with_locals(
                        element,
                        value_locals,
                        explicit_expr_type(element),
                    )
                })
                .collect::<Result<Vec<_>, _>>()?,
        ),
        IRExpr::SeqLit { elements, ty, .. } => {
            let element = match ty {
                IRType::Seq { element } => Some(element.as_ref()),
                _ => None,
            };
            elements
                .iter()
                .map(|e| eval_static_finite_expr_with_locals(e, value_locals, element))
                .collect::<Result<Vec<_>, _>>()
                .map(ExplicitValue::Seq)
        }
        IRExpr::Index { map, key, .. } if is_sequence_expr(map) => sequence_index(
            eval_static_finite_expr_with_locals(map, value_locals, None)?,
            eval_static_finite_expr_with_locals(key, value_locals, None)?,
        ),
        IRExpr::Card { expr, .. } if is_sequence_expr(expr) => {
            let ExplicitValue::Seq(values) =
                eval_static_finite_expr_with_locals(expr, value_locals, None)?
            else {
                return Err("expected sequence".to_owned());
            };
            Ok(ExplicitValue::from_integer(values.len().into()))
        }
        IRExpr::Lit {
            value: LitVal::Bool { value },
            ..
        } => Ok(ExplicitValue::Bool(*value)),
        IRExpr::Lit {
            value: LitVal::Int { value },
            ..
        } => Ok(ExplicitValue::Int(*value)),
        IRExpr::Lit {
            value: LitVal::BigInt { value },
            ..
        } => Ok(ExplicitValue::BigInt(value.clone())),
        IRExpr::Lit {
            value: LitVal::Real { value },
            ..
        } => Ok(ExplicitValue::Real(value.to_string())),
        IRExpr::Lit {
            value: LitVal::Float { value },
            ..
        } => Ok(ExplicitValue::float(*value)),
        IRExpr::Lit {
            value: LitVal::Str { value },
            ..
        } => Ok(ExplicitValue::Str(value.clone())),
        IRExpr::Ctor {
            enum_name,
            ctor,
            args,
            ..
        } => {
            let variant_field_types = expected_ty.and_then(|ty| {
                let IRType::Enum { variants, .. } = ty else {
                    return None;
                };
                variants.iter().find(|variant| variant.name == *ctor)
            });
            let fields = args
                .iter()
                .map(|(name, expr)| {
                    let field_ty = variant_field_types.and_then(|variant| {
                        variant
                            .fields
                            .iter()
                            .find(|field| field.name == *name)
                            .map(|field| &field.ty)
                    });
                    eval_static_finite_expr_with_locals(expr, value_locals, field_ty)
                        .map(|value| (name.clone(), value))
                })
                .collect::<Result<Vec<_>, _>>()?;
            Ok(ExplicitValue::Enum {
                enum_name: enum_name.clone(),
                variant: ctor.clone(),
                fields,
            })
        }
        IRExpr::Var { name, .. } => value_locals
            .get(name)
            .cloned()
            .or_else(|| fieldless_enum_variant_value_for_type(name, expected_ty))
            .ok_or_else(|| format!("unknown explicit-state static finite local `{name}`")),
        IRExpr::Field { expr, field, .. } => {
            match eval_static_finite_expr_with_locals(expr, value_locals, None)? {
                ExplicitValue::Tuple(values) => crate::ir::types::tuple_field_index(field)
                    .and_then(|i| values.get(i))
                    .cloned()
                    .ok_or_else(|| format!("unknown tuple component `{field}`")),
                ExplicitValue::Record(fields) => fields
                    .get(field)
                    .cloned()
                    .ok_or_else(|| format!("unknown explicit-state record field `{field}`")),
                ExplicitValue::Enum { fields, .. } => fields
                    .into_iter()
                    .find_map(|(name, value)| (name == *field).then_some(value))
                    .ok_or_else(|| format!("unknown explicit-state enum payload field `{field}`")),
                _ => Err("unsupported field projection in explicit-state fragment".to_owned()),
            }
        }
        IRExpr::UnOp { op, operand, .. } => eval_unop(
            op,
            eval_static_finite_expr_with_locals(operand, value_locals, None)?,
        ),
        IRExpr::BinOp {
            op, left, right, ..
        } => eval_binop(
            op,
            eval_static_finite_expr_with_locals(left, value_locals, None)?,
            eval_static_finite_expr_with_locals(right, value_locals, None)?,
        ),
        IRExpr::Let { bindings, body, .. } => {
            let mut nested_value_locals = value_locals.clone();
            for binding in bindings {
                let value =
                    eval_static_finite_expr_with_locals(&binding.expr, &nested_value_locals, None)?;
                nested_value_locals.insert(binding.name.clone(), value);
            }
            eval_static_finite_expr_with_locals(body, &nested_value_locals, expected_ty)
        }
        IRExpr::IfElse {
            cond,
            then_body,
            else_body: Some(else_body),
            ..
        } => {
            if eval_static_bool_expr_with_locals(cond, value_locals)? {
                eval_static_finite_expr_with_locals(then_body, value_locals, expected_ty)
            } else {
                eval_static_finite_expr_with_locals(else_body, value_locals, expected_ty)
            }
        }
        IRExpr::IfElse {
            else_body: None, ..
        } => Err("unsupported explicit-state finite enum payload expression".to_owned()),
        IRExpr::Match {
            scrutinee, arms, ..
        } => {
            let scrutinee_value =
                eval_static_finite_expr_with_locals(scrutinee, value_locals, None)?;
            for arm in arms {
                if !pattern_matches(&scrutinee_value, &arm.pattern) {
                    continue;
                }
                let arm_value_locals =
                    pattern_value_locals(value_locals, &arm.pattern, &scrutinee_value);
                if let Some(guard) = &arm.guard {
                    if !eval_static_bool_expr_with_locals(guard, &arm_value_locals)? {
                        continue;
                    }
                }
                return eval_static_finite_expr_with_locals(
                    &arm.body,
                    &arm_value_locals,
                    expected_ty,
                );
            }
            Err("non-exhaustive match in explicit-state fragment".to_owned())
        }
        _ => Err("unsupported explicit-state finite enum payload expression".to_owned()),
    }
}

fn supports_explicit_param_type(ty: &IRType) -> bool {
    matches!(explicit_runtime_type(ty), IRType::Entity { .. }) || finite_values_for_type(ty).is_ok()
}

// Executing a supplied argument does not require enumerating its domain.
// Root command enumeration still uses supports_explicit_param_type.
fn supports_explicit_argument_type(ty: &IRType) -> bool {
    matches!(explicit_runtime_type(ty), IRType::Int)
        || replay_data_type(ty)
        || supports_explicit_param_type(ty)
}

fn contains_real_type(ty: &IRType) -> bool {
    match explicit_runtime_type(ty) {
        IRType::Real => true,
        IRType::Seq { element } | IRType::Set { element } => contains_real_type(element),
        IRType::Map { key, value } => contains_real_type(key) || contains_real_type(value),
        IRType::Tuple { elements } => elements.iter().any(contains_real_type),
        IRType::Record { fields, .. } => fields.iter().any(|f| contains_real_type(&f.ty)),
        IRType::Enum { variants, .. } => variants
            .iter()
            .any(|v| v.fields.iter().any(|f| contains_real_type(&f.ty))),
        _ => false,
    }
}

fn potentially_unbounded_type(ty: &IRType) -> bool {
    match explicit_runtime_type(ty) {
        IRType::Int | IRType::Real | IRType::Float | IRType::Seq { .. } => true,
        IRType::Tuple { elements } => elements.iter().any(potentially_unbounded_type),
        IRType::Record { fields, .. } => fields.iter().any(|f| potentially_unbounded_type(&f.ty)),
        IRType::Enum { variants, .. } => variants
            .iter()
            .any(|v| v.fields.iter().any(|f| potentially_unbounded_type(&f.ty))),
        _ => false,
    }
}

fn is_sequence_expr(expr: &IRExpr) -> bool {
    explicit_expr_type(expr)
        .is_some_and(|ty| matches!(explicit_runtime_type(ty), IRType::Seq { .. }))
}

fn sequence_index(value: ExplicitValue, index: ExplicitValue) -> Result<ExplicitValue, String> {
    let ExplicitValue::Seq(values) = value else {
        return Err("sequence indexing requires a sequence".to_owned());
    };
    let index = index
        .as_integer()
        .and_then(|n| usize::try_from(n).ok())
        .ok_or_else(|| "sequence index must be a nonnegative integer".to_owned())?;
    values
        .get(index)
        .cloned()
        .ok_or_else(|| "sequence index out of bounds".to_owned())
}

fn explicit_runtime_type(ty: &IRType) -> &IRType {
    let mut current = ty;
    while let IRType::Refinement { base, .. } = current {
        current = base;
    }
    current
}

fn has_unconstrained_int_initial_value(
    ty: &IRType,
    default: Option<&IRExpr>,
    initial_constraint: Option<&IRExpr>,
) -> bool {
    matches!(explicit_runtime_type(ty), IRType::Int)
        && default.is_none()
        && initial_constraint.is_none()
}

fn ensure_supported_explicit_param_type(ty: &IRType) -> Result<(), String> {
    if supports_explicit_param_type(ty) {
        Ok(())
    } else {
        Err("explicit-state only supports Bool, finite-enum, and entity step parameters".to_owned())
    }
}

fn finite_values_for_param(
    ty: &IRType,
    state: &ExplicitState,
    entity_specs: &[ExplicitEntitySpec<'_>],
) -> Result<Vec<ExplicitValue>, String> {
    match explicit_runtime_type(ty) {
        IRType::Entity { name } => {
            let Some((entity_index, spec)) = entity_specs
                .iter()
                .enumerate()
                .find(|(_, spec)| spec.name == *name)
            else {
                return Err(format!(
                    "unknown explicit-state entity parameter domain `{name}`"
                ));
            };
            Ok((0..spec.slot_count)
                .filter(|slot| state.entity_slots[entity_index][*slot].active)
                .map(|slot| ExplicitValue::SlotRef(op::EntitySlotRef::new(name.clone(), slot)))
                .collect())
        }
        _ => finite_values_for_type(ty),
    }
}

#[cfg(test)]
fn enumerate_param_bindings(
    params: &[IRTransParam],
) -> Result<Vec<HashMap<String, ExplicitValue>>, String> {
    let mut out = vec![HashMap::new()];
    for param in params {
        let domain = finite_values_for_type(&param.ty)?;
        let mut next = Vec::new();
        for bindings in &out {
            for value in &domain {
                let mut extended = bindings.clone();
                extended.insert(param.name.clone(), value.clone());
                next.push(extended);
            }
        }
        out = next;
    }
    Ok(out)
}

fn enumerate_fair_param_bindings(
    params: &[IRTransParam],
    entity_specs: &[ExplicitEntitySpec<'_>],
) -> Result<Vec<HashMap<String, ExplicitValue>>, String> {
    let mut out = vec![HashMap::new()];
    for param in params {
        let domain = finite_values_for_fair_param(&param.ty, entity_specs)?;
        let mut next = Vec::new();
        for bindings in &out {
            for value in &domain {
                let mut extended = bindings.clone();
                extended.insert(param.name.clone(), value.clone());
                next.push(extended);
            }
        }
        out = next;
    }
    Ok(out)
}

fn enumerate_param_bindings_for_state(
    params: &[IRTransParam],
    state: &ExplicitState,
    entity_specs: &[ExplicitEntitySpec<'_>],
) -> Result<Vec<HashMap<String, ExplicitValue>>, String> {
    let mut out = vec![HashMap::new()];
    for param in params {
        let domain = finite_values_for_param(&param.ty, state, entity_specs)?;
        let mut next = Vec::new();
        for bindings in &out {
            for value in &domain {
                let mut extended = bindings.clone();
                extended.insert(param.name.clone(), value.clone());
                next.push(extended);
            }
        }
        out = next;
    }
    Ok(out)
}

fn finite_values_for_fair_param(
    ty: &IRType,
    entity_specs: &[ExplicitEntitySpec<'_>],
) -> Result<Vec<ExplicitValue>, String> {
    match explicit_runtime_type(ty) {
        IRType::Entity { name } => {
            let Some(spec) = entity_specs.iter().find(|spec| spec.name == *name) else {
                return Err(format!(
                    "unknown explicit-state entity fairness parameter domain `{name}`"
                ));
            };
            Ok((0..spec.slot_count)
                .map(|slot| ExplicitValue::SlotRef(op::EntitySlotRef::new(name.clone(), slot)))
                .collect())
        }
        _ => finite_values_for_type(ty),
    }
}

fn witness_value(value: &ExplicitValue) -> op::WitnessValue {
    match value {
        ExplicitValue::Set(values) => {
            op::WitnessValue::Set(values.iter().map(witness_value).collect())
        }
        ExplicitValue::Map(entries) => op::WitnessValue::Map(
            entries
                .iter()
                .map(|(k, v)| (witness_value(k), witness_value(v)))
                .collect(),
        ),
        ExplicitValue::Record(fields) => op::WitnessValue::Record(
            fields
                .iter()
                .map(|(name, value)| (name.clone(), witness_value(value)))
                .collect(),
        ),
        ExplicitValue::Seq(values) => {
            op::WitnessValue::Seq(values.iter().map(witness_value).collect())
        }
        ExplicitValue::Int(value) => op::WitnessValue::Int(*value),
        ExplicitValue::BigInt(value) => op::WitnessValue::BigInt(value.clone()),
        ExplicitValue::IntDomain(domain) => op::WitnessValue::Int(domain.representative),
        ExplicitValue::Real(value) => op::WitnessValue::Real(value.clone()),
        ExplicitValue::Float(bits) => op::WitnessValue::Float(f64::from_bits(*bits).to_string()),
        ExplicitValue::Bool(value) => op::WitnessValue::Bool(*value),
        ExplicitValue::Str(value) => op::WitnessValue::String(value.clone()),
        ExplicitValue::Enum {
            enum_name,
            variant,
            fields,
        } => op::WitnessValue::EnumVariant {
            enum_name: enum_name.clone(),
            variant: variant.clone(),
            fields: fields
                .iter()
                .map(|(name, value)| (name.clone(), witness_value(value)))
                .collect::<BTreeMap<_, _>>(),
        },
        ExplicitValue::Tuple(values) => {
            op::WitnessValue::Tuple(values.iter().map(witness_value).collect())
        }
        ExplicitValue::Identity(value) => op::WitnessValue::Identity(value.clone()),
        ExplicitValue::SlotRef(slot_ref) => op::WitnessValue::SlotRef(slot_ref.clone()),
    }
}

fn render_tuple_suffix(tuple: &HashMap<String, ExplicitValue>) -> String {
    let mut fields = tuple.iter().collect::<Vec<_>>();
    fields.sort_by_key(|(field, _)| *field);
    let rendered = fields
        .into_iter()
        .map(|(name, value)| format!("{name}={}", render_explicit_value(value)))
        .collect::<Vec<_>>()
        .join(", ");
    format!("({rendered})")
}

fn render_choice_suffix(tuple: &[ExplicitChoiceBinding]) -> String {
    if tuple.is_empty() {
        return String::new();
    }
    let parts = tuple
        .iter()
        .map(|binding| {
            format!(
                "{}={}[{}]",
                binding.binder,
                binding.selected.entity(),
                binding.selected.slot()
            )
        })
        .collect::<Vec<_>>()
        .join(",");
    format!("[{parts}]")
}

fn render_explicit_value(value: &ExplicitValue) -> String {
    match value {
        ExplicitValue::Set(values) => format!(
            "Set({})",
            values
                .iter()
                .map(render_explicit_value)
                .collect::<Vec<_>>()
                .join(", ")
        ),
        ExplicitValue::Map(values) => format!(
            "Map({})",
            values
                .iter()
                .map(|(key, value)| format!(
                    "{}, {}",
                    render_explicit_value(key),
                    render_explicit_value(value)
                ))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        ExplicitValue::Record(fields) => format!(
            "{{{}}}",
            fields
                .iter()
                .map(|(name, value)| format!("{name}: {}", render_explicit_value(value)))
                .collect::<Vec<_>>()
                .join(", ")
        ),

        ExplicitValue::Seq(values) => format!(
            "Seq({})",
            values
                .iter()
                .map(render_explicit_value)
                .collect::<Vec<_>>()
                .join(", ")
        ),
        ExplicitValue::Int(value) => value.to_string(),
        ExplicitValue::BigInt(value) => value.to_string(),
        ExplicitValue::IntDomain(domain) => domain.representative.to_string(),
        ExplicitValue::Real(value) => value.clone(),
        ExplicitValue::Float(bits) => f64::from_bits(*bits).to_string(),
        ExplicitValue::Bool(value) => value.to_string(),
        ExplicitValue::Str(value) => value.clone(),
        ExplicitValue::Enum { variant, .. } => variant.clone(),
        ExplicitValue::Tuple(values) => format!(
            "({})",
            values
                .iter()
                .map(render_explicit_value)
                .collect::<Vec<_>>()
                .join(", ")
        ),
        ExplicitValue::Identity(value) => value.clone(),
        ExplicitValue::SlotRef(slot_ref) => format!("{}#{}", slot_ref.entity(), slot_ref.slot()),
    }
}

fn explicit_slot_binding_for_ref(
    entity_specs: &[ExplicitEntitySpec<'_>],
    selected: &op::EntitySlotRef,
) -> Result<ExplicitSlotBinding, String> {
    let Some((entity_index, _)) = entity_specs
        .iter()
        .enumerate()
        .find(|(_, spec)| spec.name == selected.entity() && selected.slot() < spec.slot_count)
    else {
        return Err(format!(
            "explicit-state entity slot reference `{}#{}` is not modeled",
            selected.entity(),
            selected.slot()
        ));
    };
    Ok(ExplicitSlotBinding {
        entity_index,
        slot: selected.slot(),
    })
}

fn render_explicit_edge_label(edge: &ExplicitEdge) -> String {
    match edge {
        ExplicitEdge::Step {
            system,
            step_name,
            params,
            choices,
            ..
        } => {
            let mut parts = Vec::new();
            if !params.is_empty() {
                parts.push(format!(
                    "params({})",
                    params
                        .iter()
                        .map(|binding| {
                            format!("{}={}", binding.name, render_explicit_value(&binding.value))
                        })
                        .collect::<Vec<_>>()
                        .join(", ")
                ));
            }
            if !choices.is_empty() {
                parts.push(format!(
                    "choices({})",
                    choices
                        .iter()
                        .map(|choice| match choice {
                            op::Choice::Choose { binder, selected } => {
                                format!("{binder}={}#{}", selected.entity(), selected.slot())
                            }
                            op::Choice::ForAll { binder, iterated } => format!(
                                "{binder}=[{}]",
                                iterated
                                    .iter()
                                    .map(|slot| format!("{}#{}", slot.entity(), slot.slot()))
                                    .collect::<Vec<_>>()
                                    .join(", ")
                            ),
                            op::Choice::Create { created } => {
                                format!("create={}#{}", created.entity(), created.slot())
                            }
                        })
                        .collect::<Vec<_>>()
                        .join(", ")
                ));
            }
            if parts.is_empty() {
                format!("{system}::{step_name}")
            } else {
                format!("{system}::{step_name} [{}]", parts.join("; "))
            }
        }
        ExplicitEdge::Stutter => "stutter".to_owned(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::types::{
        IRActionMatchArm, IRActionMatchScrutinee, IRFieldPat, IRMatchArm, IRPattern, IRTransRef,
        IRUpdate, IRVariant,
    };
    use crate::verify::unsupported_corpus;

    #[test]
    fn recursive_witness_requires_complete_payloads_and_every_leaf_domain() {
        let ir = crate::verify::tests::lower_source_file(
            "witness.ab",
            r"
            type Byte = int { $ >= 0 and $ <= 255 };
            enum List = End | Node { byte:Byte, tail:List };
            system S { command accept(xs:List) = {} }
        ",
        );
        let step = &ir.systems[0].actions[0];
        let ty = &step.params[0].ty;
        assert!(
            !supports_explicit_param_type(ty),
            "a witness is not an enumeration"
        );
        let end = ExplicitValue::Enum {
            enum_name: "List".into(),
            variant: "End".into(),
            fields: vec![],
        };
        let node = |byte, tail| ExplicitValue::Enum {
            enum_name: "List".into(),
            variant: "Node".into(),
            fields: vec![
                ("byte".into(), ExplicitValue::Int(byte)),
                ("tail".into(), tail),
            ],
        };
        let valid = node(0, node(255, end.clone()));
        assert!(
            replay_value_has_type(&valid, ty),
            "complete recursive payload at both boundaries"
        );
        for invalid in [
            node(0, node(-1, end.clone())),
            node(0, node(256, end.clone())),
            node(0, ExplicitValue::Bool(false)),
        ] {
            assert!(!replay_value_has_type(&invalid, ty));
        }
        for (name, tag, fields) in [
            ("List", "Node", vec![]),
            ("Other", "End", vec![]),
            ("List", "Missing", vec![]),
            (
                "List",
                "End",
                vec![("unexpected".into(), ExplicitValue::Bool(true))],
            ),
        ] {
            let wrong = ExplicitValue::Enum {
                enum_name: name.into(),
                variant: tag.into(),
                fields,
            };
            assert!(!replay_value_has_type(&node(0, wrong), ty));
        }
    }

    fn store_quantifier(mode: QuantifierMode, store: &str, body: IRExpr) -> IRExpr {
        let domain = IRType::Entity {
            name: "Task".to_owned(),
        };
        let guard = IRExpr::Index {
            map: Box::new(var(
                store,
                IRType::Set {
                    element: Box::new(domain.clone()),
                },
            )),
            key: Box::new(var("t", domain.clone())),
            ty: IRType::Bool,
            span: None,
        };
        let body = Box::new(bin(
            if matches!(mode, QuantifierMode::Forall) {
                "OpImplies"
            } else {
                "OpAnd"
            },
            guard,
            body,
        ));
        match mode {
            QuantifierMode::Forall => IRExpr::Forall {
                var: "t".to_owned(),
                domain,
                body,
                span: None,
            },
            QuantifierMode::Exists => IRExpr::Exists {
                var: "t".to_owned(),
                domain,
                body,
                span: None,
            },
            QuantifierMode::One => IRExpr::One {
                var: "t".to_owned(),
                domain,
                body,
                span: None,
            },
            QuantifierMode::Lone => IRExpr::Lone {
                var: "t".to_owned(),
                domain,
                body,
                span: None,
            },
        }
    }

    #[test]
    fn nullary_entity_default_is_resolved_before_enumeration() {
        let ir = crate::verify::tests::lower_source_file(
            "entity_default.ab",
            "struct Cell { value: int }
             fn initial(): Cell { Cell { value: 42 } }
             entity Case { data: Cell = initial(); }
             system S(cases: Store<Case>) { command tick() = {} }
             verify v { assume { store cases: Case[1]; let s = S { cases: cases }; }
               assert always all c: Case | c.data.value == 42; }",
        );
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let obligation =
            transition::TransitionVerifyObligation::for_verify(&ir, &vctx, &ir.verifies[0], &defs)
                .unwrap();
        let (model, _) = ExplicitModel::from_obligation(&obligation, &vctx)
            .unwrap()
            .expect("finite entity model");
        let field = model.entity_specs[0]
            .fields
            .iter()
            .find(|f| f.name == "data")
            .unwrap();
        assert!(
            matches!(entity_field_default_value(field, "Case", 0).unwrap(),
                         ExplicitValue::Record(fields) if fields.get("value") == Some(&ExplicitValue::Int(42)))
        );
    }

    #[test]
    fn nullary_record_default_is_concrete_in_the_initial_state() {
        let ir = crate::verify::tests::lower_source_file(
            "initial.ab",
            "struct Cell { value: int }
             fn initial(): Cell { Cell { value: 42 } }
             system S { cell: Cell = initial(); command tick() = {} }
             verify v { assume { let s = S {}; } assert always cell.value == 42; }",
        );
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let obligation =
            transition::TransitionVerifyObligation::for_verify(&ir, &vctx, &ir.verifies[0], &defs)
                .unwrap();
        let (_, initial) = ExplicitModel::from_obligation(&obligation, &vctx)
            .unwrap()
            .expect("finite record model");
        assert_eq!(initial.len(), 1);
        assert!(
            matches!(initial[0].system_values.as_slice(), [ExplicitValue::Record(fields)] if fields.get("value") == Some(&ExplicitValue::Int(42)))
        );
    }

    #[test]
    fn record_values_preserve_names_projection_and_replay() {
        let ty = IRType::Record {
            name: "Cell".to_owned(),
            fields: vec![
                crate::ir::types::IRRecordField {
                    name: "value".to_owned(),
                    ty: IRType::Int,
                },
                crate::ir::types::IRRecordField {
                    name: "ready".to_owned(),
                    ty: IRType::Bool,
                },
            ],
        };
        let expr = IRExpr::Tuple {
            elements: vec![int_lit(7), bool_lit(true)],
            ty,
            span: None,
        };
        let value = eval_static_finite_expr(&expr).expect("record literal");
        let witness = witness_value(&value);
        assert!(
            matches!(&witness, op::WitnessValue::Record(fields) if fields.get("value") == Some(&op::WitnessValue::Int(7)))
        );
        assert_eq!(witness_to_explicit_value(&witness), Some(value));
        let field = IRExpr::Field {
            expr: Box::new(expr),
            field: "value".to_owned(),
            ty: IRType::Int,
            span: None,
        };
        assert_eq!(
            eval_static_finite_expr(&field).unwrap(),
            ExplicitValue::Int(7)
        );
    }

    #[test]
    fn explicit_validator_accepts_store_qualified_entity_quantifiers() {
        let specs = vec![entity_spec()];
        for mode in [
            QuantifierMode::Forall,
            QuantifierMode::Exists,
            QuantifierMode::One,
            QuantifierMode::Lone,
        ] {
            let expr = store_quantifier(mode, "right", bool_lit(true));
            assert!(
                supports_state_expr(
                    &expr,
                    None,
                    &HashMap::new(),
                    &HashMap::new(),
                    &specs,
                    &HashSet::new(),
                    &HashMap::new()
                ),
                "store-qualified binder rejected: {expr:?}"
            );
        }
    }

    fn quantifier_wrappers(expr: &IRExpr) -> Vec<IRExpr> {
        vec![
            expr.clone(),
            bin("OpAnd", bool_lit(true), expr.clone()),
            IRExpr::UnOp {
                op: "OpNot".to_owned(),
                ty: IRType::Bool,
                span: None,
                operand: Box::new(IRExpr::UnOp {
                    op: "OpNot".to_owned(),
                    ty: IRType::Bool,
                    span: None,
                    operand: Box::new(expr.clone()),
                }),
            },
            IRExpr::IfElse {
                cond: Box::new(bool_lit(true)),
                then_body: Box::new(expr.clone()),
                else_body: Some(Box::new(bool_lit(false))),
                span: None,
            },
            IRExpr::Let {
                bindings: vec![crate::ir::types::LetBinding {
                    name: "q".to_owned(),
                    ty: IRType::Bool,
                    expr: expr.clone(),
                }],
                body: Box::new(var("q", IRType::Bool)),
                span: None,
            },
            IRExpr::Match {
                scrutinee: Box::new(bool_lit(true)),
                arms: vec![IRMatchArm {
                    pattern: IRPattern::PWild,
                    guard: Some(bool_lit(true)),
                    body: expr.clone(),
                }],
                span: None,
            },
        ]
    }

    fn store_quantifier_fixture() -> (
        ExplicitState,
        Vec<ExplicitEntitySpec<'static>>,
        HashMap<String, VerifyStoreRange>,
    ) {
        let mut spec = entity_spec();
        spec.slot_count = 4;
        let specs = vec![spec];
        let state = ExplicitState {
            completions: Default::default(),
            system_values: vec![],
            entity_slots: vec![vec![
                ExplicitEntitySlotState {
                    active: true,
                    values: vec![ExplicitValue::Bool(false)],
                },
                ExplicitEntitySlotState {
                    active: false,
                    values: vec![ExplicitValue::Bool(false)],
                },
                ExplicitEntitySlotState {
                    active: true,
                    values: vec![ExplicitValue::Bool(true)],
                },
                ExplicitEntitySlotState {
                    active: false,
                    values: vec![ExplicitValue::Bool(false)],
                },
            ]],
        };
        let stores = HashMap::from([
            (
                "left".to_owned(),
                VerifyStoreRange {
                    entity_type: "Task".to_owned(),
                    start_slot: 0,
                    min_active: 1,
                    slot_count: 2,
                },
            ),
            (
                "right".to_owned(),
                VerifyStoreRange {
                    entity_type: "Task".to_owned(),
                    start_slot: 2,
                    min_active: 1,
                    slot_count: 2,
                },
            ),
        ]);
        (state, specs, stores)
    }

    #[test]
    fn entity_balance_sum_uses_only_active_slots_and_exact_integers() {
        let (mut state, specs, stores) = store_quantifier_fixture();
        let sum = IRExpr::Aggregate {
            kind: crate::ir::types::IRAggKind::Sum,
            var: "account".into(),
            domain: IRType::Entity {
                name: specs[0].name.clone(),
            },
            body: Box::new(int_lit(i64::MAX)),
            in_filter: None,
            span: None,
        };
        for (active, expected) in [(true, i128::from(i64::MAX) * 2), (false, 0)] {
            if !active {
                for slot in &mut state.entity_slots[0] {
                    slot.active = false;
                }
            }
            let result = eval_expr_with_store_ranges(
                ExplicitEvalCtx {
                    state: &state,
                    successor: None,
                    current_system: None,
                    system_fields: &HashMap::new(),
                    entity_specs: &specs,
                    store_ranges: &stores,
                    value_locals: &HashMap::new(),
                    slot_locals: &HashMap::new(),
                },
                &sum,
            )
            .unwrap();
            assert_eq!(result.as_integer(), Some(expected.into()));
        }
    }

    #[test]
    fn nested_store_quantifiers_keep_ranges_and_active_members() {
        let (state, specs, stores) = store_quantifier_fixture();
        let fields = HashMap::new();
        let values = HashMap::new();
        let slots = HashMap::new();
        let ctx = ExplicitEvalCtx {
            state: &state,
            successor: None,
            current_system: None,
            system_fields: &fields,
            entity_specs: &specs,
            store_ranges: &stores,
            value_locals: &values,
            slot_locals: &slots,
        };
        let field = IRExpr::Field {
            expr: Box::new(var(
                "t",
                IRType::Entity {
                    name: "Task".to_owned(),
                },
            )),
            field: "active".to_owned(),
            ty: IRType::Bool,
            span: None,
        };
        for (expr, expected) in [
            (
                store_quantifier(QuantifierMode::Forall, "right", field.clone()),
                true,
            ),
            (
                store_quantifier(QuantifierMode::Forall, "left", field.clone()),
                false,
            ),
            (
                store_quantifier(QuantifierMode::Exists, "right", field.clone()),
                true,
            ),
            (
                store_quantifier(QuantifierMode::Exists, "left", field),
                false,
            ),
            (
                store_quantifier(QuantifierMode::One, "right", bool_lit(true)),
                true,
            ),
            (
                store_quantifier(QuantifierMode::Lone, "right", bool_lit(true)),
                true,
            ),
            (
                store_quantifier(QuantifierMode::One, "right", bool_lit(false)),
                false,
            ),
        ] {
            for wrapped in quantifier_wrappers(&expr) {
                assert_eq!(
                    eval_expr_with_store_ranges(ctx, &wrapped),
                    Ok(ExplicitValue::Bool(expected)),
                    "{wrapped:?}"
                );
            }
        }
        let unknown = store_quantifier(QuantifierMode::Forall, "missing", bool_lit(true));
        assert!(
            eval_expr_with_store_ranges(ctx, &unknown).is_err(),
            "unknown stores must not become the global domain"
        );
    }

    #[test]
    fn explicit_store_membership_survives_guard_simplification() {
        let (state, specs, mut stores) = store_quantifier_fixture();
        stores.insert(
            "empty".to_owned(),
            VerifyStoreRange {
                entity_type: "Task".to_owned(),
                start_slot: 4,
                min_active: 0,
                slot_count: 0,
            },
        );
        let fields = HashMap::new();
        let values = HashMap::new();
        for (store, slot, expected) in [
            ("right", 2, true),
            ("left", 2, false),
            ("empty", 2, false),
            ("right", 3, false),
        ] {
            let slots = HashMap::from([(
                "t".to_owned(),
                ExplicitSlotBinding {
                    entity_index: 0,
                    slot,
                },
            )]);
            let ctx = ExplicitEvalCtx {
                state: &state,
                successor: None,
                current_system: None,
                system_fields: &fields,
                entity_specs: &specs,
                store_ranges: &stores,
                value_locals: &values,
                slot_locals: &slots,
            };
            let IRExpr::Exists { body, .. } =
                store_quantifier(QuantifierMode::Exists, store, bool_lit(true))
            else {
                unreachable!()
            };
            let IRExpr::BinOp {
                left: membership, ..
            } = *body
            else {
                unreachable!()
            };
            assert_eq!(
                eval_expr_with_store_ranges(ctx, &membership),
                Ok(ExplicitValue::Bool(expected))
            );
            assert!(supports_state_expr(
                &membership,
                None,
                &fields,
                &HashMap::new(),
                &specs,
                &HashSet::new(),
                &HashMap::from([("t".to_owned(), 0)])
            ));
        }
    }

    fn sequence_literal(values: &[i64]) -> IRExpr {
        IRExpr::SeqLit {
            elements: values.iter().copied().map(int_lit).collect(),
            ty: IRType::Seq {
                element: Box::new(IRType::Int),
            },
            span: None,
        }
    }

    #[test]
    fn explicit_fair_figure_eight_has_a_counterexample() {
        let ir = crate::verify::tests::lower_source_file(
            "fairwalk.ab",
            r"
        enum Place = Hub | Left | Right;
        system Walk {
            place: Place = @Hub;
            command left() when place == @Hub = { place' = @Left; }
            command right() when place == @Hub = { place' = @Right; }
            command back_left() when place == @Left = { place' = @Hub; }
            command back_right() when place == @Right = { place' = @Hub; }
        }
        verify v {
            assume { let walk = Walk {}; strong fair Walk::left; strong fair Walk::right; fair Walk::back_left; fair Walk::back_right; }
            assert eventually false;
        }",
        );
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let obligation =
            transition::TransitionVerifyObligation::for_verify(&ir, &vctx, &ir.verifies[0], &defs)
                .unwrap();
        let (model, initial) = ExplicitModel::from_obligation(&obligation, &vctx)
            .unwrap()
            .expect("finite fair model");
        assert_eq!(model.strong_fair.len(), 2);
        assert_eq!(initial.len(), 1);
        let mut nodes = vec![ExplicitProductState {
            armed: vec![],
            state: initial[0].clone(),
            monitors: vec![MonitorStatus::Pending],
        }];
        let mut adjacency = Vec::new();
        let mut index = 0;
        while index < nodes.len() {
            let mut edges = vec![(index, ExplicitEdge::Stutter)];
            for (state, edge) in model.step_successors(&nodes[index].state).unwrap() {
                let target = match nodes.iter().position(|node| node.state == state) {
                    Some(target) => target,
                    None => {
                        nodes.push(ExplicitProductState {
                            armed: vec![],
                            state,
                            monitors: vec![MonitorStatus::Pending],
                        });
                        nodes.len() - 1
                    }
                };
                edges.push((target, edge));
            }
            adjacency.push(edges);
            index += 1;
        }
        assert_eq!(nodes.len(), 3);
        let all: HashSet<_> = (0..nodes.len()).collect();
        let cycle = model
            .find_fair_cycle_in_scc(&nodes, &adjacency, &all, &all)
            .unwrap();
        assert!(cycle.is_some(), "a fair closed walk can visit Hub twice; simple cycles cannot satisfy both branch obligations");
    }

    #[test]
    fn oneshot_monitor_completes_on_its_initial_response() {
        let mut model = simple_model(leaked_step("idle", vec![]));
        model.liveness_monitors.push(ExplicitLivenessMonitor {
            domains: Vec::new(),
            trigger: bool_lit(true),
            response: bool_lit(true),
            oneshot: true,
            persistence: false,
            initial_scope: false,
            slot_binding: None,
        });
        assert_eq!(
            model
                .advance_monitors(&[MonitorStatus::Idle], &empty_state())
                .unwrap(),
            vec![MonitorStatus::Done]
        );
    }

    #[test]
    fn persistence_monitor_accepts_a_fair_cycle_with_intermittent_false_states() {
        let ir = crate::verify::tests::lower_source_file(
            "persistence.ab",
            r"system Signal { ready: bool = true; command flip() = { ready' = not ready; } }
verify v { assume { let signal = Signal {}; fair Signal::flip; } assert eventually always ready; }",
        );
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let obligation =
            transition::TransitionVerifyObligation::for_verify(&ir, &vctx, &ir.verifies[0], &defs)
                .unwrap();
        let (model, initial) = ExplicitModel::from_obligation(&obligation, &vctx)
            .unwrap()
            .unwrap();
        let first = ExplicitProductState {
            armed: vec![],
            state: initial[0].clone(),
            monitors: vec![MonitorStatus::Idle],
        };
        let (second_state, edge0) = model.step_successors(&first.state).unwrap().remove(0);
        let second = ExplicitProductState {
            armed: vec![],
            state: second_state,
            monitors: model
                .advance_monitors(&first.monitors, &first.state)
                .unwrap(),
        };
        let (third_state, edge1) = model.step_successors(&second.state).unwrap().remove(0);
        let third = ExplicitProductState {
            armed: vec![],
            state: third_state,
            monitors: model
                .advance_monitors(&second.monitors, &second.state)
                .unwrap(),
        };
        let (fourth_state, edge2) = model.step_successors(&third.state).unwrap().remove(0);
        assert_eq!(fourth_state, second.state);
        assert_eq!(
            model
                .advance_monitors(&third.monitors, &third.state)
                .unwrap(),
            second.monitors
        );
        let adjacency = vec![
            vec![(1, edge0.clone())],
            vec![(2, edge1.clone())],
            vec![(1, edge2)],
        ];
        let parents = vec![None, Some((0, edge0)), Some((1, edge1))];
        let result = model
            .find_liveness_violation(
                &[first, second, third],
                &adjacency,
                &parents,
                &ir.verifies[0],
                vec![],
            )
            .unwrap();
        assert!(
            matches!(result, Some(VerificationResult::LivenessViolation { .. })),
            "{result:?}"
        );
    }

    #[test]
    fn explicit_entity_helpers_preserve_guards_and_atomic_updates() {
        let ir = crate::verify::tests::lower_source_file(
            "helpers.ab",
            r"
module Helpers;
fn enabled(n: int): bool = n < 2;
fn increment(n: int): int = n + 1;
fn twice(n: int): int = increment(increment(n));
entity Counter {
  value: int = 0;
  previous: int = 0;
  action tick() when enabled(value) = {
    value' = twice(value);
    previous' = increment(value);
  }
}
system Counting(counters: Store<Counter>) {
  command tick() = { choose c: Counter where true { c.tick(); } }
}
verify safety {
  assume { store counters: Counter[1]; let counting = Counting { counters: counters }; }
  assert always all c: Counter | c.value <= 2;
}
",
        );
        let graph = explore_verify_state_space(
            &ir,
            &ir.verifies[0],
            &super::super::VerifyConfig::default(),
        )
        .unwrap()
        .expect("pure helpers in entity actions");
        assert_eq!(graph.depth_bound, None);
        let values: Vec<_> = graph
            .states
            .iter()
            .map(|state| {
                let fields = state.entity_slots().values().next().unwrap().fields();
                (fields["value"].clone(), fields["previous"].clone())
            })
            .collect();
        assert_eq!(
            values,
            vec![
                (op::WitnessValue::Int(0), op::WitnessValue::Int(0)),
                (op::WitnessValue::Int(2), op::WitnessValue::Int(1)),
            ]
        );
    }

    #[test]
    fn explicit_scheduler_selector_executes_the_source_scan() {
        let original = include_str!("../../../abide/tests/fixtures/atomic_selection.ab");
        for (source, expected) in [
            (original.to_owned(), 0),
            (
                original.replace(
                    "id: 1, priority: priority, affinity: Set(0), deps: Set()",
                    "id: 1, priority: priority, affinity: Set(0), deps: Set(7)",
                ),
                1,
            ),
            (original.replace("affinity: Set(1)", "affinity: Set(0)"), 2),
        ] {
            let ir = crate::verify::tests::lower_source_file("scheduler.ab", &source);
            let graph = explore_verify_state_space(
                &ir,
                &ir.verifies[0],
                &super::super::VerifyConfig::default(),
            )
            .unwrap()
            .expect("exact scheduler execution");
            let states: Vec<_> = graph
                .states
                .iter()
                .map(|state| {
                    let fields = state.entity_slots().values().next().unwrap().fields();
                    (fields["chosen"].clone(), fields["untouched"].clone())
                })
                .collect();
            assert_eq!(
                states,
                vec![
                    (op::WitnessValue::Int(-1), op::WitnessValue::Int(41)),
                    (op::WitnessValue::Int(expected), op::WitnessValue::Int(41)),
                ]
            );
        }
    }

    #[test]
    fn explicit_direct_atomic_computation_preserves_exact_state() {
        let ir = crate::verify::tests::lower_source_file(
            "direct.ab",
            r"
            entity Cell {
                x: int = 1;
                y: int = 0;
                action flip() when x == 1 = {
                    x' = y; y' = x;
                    var n = 0;
                    while n < 3 invariant n >= 0 and n <= 3 decreases 3 - n { n = n + 1; }
                    x' = y + n - 1; y' = x;
                }
            }
            system Runner(cs: Store<Cell>) { command flip() = { choose c: Cell where true { c.flip(); } } }
            verify exact [depth: 2] {
                assume { store cs: Cell[1]; let r = Runner { cs: cs }; stutter; }
                assert always all c: Cell | c.y == 0;
            }
        ",
        );
        let graph = explore_verify_state_space(
            &ir,
            &ir.verifies[0],
            &super::super::VerifyConfig::default(),
        )
        .unwrap()
        .expect("direct atomic computation must have exact execution");
        let states: Vec<_> = graph
            .states
            .iter()
            .map(|state| {
                let fields = state.entity_slots().values().next().unwrap().fields();
                (fields["x"].clone(), fields["y"].clone())
            })
            .collect();
        assert_eq!(
            states,
            vec![
                (op::WitnessValue::Int(1), op::WitnessValue::Int(0)),
                (op::WitnessValue::Int(3), op::WitnessValue::Int(0))
            ]
        );
    }

    #[test]
    fn explicit_direct_atomic_system_computation_preserves_exact_state() {
        let ir = crate::verify::tests::lower_source_file(
            "system_direct.ab",
            r"
            entity Marker { value: int = 41; }
            system Pair(ms: Store<Marker>) {
                x: int = 1; y: int = 0;
                command flip() when x == 1 = { if x == 1 { x' = 3; y' = x; } else { x' = 9; } }
            }
            verify exact [depth: 2] {
                assume { store ms: Marker[1]; let p = Pair { ms: ms }; stutter; }
                assert always ((x == 1 and y == 0) or (x == 3 and y == 1));
            }
        ",
        );
        let graph = explore_verify_state_space(
            &ir,
            &ir.verifies[0],
            &super::super::VerifyConfig::default(),
        )
        .unwrap()
        .unwrap();
        let states: Vec<_> = graph
            .states
            .iter()
            .map(|state| {
                let fields = &state.system_fields()["Pair"];
                (fields["x"].clone(), fields["y"].clone())
            })
            .collect();
        assert_eq!(
            states,
            vec![
                (op::WitnessValue::Int(1), op::WitnessValue::Int(0)),
                (op::WitnessValue::Int(3), op::WitnessValue::Int(1))
            ]
        );
    }

    #[test]
    fn computed_constants_expand_with_call_checks_during_replay() {
        for (arg, valid) in [(4, true), (0, false)] {
            let source = format!(
                r"
fn increment(n: int): int requires n > 0 {{ n + 1 }}
const limit = increment({arg});
system Counter {{ serial: int = 1; command tick() = {{ serial' = limit; }} }}
verify changed [depth: 1] {{ assume {{ let c = Counter {{}}; }} assert always serial < 5; }}"
            );
            let ir = crate::verify::tests::lower_source_file("constant_replay.ab", &source);
            let result = explore_verify_state_space(
                &ir,
                &ir.verifies[0],
                &super::super::VerifyConfig::default(),
            );
            if valid {
                let graph = result.unwrap().expect("exact expansion");
                assert_eq!(graph.states.len(), 2);
            } else {
                assert!(
                    matches!(&result, Err(reason) if reason.contains("contract/assertion")),
                    "{result:?}"
                );
            }
        }
    }

    #[test]
    fn computed_constants_seed_exact_explicit_fields() {
        let ir = crate::verify::tests::lower_source_file(
            "initial.ab",
            r"
const base=4; const limit=base + 1;
system Counter { serial:int=limit; command idle() = {} }
verify positive [depth:1] { assume { let c=Counter{}; stutter; } assert always serial == 5; }",
        );
        let graph = explore_verify_state_space(
            &ir,
            &ir.verifies[0],
            &super::super::VerifyConfig::default(),
        )
        .unwrap()
        .expect("constant initializer");
        assert_eq!(
            graph.states[0].system_fields()["Counter"]["serial"],
            op::WitnessValue::Int(5)
        );
    }

    #[test]
    fn explicit_computations_keep_call_domains_and_discarded_arguments() {
        for (helper, call, expected) in [
            ("fn f(n: int): int requires n > 0 ensures result == n { n }", "f(0)", "contract/assertion"),
            ("fn f(n: int): int = 7;", "f(1 / 0)", "zero"),
            ("fn f(n: int): int { var i = 0; while i < 2 invariant i <= 1 decreases 2 - i { i = i + 1; } i }", "f(0)", "contract/assertion"),
        ] {
            let source = format!(r"
                {helper}
                entity Cell {{ value: int = 0; action set() = {{ value' = {call}; }} }}
                system Runner(cs: Store<Cell>) {{ command run() = {{ choose c: Cell where true {{ c.set(); }} }} }}
                verify test [depth: 1] {{ assume {{ store cs: Cell[1]; let r = Runner {{ cs: cs }}; stutter; }} assert always all c: Cell | c.value == 0; }}
            ");
            let ir = crate::verify::tests::lower_source_file("execution_domains.ab", &source);
            let result = explore_verify_state_space(&ir, &ir.verifies[0], &super::super::VerifyConfig::default());
            assert!(matches!(&result, Err(reason) if reason.contains(expected)), "{result:?}");
        }
    }

    #[test]
    fn explicit_entity_helpers_reject_recursive_and_admitted_bodies() {
        for body in ["sorry", "todo", "increment(n)"] {
            let source = format!(
                r"
module UnsafeHelpers;
fn increment(n: int): int decreases * {{ {body} }}
entity Counter {{
  value: int = 0;
  action tick() = {{ value' = increment(value); }}
}}
system Counting(counters: Store<Counter>) {{
  command tick() = {{ choose c: Counter where true {{ c.tick(); }} }}
}}
verify safety {{
  assume {{ store counters: Counter[1]; let counting = Counting {{ counters: counters }}; }}
  assert always all c: Counter | c.value == 0;
}}
"
            );
            let ir = crate::verify::tests::lower_source_file("unsafe.ab", &source);
            let result = explore_verify_state_space(
                &ir,
                &ir.verifies[0],
                &super::super::VerifyConfig::default(),
            );
            assert!(
                matches!(result, Err(ref reason) if reason.contains("unsupported explicit-state helper")),
                "{body}: {result:?}"
            );
        }
    }

    #[test]
    fn explicit_collection_invariant_detects_a_bad_update() {
        let ir = crate::verify::tests::lower_source_file(
            "invariant.ab",
            r"
module Invariant;
entity Queue {
  values: Seq<int> = Seq(1);
  invariant size { #values == 1 }
  action grow() = { values' = Seq(1, 2); }
}
system Queuing(queues: Store<Queue>) {
  command grow() = { choose q: Queue where true { q.grow(); } }
}
verify safety {
  assume { store queues: Queue[1]; let queuing = Queuing { queues: queues }; }
  assert true;
}
",
        );
        let results = super::super::verify_all(
            &ir,
            &super::super::VerifyConfig {
                unbounded_only: true,
                ..super::super::VerifyConfig::default()
            },
        );
        assert!(
            matches!(&results[0], VerificationResult::Counterexample { replay: Some(replay), .. } if replay.checked && replay.steps == 1 && replay.property_violated),
            "{results:#?}"
        );
    }

    #[test]
    fn explicit_liveness_checks_invariants_instead_of_discarding_them() {
        for invariant in ["true", "not done"] {
            let ir = crate::verify::tests::lower_source_file(
                "live.ab",
                &format!(
                    r"
module Live;
entity Job {{
  done: bool = false;
  invariant safety {{ {invariant} }}
  action finish() when not done = {{ done' = true; }}
}}
system Jobs(jobs: Store<Job>) {{
  command finish() = {{ choose j: Job where true {{ j.finish(); }} }}
}}
verify completion {{
  assume {{ store jobs: Job[1]; let runner = Jobs {{ jobs: jobs }}; fair Jobs::finish; }}
  assert all j: Job | eventually j.done;
}}
"
                ),
            );
            let results = super::super::verify_all(
                &ir,
                &super::super::VerifyConfig {
                    unbounded_only: true,
                    ..super::super::VerifyConfig::default()
                },
            );
            if invariant == "true" {
                assert!(
                    matches!(&results[0], VerificationResult::Proved { method, .. } if method.contains("explicit-state")),
                    "{results:#?}"
                );
            } else {
                assert!(
                    matches!(&results[0], VerificationResult::Counterexample { replay: Some(replay), .. } if replay.checked && replay.steps == 1),
                    "{results:#?}"
                );
            }
        }
    }

    #[test]
    fn collection_forall_checks_present_keys_values_and_the_complement() {
        let state = ExplicitState {
            completions: Default::default(),
            system_values: vec![],
            entity_slots: vec![],
        };
        for (body, expected) in [
            ("i in m implies m[i] == 2", Some(true)),
            ("i in m implies m[i] == 1", Some(false)),
            ("i in m or xs[0] == i", Some(false)),
            ("xs[0] == i implies i in m", Some(false)),
            ("i >= 0 and i < #xs implies xs[i] < 7", Some(false)),
            ("i >= 0 and i < #xs implies xs[i] <= 7", Some(true)),
            ("i >= 0 and i < n and i != 0 implies xs[i] == 7", Some(true)),
            ("i >= 0 and i < n and i != 0 implies xs[i] < 7", Some(false)),
            ("i >= 0 and i < big implies i != 256", None),
            ("i >= 0 and i < i implies false", None),
            ("(i >= 0 and i < n or i == 9) implies i != 9", None),
            ("i in m or i + 1 != 10", None),
        ] {
            let ir = crate::verify::tests::lower_source_file(
                "support.ab",
                &format!("fn ok(m: Map<int,int>, xs:Seq<int>, n:int, big:int):bool = all i:int | {body};"),
            );
            let mut expr = &ir.functions[0].body;
            while let IRExpr::Lam { body, .. } = expr {
                expr = body;
            }
            let values = HashMap::from([
                ("n".to_owned(), ExplicitValue::Int(2)),
                ("big".to_owned(), ExplicitValue::Int(257)),
                (
                    "m".to_owned(),
                    ExplicitValue::Map(BTreeMap::from([(
                        ExplicitValue::Int(42),
                        ExplicitValue::Int(2),
                    )])),
                ),
                (
                    "xs".to_owned(),
                    ExplicitValue::Seq(vec![ExplicitValue::Int(5), ExplicitValue::Int(7)]),
                ),
            ]);
            let result = eval_expr(
                &state,
                expr,
                None,
                &HashMap::new(),
                &[],
                &values,
                &HashMap::new(),
            );
            assert_eq!(
                result.as_ref().ok(),
                expected.map(ExplicitValue::Bool).as_ref(),
                "{body} {result:?}"
            );
        }
    }

    #[test]
    fn sequence_slice_and_membership_require_exact_order_and_bounds() {
        use ExplicitValue::{Bool, Int, Seq};
        let check = |op: &str, n: i64| eval_binop(op, Seq(vec![Int(3), Int(8), Int(8)]), Int(n));
        assert_eq!(check("OpSeqPrefix", 2), Ok(Seq(vec![Int(3), Int(8)])));
        assert_eq!(check("OpSeqSuffix", 1), Ok(Seq(vec![Int(8), Int(8)])));
        assert_eq!(check("OpSeqSuffix", 3), Ok(Seq(vec![])));
        assert!(check("OpSeqPrefix", 4).is_err());
        assert!(check("OpSeqSuffix", -1).is_err());
        assert_eq!(check("OpSeqContains", 8), Ok(Bool(true)));
        assert_eq!(check("OpSeqContains", 1), Ok(Bool(false)));
    }

    #[test]
    fn explicit_sequence_equality_preserves_order_and_multiplicity() {
        let state = ExplicitState {
            completions: Default::default(),
            system_values: vec![],
            entity_slots: vec![],
        };
        for (left, right) in [(&[1, 2][..], &[2, 1][..]), (&[1, 1][..], &[1][..])] {
            let expr = bin("OpEq", sequence_literal(left), sequence_literal(right));
            let value = eval_expr(
                &state,
                &expr,
                None,
                &HashMap::new(),
                &[],
                &HashMap::new(),
                &HashMap::new(),
            )
            .unwrap();
            assert_eq!(value, ExplicitValue::Bool(false));
        }
    }

    #[test]
    fn explicit_sequence_default_is_an_ordered_concrete_value() {
        let ir = crate::verify::tests::lower_source_file(
            "sequence.ab",
            r"module Sequences;
entity Queue { values: Seq<int> = Seq(2, 1, 2); }",
        );
        let value =
            finite_default_value(&ir.entities[0].fields[0]).expect("concrete sequence default");
        assert_eq!(
            witness_value(&value),
            op::WitnessValue::Seq(vec![
                op::WitnessValue::Int(2),
                op::WitnessValue::Int(1),
                op::WitnessValue::Int(2)
            ])
        );
        assert_eq!(
            witness_to_explicit_value(&witness_value(&value)),
            Some(value)
        );
    }

    #[test]
    fn explicit_sequence_graph_preserves_every_ordered_output_prefix() {
        let ir = crate::verify::tests::lower_source_file(
            "queue.ab",
            include_str!("../../../abide/tests/fixtures/sequence_temporal.ab"),
        );
        let graph = explore_verify_state_space(
            &ir,
            &ir.verifies[0],
            &super::super::VerifyConfig::default(),
        )
        .unwrap()
        .expect("concrete sequence graph");
        assert_eq!(graph.depth_bound, None);
        assert_eq!(graph.states.len(), 4);
        let outputs: Vec<_> = graph
            .states
            .iter()
            .map(|state| state.entity_slots().values().next().unwrap().fields()["output"].clone())
            .collect();
        assert_eq!(
            outputs,
            [vec![], vec![2], vec![2, 1], vec![2, 1, 2]]
                .into_iter()
                .map(|values| op::WitnessValue::Seq(
                    values.into_iter().map(op::WitnessValue::Int).collect()
                ))
                .collect::<Vec<_>>()
        );
    }

    #[test]
    fn explicit_sequence_with_unbounded_elements_never_claims_finite_closure() {
        let ir = crate::verify::tests::lower_source_file(
            "growing.ab",
            r"
module Growing;
entity Counter {
  values: Seq<int> = Seq(0);
  action tick() = { values' = Seq(values[0] + 1); }
}
system Counting(counters: Store<Counter>) {
  command tick() = { choose c: Counter where true { c.tick(); } }
}
verify growing {
  assume { store counters: Counter[1]; let counting = Counting { counters: counters }; }
  assert always all c: Counter | #c.values == 1;
}
",
        );
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let result = try_check_verify_block_explicit(
            &ir,
            &vctx,
            &defs,
            &ir.verifies[0],
            &super::super::VerifyConfig {
                unbounded_only: true,
                ..super::super::VerifyConfig::default()
            },
            None,
        );
        assert!(
            result.is_none(),
            "a sequence of fixed length can still have infinitely many states: {result:?}"
        );
    }

    #[test]
    fn fair_exhaustion_and_relational_encoding_accept_unused_reference_fields() {
        let job = crate::verify::tests::lower_source_file(
            "job.ab",
            include_str!("../../tests/fixtures/tutorial/job-progress.ab"),
        );
        let fs = crate::verify::tests::lower_source_file(
            "fs.ab",
            include_str!("../../tests/fixtures/tutorial/filesystem-comprehensions.ab"),
        );
        assert!(super::super::relational::supports_verify_fragment(&fs, &fs.verifies[2]).unwrap());
        let result = try_check_verify_block_explicit(
            &job,
            &VerifyContext::from_ir(&job),
            &defenv::DefEnv::from_ir(&job),
            &job.verifies[0],
            &super::super::VerifyConfig::default(),
            None,
        );
        assert!(
            matches!(result, Some(VerificationResult::Proved { .. })),
            "{result:?}"
        );
    }

    #[test]
    fn exact_integer_explicit_arithmetic_preserves_values_beyond_machine_range() {
        use ExplicitValue::Int;
        let result = eval_binop("OpAdd", Int(i64::MAX), Int(1)).unwrap();
        assert_eq!(render_explicit_value(&result), "9223372036854775808");
        assert_eq!(
            eval_binop("OpSub", result.clone(), Int(1)),
            Ok(Int(i64::MAX))
        );
        assert_eq!(eval_unop("OpNeg", result.clone()), Ok(Int(i64::MIN)));
        assert_eq!(
            eval_binop("OpGt", result, Int(i64::MAX)),
            Ok(ExplicitValue::Bool(true))
        );
        let result = eval_unop("OpNeg", Int(i64::MIN)).unwrap();
        assert_eq!(render_explicit_value(&result), "9223372036854775808");
    }

    fn integer_graph(guard: &str) -> Option<VerificationResult> {
        let source = format!(
            r"
system Counter {{
  value: int = 0;
  command tick() when {guard} = {{ value' = value + 1; }}
}}
verify safe {{
  assume {{ let counter = Counter {{}}; stutter; }}
  assert always value >= 0;
}}
"
        );
        let ir = crate::verify::tests::lower_source_file("integer_graph.ab", &source);
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        try_check_verify_block_explicit(
            &ir,
            &vctx,
            &defs,
            &ir.verifies[0],
            &super::super::VerifyConfig {
                unbounded_only: true,
                ..super::super::VerifyConfig::default()
            },
            None,
        )
    }

    #[test]
    fn finite_integer_graph_is_proved_only_after_closure() {
        let result = integer_graph("value < 2");
        assert!(
            matches!(result, Some(VerificationResult::Proved { ref method, .. }) if method == "explicit-state exhaustive search"),
            "{result:?}"
        );
    }

    #[test]
    fn infinite_integer_graph_declines_for_symbolic_fallback() {
        assert!(integer_graph("true").is_none());
    }

    fn frontier_source(stutter: &str) -> String {
        format!(
            r"
        module Frontier;
        entity Cell {{
          done: bool = false;
          action finish() when not done = {{ done' = true; }}
        }}
        system Cells(cells: Store<Cell>) {{
          command finish() = {{ choose c: Cell where not c.done {{ c.finish(); }} }}
        }}
        verify frontier [depth: 1] {{
          assume {{ store cells: Cell[1]; let sys = Cells {{ cells: cells }}; {stutter}; }}
          assert always true;
        }}
        "
        )
    }

    #[test]
    fn explicit_search_stops_before_frontier_successors() {
        let ir =
            crate::verify::tests::lower_source_file("frontier.ab", &frontier_source("no stutter"));
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let result = try_check_verify_block_explicit(
            &ir,
            &vctx,
            &defs,
            &ir.verifies[0],
            &super::super::VerifyConfig::default(),
            None,
        )
        .unwrap();
        assert!(
            matches!(result, VerificationResult::Checked { depth: 1, .. }),
            "the depth-one frontier needs no successor: {result:?}"
        );
    }

    #[test]
    fn explicit_search_does_not_prove_a_truncated_graph() {
        let ir =
            crate::verify::tests::lower_source_file("frontier.ab", &frontier_source("stutter"));
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let result = try_check_verify_block_explicit(
            &ir,
            &vctx,
            &defs,
            &ir.verifies[0],
            &super::super::VerifyConfig::default(),
            None,
        )
        .unwrap();
        assert!(
            matches!(result, VerificationResult::Checked { depth: 1, .. }),
            "an unexpanded frontier is not exhaustive: {result:?}"
        );
    }

    #[test]
    fn explicit_deadlock_depth_is_independent_of_bfs_node_index() {
        let source = r"
module BranchingDeadlock;
enum Phase = Start | Live | Dead;
system Branching {
  phase: Phase = @Start;
  command live() when phase == @Start = { phase' = @Live; }
  command stop() when phase == @Start = { phase' = @Dead; }
  command loop() when phase == @Live = { phase' = @Live; }
}
verify safety [depth: 3] {
  assume { let sys = Branching {}; no stutter; }
  assert always true;
}
";
        let reordered = source.replace(
            "  command live() when phase == @Start = { phase' = @Live; }\n  command stop() when phase == @Start = { phase' = @Dead; }",
            "  command stop() when phase == @Start = { phase' = @Dead; }\n  command live() when phase == @Start = { phase' = @Live; }",
        );
        for source in [source, reordered.as_str()] {
            for initial in ["Start", "Dead"] {
                for depth in [0, 1, 2, 3] {
                    let source = source
                        .replace(
                            "phase: Phase = @Start",
                            &format!("phase: Phase = @{initial}"),
                        )
                        .replace("depth: 3", &format!("depth: {depth}"));
                    let ir = crate::verify::tests::lower_source_file("branching.ab", &source);
                    let result = try_check_verify_block_explicit(
                        &ir,
                        &VerifyContext::from_ir(&ir),
                        &defenv::DefEnv::from_ir(&ir),
                        &ir.verifies[0],
                        &super::super::VerifyConfig::default(),
                        None,
                    )
                    .expect("finite branching model");
                    let deadlock_depth = usize::from(initial == "Start");
                    if depth <= deadlock_depth {
                        assert!(
                            matches!(result, VerificationResult::Checked { depth: actual, .. } if actual == depth),
                            "{result:?}"
                        );
                    } else {
                        assert!(
                            matches!(result, VerificationResult::Deadlock { step, .. } if step == deadlock_depth),
                            "{result:?}"
                        );
                        assert_eq!(
                            result
                                .operational_witness()
                                .unwrap()
                                .behavior()
                                .transitions()
                                .len(),
                            deadlock_depth
                        );
                    }
                }
            }
        }
    }

    /// The explicit-state evaluator computes integer `/` and `%` with Euclidean
    /// semantics (matching the SMT backends) and rejects division/modulo by
    /// zero conservatively instead of panicking.
    #[test]
    fn eval_binop_int_div_mod_are_euclidean_and_reject_zero() {
        use ExplicitValue::Int;
        // Negative dividend: remainder is non-negative.
        assert_eq!(eval_binop("OpDiv", Int(-7), Int(2)), Ok(Int(-4)));
        assert_eq!(eval_binop("OpMod", Int(-7), Int(2)), Ok(Int(1)));
        // Negative divisor.
        assert_eq!(eval_binop("OpDiv", Int(7), Int(-2)), Ok(Int(-3)));
        assert_eq!(eval_binop("OpMod", Int(7), Int(-2)), Ok(Int(1)));
        // Positive operands are unchanged.
        assert_eq!(eval_binop("OpDiv", Int(9), Int(3)), Ok(Int(3)));
        assert_eq!(eval_binop("OpMod", Int(10), Int(4)), Ok(Int(2)));
        // Division / modulo by zero is rejected, never a panic.
        assert!(eval_binop("OpDiv", Int(1), Int(0)).is_err());
        assert!(eval_binop("OpMod", Int(1), Int(0)).is_err());
    }

    fn tiny_float_literal() -> IRExpr {
        IRExpr::Lit {
            ty: IRType::Float,
            value: LitVal::Float { value: 0.000_000_9 },
            span: None,
        }
    }

    #[test]
    fn float_literals_are_supported_without_enumerating_their_domain() {
        assert!(ensure_supported_explicit_param_type(&IRType::Float).is_err());
        assert!(supports_state_expr(
            &tiny_float_literal(),
            None,
            &HashMap::new(),
            &HashMap::new(),
            &[],
            &HashSet::new(),
            &HashMap::new()
        ));
    }

    #[test]
    fn float_literal_evaluation_preserves_tiny_values() {
        let state = ExplicitState {
            completions: Default::default(),
            system_values: vec![],
            entity_slots: vec![],
        };
        let result = eval_expr(
            &state,
            &tiny_float_literal(),
            None,
            &HashMap::new(),
            &[],
            &HashMap::new(),
            &HashMap::new(),
        );
        assert_eq!(
            witness_value(&result.unwrap()),
            op::WitnessValue::Float("0.0000009".into())
        );
    }

    #[test]
    fn float_deterministic_state_graph_keeps_both_zero_signs() {
        let ir = crate::verify::tests::lower_source_file(
            "signed_zero.ab",
            "system Numbers { x: float = 0.0f; command step() = { x' = -0.0f; } }
             verify signs [depth: 1] { assume { let n = Numbers {}; stutter; } assert always (1.0f / x > 0.0f); }",
        );
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let obligation =
            transition::TransitionVerifyObligation::for_verify(&ir, &vctx, &ir.verifies[0], &defs)
                .unwrap();
        let (model, initial) = ExplicitModel::from_obligation(&obligation, &vctx)
            .unwrap()
            .expect("one concrete initial state");
        assert_eq!(initial.len(), 1);
        assert!(model.property_holds(&initial[0], &mut []).unwrap());
        let mut negative = initial[0].clone();
        negative.system_values[0] = ExplicitValue::float(-0.0);
        assert_ne!(negative, initial[0]);
        assert!(!model.property_holds(&negative, &mut []).unwrap());
    }

    #[test]
    fn float_aggregate_replay_skips_filtered_nan_and_preserves_signed_zero() {
        use crate::ir::types::IRAggKind;
        let state = ExplicitState {
            completions: Default::default(),
            system_values: vec![],
            entity_slots: vec![],
        };
        for (kind, included, expected) in [
            (IRAggKind::Sum, false, Some(0.0)),
            (IRAggKind::Product, false, Some(1.0)),
            (IRAggKind::Min, false, None),
            (IRAggKind::Max, false, None),
            (IRAggKind::Min, true, Some(-0.0)),
            (IRAggKind::Max, true, Some(-0.0)),
        ] {
            let value = if included { -0.0 } else { f64::NAN };
            let expr = IRExpr::Aggregate {
                kind,
                var: "b".into(),
                domain: IRType::Bool,
                body: Box::new(IRExpr::Lit {
                    value: LitVal::Float { value },
                    ty: IRType::Float,
                    span: None,
                }),
                in_filter: (!included).then(|| Box::new(bool_lit(false))),
                span: None,
            };
            let actual = eval_expr(
                &state,
                &expr,
                None,
                &HashMap::new(),
                &[],
                &HashMap::new(),
                &HashMap::new(),
            );
            if let Some(expected) = expected {
                assert_eq!(actual, Ok(ExplicitValue::float(expected)));
            } else {
                assert!(actual.unwrap_err().contains("nonempty"));
            }
        }
    }

    #[test]
    fn float_external_result_checks_its_own_sort() {
        let value = ExplicitValue::float(-0.0);
        let ty = IRType::Float;
        let mut holds = |_: &IRExpr, _: &ExplicitValue| Ok(true);
        check_operation_result(Some(&ty), Some(&value), &mut holds).unwrap();
        assert!(check_operation_result(
            Some(&ty),
            Some(&ExplicitValue::Real("0".into())),
            &mut holds
        )
        .is_err());
    }

    #[test]
    fn float_witnesses_are_not_converted_to_explicit_reals() {
        let decode = |s: &str| witness_to_explicit_value(&op::WitnessValue::Float(s.into()));
        for text in ["0.0000009", "-0", "0", "inf", "-inf", "NaN"] {
            let v = decode(text).unwrap();
            assert_eq!(witness_value(&v), op::WitnessValue::Float(text.into()));
        }
        for text in ["", "1/2", "1e999", "1e-999", "not-a-number"] {
            assert!(decode(text).is_none(), "{text}");
        }
        let nan = decode("NaN").unwrap();
        let zero = decode("0").unwrap();
        let negative = decode("-0").unwrap();
        assert_eq!(nan, nan.clone());
        assert_ne!(negative, zero);
        assert_eq!(
            eval_binop("OpEq", negative, zero.clone()),
            Ok(ExplicitValue::Bool(true))
        );
        for op in ["OpEq", "OpLt", "OpGt", "OpLe", "OpGe"] {
            assert_eq!(
                eval_binop(op, nan.clone(), nan.clone()),
                Ok(ExplicitValue::Bool(false))
            );
        }
        assert!(eval_binop("OpMod", nan.clone(), zero).is_err());
        let tiny = decode("5e-324").unwrap();
        assert_eq!(tiny, decode(&f64::from_bits(1).to_string()).unwrap());
        assert!(eval_binop("OpAdd", tiny, ExplicitValue::Real("1".into())).is_err());
    }

    #[test]
    fn real_comparison_preserves_values_beyond_binary64_precision() {
        assert_eq!(
            compare_reals("OpLt", "9007199254740993.25", "9007199254740993.5"),
            Ok(true)
        );
        assert_eq!(
            compare_reals("OpGe", "9007199254740993.25", "9007199254740993.5"),
            Ok(false)
        );
        assert_eq!(
            compare_reals("OpLt", "1/3", "0.3333333333333333334"),
            Ok(true)
        );
    }

    #[test]
    fn mixed_real_replay_division_is_exact_in_both_orders() {
        use ExplicitValue::{Int, Real};
        assert_eq!(
            eval_binop("OpDiv", Real("1".into()), Int(3)),
            Ok(Real("1/3".into()))
        );
        assert_eq!(
            eval_binop("OpDiv", Int(1), Real("3".into())),
            Ok(Real("1/3".into()))
        );
        assert!(eval_binop("OpDiv", Real("1".into()), Int(0)).is_err());
    }

    #[test]
    fn exact_real_replay_arithmetic_and_representation_controls() {
        let real = |text: &str| ExplicitValue::Real(text.to_owned());
        for (op, left, right, expected) in [
            ("OpAdd", "1/3", "2/3", "1.0"),
            ("OpSub", "0.3", "0.2", "0.1"),
            ("OpMul", "1/3", "0.3", "0.1"),
            ("OpDiv", "2.0", "3.0", "2/3"),
            ("OpMod", "-7.5", "-2.0", "0.5"),
        ] {
            let value = eval_binop(op, real(left), real(right)).unwrap();
            assert_eq!(
                eval_eq(value, real(expected)),
                Ok(ExplicitValue::Bool(true))
            );
        }
        assert_eq!(
            eval_eq(real("0.5"), real("2/4")),
            Ok(ExplicitValue::Bool(true))
        );
        assert_eq!(eval_unop("OpNeg", real("1/3")), Ok(real("-1/3")));
        for op in ["OpDiv", "OpMod"] {
            assert!(eval_binop(op, real("1.0"), real("0.0"))
                .unwrap_err()
                .contains("zero"));
        }
        assert!(eval_binop(
            "OpMul",
            real("100000000000000000000"),
            real("100000000000000000000")
        )
        .unwrap_err()
        .contains("resource limit"));
        assert!(eval_binop("OpAdd", real("(root-obj (+ (^ x 2) (- 2)) 2)"), real("1.0")).is_err());
        assert_eq!(
            witness_to_explicit_value(&op::WitnessValue::Real("(/ 2.0 6.0)".to_owned())),
            Some(real("1/3"))
        );
        assert_eq!(
            witness_to_explicit_value(&op::WitnessValue::Real("(- (/ 1.0 3.0))".to_owned())),
            Some(real("-1/3"))
        );
        for text in ["(/ 1 0)", "(/ 1 3) trailing", "(root-obj x 1)", "NaN"] {
            assert!(witness_to_explicit_value(&op::WitnessValue::Real(text.to_owned())).is_none());
        }
    }

    #[test]
    fn real_literal_eval_preserves_exact_decimal_precision() {
        use std::collections::HashMap;
        let state = ExplicitState {
            completions: Default::default(),
            system_values: vec![],
            entity_slots: vec![],
        };
        let specs: Vec<ExplicitEntitySpec> = vec![];
        let fields = HashMap::new();
        let vals = HashMap::new();
        let slots = HashMap::new();
        let real_lit = |v: &str| IRExpr::Lit {
            ty: IRType::Real,
            value: LitVal::Real {
                value: v.parse().unwrap(),
            },
            span: None,
        };
        let a = eval_expr(
            &state,
            &real_lit("0.1234567"),
            None,
            &fields,
            &specs,
            &vals,
            &slots,
        )
        .unwrap();
        let b = eval_expr(
            &state,
            &real_lit("0.123456"),
            None,
            &fields,
            &specs,
            &vals,
            &slots,
        )
        .unwrap();
        assert_ne!(
            a, b,
            "distinct decimals must stay distinct in explicit-state"
        );
        assert_eq!(eval_eq(a, b), Ok(ExplicitValue::Bool(false)));
    }

    fn bool_lit(value: bool) -> IRExpr {
        IRExpr::Lit {
            ty: IRType::Bool,
            value: LitVal::Bool { value },
            span: None,
        }
    }

    fn bool_field(name: &str, default: Option<bool>) -> IRField {
        IRField {
            is_identity: false,
            name: name.to_owned(),
            ty: IRType::Bool,
            default: default.map(bool_lit),
            initial_constraint: None,
        }
    }

    fn enum_type() -> IRType {
        IRType::Enum {
            name: "Status".to_owned(),
            variants: vec![IRVariant::simple("Open"), IRVariant::simple("Closed")],
        }
    }

    fn enum_ctor(variant: &str) -> IRExpr {
        IRExpr::Ctor {
            enum_name: "Status".to_owned(),
            ctor: variant.to_owned(),
            args: vec![],
            span: None,
        }
    }

    fn payload_enum_type() -> IRType {
        IRType::Enum {
            name: "Decision".to_owned(),
            variants: vec![
                IRVariant {
                    name: "Accept".to_owned(),
                    fields: vec![crate::ir::types::IRVariantField {
                        name: "allowed".to_owned(),
                        ty: IRType::Bool,
                    }],
                },
                IRVariant::simple("Reject"),
            ],
        }
    }

    fn total_payload_enum_type() -> IRType {
        IRType::Enum {
            name: "Decision".to_owned(),
            variants: vec![
                IRVariant {
                    name: "Accept".to_owned(),
                    fields: vec![crate::ir::types::IRVariantField {
                        name: "allowed".to_owned(),
                        ty: IRType::Bool,
                    }],
                },
                IRVariant {
                    name: "Reject".to_owned(),
                    fields: vec![crate::ir::types::IRVariantField {
                        name: "allowed".to_owned(),
                        ty: IRType::Bool,
                    }],
                },
            ],
        }
    }

    fn payload_enum_ctor(allowed: bool) -> IRExpr {
        IRExpr::Ctor {
            enum_name: "Decision".to_owned(),
            ctor: "Accept".to_owned(),
            args: vec![("allowed".to_owned(), bool_lit(allowed))],
            span: None,
        }
    }

    fn var(name: &str, ty: IRType) -> IRExpr {
        IRExpr::Var {
            name: name.to_owned(),
            ty,
            span: None,
        }
    }

    fn prime(expr: IRExpr) -> IRExpr {
        IRExpr::Prime {
            expr: Box::new(expr),
            span: None,
        }
    }

    fn int_lit(value: i64) -> IRExpr {
        IRExpr::Lit {
            ty: IRType::Int,
            value: LitVal::Int { value },
            span: None,
        }
    }

    fn bin(op: &str, left: IRExpr, right: IRExpr) -> IRExpr {
        bin_typed(op, left, right, IRType::Bool)
    }

    fn bin_typed(op: &str, left: IRExpr, right: IRExpr, ty: IRType) -> IRExpr {
        IRExpr::BinOp {
            op: op.to_owned(),
            left: Box::new(left),
            right: Box::new(right),
            ty,
            span: None,
        }
    }

    fn entity_spec() -> ExplicitEntitySpec<'static> {
        let fields = vec![bool_field("active", Some(false))];
        let field_indices = HashMap::from([("active".to_owned(), 0)]);
        ExplicitEntitySpec {
            name: "Task".to_owned(),
            slot_count: 2,
            fields,
            field_indices,
            transitions: HashMap::new(),
            fsm_decls: Vec::new(),
        }
    }

    fn sample_state() -> ExplicitState {
        ExplicitState {
            completions: Default::default(),
            system_values: vec![ExplicitValue::Bool(false)],
            entity_slots: vec![vec![
                ExplicitEntitySlotState {
                    active: true,
                    values: vec![ExplicitValue::Bool(true)],
                },
                ExplicitEntitySlotState {
                    active: false,
                    values: vec![ExplicitValue::Bool(false)],
                },
            ]],
        }
    }

    fn empty_state() -> ExplicitState {
        ExplicitState {
            completions: Default::default(),
            system_values: vec![],
            entity_slots: vec![],
        }
    }

    fn leaked_step(name: &str, params: Vec<IRTransParam>) -> &'static IRSystemAction {
        Box::leak(Box::new(IRSystemAction {
            body_kind: abide_core::operation::OperationBodyKind::Atomic,
            preconditions: Vec::new(),
            param_domains: Vec::new(),
            postcondition: None,
            name: name.to_owned(),
            params,
            guard: bool_lit(true),
            body: vec![],
            return_expr: None,
        }))
    }

    fn simple_model<'a>(step: &'a IRSystemAction) -> ExplicitModel<'a> {
        ExplicitModel {
            roots: vec!["Sys".to_owned()],
            system_fields: vec![],
            system_field_indices: HashMap::new(),
            entity_specs: vec![],
            entity_indices: HashMap::new(),
            steps: vec![ExplicitStepRef {
                external: false,
                system: "Sys".to_owned(),
                store_param_count: 0,
                return_type: None,
                step: Cow::Borrowed(step),
            }],
            step_indices: HashMap::from([(("Sys".to_owned(), step.name.clone()), 0usize)]),
            safety_properties: vec![],
            persistent_responses: vec![],
            liveness_monitors: vec![],
            extern_assume_exprs: vec![],
            initial_constraints: vec![],
            initial_slot_locals: HashMap::new(),
            store_ranges: HashMap::new(),
            callee_store_ranges: HashMap::new(),
            stutter: true,
            weak_fair: vec![],
            strong_fair: vec![],
            per_tuple_fair: vec![],
        }
    }

    #[test]
    fn explicit_flat_atomic_groups_read_one_prestate_and_reject_conflicts() {
        let ir = crate::verify::tests::lower_source_file(
            "flat_group.ab",
            r"
system Pair {
  x: int = 1;
  y: int = 0;
  command flip() = { x' = y; y' = 1 / x; }
  command conflict() = { x' = 0; x' = 1; }
}
",
        );
        let actions = &ir.systems[0].actions;
        let mut model = simple_model(&actions[0]);
        model.system_field_indices = HashMap::from([
            ("Pair::x".to_owned(), 0),
            ("Pair::y".to_owned(), 1),
            ("x".to_owned(), 0),
            ("y".to_owned(), 1),
        ]);
        let initial = ExplicitState {
            completions: Default::default(),
            system_values: vec![
                ExplicitValue::Int(1.into()),
                ExplicitValue::Int(0.into()),
                ExplicitValue::Int(41.into()),
            ],
            entity_slots: vec![],
        };
        let result = execute_actions(
            &model,
            initial.clone(),
            "Pair",
            &actions[0].body,
            &HashMap::new(),
            &HashMap::new(),
        )
        .expect("both right-hand sides read the group's original x=1,y=0");
        assert_eq!(result.len(), 1);
        assert_eq!(
            result[0].0.system_values,
            vec![
                ExplicitValue::Int(0.into()),
                ExplicitValue::Int(1.into()),
                ExplicitValue::Int(41.into())
            ]
        );
        let result = execute_actions(
            &model,
            initial,
            "Pair",
            &actions[1].body,
            &HashMap::new(),
            &HashMap::new(),
        )
        .unwrap();
        assert!(
            result.is_empty(),
            "contradictory relational writes must not become last-write-wins"
        );
    }

    #[test]
    fn extern_outcomes_are_never_scheduled_as_root_steps() {
        let step = leaked_step("outcome", vec![]);
        let mut model = simple_model(step);
        assert_eq!(model.step_successors(&empty_state()).unwrap().len(), 1);
        model.steps[0].external = true;
        assert!(model.step_successors(&empty_state()).unwrap().is_empty());
    }

    #[test]
    fn activated_verify_property_reads_the_named_slot_in_each_state() {
        let ir = crate::verify::tests::lower_source_file("named.ab",
            "entity Repo { deleted: bool = false; }
             system Git(repos: Store<Repo>) {}
             verify untouched [depth: 1] {
               assume { store repos: Repo[2]; activate {a, b} in repos; let g = Git { repos: repos }; stutter; }
               assert always not b.deleted;
             }");
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let obligation =
            transition::TransitionVerifyObligation::for_verify(&ir, &vctx, &ir.verifies[0], &defs)
                .unwrap();
        let (model, states) =
            ExplicitModel::build_with_extern_calls(&obligation, &vctx, false, None, None)
                .unwrap()
                .expect("activated predicates must support explicit evaluation");
        let mut state = states[0].clone();
        state.entity_slots[0][0].values[0] = ExplicitValue::Bool(true);
        assert!(model.property_holds(&state, &mut []).unwrap());
        state.entity_slots[0][1].values[0] = ExplicitValue::Bool(true);
        assert!(!model.property_holds(&state, &mut []).unwrap());
    }

    #[test]
    fn supplied_initial_system_integer_must_satisfy_the_assumption() {
        let ir = crate::verify::tests::lower_source_file("supplied.ab",
            "system S { x: int; command keep() = { x' = x; } }
             verify v [depth: 1] { assume { let s = S {}; assume s.x == 7; stutter; } assert always x == 7; }");
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let obligation =
            transition::TransitionVerifyObligation::for_verify(&ir, &vctx, &ir.verifies[0], &defs)
                .unwrap();
        // A witness does not provide a finite domain for exploration.
        assert!(
            ExplicitModel::build_with_extern_calls(&obligation, &vctx, false, None, None)
                .unwrap()
                .is_none()
        );
        for value in [7, 8] {
            let witness = op::State::builder()
                .system_field("S", "x", op::WitnessValue::Int(value))
                .build();
            let replay = ExplicitModel::build_with_extern_calls(
                &obligation,
                &vctx,
                true,
                Some(&witness),
                None,
            )
            .unwrap();
            assert_eq!(replay.is_some(), value == 7, "initial value {value}");
        }
    }

    #[test]
    fn supplied_string_initialization_checks_defaults_and_preserves_unconstrained_values() {
        let ir = crate::verify::tests::lower_source_file(
            "string-fields.ab",
            "entity Item { source: string; branch: string = \"main\"; }",
        );
        let source = &ir.entities[0].fields[0];
        let branch = &ir.entities[0].fields[1];
        let value = op::WitnessValue::String("topic".into());
        let supplied = Some(&value);
        assert_eq!(
            replay_initial_values(source, supplied),
            Ok(vec![ExplicitValue::Str("topic".into())])
        );
        assert_eq!(replay_initial_values(branch, supplied), Ok(Vec::new()));
        assert!(replay_initial_values(source, Some(&op::WitnessValue::Int(1))).is_err());
    }

    #[test]
    fn primed_replay_compares_only_actual_successors() {
        let state = |n| {
            op::State::builder()
                .system_field("S", "n", op::WitnessValue::Int(n))
                .build()
        };
        let transition = op::Transition::builder()
            .atomic_step(
                op::AtomicStep::builder(op::AtomicStepId::new("first").unwrap(), "S", "inc")
                    .build()
                    .unwrap(),
            )
            .build()
            .unwrap();
        let counterexample = |n| {
            op::OperationalWitness::counterexample(
                op::Behavior::from_parts(vec![state(0), state(n)], vec![transition.clone()])
                    .unwrap(),
            )
            .unwrap()
        };
        for (claim, violated) in [("n' == n+1", false), ("n' == n", true)] {
            let ir = crate::verify::tests::lower_source_file(
                "replay.ab",
                &format!(
                    "system S {{ n:int = 0; command inc() = {{ n' = n+1; }} }}
                 verify v [depth: 1] {{ assume {{ let s = S {{}}; }} assert always {claim}; }}"
                ),
            );
            let report = replay_counterexample_witness(&ir, &ir.verifies[0], &counterexample(1));
            assert!(report.checked, "{report:?}");
            assert_eq!(report.property_violated, violated);
            assert!(
                !replay_counterexample_witness(&ir, &ir.verifies[0], &counterexample(2)).checked
            );
        }
    }

    #[test]
    fn replay_checks_root_requires_before_enabledness() {
        let transition = op::Transition::builder()
            .atomic_step(
                op::AtomicStep::builder(op::AtomicStepId::new("step").unwrap(), "Sys", "accept")
                    .build()
                    .unwrap(),
            )
            .build()
            .unwrap();
        for enabled in [true, false] {
            let mut step = leaked_step("accept", vec![]).clone();
            step.guard = bool_lit(enabled);
            step.preconditions.push(bool_lit(false));
            let error = simple_model(&step)
                .witness_successors(&empty_state(), &transition)
                .err()
                .expect("a refused call must not replay");
            assert!(
                error.contains("precondition") && error.contains("Sys::accept"),
                "{error}"
            );
            step.preconditions = vec![bool_lit(true)];
            let successors = simple_model(&step)
                .witness_successors(&empty_state(), &transition)
                .unwrap();
            assert_eq!(successors.len(), usize::from(enabled));
        }
    }

    #[test]
    fn replay_stutter_cannot_claim_extern_observations() {
        let plain = op::Transition::builder()
            .observation(
                op::TransitionObservation::new("stutter", op::WitnessValue::Bool(true)).unwrap(),
            )
            .build()
            .unwrap();
        assert!(edge_matches_transition(&ExplicitEdge::Stutter, &plain));
        let corrupted = op::Transition::builder()
            .observation(plain.observations()[0].clone())
            .observation(super::super::walkers::extern_call_observation(
                "Gateway",
                "decide",
                &[op::WitnessValue::Int(7)],
            ))
            .build()
            .unwrap();
        assert!(!edge_matches_transition(&ExplicitEdge::Stutter, &corrupted));
    }

    #[test]
    fn choice_completion_requires_command_identity_and_exact_parameters() {
        let choices = vec![op::Choice::Choose {
            binder: "task".to_owned(),
            selected: op::EntitySlotRef::new("Task", 1),
        }];
        let edge = ExplicitEdge::Step {
            observations: vec![],
            system: "Sys".to_owned(),
            step_name: "close".to_owned(),
            params: vec![ExplicitParamBinding {
                name: "enabled".to_owned(),
                value: ExplicitValue::Bool(true),
            }],
            choices: choices.clone(),
        };
        let transition = |system: &str, command: &str, value: bool| {
            op::Transition::builder()
                .atomic_step(
                    op::AtomicStep::builder(AtomicStepId::new("step").unwrap(), system, command)
                        .step_name("close#1")
                        .param(
                            Binding::new("enabled", op::WitnessValue::Bool(value))
                                .unwrap()
                                .with_ty_hint("bool"),
                        )
                        .result(op::WitnessValue::Bool(true))
                        .build()
                        .unwrap(),
                )
                .observation(
                    op::TransitionObservation::new("note", op::WitnessValue::Bool(true)).unwrap(),
                )
                .build()
                .unwrap()
        };
        let original = transition("Sys", "close", true);
        let completed = complete_transition_choices(&edge, &original).expect("matching command");
        let before = &original.atomic_steps()[0];
        let after = &completed.atomic_steps()[0];
        assert_eq!(after.choices(), choices);
        assert_eq!(after.params(), before.params());
        assert_eq!(after.result(), before.result());
        assert_eq!(after.id(), before.id());
        assert_eq!(after.step_name(), before.step_name());
        assert_eq!(completed.observations(), original.observations());
        for invalid in [
            transition("Other", "close", true),
            transition("Sys", "open", true),
            transition("Sys", "close", false),
        ] {
            assert!(complete_transition_choices(&edge, &invalid).is_none());
        }
    }

    #[test]
    fn explicit_finite_defaults_and_param_domains_cover_supported_and_error_paths() {
        assert_eq!(
            finite_default_value(&bool_field("flag", None)).unwrap(),
            ExplicitValue::Bool(false)
        );
        assert_eq!(
            finite_default_value(&bool_field("flag", Some(true))).unwrap(),
            ExplicitValue::Bool(true)
        );
        let enum_field = IRField {
            is_identity: false,
            name: "status".to_owned(),
            ty: enum_type(),
            default: Some(enum_ctor("Closed")),
            initial_constraint: None,
        };
        assert_eq!(
            finite_default_value(&enum_field).unwrap(),
            ExplicitValue::Enum {
                enum_name: "Status".to_owned(),
                variant: "Closed".to_owned(),
                fields: vec![],
            }
        );
        let identity_field = IRField {
            is_identity: true,
            name: "id".to_owned(),
            ty: IRType::Identity,
            default: None,
            initial_constraint: None,
        };
        assert_eq!(
            entity_field_default_value(&identity_field, "Task", 3).unwrap(),
            ExplicitValue::Identity("Task#3".to_owned())
        );
        assert!(finite_values_for_type(&IRType::Int).is_err());
        assert!(ensure_supported_explicit_param_type(&IRType::Bool).is_ok());
        assert!(ensure_supported_explicit_param_type(&IRType::Real).is_err());

        let params = vec![
            IRTransParam {
                name: "flag".to_owned(),
                ty: IRType::Bool,
            },
            IRTransParam {
                name: "status".to_owned(),
                ty: enum_type(),
            },
        ];
        let bindings = enumerate_param_bindings(&params).unwrap();
        assert_eq!(bindings.len(), 4);

        let payload_params = vec![IRTransParam {
            name: "decision".to_owned(),
            ty: payload_enum_type(),
        }];
        let payload_bindings = enumerate_param_bindings(&payload_params).unwrap();
        assert_eq!(payload_bindings.len(), 3);
        assert!(field_types_with_params(&HashMap::new(), &payload_params)
            .get("decision")
            .is_some_and(|ty| product_type_has_field(ty, "allowed")));

        let entity_param = vec![IRTransParam {
            name: "task".to_owned(),
            ty: IRType::Entity {
                name: "Task".to_owned(),
            },
        }];
        assert!(
            enumerate_param_bindings(&entity_param).is_err(),
            "ordinary static param enumeration must not pretend entity params are finite without a store"
        );
        let entity_specs = vec![entity_spec()];
        let fair_bindings = enumerate_fair_param_bindings(&entity_param, &entity_specs).unwrap();
        assert_eq!(fair_bindings.len(), 2);
        assert_eq!(
            fair_bindings[0].get("task"),
            Some(&ExplicitValue::SlotRef(op::EntitySlotRef::new(
                "Task".to_owned(),
                0
            )))
        );
        assert_eq!(
            fair_bindings[1].get("task"),
            Some(&ExplicitValue::SlotRef(op::EntitySlotRef::new(
                "Task".to_owned(),
                1
            )))
        );
    }

    #[test]
    fn intrinsic_identity_reference_default_is_not_the_owning_identity() {
        let reference = IRField {
            is_identity: false,
            name: "user_id".to_owned(),
            ty: IRType::Identity,
            default: None,
            initial_constraint: None,
        };
        assert!(
            entity_field_default_value(&reference, "Session", 0).is_err(),
            "an unconstrained reference requires a domain, not an invented owner value"
        );
    }

    #[test]
    fn explicit_state_expr_support_and_eval_cover_fields_quantifiers_and_errors() {
        let state = sample_state();
        let specs = vec![entity_spec()];
        let system_fields = HashMap::from([
            ("Orders::flag".to_owned(), 0usize),
            ("flag".to_owned(), 0usize),
        ]);
        let system_field_types = HashMap::from([
            ("Orders::flag".to_owned(), IRType::Bool),
            ("flag".to_owned(), IRType::Bool),
        ]);
        let value_locals = HashMap::from([("local".to_owned(), ExplicitValue::Bool(true))]);
        let slot_locals = HashMap::from([(
            "task".to_owned(),
            ExplicitSlotBinding {
                entity_index: 0,
                slot: 0,
            },
        )]);
        let value_names = HashSet::from(["local".to_owned()]);
        let slot_names = HashMap::from([("task".to_owned(), 0usize)]);

        assert!(supports_state_expr(
            &var("flag", IRType::Bool),
            Some("Orders"),
            &system_fields,
            &system_field_types,
            &specs,
            &value_names,
            &slot_names,
        ));
        assert!(supports_state_expr(
            &IRExpr::Field {
                expr: Box::new(var(
                    "task",
                    IRType::Entity {
                        name: "Task".to_owned()
                    }
                )),
                field: "active".to_owned(),
                ty: IRType::Bool,
                span: None,
            },
            Some("Orders"),
            &system_fields,
            &system_field_types,
            &specs,
            &value_names,
            &slot_names,
        ));
        assert!(supports_state_expr(
            &int_lit(1),
            Some("Orders"),
            &system_fields,
            &system_field_types,
            &specs,
            &value_names,
            &slot_names,
        ));
        assert_eq!(
            eval_expr(
                &state,
                &int_lit(1),
                Some("Orders"),
                &system_fields,
                &specs,
                &value_locals,
                &slot_locals,
            )
            .unwrap(),
            ExplicitValue::Int(1)
        );

        let field_value = eval_expr(
            &state,
            &IRExpr::Field {
                expr: Box::new(var(
                    "task",
                    IRType::Entity {
                        name: "Task".to_owned(),
                    },
                )),
                field: "active".to_owned(),
                ty: IRType::Bool,
                span: None,
            },
            Some("Orders"),
            &system_fields,
            &specs,
            &value_locals,
            &slot_locals,
        )
        .unwrap();
        assert_eq!(field_value, ExplicitValue::Bool(true));

        let forall_active = IRExpr::Forall {
            var: "t".to_owned(),
            domain: IRType::Entity {
                name: "Task".to_owned(),
            },
            body: Box::new(IRExpr::Field {
                expr: Box::new(var(
                    "t",
                    IRType::Entity {
                        name: "Task".to_owned(),
                    },
                )),
                field: "active".to_owned(),
                ty: IRType::Bool,
                span: None,
            }),
            span: None,
        };
        assert_eq!(
            eval_expr(
                &state,
                &forall_active,
                Some("Orders"),
                &system_fields,
                &specs,
                &value_locals,
                &HashMap::new(),
            )
            .unwrap(),
            ExplicitValue::Bool(true)
        );

        let inactive_only = ExplicitState {
            completions: Default::default(),
            system_values: vec![],
            entity_slots: vec![vec![
                ExplicitEntitySlotState {
                    active: false,
                    values: vec![ExplicitValue::Bool(false)],
                },
                ExplicitEntitySlotState {
                    active: false,
                    values: vec![ExplicitValue::Bool(false)],
                },
            ]],
        };
        let forall_false = IRExpr::Forall {
            var: "t".to_owned(),
            domain: IRType::Entity {
                name: "Task".to_owned(),
            },
            body: Box::new(bool_lit(false)),
            span: None,
        };
        assert_eq!(
            eval_expr(
                &inactive_only,
                &forall_false,
                Some("Orders"),
                &system_fields,
                &specs,
                &value_locals,
                &HashMap::new(),
            )
            .unwrap(),
            ExplicitValue::Bool(true)
        );
        assert!(eval_expr(
            &state,
            &var("missing", IRType::Bool),
            Some("Orders"),
            &system_fields,
            &specs,
            &value_locals,
            &slot_locals,
        )
        .is_err());
    }

    #[test]
    fn explicit_state_eval_rejects_shared_unsupported_ir_corpus() {
        let state = empty_state();
        let system_fields = HashMap::new();
        let value_locals = HashMap::new();
        let slot_locals = HashMap::new();

        for case in unsupported_corpus::pure_expression_rejection_cases() {
            // Concrete computation replay now executes assertions, while the
            // pure SMT routes still reject them. Test both outcomes so this
            // capability cannot become silent assertion erasure.
            if matches!(case.expr, IRExpr::Assert { .. }) {
                for truth in [true, false] {
                    let assertion = IRExpr::Assert {
                        local_domain: None,
                        expr: Box::new(bool_lit(truth)),
                        span: None,
                    };
                    let result = eval_expr(
                        &state,
                        &assertion,
                        None,
                        &system_fields,
                        &[],
                        &value_locals,
                        &slot_locals,
                    );
                    if truth {
                        assert_eq!(result.unwrap(), ExplicitValue::Tuple(Vec::new()));
                    } else {
                        assert!(result.unwrap_err().contains("contract/assertion"));
                    }
                }
                continue;
            }
            eval_expr(
                &state,
                &case.expr,
                None,
                &system_fields,
                &[],
                &value_locals,
                &slot_locals,
            )
            .expect_err("unsupported explicit-state corpus case must not evaluate successfully");
        }
    }

    #[test]
    fn explicit_state_initial_constraints_enumerate_finite_field_values() {
        let constrained_field = IRField {
            is_identity: false,
            name: "heads".to_owned(),
            ty: IRType::Bool,
            default: None,
            initial_constraint: Some(bin("OpEq", var("$", IRType::Bool), bool_lit(true))),
        };
        let spec = ExplicitEntitySpec {
            name: "Coin".to_owned(),
            slot_count: 1,
            fields: vec![constrained_field],
            field_indices: HashMap::from([("heads".to_owned(), 0)]),
            transitions: HashMap::new(),
            fsm_decls: Vec::new(),
        };

        let states = enumerate_initial_states(
            &[spec],
            &HashSet::from([(0usize, 0usize)]),
            vec![vec![]],
            &HashMap::new(),
            None,
        )
        .unwrap();

        assert_eq!(states.len(), 1);
        assert!(states[0].entity_slots[0][0].active);
        assert_eq!(
            states[0].entity_slots[0][0].values[0],
            ExplicitValue::Bool(true)
        );
    }

    #[test]
    fn explicit_state_initial_constraints_support_payload_field_projection() {
        let constrained_field = IRField {
            is_identity: false,
            name: "decision".to_owned(),
            ty: total_payload_enum_type(),
            default: None,
            initial_constraint: Some(bin(
                "OpEq",
                IRExpr::Field {
                    expr: Box::new(var("$", total_payload_enum_type())),
                    field: "allowed".to_owned(),
                    ty: IRType::Bool,
                    span: None,
                },
                bool_lit(true),
            )),
        };
        let entity = IREntity {
            name: "Ticket".to_owned(),
            fields: vec![constrained_field],
            transitions: vec![],
            derived_fields: vec![],
            invariants: vec![],
            fsm_decls: vec![],
        };

        let spec = build_entity_spec(&entity, 1, None, &defenv::DefEnv::empty(), false)
            .expect("payload initial constraints should validate as explicit-state finite");
        let states = enumerate_initial_states(
            &[spec],
            &HashSet::from([(0usize, 0usize)]),
            vec![vec![]],
            &HashMap::new(),
            None,
        )
        .expect("payload initial constraints should enumerate finite values");

        assert_eq!(states.len(), 2);
        assert!(states[0].entity_slots[0][0].active);
        assert!(
            states.iter().all(|state| matches!(
                &state.entity_slots[0][0].values[0],
                ExplicitValue::Enum { fields, .. }
                    if fields.iter().any(|(name, value)| name == "allowed" && value == &ExplicitValue::Bool(true))
            )),
            "all enumerated payload values should satisfy allowed=true: {states:?}"
        );
    }

    #[test]
    fn explicit_state_unconstrained_payload_fields_enumerate_finite_values() {
        let field = IRField {
            is_identity: false,
            name: "decision".to_owned(),
            ty: total_payload_enum_type(),
            default: None,
            initial_constraint: None,
        };
        let entity = IREntity {
            name: "Ticket".to_owned(),
            fields: vec![field],
            transitions: vec![],
            derived_fields: vec![],
            invariants: vec![],
            fsm_decls: vec![],
        };

        let spec = build_entity_spec(&entity, 1, None, &defenv::DefEnv::empty(), false)
            .expect("unconstrained payload fields should validate as finite explicit-state fields");
        let states = enumerate_initial_states(
            &[spec],
            &HashSet::from([(0usize, 0usize)]),
            vec![vec![]],
            &HashMap::new(),
            None,
        )
        .expect("unconstrained payload fields should enumerate finite values");

        assert_eq!(states.len(), 4);
        assert!(states.iter().all(|state| matches!(
            &state.entity_slots[0][0].values[0],
            ExplicitValue::Enum { fields, .. }
                if fields.iter().any(|(name, value)| name == "allowed" && matches!(value, ExplicitValue::Bool(_)))
        )));
    }

    #[test]
    fn explicit_state_unconstrained_payload_system_fields_enumerate_finite_values() {
        let fields = vec![IRField {
            is_identity: false,
            name: "decision".to_owned(),
            ty: total_payload_enum_type(),
            default: None,
            initial_constraint: None,
        }];

        let values = enumerate_system_initial_values(&fields)
            .expect("unconstrained payload system fields should enumerate finite values");

        assert_eq!(values.len(), 4);
        assert!(values.iter().all(|system_values| matches!(
            &system_values[0],
            ExplicitValue::Enum { fields, .. }
                if fields.iter().any(|(name, value)| name == "allowed" && matches!(value, ExplicitValue::Bool(_)))
        )));
    }

    #[test]
    fn explicit_state_create_enumerates_payload_field_constraints() {
        let constrained_field = IRField {
            is_identity: false,
            name: "decision".to_owned(),
            ty: total_payload_enum_type(),
            default: None,
            initial_constraint: Some(bin(
                "OpEq",
                IRExpr::Field {
                    expr: Box::new(var("$", total_payload_enum_type())),
                    field: "allowed".to_owned(),
                    ty: IRType::Bool,
                    span: None,
                },
                bool_lit(true),
            )),
        };
        let entity = IREntity {
            name: "Ticket".to_owned(),
            fields: vec![constrained_field],
            transitions: vec![],
            derived_fields: vec![],
            invariants: vec![],
            fsm_decls: vec![],
        };
        let spec = build_entity_spec(&entity, 1, None, &defenv::DefEnv::empty(), false)
            .expect("payload create constraints should validate as explicit-state finite");
        let model = ExplicitModel {
            roots: vec!["Queue".to_owned()],
            system_fields: vec![],
            system_field_indices: HashMap::new(),
            entity_specs: vec![spec],
            entity_indices: HashMap::from([("Ticket".to_owned(), 0usize)]),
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
            stutter: true,
            weak_fair: vec![],
            strong_fair: vec![],
            per_tuple_fair: vec![],
        };
        let state = ExplicitState {
            completions: Default::default(),
            system_values: vec![],
            entity_slots: vec![vec![ExplicitEntitySlotState {
                active: false,
                values: vec![ExplicitValue::Enum {
                    enum_name: "Decision".to_owned(),
                    variant: "Accept".to_owned(),
                    fields: vec![("allowed".to_owned(), ExplicitValue::Bool(true))],
                }],
            }]],
        };

        let outcomes = execute_actions(
            &model,
            state,
            "Queue",
            &[IRAction::Create {
                store: None,
                entity: "Ticket".to_owned(),
                fields: vec![],
            }],
            &HashMap::new(),
            &HashMap::new(),
        )
        .expect("create should enumerate finite constrained payload values");

        assert_eq!(outcomes.len(), 2);
        assert!(outcomes.iter().all(|(next, _, _)| {
            next.entity_slots[0][0].active
                && matches!(
                    &next.entity_slots[0][0].values[0],
                    ExplicitValue::Enum { fields, .. }
                        if fields.iter().any(|(name, value)| name == "allowed" && value == &ExplicitValue::Bool(true))
                )
        }));
    }

    #[test]
    fn explicit_state_witness_value_preserves_enum_payload_fields() {
        let value = ExplicitValue::Enum {
            enum_name: "Decision".to_owned(),
            variant: "Accept".to_owned(),
            fields: vec![("allowed".to_owned(), ExplicitValue::Bool(false))],
        };

        let witness = witness_value(&value);
        let encoded = serde_json::to_value(witness).expect("witness value should serialize");

        assert_eq!(
            encoded
                .pointer("/value/fields/allowed/kind")
                .and_then(serde_json::Value::as_str),
            Some("bool")
        );
        assert_eq!(
            encoded
                .pointer("/value/fields/allowed/value")
                .and_then(serde_json::Value::as_bool),
            Some(false)
        );
    }

    #[test]
    fn explicit_state_static_finite_enum_payload_defaults_allow_bool_exprs() {
        let field = IRField {
            is_identity: false,
            name: "decision".to_owned(),
            ty: payload_enum_type(),
            default: Some(IRExpr::Ctor {
                enum_name: "Decision".to_owned(),
                ctor: "Accept".to_owned(),
                args: vec![(
                    "allowed".to_owned(),
                    IRExpr::UnOp {
                        op: "OpNot".to_owned(),
                        operand: Box::new(bool_lit(false)),
                        ty: IRType::Bool,
                        span: None,
                    },
                )],
                span: None,
            }),
            initial_constraint: None,
        };

        assert_eq!(
            finite_default_value(&field).expect("static payload bool expression should evaluate"),
            ExplicitValue::Enum {
                enum_name: "Decision".to_owned(),
                variant: "Accept".to_owned(),
                fields: vec![("allowed".to_owned(), ExplicitValue::Bool(true))],
            }
        );
    }

    #[test]
    fn explicit_state_static_finite_enum_payload_defaults_allow_core_exprs() {
        let let_default = IRExpr::Let {
            bindings: vec![crate::ir::types::LetBinding {
                name: "accepted".to_owned(),
                ty: IRType::Bool,
                expr: bool_lit(true),
            }],
            body: Box::new(IRExpr::Ctor {
                enum_name: "Decision".to_owned(),
                ctor: "Accept".to_owned(),
                args: vec![("allowed".to_owned(), var("accepted", IRType::Bool))],
                span: None,
            }),
            span: None,
        };
        let if_default = IRExpr::IfElse {
            cond: Box::new(bool_lit(true)),
            then_body: Box::new(payload_enum_ctor(true)),
            else_body: Some(Box::new(IRExpr::Ctor {
                enum_name: "Decision".to_owned(),
                ctor: "Reject".to_owned(),
                args: vec![],
                span: None,
            })),
            span: None,
        };
        let match_default = IRExpr::Match {
            scrutinee: Box::new(payload_enum_ctor(true)),
            arms: vec![
                IRMatchArm {
                    pattern: IRPattern::PCtor {
                        name: "Accept".to_owned(),
                        fields: vec![IRFieldPat {
                            name: "allowed".to_owned(),
                            pattern: IRPattern::PVar {
                                name: "accepted".to_owned(),
                            },
                        }],
                    },
                    guard: Some(var("accepted", IRType::Bool)),
                    body: IRExpr::Ctor {
                        enum_name: "Decision".to_owned(),
                        ctor: "Accept".to_owned(),
                        args: vec![("allowed".to_owned(), var("accepted", IRType::Bool))],
                        span: None,
                    },
                },
                IRMatchArm {
                    pattern: IRPattern::PCtor {
                        name: "Reject".to_owned(),
                        fields: vec![],
                    },
                    guard: None,
                    body: IRExpr::Ctor {
                        enum_name: "Decision".to_owned(),
                        ctor: "Reject".to_owned(),
                        args: vec![],
                        span: None,
                    },
                },
            ],
            span: None,
        };

        for default in [let_default, if_default, match_default] {
            assert_eq!(
                eval_static_finite_expr(&default)
                    .expect("static core expression default should evaluate"),
                ExplicitValue::Enum {
                    enum_name: "Decision".to_owned(),
                    variant: "Accept".to_owned(),
                    fields: vec![("allowed".to_owned(), ExplicitValue::Bool(true))],
                }
            );
        }

        let fieldless_atom_default = IRExpr::IfElse {
            cond: Box::new(bool_lit(false)),
            then_body: Box::new(payload_enum_ctor(true)),
            else_body: Some(Box::new(var("Reject", IRType::Int))),
            span: None,
        };
        assert_eq!(
            eval_static_finite_expr_for_type(&fieldless_atom_default, &payload_enum_type())
                .expect("expected enum type should resolve fieldless constructor atoms"),
            ExplicitValue::Enum {
                enum_name: "Decision".to_owned(),
                variant: "Reject".to_owned(),
                fields: vec![],
            }
        );
    }

    #[test]
    fn explicit_state_forall_action_iterates_active_slots() {
        let state = sample_state();
        let spec = entity_spec();
        let model = ExplicitModel {
            roots: vec!["Sys".to_owned()],
            system_fields: vec![],
            system_field_indices: HashMap::new(),
            entity_specs: vec![spec],
            entity_indices: HashMap::from([("Task".to_owned(), 0)]),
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
            stutter: true,
            weak_fair: vec![],
            strong_fair: vec![],
            per_tuple_fair: vec![],
        };

        let outcomes = execute_actions(
            &model,
            state.clone(),
            "Sys",
            &[IRAction::ForAll {
                var: "task".to_owned(),
                entity: "Task".to_owned(),
                ops: vec![],
            }],
            &HashMap::new(),
            &HashMap::new(),
        )
        .expect("forall action should execute over finite active slots");

        assert_eq!(outcomes.len(), 1);
        assert_eq!(outcomes[0].0, state);
        assert_eq!(
            outcomes[0].2.choices,
            vec![op::Choice::ForAll {
                binder: "task".to_owned(),
                iterated: vec![op::EntitySlotRef::new("Task", 0)],
            }]
        );
    }

    #[test]
    fn explicit_state_bare_entity_apply_targets_active_slots() {
        let close: &'static IRTransition = Box::leak(Box::new(IRTransition {
            process_body: None,
            body_kind: abide_core::operation::OperationBodyKind::Atomic,
            preconditions: Vec::new(),
            param_domains: Vec::new(),
            name: "close".to_owned(),
            refs: vec![],
            params: vec![],
            guard: var("active", IRType::Bool),
            updates: vec![IRUpdate {
                field: "active".to_owned(),
                value: bool_lit(false),
            }],
            postcondition: None,
        }));
        let mut spec = entity_spec();
        spec.transitions = HashMap::from([("close".to_owned(), Cow::Borrowed(close))]);
        let model = ExplicitModel {
            roots: vec!["Sys".to_owned()],
            system_fields: vec![],
            system_field_indices: HashMap::new(),
            entity_specs: vec![spec],
            entity_indices: HashMap::from([("Task".to_owned(), 0)]),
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
            stutter: true,
            weak_fair: vec![],
            strong_fair: vec![],
            per_tuple_fair: vec![],
        };
        let action = IRAction::Apply {
            target: "Task".to_owned(),
            transition: "close".to_owned(),
            refs: vec![],
            args: vec![],
        };

        let mut active_calls = HashSet::new();
        validate_actions(
            std::slice::from_ref(&action),
            &ExplicitValidationCtx {
                current_system: "Sys",
                system_fields: &HashMap::new(),
                entity_specs: &model.entity_specs,
                steps: &[],
                step_indices: &HashMap::new(),
            },
            ExplicitValidationScope {
                system_field_types: &HashMap::new(),
                value_locals: &HashSet::new(),
                slot_locals: &HashMap::new(),
            },
            &mut active_calls,
        )
        .expect("bare entity Apply targets should validate for explicit-state");

        let outcomes = execute_actions(
            &model,
            sample_state(),
            "Sys",
            &[action],
            &HashMap::new(),
            &HashMap::new(),
        )
        .expect("bare entity Apply targets should execute over active slots");

        assert_eq!(outcomes.len(), 1);
        assert_eq!(
            outcomes[0].0.entity_slots[0][0].values[0],
            ExplicitValue::Bool(false)
        );
    }

    #[test]
    fn explicit_state_empty_choose_body_validates_and_records_choice() {
        let state = sample_state();
        let spec = entity_spec();
        let model = ExplicitModel {
            roots: vec!["Sys".to_owned()],
            system_fields: vec![],
            system_field_indices: HashMap::new(),
            entity_specs: vec![spec],
            entity_indices: HashMap::from([("Task".to_owned(), 0)]),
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
            stutter: true,
            weak_fair: vec![],
            strong_fair: vec![],
            per_tuple_fair: vec![],
        };
        let action = IRAction::Choose {
            var: "task".to_owned(),
            entity: "Task".to_owned(),
            filter: Box::new(bool_lit(true)),
            ops: vec![],
        };

        let mut active_calls = HashSet::new();
        let validated = validate_actions(
            std::slice::from_ref(&action),
            &ExplicitValidationCtx {
                current_system: "Sys",
                system_fields: &HashMap::new(),
                entity_specs: &model.entity_specs,
                steps: &[],
                step_indices: &HashMap::new(),
            },
            ExplicitValidationScope {
                system_field_types: &HashMap::new(),
                value_locals: &HashSet::new(),
                slot_locals: &HashMap::new(),
            },
            &mut active_calls,
        )
        .expect("empty choose bodies are finite no-op choices");

        assert!(validated.is_empty());

        let outcomes = execute_actions(
            &model,
            state.clone(),
            "Sys",
            &[action],
            &HashMap::new(),
            &HashMap::new(),
        )
        .expect("empty choose body should execute over matching active slots");

        assert_eq!(outcomes.len(), 1);
        assert_eq!(outcomes[0].0, state);
        assert_eq!(
            outcomes[0].2.choices,
            vec![op::Choice::Choose {
                binder: "task".to_owned(),
                selected: op::EntitySlotRef::new("Task", 0),
            }]
        );
    }

    #[test]
    fn explicit_state_action_match_payload_bindings_scope_guards_and_bodies() {
        let state = ExplicitState {
            completions: Default::default(),
            system_values: vec![ExplicitValue::Bool(false)],
            entity_slots: vec![],
        };
        let system_fields = HashMap::from([
            ("Billing::charged".to_owned(), 0usize),
            ("charged".to_owned(), 0usize),
        ]);
        let system_field_types = HashMap::from([
            ("Billing::charged".to_owned(), IRType::Bool),
            ("charged".to_owned(), IRType::Bool),
        ]);
        let model = ExplicitModel {
            roots: vec!["Billing".to_owned()],
            system_fields: vec![ExplicitFieldRef {
                system: "Billing".to_owned(),
                field: "charged".to_owned(),
                ty: IRType::Bool,
            }],
            system_field_indices: system_fields.clone(),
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
            stutter: true,
            weak_fair: vec![],
            strong_fair: vec![],
            per_tuple_fair: vec![],
        };
        let payload = ExplicitValue::Enum {
            enum_name: "Outcome".to_owned(),
            variant: "ok".to_owned(),
            fields: vec![("accepted".to_owned(), ExplicitValue::Bool(true))],
        };
        let value_locals = HashMap::from([("result".to_owned(), payload)]);
        let value_names = HashSet::from(["result".to_owned()]);
        let action = IRAction::Match {
            scrutinee: IRActionMatchScrutinee::Var {
                name: "result".to_owned(),
            },
            arms: vec![IRActionMatchArm {
                pattern: IRPattern::PCtor {
                    name: "ok".to_owned(),
                    fields: vec![IRFieldPat {
                        name: "accepted".to_owned(),
                        pattern: IRPattern::PVar {
                            name: "accepted".to_owned(),
                        },
                    }],
                },
                guard: Some(var("accepted", IRType::Bool)),
                body: vec![IRAction::ExprStmt {
                    expr: bin(
                        "OpEq",
                        prime(var("charged", IRType::Bool)),
                        var("accepted", IRType::Bool),
                    ),
                }],
            }],
        };

        let mut active_calls = HashSet::new();
        validate_actions(
            std::slice::from_ref(&action),
            &ExplicitValidationCtx {
                current_system: "Billing",
                system_fields: &system_fields,
                entity_specs: &model.entity_specs,
                steps: &[],
                step_indices: &HashMap::new(),
            },
            ExplicitValidationScope {
                system_field_types: &system_field_types,
                value_locals: &value_names,
                slot_locals: &HashMap::new(),
            },
            &mut active_calls,
        )
        .expect("action match payload bindings should scope over guards and bodies");

        let outcomes = execute_actions(
            &model,
            state,
            "Billing",
            &[action],
            &value_locals,
            &HashMap::new(),
        )
        .expect("action match payload bindings should execute guards and bodies");

        assert_eq!(outcomes.len(), 1);
        assert_eq!(outcomes[0].0.system_values[0], ExplicitValue::Bool(true));
    }

    #[test]
    fn explicit_state_cross_call_args_can_read_choose_slot_fields() {
        let ticket_spec = ExplicitEntitySpec {
            name: "Ticket".to_owned(),
            slot_count: 1,
            fields: vec![IRField {
                is_identity: false,
                name: "decision".to_owned(),
                ty: total_payload_enum_type(),
                default: None,
                initial_constraint: None,
            }],
            field_indices: HashMap::from([("decision".to_owned(), 0usize)]),
            transitions: HashMap::new(),
            fsm_decls: Vec::new(),
        };
        let record_step = Box::leak(Box::new(IRSystemAction {
            body_kind: abide_core::operation::OperationBodyKind::Atomic,
            preconditions: Vec::new(),
            param_domains: Vec::new(),
            postcondition: None,
            name: "record".to_owned(),
            params: vec![IRTransParam {
                name: "flag".to_owned(),
                ty: IRType::Bool,
            }],
            guard: bool_lit(true),
            body: vec![IRAction::ExprStmt {
                expr: bin(
                    "OpEq",
                    prime(var("recorded", IRType::Bool)),
                    var("flag", IRType::Bool),
                ),
            }],
            return_expr: None,
        }));
        let system_fields = HashMap::from([
            ("Audit::recorded".to_owned(), 0usize),
            ("recorded".to_owned(), 0usize),
        ]);
        let system_field_types = HashMap::from([
            ("Audit::recorded".to_owned(), IRType::Bool),
            ("recorded".to_owned(), IRType::Bool),
        ]);
        let steps = vec![ExplicitStepRef {
            external: false,
            system: "Audit".to_owned(),
            store_param_count: 0,
            return_type: None,
            step: Cow::Borrowed(record_step),
        }];
        let step_indices = HashMap::from([(("Audit".to_owned(), "record".to_owned()), 0usize)]);
        let arg = IRExpr::Field {
            expr: Box::new(IRExpr::Field {
                expr: Box::new(var(
                    "ticket",
                    IRType::Entity {
                        name: "Ticket".to_owned(),
                    },
                )),
                field: "decision".to_owned(),
                ty: total_payload_enum_type(),
                span: None,
            }),
            field: "allowed".to_owned(),
            ty: IRType::Bool,
            span: None,
        };
        let action = IRAction::Choose {
            var: "ticket".to_owned(),
            entity: "Ticket".to_owned(),
            filter: Box::new(bool_lit(true)),
            ops: vec![IRAction::CrossCall {
                system: "Audit".to_owned(),
                command: "record".to_owned(),
                args: vec![arg],
            }],
        };
        let entity_specs = vec![ticket_spec];

        let mut active_calls = HashSet::new();
        validate_actions(
            std::slice::from_ref(&action),
            &ExplicitValidationCtx {
                current_system: "Queue",
                system_fields: &system_fields,
                entity_specs: &entity_specs,
                steps: &steps,
                step_indices: &step_indices,
            },
            ExplicitValidationScope {
                system_field_types: &system_field_types,
                value_locals: &HashSet::new(),
                slot_locals: &HashMap::new(),
            },
            &mut active_calls,
        )
        .expect("cross-call args should validate against choose slot fields");

        let model = ExplicitModel {
            roots: vec!["Audit".to_owned(), "Queue".to_owned()],
            system_fields: vec![ExplicitFieldRef {
                system: "Audit".to_owned(),
                field: "recorded".to_owned(),
                ty: IRType::Bool,
            }],
            system_field_indices: system_fields,
            entity_specs,
            entity_indices: HashMap::from([("Ticket".to_owned(), 0usize)]),
            steps,
            step_indices,
            safety_properties: vec![],
            persistent_responses: vec![],
            liveness_monitors: vec![],
            extern_assume_exprs: vec![],
            initial_constraints: vec![],
            initial_slot_locals: HashMap::new(),
            store_ranges: HashMap::new(),
            callee_store_ranges: HashMap::new(),
            stutter: true,
            weak_fair: vec![],
            strong_fair: vec![],
            per_tuple_fair: vec![],
        };
        let state = ExplicitState {
            completions: Default::default(),
            system_values: vec![ExplicitValue::Bool(false)],
            entity_slots: vec![vec![ExplicitEntitySlotState {
                active: true,
                values: vec![ExplicitValue::Enum {
                    enum_name: "Decision".to_owned(),
                    variant: "Accept".to_owned(),
                    fields: vec![("allowed".to_owned(), ExplicitValue::Bool(true))],
                }],
            }]],
        };

        let outcomes = execute_actions(
            &model,
            state,
            "Queue",
            &[action],
            &HashMap::new(),
            &HashMap::new(),
        )
        .expect("cross-call args should execute against choose slot fields");

        assert_eq!(outcomes.len(), 1);
        assert_eq!(outcomes[0].0.system_values[0], ExplicitValue::Bool(true));
    }

    #[test]
    fn explicit_state_entity_step_params_can_target_entity_actions() {
        let ticket_ty = IRType::Entity {
            name: "Ticket".to_owned(),
        };
        let status_field = IRField {
            is_identity: false,
            name: "status".to_owned(),
            ty: enum_type(),
            default: Some(enum_ctor("Open")),
            initial_constraint: None,
        };
        let close: &'static IRTransition = Box::leak(Box::new(IRTransition {
            process_body: None,
            body_kind: abide_core::operation::OperationBodyKind::Atomic,
            preconditions: Vec::new(),
            param_domains: Vec::new(),
            name: "close".to_owned(),
            refs: vec![],
            params: vec![],
            guard: bin("OpEq", var("status", enum_type()), enum_ctor("Open")),
            updates: vec![IRUpdate {
                field: "status".to_owned(),
                value: enum_ctor("Closed"),
            }],
            postcondition: None,
        }));
        let ticket_spec = ExplicitEntitySpec {
            name: "Ticket".to_owned(),
            slot_count: 1,
            fields: vec![status_field],
            field_indices: HashMap::from([("status".to_owned(), 0usize)]),
            transitions: HashMap::from([("close".to_owned(), Cow::Borrowed(close))]),
            fsm_decls: Vec::new(),
        };
        let action = IRAction::Apply {
            target: "ticket".to_owned(),
            transition: "close".to_owned(),
            refs: vec![],
            args: vec![],
        };
        let system_field_types = HashMap::from([("ticket".to_owned(), ticket_ty.clone())]);
        let value_names = HashSet::from(["ticket".to_owned()]);
        let entity_specs = vec![ticket_spec];

        let mut active_calls = HashSet::new();
        validate_actions(
            std::slice::from_ref(&action),
            &ExplicitValidationCtx {
                current_system: "Queue",
                system_fields: &HashMap::new(),
                entity_specs: &entity_specs,
                steps: &[],
                step_indices: &HashMap::new(),
            },
            ExplicitValidationScope {
                system_field_types: &system_field_types,
                value_locals: &value_names,
                slot_locals: &HashMap::new(),
            },
            &mut active_calls,
        )
        .expect("entity step parameters should validate as entity action targets");

        let model = ExplicitModel {
            roots: vec!["Queue".to_owned()],
            system_fields: vec![],
            system_field_indices: HashMap::new(),
            entity_specs,
            entity_indices: HashMap::from([("Ticket".to_owned(), 0usize)]),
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
            stutter: true,
            weak_fair: vec![],
            strong_fair: vec![],
            per_tuple_fair: vec![],
        };
        let state = ExplicitState {
            completions: Default::default(),
            system_values: vec![],
            entity_slots: vec![vec![ExplicitEntitySlotState {
                active: true,
                values: vec![ExplicitValue::Enum {
                    enum_name: "Status".to_owned(),
                    variant: "Open".to_owned(),
                    fields: vec![],
                }],
            }]],
        };
        let value_locals = HashMap::from([(
            "ticket".to_owned(),
            ExplicitValue::SlotRef(op::EntitySlotRef::new("Ticket", 0)),
        )]);

        let outcomes = execute_actions(
            &model,
            state,
            "Queue",
            &[action],
            &value_locals,
            &HashMap::new(),
        )
        .expect("entity step parameters should execute as entity action targets");

        assert_eq!(outcomes.len(), 1);
        assert_eq!(
            outcomes[0].0.entity_slots[0][0].values[0],
            ExplicitValue::Enum {
                enum_name: "Status".to_owned(),
                variant: "Closed".to_owned(),
                fields: vec![],
            }
        );
    }

    #[test]
    fn explicit_state_entity_step_params_can_supply_action_refs() {
        let ticket_ty = IRType::Entity {
            name: "Ticket".to_owned(),
        };
        let status_field = IRField {
            is_identity: false,
            name: "status".to_owned(),
            ty: enum_type(),
            default: Some(enum_ctor("Open")),
            initial_constraint: None,
        };
        let mirror: &'static IRTransition = Box::leak(Box::new(IRTransition {
            process_body: None,
            body_kind: abide_core::operation::OperationBodyKind::Atomic,
            preconditions: Vec::new(),
            param_domains: Vec::new(),
            name: "mirror".to_owned(),
            refs: vec![IRTransRef {
                name: "other".to_owned(),
                entity: "Ticket".to_owned(),
            }],
            params: vec![],
            guard: bin(
                "OpEq",
                IRExpr::Field {
                    expr: Box::new(var("other", ticket_ty.clone())),
                    field: "status".to_owned(),
                    ty: enum_type(),
                    span: None,
                },
                enum_ctor("Open"),
            ),
            updates: vec![IRUpdate {
                field: "status".to_owned(),
                value: enum_ctor("Closed"),
            }],
            postcondition: None,
        }));
        let ticket_spec = ExplicitEntitySpec {
            name: "Ticket".to_owned(),
            slot_count: 2,
            fields: vec![status_field],
            field_indices: HashMap::from([("status".to_owned(), 0usize)]),
            transitions: HashMap::from([("mirror".to_owned(), Cow::Borrowed(mirror))]),
            fsm_decls: Vec::new(),
        };
        let action = IRAction::Apply {
            target: "ticket".to_owned(),
            transition: "mirror".to_owned(),
            refs: vec!["other".to_owned()],
            args: vec![],
        };
        let system_field_types = HashMap::from([
            ("ticket".to_owned(), ticket_ty.clone()),
            ("other".to_owned(), ticket_ty.clone()),
        ]);
        let value_names = HashSet::from(["ticket".to_owned(), "other".to_owned()]);
        let entity_specs = vec![ticket_spec];

        let mut active_calls = HashSet::new();
        validate_actions(
            std::slice::from_ref(&action),
            &ExplicitValidationCtx {
                current_system: "Queue",
                system_fields: &HashMap::new(),
                entity_specs: &entity_specs,
                steps: &[],
                step_indices: &HashMap::new(),
            },
            ExplicitValidationScope {
                system_field_types: &system_field_types,
                value_locals: &value_names,
                slot_locals: &HashMap::new(),
            },
            &mut active_calls,
        )
        .expect("entity step parameters should validate as entity action refs");

        let model = ExplicitModel {
            roots: vec!["Queue".to_owned()],
            system_fields: vec![],
            system_field_indices: HashMap::new(),
            entity_specs,
            entity_indices: HashMap::from([("Ticket".to_owned(), 0usize)]),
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
            stutter: true,
            weak_fair: vec![],
            strong_fair: vec![],
            per_tuple_fair: vec![],
        };
        let state = ExplicitState {
            completions: Default::default(),
            system_values: vec![],
            entity_slots: vec![vec![
                ExplicitEntitySlotState {
                    active: true,
                    values: vec![ExplicitValue::Enum {
                        enum_name: "Status".to_owned(),
                        variant: "Open".to_owned(),
                        fields: vec![],
                    }],
                },
                ExplicitEntitySlotState {
                    active: true,
                    values: vec![ExplicitValue::Enum {
                        enum_name: "Status".to_owned(),
                        variant: "Open".to_owned(),
                        fields: vec![],
                    }],
                },
            ]],
        };
        let value_locals = HashMap::from([
            (
                "ticket".to_owned(),
                ExplicitValue::SlotRef(op::EntitySlotRef::new("Ticket", 0)),
            ),
            (
                "other".to_owned(),
                ExplicitValue::SlotRef(op::EntitySlotRef::new("Ticket", 1)),
            ),
        ]);

        let outcomes = execute_actions(
            &model,
            state,
            "Queue",
            &[action],
            &value_locals,
            &HashMap::new(),
        )
        .expect("entity step parameters should execute as entity action refs");

        assert_eq!(outcomes.len(), 1);
        assert_eq!(
            outcomes[0].0.entity_slots[0][0].values[0],
            ExplicitValue::Enum {
                enum_name: "Status".to_owned(),
                variant: "Closed".to_owned(),
                fields: vec![],
            }
        );
    }

    #[test]
    fn explicit_state_entity_choose_cross_call_returns_feed_entity_actions() {
        let ticket_ty = IRType::Entity {
            name: "Ticket".to_owned(),
        };
        let status_field = IRField {
            is_identity: false,
            name: "status".to_owned(),
            ty: enum_type(),
            default: Some(enum_ctor("Open")),
            initial_constraint: None,
        };
        let close: &'static IRTransition = Box::leak(Box::new(IRTransition {
            process_body: None,
            body_kind: abide_core::operation::OperationBodyKind::Atomic,
            preconditions: Vec::new(),
            param_domains: Vec::new(),
            name: "close".to_owned(),
            refs: vec![],
            params: vec![],
            guard: bin("OpEq", var("status", enum_type()), enum_ctor("Open")),
            updates: vec![IRUpdate {
                field: "status".to_owned(),
                value: enum_ctor("Closed"),
            }],
            postcondition: None,
        }));
        let entity_specs = vec![ExplicitEntitySpec {
            name: "Ticket".to_owned(),
            slot_count: 1,
            fields: vec![status_field],
            field_indices: HashMap::from([("status".to_owned(), 0usize)]),
            transitions: HashMap::from([("close".to_owned(), Cow::Borrowed(close))]),
            fsm_decls: Vec::new(),
        }];
        let pick_open: &'static IRSystemAction = Box::leak(Box::new(IRSystemAction {
            body_kind: abide_core::operation::OperationBodyKind::Atomic,
            preconditions: Vec::new(),
            param_domains: Vec::new(),
            postcondition: None,
            name: "pick_open".to_owned(),
            params: vec![],
            guard: bool_lit(true),
            body: vec![],
            return_expr: Some(IRExpr::Choose {
                var: "ticket".to_owned(),
                domain: ticket_ty.clone(),
                predicate: Some(Box::new(bin(
                    "OpEq",
                    IRExpr::Field {
                        expr: Box::new(var("ticket", ticket_ty.clone())),
                        field: "status".to_owned(),
                        ty: enum_type(),
                        span: None,
                    },
                    enum_ctor("Open"),
                ))),
                ty: ticket_ty.clone(),
                span: None,
            }),
        }));
        let steps = vec![ExplicitStepRef {
            external: false,
            system: "Picker".to_owned(),
            store_param_count: 0,
            return_type: Some(ticket_ty.clone()),
            step: Cow::Borrowed(pick_open),
        }];
        let step_indices = HashMap::from([(("Picker".to_owned(), "pick_open".to_owned()), 0usize)]);
        let actions = vec![
            IRAction::LetCrossCall {
                name: "ticket".to_owned(),
                system: "Picker".to_owned(),
                command: "pick_open".to_owned(),
                args: vec![],
            },
            IRAction::Apply {
                target: "ticket".to_owned(),
                transition: "close".to_owned(),
                refs: vec![],
                args: vec![],
            },
        ];

        let mut active_calls = HashSet::new();
        validate_actions(
            &actions,
            &ExplicitValidationCtx {
                current_system: "Queue",
                system_fields: &HashMap::new(),
                entity_specs: &entity_specs,
                steps: &steps,
                step_indices: &step_indices,
            },
            ExplicitValidationScope {
                system_field_types: &HashMap::new(),
                value_locals: &HashSet::new(),
                slot_locals: &HashMap::new(),
            },
            &mut active_calls,
        )
        .expect("entity choose cross-call returns should validate");

        let model = ExplicitModel {
            roots: vec!["Queue".to_owned()],
            system_fields: vec![],
            system_field_indices: HashMap::new(),
            entity_specs,
            entity_indices: HashMap::from([("Ticket".to_owned(), 0usize)]),
            steps,
            step_indices,
            safety_properties: vec![],
            persistent_responses: vec![],
            liveness_monitors: vec![],
            extern_assume_exprs: vec![],
            initial_constraints: vec![],
            initial_slot_locals: HashMap::new(),
            store_ranges: HashMap::new(),
            callee_store_ranges: HashMap::new(),
            stutter: true,
            weak_fair: vec![],
            strong_fair: vec![],
            per_tuple_fair: vec![],
        };
        let state = ExplicitState {
            completions: Default::default(),
            system_values: vec![],
            entity_slots: vec![vec![ExplicitEntitySlotState {
                active: true,
                values: vec![ExplicitValue::Enum {
                    enum_name: "Status".to_owned(),
                    variant: "Open".to_owned(),
                    fields: vec![],
                }],
            }]],
        };

        let outcomes = execute_actions(
            &model,
            state,
            "Queue",
            &actions,
            &HashMap::new(),
            &HashMap::new(),
        )
        .expect("entity choose cross-call returns should execute");

        assert_eq!(outcomes.len(), 1);
        assert_eq!(
            outcomes[0].0.entity_slots[0][0].values[0],
            ExplicitValue::Enum {
                enum_name: "Status".to_owned(),
                variant: "Closed".to_owned(),
                fields: vec![],
            }
        );
    }

    #[test]
    fn explicit_state_payload_step_param_field_projection_validates() {
        let system_fields = HashMap::from([
            ("Gate::allowed".to_owned(), 0usize),
            ("allowed".to_owned(), 0usize),
        ]);
        let params = vec![IRTransParam {
            name: "decision".to_owned(),
            ty: payload_enum_type(),
        }];
        let system_field_types = field_types_with_params(
            &HashMap::from([
                ("Gate::allowed".to_owned(), IRType::Bool),
                ("allowed".to_owned(), IRType::Bool),
            ]),
            &params,
        );
        let value_names = HashSet::from(["decision".to_owned()]);
        let action = IRAction::ExprStmt {
            expr: bin(
                "OpEq",
                prime(var("allowed", IRType::Bool)),
                IRExpr::Field {
                    expr: Box::new(var("decision", payload_enum_type())),
                    field: "allowed".to_owned(),
                    ty: IRType::Bool,
                    span: None,
                },
            ),
        };

        let mut active_calls = HashSet::new();
        validate_actions(
            &[action],
            &ExplicitValidationCtx {
                current_system: "Gate",
                system_fields: &system_fields,
                entity_specs: &[],
                steps: &[],
                step_indices: &HashMap::new(),
            },
            ExplicitValidationScope {
                system_field_types: &system_field_types,
                value_locals: &value_names,
                slot_locals: &HashMap::new(),
            },
            &mut active_calls,
        )
        .expect("payload enum step parameters should support payload field projection");
    }

    #[test]
    fn explicit_entity_spec_consumes_structured_verify_context_defaults() {
        let entity = IREntity {
            name: "Task".to_owned(),
            fields: vec![bool_field("active", Some(false))],
            transitions: vec![],
            derived_fields: vec![],
            invariants: vec![],
            fsm_decls: vec![],
        };
        let entity_info = EntityInfo {
            name: "Task".to_owned(),
            fields: vec![crate::verify::context::FieldInfo {
                name: "active".to_owned(),
                ty: IRType::Bool,
                default: Some(bool_lit(true)),
            }],
            actions: vec![],
        };

        let spec = build_entity_spec(
            &entity,
            1,
            Some(&entity_info),
            &defenv::DefEnv::empty(),
            false,
        )
        .expect("entity spec should consume structured context defaults");

        assert_eq!(
            entity_field_default_value(&spec.fields[0], "Task", 0).unwrap(),
            ExplicitValue::Bool(true)
        );
    }

    #[test]
    fn explicit_state_expr_support_and_eval_cover_finite_quantifier_and_choose_domains() {
        let state = empty_state();
        let specs = vec![];
        let system_fields = HashMap::new();
        let system_field_types = HashMap::new();
        let value_locals = HashMap::new();
        let slot_locals = HashMap::new();
        let value_names = HashSet::new();
        let slot_names = HashMap::new();

        let forall_bool = IRExpr::Forall {
            var: "b".to_owned(),
            domain: IRType::Bool,
            body: Box::new(bin(
                "OpOr",
                var("b", IRType::Bool),
                IRExpr::UnOp {
                    op: "OpNot".to_owned(),
                    operand: Box::new(var("b", IRType::Bool)),
                    ty: IRType::Bool,
                    span: None,
                },
            )),
            span: None,
        };
        let exists_enum = IRExpr::Exists {
            var: "s".to_owned(),
            domain: enum_type(),
            body: Box::new(bin("OpEq", var("s", enum_type()), enum_ctor("Closed"))),
            span: None,
        };
        let one_enum = IRExpr::One {
            var: "s".to_owned(),
            domain: enum_type(),
            body: Box::new(bin("OpEq", var("s", enum_type()), enum_ctor("Open"))),
            span: None,
        };
        let lone_enum = IRExpr::Lone {
            var: "s".to_owned(),
            domain: enum_type(),
            body: Box::new(bin("OpEq", var("s", enum_type()), enum_ctor("Open"))),
            span: None,
        };
        let choose_enum = IRExpr::Choose {
            var: "s".to_owned(),
            domain: enum_type(),
            predicate: Some(Box::new(bin(
                "OpEq",
                var("s", enum_type()),
                enum_ctor("Closed"),
            ))),
            ty: enum_type(),
            span: None,
        };
        let choose_payload_projection = IRExpr::Field {
            expr: Box::new(IRExpr::Choose {
                var: "decision".to_owned(),
                domain: payload_enum_type(),
                predicate: Some(Box::new(bin(
                    "OpEq",
                    var("decision", payload_enum_type()),
                    payload_enum_ctor(false),
                ))),
                ty: payload_enum_type(),
                span: None,
            }),
            field: "allowed".to_owned(),
            ty: IRType::Bool,
            span: None,
        };

        for expr in [
            &forall_bool,
            &exists_enum,
            &one_enum,
            &lone_enum,
            &choose_enum,
            &choose_payload_projection,
        ] {
            assert!(supports_state_expr(
                expr,
                Some("Orders"),
                &system_fields,
                &system_field_types,
                &specs,
                &value_names,
                &slot_names,
            ));
        }
        assert_eq!(
            eval_expr(
                &state,
                &forall_bool,
                Some("Orders"),
                &system_fields,
                &specs,
                &value_locals,
                &slot_locals,
            )
            .unwrap(),
            ExplicitValue::Bool(true)
        );
        assert_eq!(
            eval_expr(
                &state,
                &exists_enum,
                Some("Orders"),
                &system_fields,
                &specs,
                &value_locals,
                &slot_locals,
            )
            .unwrap(),
            ExplicitValue::Bool(true)
        );
        assert_eq!(
            eval_expr(
                &state,
                &one_enum,
                Some("Orders"),
                &system_fields,
                &specs,
                &value_locals,
                &slot_locals,
            )
            .unwrap(),
            ExplicitValue::Bool(true)
        );
        assert_eq!(
            eval_expr(
                &state,
                &lone_enum,
                Some("Orders"),
                &system_fields,
                &specs,
                &value_locals,
                &slot_locals,
            )
            .unwrap(),
            ExplicitValue::Bool(true)
        );
        assert_eq!(
            eval_expr(
                &state,
                &choose_enum,
                Some("Orders"),
                &system_fields,
                &specs,
                &value_locals,
                &slot_locals,
            )
            .unwrap(),
            ExplicitValue::Enum {
                enum_name: "Status".to_owned(),
                variant: "Closed".to_owned(),
                fields: vec![],
            }
        );
        assert_eq!(
            eval_expr(
                &state,
                &choose_payload_projection,
                Some("Orders"),
                &system_fields,
                &specs,
                &value_locals,
                &slot_locals,
            )
            .unwrap(),
            ExplicitValue::Bool(false)
        );
    }

    #[test]
    fn explicit_state_expr_support_and_eval_cover_cardinality_and_numeric_ops() {
        let state = sample_state();
        let specs = vec![entity_spec()];
        let system_fields = HashMap::new();
        let system_field_types = HashMap::new();
        let value_locals = HashMap::new();
        let slot_locals = HashMap::new();
        let value_names = HashSet::new();
        let slot_names = HashMap::new();

        let bool_card = IRExpr::Card {
            expr: Box::new(IRExpr::SetComp {
                var: "b".to_owned(),
                domain: IRType::Bool,
                source: None,
                filter: Box::new(var("b", IRType::Bool)),
                projection: None,
                ty: IRType::Set {
                    element: Box::new(IRType::Bool),
                },
                span: None,
            }),
            span: None,
        };
        let entity_card = IRExpr::Card {
            expr: Box::new(IRExpr::SetComp {
                var: "task".to_owned(),
                domain: IRType::Entity {
                    name: "Task".to_owned(),
                },
                source: None,
                filter: Box::new(IRExpr::Field {
                    expr: Box::new(var(
                        "task",
                        IRType::Entity {
                            name: "Task".to_owned(),
                        },
                    )),
                    field: "active".to_owned(),
                    ty: IRType::Bool,
                    span: None,
                }),
                projection: Some(Box::new(var(
                    "task",
                    IRType::Entity {
                        name: "Task".to_owned(),
                    },
                ))),
                ty: IRType::Set {
                    element: Box::new(IRType::Entity {
                        name: "Task".to_owned(),
                    }),
                },
                span: None,
            }),
            span: None,
        };
        let numeric_expr = bin(
            "OpAnd",
            bin(
                "OpEq",
                bin_typed("OpAdd", bool_card.clone(), int_lit(1), IRType::Int),
                int_lit(2),
            ),
            bin("OpGe", entity_card.clone(), int_lit(1)),
        );
        let negated_card = IRExpr::UnOp {
            op: "OpNeg".to_owned(),
            operand: Box::new(bool_card.clone()),
            ty: IRType::Int,
            span: None,
        };
        let literal_membership = IRExpr::Index {
            map: Box::new(IRExpr::SetLit {
                elements: vec![bool_lit(true)],
                ty: IRType::Set {
                    element: Box::new(IRType::Bool),
                },
                span: None,
            }),
            key: Box::new(bool_lit(true)),
            ty: IRType::Bool,
            span: None,
        };
        let finite_setcomp_membership = IRExpr::Index {
            map: Box::new(IRExpr::SetComp {
                var: "b".to_owned(),
                domain: IRType::Bool,
                source: None,
                filter: Box::new(bool_lit(true)),
                projection: Some(Box::new(bool_lit(true))),
                ty: IRType::Set {
                    element: Box::new(IRType::Bool),
                },
                span: None,
            }),
            key: Box::new(bool_lit(true)),
            ty: IRType::Bool,
            span: None,
        };
        let set_lit = |values: Vec<bool>| IRExpr::SetLit {
            elements: values.into_iter().map(bool_lit).collect(),
            ty: IRType::Set {
                element: Box::new(IRType::Bool),
            },
            span: None,
        };
        let subset = bin(
            "OpSetSubset",
            set_lit(vec![true]),
            set_lit(vec![false, true]),
        );
        let disjoint = bin("OpDisjoint", set_lit(vec![true]), set_lit(vec![false]));

        for expr in [
            &bool_card,
            &entity_card,
            &numeric_expr,
            &negated_card,
            &literal_membership,
            &finite_setcomp_membership,
            &subset,
            &disjoint,
        ] {
            assert!(supports_state_expr(
                expr,
                Some("Orders"),
                &system_fields,
                &system_field_types,
                &specs,
                &value_names,
                &slot_names,
            ));
        }
        assert_eq!(
            eval_expr(
                &state,
                &bool_card,
                Some("Orders"),
                &system_fields,
                &specs,
                &value_locals,
                &slot_locals,
            )
            .unwrap(),
            ExplicitValue::Int(1)
        );
        assert_eq!(
            eval_expr(
                &state,
                &entity_card,
                Some("Orders"),
                &system_fields,
                &specs,
                &value_locals,
                &slot_locals,
            )
            .unwrap(),
            ExplicitValue::Int(1)
        );
        assert_eq!(
            eval_expr(
                &state,
                &numeric_expr,
                Some("Orders"),
                &system_fields,
                &specs,
                &value_locals,
                &slot_locals,
            )
            .unwrap(),
            ExplicitValue::Bool(true)
        );
        assert_eq!(
            eval_expr(
                &state,
                &negated_card,
                Some("Orders"),
                &system_fields,
                &specs,
                &value_locals,
                &slot_locals,
            )
            .unwrap(),
            ExplicitValue::Int(-1)
        );
        assert_eq!(
            eval_expr(
                &state,
                &literal_membership,
                Some("Orders"),
                &system_fields,
                &specs,
                &value_locals,
                &slot_locals,
            )
            .unwrap(),
            ExplicitValue::Bool(true)
        );
        assert_eq!(
            eval_expr(
                &state,
                &finite_setcomp_membership,
                Some("Orders"),
                &system_fields,
                &specs,
                &value_locals,
                &slot_locals,
            )
            .unwrap(),
            ExplicitValue::Bool(true)
        );
        assert_eq!(
            eval_expr(
                &state,
                &subset,
                Some("Orders"),
                &system_fields,
                &specs,
                &value_locals,
                &slot_locals,
            )
            .unwrap(),
            ExplicitValue::Bool(true)
        );
        assert_eq!(
            eval_expr(
                &state,
                &disjoint,
                Some("Orders"),
                &system_fields,
                &specs,
                &value_locals,
                &slot_locals,
            )
            .unwrap(),
            ExplicitValue::Bool(true)
        );
    }

    #[test]
    fn static_map_updates_keep_other_keys_and_last_write() {
        let ty = IRType::Map {
            key: Box::new(IRType::Int),
            value: Box::new(IRType::Int),
        };
        let base = IRExpr::MapLit {
            entries: vec![(int_lit(4), int_lit(3))],
            ty: ty.clone(),
            span: None,
        };
        let write = |map, key, value| IRExpr::MapUpdate {
            map: Box::new(map),
            key: Box::new(int_lit(key)),
            value: Box::new(value),
            ty: ty.clone(),
            span: None,
        };
        let updated = write(write(base.clone(), 3, int_lit(99)), 3, int_lit(2));
        assert_eq!(
            eval_static_finite_expr(&updated).unwrap(),
            ExplicitValue::Map(BTreeMap::from([
                (ExplicitValue::Int(4), ExplicitValue::Int(3)),
                (ExplicitValue::Int(3), ExplicitValue::Int(2))
            ]))
        );
        // A subsequent overwrite must not erase a failing earlier expression.
        let invalid = IRExpr::Var {
            name: "missing".into(),
            ty: IRType::Int,
            span: None,
        };
        let hidden = write(write(base, 3, invalid), 3, int_lit(2));
        assert!(eval_static_finite_expr(&hidden)
            .unwrap_err()
            .contains("missing"));
    }

    #[test]
    fn literal_map_lookup_evaluates_all_entries_in_store_order() {
        let lookup = |entries| IRExpr::Index {
            map: Box::new(IRExpr::MapLit {
                entries,
                ty: IRType::Map {
                    key: Box::new(IRType::Int),
                    value: Box::new(IRType::Int),
                },
                span: None,
            }),
            key: Box::new(int_lit(1)),
            ty: IRType::Int,
            span: None,
        };
        let eval = |e: &IRExpr| {
            eval_expr(
                &sample_state(),
                e,
                None,
                &HashMap::new(),
                &[],
                &HashMap::new(),
                &HashMap::new(),
            )
        };
        assert_eq!(
            eval(&lookup(vec![
                (int_lit(1), int_lit(3)),
                (int_lit(1), int_lit(8))
            ]))
            .unwrap(),
            ExplicitValue::Int(8)
        );
        let missing = lookup(vec![]);
        assert!(eval(&lookup(vec![
            (int_lit(1), int_lit(3)),
            (int_lit(2), missing)
        ]))
        .unwrap_err()
        .contains("map key not present"));
    }

    #[test]
    fn explicit_state_evaluates_tuple_projection_from_finite_map_domain_source() {
        let state = sample_state();
        let specs = vec![entity_spec()];
        let system_fields = HashMap::new();
        let system_field_types = HashMap::new();
        let value_locals = HashMap::new();
        let slot_locals = HashMap::new();
        let value_names = HashSet::new();
        let slot_names = HashMap::new();
        let map_ty = IRType::Map {
            key: Box::new(IRType::Int),
            value: Box::new(IRType::Int),
        };
        let tuple_ty = IRType::Tuple {
            elements: vec![IRType::Int, IRType::Int],
        };
        let map_lit = IRExpr::MapLit {
            entries: vec![(int_lit(1), int_lit(10)), (int_lit(2), int_lit(20))],
            ty: map_ty,
            span: None,
        };
        let entry_var = var("entry", IRType::Int);
        let card = IRExpr::Card {
            expr: Box::new(IRExpr::SetComp {
                var: "entry".to_owned(),
                domain: IRType::Int,
                source: Some(Box::new(IRExpr::UnOp {
                    op: "OpMapDomain".to_owned(),
                    operand: Box::new(map_lit.clone()),
                    ty: IRType::Set {
                        element: Box::new(IRType::Int),
                    },
                    span: None,
                })),
                filter: Box::new(bool_lit(true)),
                projection: Some(Box::new(IRExpr::Tuple {
                    elements: vec![
                        entry_var.clone(),
                        IRExpr::Index {
                            map: Box::new(map_lit),
                            key: Box::new(entry_var),
                            ty: IRType::Int,
                            span: None,
                        },
                    ],
                    ty: tuple_ty.clone(),
                    span: None,
                })),
                ty: IRType::Set {
                    element: Box::new(tuple_ty),
                },
                span: None,
            }),
            span: None,
        };

        assert!(supports_state_expr(
            &card,
            Some("Orders"),
            &system_fields,
            &system_field_types,
            &specs,
            &value_names,
            &slot_names,
        ));
        assert_eq!(
            eval_expr(
                &state,
                &card,
                Some("Orders"),
                &system_fields,
                &specs,
                &value_locals,
                &slot_locals,
            )
            .unwrap(),
            ExplicitValue::Int(2)
        );
    }

    #[test]
    fn explicit_state_expr_support_and_eval_cover_match_guards() {
        let state = sample_state();
        let specs = vec![entity_spec()];
        let system_fields = HashMap::from([
            ("Orders::flag".to_owned(), 0usize),
            ("flag".to_owned(), 0usize),
        ]);
        let system_field_types = HashMap::from([
            ("Orders::flag".to_owned(), IRType::Bool),
            ("flag".to_owned(), IRType::Bool),
        ]);
        let value_locals = HashMap::new();
        let slot_locals = HashMap::new();
        let value_names = HashSet::new();
        let slot_names = HashMap::new();
        let match_expr = IRExpr::Match {
            scrutinee: Box::new(enum_ctor("Open")),
            arms: vec![
                IRMatchArm {
                    pattern: IRPattern::PCtor {
                        name: "Open".to_owned(),
                        fields: vec![],
                    },
                    guard: Some(bool_lit(false)),
                    body: bool_lit(false),
                },
                IRMatchArm {
                    pattern: IRPattern::PCtor {
                        name: "Open".to_owned(),
                        fields: vec![],
                    },
                    guard: Some(bool_lit(true)),
                    body: bool_lit(true),
                },
                IRMatchArm {
                    pattern: IRPattern::PWild,
                    guard: None,
                    body: bool_lit(false),
                },
            ],
            span: None,
        };

        assert!(supports_state_expr(
            &match_expr,
            Some("Orders"),
            &system_fields,
            &system_field_types,
            &specs,
            &value_names,
            &slot_names,
        ));
        assert_eq!(
            eval_expr(
                &state,
                &match_expr,
                Some("Orders"),
                &system_fields,
                &specs,
                &value_locals,
                &slot_locals,
            )
            .unwrap(),
            ExplicitValue::Bool(true)
        );
    }

    #[test]
    fn explicit_state_expr_support_and_eval_cover_let_bindings() {
        let state = sample_state();
        let specs = vec![entity_spec()];
        let system_fields = HashMap::from([
            ("Orders::flag".to_owned(), 0usize),
            ("flag".to_owned(), 0usize),
        ]);
        let system_field_types = HashMap::from([
            ("Orders::flag".to_owned(), IRType::Bool),
            ("flag".to_owned(), IRType::Bool),
        ]);
        let value_locals = HashMap::new();
        let slot_locals = HashMap::new();
        let value_names = HashSet::new();
        let slot_names = HashMap::new();
        let let_expr = IRExpr::Let {
            bindings: vec![crate::ir::types::LetBinding {
                name: "current".to_owned(),
                ty: IRType::Bool,
                expr: IRExpr::UnOp {
                    op: "OpNot".to_owned(),
                    operand: Box::new(var("flag", IRType::Bool)),
                    ty: IRType::Bool,
                    span: None,
                },
            }],
            body: Box::new(var("current", IRType::Bool)),
            span: None,
        };

        assert!(supports_state_expr(
            &let_expr,
            Some("Orders"),
            &system_fields,
            &system_field_types,
            &specs,
            &value_names,
            &slot_names,
        ));
        assert_eq!(
            eval_expr(
                &state,
                &let_expr,
                Some("Orders"),
                &system_fields,
                &specs,
                &value_locals,
                &slot_locals,
            )
            .unwrap(),
            ExplicitValue::Bool(true)
        );
    }

    #[test]
    fn explicit_state_expr_support_and_eval_cover_ifelse() {
        let state = sample_state();
        let specs = vec![entity_spec()];
        let system_fields = HashMap::from([
            ("Orders::flag".to_owned(), 0usize),
            ("flag".to_owned(), 0usize),
        ]);
        let system_field_types = HashMap::from([
            ("Orders::flag".to_owned(), IRType::Bool),
            ("flag".to_owned(), IRType::Bool),
        ]);
        let value_locals = HashMap::new();
        let slot_locals = HashMap::new();
        let value_names = HashSet::new();
        let slot_names = HashMap::new();
        let ifelse_expr = IRExpr::IfElse {
            cond: Box::new(var("flag", IRType::Bool)),
            then_body: Box::new(bool_lit(false)),
            else_body: Some(Box::new(bool_lit(true))),
            span: None,
        };

        assert!(supports_state_expr(
            &ifelse_expr,
            Some("Orders"),
            &system_fields,
            &system_field_types,
            &specs,
            &value_names,
            &slot_names,
        ));
        assert_eq!(
            eval_expr(
                &state,
                &ifelse_expr,
                Some("Orders"),
                &system_fields,
                &specs,
                &value_locals,
                &slot_locals,
            )
            .unwrap(),
            ExplicitValue::Bool(true)
        );
    }

    #[test]
    fn explicit_state_expr_support_and_eval_cover_finite_enum_payloads() {
        let state = empty_state();
        let specs = vec![];
        let system_fields = HashMap::new();
        let system_field_types = HashMap::new();
        let value_locals = HashMap::from([(
            "decision".to_owned(),
            ExplicitValue::Enum {
                enum_name: "Decision".to_owned(),
                variant: "Accept".to_owned(),
                fields: vec![("allowed".to_owned(), ExplicitValue::Bool(true))],
            },
        )]);
        let slot_locals = HashMap::new();
        let value_names = HashSet::from(["decision".to_owned()]);
        let slot_names = HashMap::new();
        let payload_projection = IRExpr::Field {
            expr: Box::new(var("decision", payload_enum_type())),
            field: "allowed".to_owned(),
            ty: IRType::Bool,
            span: None,
        };
        let lowered_system_state = ExplicitState {
            completions: Default::default(),
            system_values: vec![ExplicitValue::Enum {
                enum_name: "Decision".to_owned(),
                variant: "Accept".to_owned(),
                fields: vec![("allowed".to_owned(), ExplicitValue::Bool(true))],
            }],
            entity_slots: vec![],
        };
        let lowered_system_fields = HashMap::from([
            ("Gate::decision".to_owned(), 0usize),
            ("decision".to_owned(), 0usize),
        ]);
        let lowered_system_field_types = HashMap::from([
            ("Gate::decision".to_owned(), payload_enum_type()),
            ("decision".to_owned(), payload_enum_type()),
        ]);
        let lowered_payload_projection = IRExpr::Field {
            expr: Box::new(var("decision", IRType::Int)),
            field: "allowed".to_owned(),
            ty: IRType::Int,
            span: None,
        };
        let match_expr = IRExpr::Match {
            scrutinee: Box::new(payload_enum_ctor(true)),
            arms: vec![
                IRMatchArm {
                    pattern: IRPattern::PCtor {
                        name: "Accept".to_owned(),
                        fields: vec![IRFieldPat {
                            name: "allowed".to_owned(),
                            pattern: IRPattern::PVar {
                                name: "allowed".to_owned(),
                            },
                        }],
                    },
                    guard: None,
                    body: var("allowed", IRType::Bool),
                },
                IRMatchArm {
                    pattern: IRPattern::PCtor {
                        name: "Reject".to_owned(),
                        fields: vec![],
                    },
                    guard: None,
                    body: bool_lit(false),
                },
            ],
            span: None,
        };

        assert!(supports_state_expr(
            &payload_enum_ctor(true),
            Some("Orders"),
            &system_fields,
            &system_field_types,
            &specs,
            &value_names,
            &slot_names,
        ));
        assert!(supports_state_expr(
            &match_expr,
            Some("Orders"),
            &system_fields,
            &system_field_types,
            &specs,
            &value_names,
            &slot_names,
        ));
        assert!(supports_state_expr(
            &payload_projection,
            Some("Orders"),
            &system_fields,
            &system_field_types,
            &specs,
            &value_names,
            &slot_names,
        ));
        assert!(supports_state_expr(
            &lowered_payload_projection,
            Some("Gate"),
            &lowered_system_fields,
            &lowered_system_field_types,
            &specs,
            &HashSet::new(),
            &slot_names,
        ));
        assert_eq!(
            eval_expr(
                &state,
                &match_expr,
                Some("Orders"),
                &system_fields,
                &specs,
                &value_locals,
                &slot_locals,
            )
            .unwrap(),
            ExplicitValue::Bool(true)
        );
        assert_eq!(
            eval_expr(
                &state,
                &payload_projection,
                Some("Orders"),
                &system_fields,
                &specs,
                &value_locals,
                &slot_locals,
            )
            .unwrap(),
            ExplicitValue::Bool(true)
        );
        assert_eq!(
            eval_expr(
                &lowered_system_state,
                &lowered_payload_projection,
                Some("Gate"),
                &lowered_system_fields,
                &specs,
                &HashMap::new(),
                &HashMap::new(),
            )
            .unwrap(),
            ExplicitValue::Bool(true)
        );
        assert_eq!(
            finite_values_for_type(&payload_enum_type()).unwrap().len(),
            3
        );
    }

    #[test]
    fn explicit_state_typed_fieldless_enum_atoms_do_not_require_entity_fields() {
        let state = empty_state();
        let specs = vec![];
        let system_fields = HashMap::new();
        let system_field_types = HashMap::new();
        let value_locals = HashMap::new();
        let slot_locals = HashMap::new();
        let value_names = HashSet::new();
        let slot_names = HashMap::new();
        let atom = var("Closed", enum_type());

        assert!(supports_state_expr(
            &atom,
            Some("Gateway"),
            &system_fields,
            &system_field_types,
            &specs,
            &value_names,
            &slot_names,
        ));
        assert_eq!(
            eval_expr(
                &state,
                &atom,
                Some("Gateway"),
                &system_fields,
                &specs,
                &value_locals,
                &slot_locals,
            )
            .unwrap(),
            ExplicitValue::Enum {
                enum_name: "Status".to_owned(),
                variant: "Closed".to_owned(),
                fields: vec![],
            }
        );
    }

    #[test]
    fn explicit_assignment_targets_and_application_update_state() {
        let mut state = sample_state();
        let specs = vec![entity_spec()];
        let system_fields = HashMap::from([
            ("Orders::flag".to_owned(), 0usize),
            ("flag".to_owned(), 0usize),
        ]);
        let value_locals = HashMap::new();
        let slot_locals = HashMap::from([(
            "task".to_owned(),
            ExplicitSlotBinding {
                entity_index: 0,
                slot: 0,
            },
        )]);

        apply_assignment(
            &mut state,
            &bin("OpEq", prime(var("flag", IRType::Bool)), bool_lit(true)),
            Some("Orders"),
            &system_fields,
            &specs,
            &value_locals,
            &slot_locals,
        )
        .unwrap();
        assert_eq!(state.system_values[0], ExplicitValue::Bool(true));

        apply_assignment(
            &mut state,
            &bin(
                "OpEq",
                prime(IRExpr::Field {
                    expr: Box::new(var(
                        "task",
                        IRType::Entity {
                            name: "Task".to_owned(),
                        },
                    )),
                    field: "active".to_owned(),
                    ty: IRType::Bool,
                    span: None,
                }),
                bool_lit(false),
            ),
            Some("Orders"),
            &system_fields,
            &specs,
            &value_locals,
            &slot_locals,
        )
        .unwrap();
        assert_eq!(
            state.entity_slots[0][0].values[0],
            ExplicitValue::Bool(false)
        );

        assert!(apply_assignment(
            &mut state,
            &bool_lit(true),
            Some("Orders"),
            &system_fields,
            &specs,
            &value_locals,
            &slot_locals,
        )
        .is_err());
    }

    #[test]
    fn explicit_patterns_rendering_and_scc_helpers_cover_branchy_paths() {
        let ctor = IRPattern::PCtor {
            name: "Open".to_owned(),
            fields: vec![],
        };
        let unsupported_ctor = IRPattern::PCtor {
            name: "Open".to_owned(),
            fields: vec![IRFieldPat {
                name: "value".to_owned(),
                pattern: IRPattern::PWild,
            }],
        };
        let wildcard_or_ctor = IRPattern::POr {
            left: Box::new(IRPattern::PWild),
            right: Box::new(ctor.clone()),
        };
        assert!(pattern_matches(
            &ExplicitValue::Enum {
                enum_name: "Status".to_owned(),
                variant: "Closed".to_owned(),
                fields: vec![],
            },
            &wildcard_or_ctor
        ));
        assert!(pattern_matches(
            &ExplicitValue::Enum {
                enum_name: "Status".to_owned(),
                variant: "Open".to_owned(),
                fields: vec![],
            },
            &ctor
        ));
        assert!(!pattern_matches(
            &ExplicitValue::Enum {
                enum_name: "Status".to_owned(),
                variant: "Open".to_owned(),
                fields: vec![],
            },
            &unsupported_ctor
        ));
        assert!(!pattern_matches(
            &ExplicitValue::Enum {
                enum_name: "Status".to_owned(),
                variant: "Closed".to_owned(),
                fields: vec![],
            },
            &ctor
        ));

        let tuple = HashMap::from([
            ("b".to_owned(), ExplicitValue::Bool(false)),
            ("a".to_owned(), ExplicitValue::Identity("id".to_owned())),
        ]);
        assert_eq!(render_tuple_suffix(&tuple), "(a=id, b=false)");
        assert_eq!(render_choice_suffix(&[]), "");
        assert_eq!(
            render_choice_suffix(&[ExplicitChoiceBinding {
                binder: "x".to_owned(),
                selected: op::EntitySlotRef::new("Task", 1)
            }]),
            "[x=Task[1]]"
        );

        let adjacency = vec![
            vec![(1, ExplicitEdge::Stutter)],
            vec![(0, ExplicitEdge::Stutter), (2, ExplicitEdge::Stutter)],
            vec![],
        ];
        let subset = HashSet::from([0usize, 1usize, 2usize]);
        let components = strongly_connected_components(&adjacency, &subset);
        assert!(components
            .iter()
            .any(|component| component == &HashSet::from([0, 1])));
        assert!(components
            .iter()
            .any(|component| component == &HashSet::from([2])));
    }

    #[test]
    fn explicit_edge_labels_include_params_choices_and_stutter() {
        let label = render_explicit_edge_label(&ExplicitEdge::Step {
            observations: vec![],
            system: "Orders".to_owned(),
            step_name: "advance".to_owned(),
            params: vec![ExplicitParamBinding {
                name: "flag".to_owned(),
                value: ExplicitValue::Bool(true),
            }],
            choices: vec![
                op::Choice::Choose {
                    binder: "task".to_owned(),
                    selected: op::EntitySlotRef::new("Task", 0),
                },
                op::Choice::ForAll {
                    binder: "each".to_owned(),
                    iterated: vec![op::EntitySlotRef::new("Task", 1)],
                },
                op::Choice::Create {
                    created: op::EntitySlotRef::new("Task", 2),
                },
            ],
        });
        assert!(label.contains("Orders::advance"));
        assert!(label.contains("params(flag=true)"));
        assert!(label.contains("task=Task#0"));
        assert!(label.contains("each=[Task#1]"));
        assert!(label.contains("create=Task#2"));
        assert_eq!(
            render_explicit_edge_label(&ExplicitEdge::Stutter),
            "stutter"
        );
    }

    #[test]
    fn explicit_model_fairness_helpers_cover_key_tuple_and_choice_paths() {
        let step = leaked_step(
            "go",
            vec![IRTransParam {
                name: "flag".to_owned(),
                ty: IRType::Bool,
            }],
        );
        let mut model = simple_model(step);
        let state = empty_state();

        assert!(model.system_is_scheduled("Sys"));
        assert!(!model.system_is_scheduled("Other"));
        assert!(model.step_enabled_by_key(&state, "Sys", "go").unwrap());
        assert!(!model.step_enabled_by_key(&state, "Other", "go").unwrap());

        model.per_tuple_fair = vec![("Sys".to_owned(), "go".to_owned())];
        let tuples = model.fair_param_tuples("Sys", "go").unwrap().unwrap();
        assert_eq!(tuples.len(), 2);
        assert!(model.fair_param_tuples("Sys", "missing").unwrap().is_none());
        model.per_tuple_fair.clear();

        let fired_edge = ExplicitEdge::Step {
            observations: vec![],
            system: "Sys".to_owned(),
            step_name: "go".to_owned(),
            params: vec![ExplicitParamBinding {
                name: "flag".to_owned(),
                value: ExplicitValue::Bool(true),
            }],
            choices: vec![op::Choice::Choose {
                binder: "picked".to_owned(),
                selected: op::EntitySlotRef::new("Task", 0),
            }],
        };
        let tuple = HashMap::from([("flag".to_owned(), ExplicitValue::Bool(true))]);
        assert!(model.edge_fired_tuple(&fired_edge, "Sys", "go", &tuple));
        assert!(!model.edge_fired_tuple(&ExplicitEdge::Stutter, "Sys", "go", &tuple));

        let choice_tuple = model
            .edge_choice_tuple(&fired_edge, "Sys", "go")
            .expect("choose edge should expose a choice tuple");
        assert!(model.edge_fired_choice_tuple(&fired_edge, "Sys", "go", &choice_tuple));
        assert_eq!(
            model
                .fair_choice_tuples_in_cycle(&[vec![(0, fired_edge.clone())]], &[0], "Sys", "go")
                .len(),
            1
        );

        model.weak_fair = vec![("Sys".to_owned(), "go".to_owned())];
        model.strong_fair = vec![("Sys".to_owned(), "go".to_owned())];
        let nodes = vec![ExplicitProductState {
            armed: vec![],
            state,
            monitors: vec![],
        }];
        let adjacency = vec![vec![(0, fired_edge.clone())]];
        let fairness = model
            .evaluate_fair_cycle(&nodes, &adjacency, &[0], &[fired_edge])
            .unwrap()
            .expect("fired self-loop satisfies weak and strong fairness");
        assert_eq!(fairness.len(), 2);
        assert!(fairness
            .iter()
            .all(|analysis| analysis.status == FairnessStatus::EnabledAndFired));
    }
}

#[cfg(test)]
mod operation_result_tests {
    use super::*;

    #[test]
    fn materialized_collection_arguments_enforce_key_value_and_element_domains() {
        let positive = IRType::Refinement {
            base: Box::new(IRType::Int),
            predicate: Box::new(IRExpr::Lit {
                ty: IRType::Bool,
                value: LitVal::Bool { value: true },
                span: None,
            }),
        };
        let map = IRType::Map {
            key: Box::new(positive.clone()),
            value: Box::new(positive.clone()),
        };
        let set = IRType::Set {
            element: Box::new(positive),
        };
        let mut holds =
            |_: &IRExpr, v: &ExplicitValue| Ok(matches!(v,ExplicitValue::Int(n) if *n > 0));
        for (k, v, valid) in [(1, 2, true), (0, 2, false), (1, 0, false)] {
            let entries = ExplicitValue::Map(BTreeMap::from([(
                ExplicitValue::Int(k),
                ExplicitValue::Int(v),
            )]));
            assert_eq!(
                check_argument_domain("entries", &map, &entries, &mut holds).is_ok(),
                valid
            );
        }
        for n in [0, 1] {
            let values = ExplicitValue::Set(BTreeSet::from([ExplicitValue::Int(n)]));
            assert_eq!(
                check_argument_domain("values", &set, &values, &mut holds).is_ok(),
                n > 0
            );
        }
    }

    #[test]
    fn declared_result_domains_are_checked_and_undeclared_results_are_not_invented() {
        let positive = IRType::Refinement {
            base: Box::new(IRType::Int),
            predicate: Box::new(IRExpr::Lit {
                ty: IRType::Bool,
                value: crate::ir::types::LitVal::Bool { value: true },
                span: None,
            }),
        };
        let mut holds = |_: &IRExpr, value: &ExplicitValue| {
            Ok(matches!(value, ExplicitValue::Int(n) if *n > 0))
        };
        let zero = ExplicitValue::Int(0);
        let three = ExplicitValue::Int(3);
        assert!(check_operation_result(Some(&positive), Some(&zero), &mut holds).is_err());
        assert!(check_operation_result(Some(&positive), Some(&three), &mut holds).is_ok());
        assert!(check_operation_result(Some(&positive), None, &mut holds).is_err());
        assert!(
            check_operation_result(Some(&IRType::Bool), Some(&three), &mut holds).is_err(),
            "a value of the wrong shape is not a declared result"
        );
        assert!(check_operation_result(None, Some(&three), &mut holds).is_ok());
        assert!(check_operation_result(None, None, &mut holds).is_ok());
    }
}

#[cfg(test)]
#[test]
fn nominal_enum_recursion_edges_are_not_empty_finite_domains() {
    let nominal = IRType::Enum {
        name: "List".into(),
        variants: vec![],
    };
    assert!(finite_values_for_type(&nominal).is_err());
}

//! Bounded verification harness — multi-slot entity pools with time-stepped variables.
//!
//! Implements the Alloy-style bounded model: each entity type has N slots
//! (from scope), each with an `active` flag and field variables per time step.
//! Actions are transition relations, events compose actions, and the harness
//! assembles domain/transition/frame/initial constraints for the solver.

use std::collections::{HashMap, HashSet};

use super::smt::Bool;

use crate::ir::types::{
    IRAction, IRAssumptionSet, IREntity, IRExpr, IRField, IRSystem, IRSystemAction, IRTransParam,
    IRTransRef, IRTransition, IRType, LitVal,
};

use super::context::VerifyContext;
use super::defenv;
use super::defenv::AppHeadKind;
use super::encode::unqualify_ctor_name;
use super::scope::VerifyStoreRange;
use super::smt::{self, SmtValue};
mod action;
pub(super) mod collection_paths;
mod expr;
mod fairness;
mod framing;
mod guard;
mod recursive_input;
mod step;
mod temporal;
use self::action::*;
pub use self::action::{
    encode_action, encode_action_with_vars, encode_create, try_encode_action,
    try_encode_action_with_vars, try_encode_create,
};
pub(crate) use self::action::{try_build_apply_params, try_encode_create_at_slot};
use self::expr::*;
pub use self::expr::{encode_slot_expr, try_encode_slot_expr};
pub use self::fairness::{fairness_constraints, try_fairness_constraints};
pub(crate) use self::framing::system_field_frame_conjuncts;
use self::framing::*;
pub use self::framing::{
    extract_primed_system_fields, frame_specific_slots, frame_system_fields, stutter_constraint,
    system_field_initial_constraints, try_system_field_initial_constraints,
};
pub(crate) use self::guard::try_encode_guard_expr;
use self::guard::*;
use self::step::*;
pub(crate) use self::step::{
    apply_global_frame, collect_step_prefix_obligations, try_encode_step_inner, StepEncodingOptions,
};
pub(super) use self::temporal::try_transition_cases;
pub use self::temporal::{
    encode_step_enabled, encode_step_enabled_with_params, lasso_loopback, transition_constraints,
    transition_constraints_with_fire, try_encode_step_enabled, try_encode_step_enabled_with_params,
    try_transition_constraints, try_transition_constraints_with_fire, FireTracking, LassoLoop,
};

// ── Multi-slot entity pool ──────────────────────────────────────────

/// Multi-slot pool: each entity type has `pool_size` slots, each with
/// `bound + 1` time steps. Variables are named `{entity}_s{slot}_{field}_t{step}`.
#[derive(Debug, Clone)]
pub struct SlotPool {
    /// Scene event wiring, indexed by declaring system then local store name.
    /// The same system can be bound differently by the next event.
    pub(super) scene_stores: Option<HashMap<String, HashMap<String, VerifyStoreRange>>>,
    /// Available only while encoding a scene prefix, never a later assertion.
    pub(super) scene_prefix: std::rc::Weak<smt::AbideSolver>,
    /// (`entity`, `slot`, `field`) → vec of `SmtValue` per time step
    pub field_vars: HashMap<(String, usize, String), Vec<SmtValue>>,
    /// (`entity`, `slot`) → vec of `Bool` active flags per time step
    pub active_vars: HashMap<(String, usize), Vec<SmtValue>>,
    /// Entity name → number of slots
    pub pool_sizes: HashMap<String, usize>,
    /// Allocated owning identities: SMT integer spelling → stable witness label.
    /// Captured during allocation so extraction cannot infer a different order.
    identity_labels: HashMap<String, String>,
    /// Bound (number of transition steps)
    pub bound: usize,
    /// system flat state field variables.
    /// (`system_name`, `field_name`) → vec of `SmtValue` per time step.
    /// Field names may be compound for struct fields: "ui.screen".
    pub system_field_vars: HashMap<(String, String), Vec<SmtValue>>,
    system_field_types: std::rc::Rc<HashMap<(String, String), IRType>>,
    /// set of struct-typed system field base names per system.
    /// Used to detect `Field(Var("ui"), "screen")` as a system field access.
    pub system_struct_fields: HashMap<String, HashSet<String>>,
    /// Autonomous roots for this encoding. Callees remain available for inlining.
    /// None is the low-level harness convention: all supplied systems are roots.
    scheduled_systems: Option<HashSet<String>>,
    /// Established only for reachable prefixes whose empty stores cannot change.
    pub(super) stutter_only: bool,
}

fn expr_type(expr: &IRExpr) -> Option<&IRType> {
    match expr {
        IRExpr::Lit { ty, .. }
        | IRExpr::Var { ty, .. }
        | IRExpr::BinOp { ty, .. }
        | IRExpr::UnOp { ty, .. }
        | IRExpr::App { ty, .. }
        | IRExpr::Field { ty, .. }
        | IRExpr::Choose { ty, .. }
        | IRExpr::MapUpdate { ty, .. }
        | IRExpr::Index { ty, .. }
        | IRExpr::SetLit { ty, .. }
        | IRExpr::SeqLit { ty, .. }
        | IRExpr::Tuple { ty, .. }
        | IRExpr::MapLit { ty, .. }
        | IRExpr::SetComp { ty, .. } => Some(ty),
        IRExpr::Prime { expr, .. } => expr_type(expr),
        IRExpr::Let { body, .. } => expr_type(body),
        IRExpr::Ctor { .. } => None,
        _ => None,
    }
}

impl SlotPool {
    #[must_use]
    pub fn with_scheduled_systems(mut self, roots: &[String]) -> Self {
        self.scheduled_systems = Some(roots.iter().cloned().collect());
        self
    }

    pub fn system_is_scheduled(&self, name: &str) -> bool {
        self.scheduled_systems
            .as_ref()
            .is_none_or(|roots| roots.contains(name))
    }

    pub(super) fn identity_label(&self, raw: &str) -> Option<&str> {
        self.identity_labels.get(raw).map(String::as_str)
    }

    /// Look up a field variable for a specific entity slot at a time step.
    pub fn field_at(
        &self,
        entity: &str,
        slot: usize,
        field: &str,
        step: usize,
    ) -> Option<&SmtValue> {
        self.field_vars
            .get(&(entity.to_owned(), slot, field.to_owned()))
            .and_then(|v| v.get(step))
    }

    /// Look up the active flag for a specific entity slot at a time step.
    pub fn active_at(&self, entity: &str, slot: usize, step: usize) -> Option<&SmtValue> {
        self.active_vars
            .get(&(entity.to_owned(), slot))
            .and_then(|v| v.get(step))
    }

    /// Get the number of slots for an entity type.
    pub fn slots_for(&self, entity: &str) -> usize {
        *self.pool_sizes.get(entity).unwrap_or(&0)
    }

    /// look up a system flat state field variable at a time step.
    pub fn system_field_at(&self, system: &str, field: &str, step: usize) -> Option<&SmtValue> {
        self.system_field_vars
            .get(&(system.to_owned(), field.to_owned()))
            .and_then(|v| v.get(step))
    }

    /// check if a name is a struct-typed system field base name.
    pub fn is_system_struct_field(&self, system: &str, base_name: &str) -> bool {
        self.system_struct_fields
            .get(system)
            .is_some_and(|s| s.contains(base_name))
    }
}

/// Create a multi-slot pool from IR entities with given scope sizes.
///
/// `scopes` maps entity name → number of slots.
/// Creates `slots × (bound + 1)` variables per field, plus active flags.
#[allow(clippy::implicit_hasher)]
pub fn create_slot_pool(
    entities: &[IREntity],
    scopes: &HashMap<String, usize>,
    bound: usize,
) -> Result<SlotPool, String> {
    create_slot_pool_with_systems(entities, scopes, bound, &[])
}

fn state_field_var(name: &str, ty: &IRType) -> Result<SmtValue, String> {
    Ok(match ty {
        IRType::Bool => smt::bool_var(name),
        IRType::Real => smt::real_var(name),
        IRType::Float => smt::float_var(name),
        IRType::Map { .. } | IRType::Set { .. } => smt::array_var(name, ty)?,
        IRType::Seq { .. } | IRType::Record { .. } | IRType::Tuple { .. } => {
            SmtValue::Dynamic(smt::dynamic_const(name, &smt::ir_type_to_sort(ty)?))
        }
        IRType::Enum { .. } if smt::enum_has_payload(ty) => {
            SmtValue::Dynamic(smt::dynamic_const(name, &smt::ir_type_to_sort(ty)?))
        }
        _ => smt::int_var(name),
    })
}

/// Create a multi-slot pool with system flat state fields ().
#[allow(clippy::implicit_hasher)]
pub fn create_slot_pool_with_systems(
    entities: &[IREntity],
    scopes: &HashMap<String, usize>,
    bound: usize,
    systems: &[IRSystem],
) -> Result<SlotPool, String> {
    Ok({
        let mut field_vars = HashMap::new();
        let mut active_vars = HashMap::new();
        let mut pool_sizes = HashMap::new();
        let mut identity_offset = 0_i64;
        let mut identity_labels = HashMap::new();

        for entity in entities {
            let n_slots = scopes.get(&entity.name).copied().unwrap_or(1);
            pool_sizes.insert(entity.name.clone(), n_slots);

            for slot in 0..n_slots {
                let identity = identity_offset + i64::try_from(slot).expect("slot fits i64");
                if entity.fields.iter().any(|field| field.is_identity) {
                    identity_labels.insert(identity.to_string(), format!("{}#{slot}", entity.name));
                }
                // Active flag per slot per step
                let actives: Vec<SmtValue> = (0..=bound)
                    .map(|step| {
                        smt::bool_var(&format!("{}_s{}__active_t{}", entity.name, slot, step))
                    })
                    .collect();
                active_vars.insert((entity.name.clone(), slot), actives);

                // Field variables per slot per step
                for field in &entity.fields {
                    let vars: Vec<SmtValue> = (0..=bound)
                        .map(|step| {
                            if field.is_identity {
                                // Slots are only activated, never destroyed/reused by the
                                // current IR. One constant therefore represents the entire
                                // lifetime; reserve disjoint ranges across entity types.
                                return Ok(smt::int_val(identity));
                            }
                            let name =
                                format!("{}_s{}_{}_t{}", entity.name, slot, field.name, step);
                            state_field_var(&name, &field.ty)
                        })
                        .collect::<Result<Vec<_>, String>>()?;
                    field_vars.insert((entity.name.clone(), slot, field.name.clone()), vars);
                }
            }
            identity_offset = identity_offset
                .checked_add(i64::try_from(n_slots).expect("scope fits i64"))
                .expect("total identity capacity fits i64");
        }

        // create Z3 variables for system flat state fields.
        let mut system_field_vars = HashMap::new();
        let mut system_field_types = HashMap::new();
        let mut system_struct_fields: HashMap<String, HashSet<String>> = HashMap::new();
        for sys in systems {
            for field in &sys.fields {
                let vars: Vec<SmtValue> = (0..=bound)
                    .map(|step| {
                        let name = format!("{}__{}_t{}", sys.name, field.name, step);
                        state_field_var(&name, &field.ty)
                    })
                    .collect::<Result<Vec<_>, String>>()?;
                let key = (sys.name.clone(), field.name.clone());
                system_field_types.insert(key.clone(), field.ty.clone());
                system_field_vars.insert(key, vars);
                // Track struct base names (fields with "." in their name).
                if let Some(base) = field.name.split('.').next() {
                    if field.name.contains('.') {
                        system_struct_fields
                            .entry(sys.name.clone())
                            .or_default()
                            .insert(base.to_owned());
                    }
                }
            }
        }

        SlotPool {
            scene_stores: None,
            scene_prefix: std::rc::Weak::new(),
            field_vars,
            active_vars,
            pool_sizes,
            identity_labels,
            bound,
            system_field_vars,
            system_field_types: std::rc::Rc::new(system_field_types),
            system_struct_fields,
            scheduled_systems: None,
            stutter_only: false,
        }
    })
}

// ── Slot-scoped encoding context ─────────────────────────────────────

/// Context for encoding IR expressions scoped to a specific entity slot.
///
/// Bundles pool, verification context, entity name, slot index, and
/// any in-scope action/event parameters so that `encode_slot_expr` can
/// resolve `Var` references in the right order: params first, then slot fields.
///
/// `bindings` tracks variables from prior Choose blocks, mapping
/// `var_name` -> `(entity_name, slot_index)`. This enables cross-entity
/// field references like `r.product_id` in a subsequent Choose over Product.
pub struct SlotEncodeCtx<'a> {
    pub pool: &'a SlotPool,
    pub vctx: &'a VerifyContext,
    pub entity: &'a str,
    pub slot: usize,
    pub params: HashMap<String, SmtValue>,
    pub bindings: HashMap<String, (String, usize)>,
    /// the system whose step we're encoding. Empty when not in a system step context.
    pub system_name: &'a str,
    /// entity-typed step parameter names → entity type name.
    /// Enables Field(Var("item"), "status") resolution by looking up the
    /// param's entity slot fields directly from the pool.
    pub entity_param_types: &'a HashMap<String, String>,
    /// store-typed system parameter names → entity type name.
    /// Enables `x in store` quantifiers and store membership checks in guards.
    pub store_param_types: &'a HashMap<String, String>,
}

// ── Constraint generation ───────────────────────────────────────────

/// Generate domain constraints: enum fields stay within valid variant ID range.
///
/// For every entity slot × field × step, if the field type is an enum,
/// assert `min_id <= var <= max_id`.
pub fn domain_constraints(
    pool: &SlotPool,
    vctx: &VerifyContext,
    entities: &[IREntity],
) -> Result<Vec<Bool>, String> {
    Ok({
        let mut constraints = Vec::new();

        for entity in entities {
            let n_slots = pool.slots_for(&entity.name);
            for slot in 0..n_slots {
                for field in &entity.fields {
                    // Visit nested collections when needed to exclude nonconstructor keys.
                    let collection_domains = if contains_enum_map(&field.ty) {
                        DomainTraversal::Collections
                    } else {
                        DomainTraversal::Products
                    };
                    for step in 0..=pool.bound {
                        if let Some(value) = pool.field_at(&entity.name, slot, &field.name, step) {
                            append_enum_domains(
                                vctx,
                                &field.ty,
                                value,
                                &mut constraints,
                                collection_domains,
                                None,
                            )?;
                        }
                    }
                }
            }
        }

        for (key, ty) in pool.system_field_types.iter() {
            let values = pool
                .system_field_vars
                .get(key)
                .ok_or_else(|| format!("missing state variables for {}.{}", key.0, key.1))?;
            for value in values {
                append_value_enum_domains(vctx, ty, value, &mut constraints)?;
            }
        }

        constraints
    })
}

// Product sorts preserve field sorts, but fieldless enums use integer IDs.
// Their finite domains must therefore be imposed on projections as well as on
// top-level fields. Otherwise an arbitrary record can contain a nonexistent
// variant and generate a spurious counterexample.
pub(super) fn append_value_enum_domains(
    vctx: &VerifyContext,
    ty: &IRType,
    value: &SmtValue,
    constraints: &mut Vec<Bool>,
) -> Result<(), String> {
    append_enum_domains(
        vctx,
        ty,
        value,
        constraints,
        DomainTraversal::Collections,
        None,
    )?;
    Ok(())
}

/// Encodes a refinement predicate for a value standing in for `$`.
pub(super) type RefinementEncoder<'a> = &'a dyn Fn(&IRExpr, &SmtValue) -> Result<Bool, String>;

/// The declared refinements of `value`: every refinement predicate of its
/// type, including those nested in records, tuples, enum payloads and
/// collections. The finite ranges of integer-encoded enums are a property of
/// the encoding, not a declared restriction, and are not included.
pub(super) fn append_declared_refinements(
    vctx: &VerifyContext,
    ty: &IRType,
    value: &SmtValue,
    constraints: &mut Vec<Bool>,
    refine: RefinementEncoder<'_>,
) -> Result<(), String> {
    append_enum_domains(
        vctx,
        ty,
        value,
        constraints,
        DomainTraversal::Collections,
        Some(refine),
    )
}

fn fieldless_key(ty: &IRType) -> Option<(&str, &[crate::ir::types::IRVariant])> {
    match ty {
        IRType::Enum { name, variants } if !variants.is_empty() && !smt::enum_has_payload(ty) => {
            Some((name, variants))
        }
        IRType::Refinement { base, .. } => fieldless_key(base),
        _ => None,
    }
}

pub(super) fn enum_map_keys(
    variants: &super::context::VariantMap,
    key: &IRType,
) -> Result<Option<Vec<SmtValue>>, String> {
    let Some((name, constructors)) = fieldless_key(key) else {
        return Ok(None);
    };
    variants.constructor_values(name, constructors).map(Some)
}

/// An enum-domain map is exactly the array obtained by copying the optional
/// cells at its constructors onto an absent default. Copying the cell keeps
/// absence distinct from every payload, including zero.
pub(super) fn enum_map_support(
    variants: &super::context::VariantMap,
    map: &SmtValue,
    key: &IRType,
    value: &IRType,
) -> Result<Option<(Bool, Vec<SmtValue>)>, String> {
    let Some(keys) = enum_map_keys(variants, key)? else {
        return Ok(None);
    };
    Ok(Some((smt::map_supported_at(map, key, value, &keys)?, keys)))
}

fn contains_enum_map(ty: &IRType) -> bool {
    match ty {
        IRType::Map { key, value } => {
            fieldless_key(key).is_some() || contains_enum_map(key) || contains_enum_map(value)
        }
        IRType::Seq { element }
        | IRType::Set { element }
        | IRType::Refinement { base: element, .. } => contains_enum_map(element),
        IRType::Tuple { elements } => elements.iter().any(contains_enum_map),
        IRType::Record { fields, .. } => fields.iter().any(|field| contains_enum_map(&field.ty)),
        IRType::Enum { variants, .. } => variants
            .iter()
            .flat_map(|variant| &variant.fields)
            .any(|field| contains_enum_map(&field.ty)),
        _ => false,
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum DomainTraversal {
    Products,
    Collections,
    FiniteInputs,
}

pub(super) fn needs_finite_input_search(ty: &IRType) -> bool {
    fn infinite_key(ty: &IRType) -> bool {
        match ty {
            IRType::Refinement { base, .. } => infinite_key(base),
            IRType::Bool | IRType::Float => false,
            IRType::Enum { .. } => smt::enum_has_payload(ty),
            _ => true,
        }
    }
    match ty {
        IRType::Map { key, value } => infinite_key(key) || needs_finite_input_search(value),
        IRType::Set { element } => infinite_key(element),
        IRType::Seq { element } | IRType::Refinement { base: element, .. } => {
            needs_finite_input_search(element)
        }
        IRType::Record { fields, .. } => fields
            .iter()
            .any(|field| needs_finite_input_search(&field.ty)),
        IRType::Tuple { elements } => elements.iter().any(needs_finite_input_search),
        IRType::Enum { variants, .. } => variants
            .iter()
            .flat_map(|v| &v.fields)
            .any(|f| needs_finite_input_search(&f.ty)),
        _ => false,
    }
}

/// Symbolic operation inputs range over source collections, which are finite.
/// Integer support is finite exactly when contained in some finite interval.
/// A finite sequence covers the support of a collection over any other sort.
fn finite_input_support(
    key: &IRType,
    index: &smt::Dynamic,
    present: &Bool,
) -> Result<Option<Bool>, String> {
    match key {
        IRType::Refinement { base, .. } => return finite_input_support(base, index, present),
        IRType::Bool | IRType::Float => return Ok(None),
        IRType::Enum { .. } if !smt::enum_has_payload(key) => return Ok(None),
        _ => {}
    }
    let sort = smt::sort_int();
    if let Some(index_value) = smt::dynamic_as_int(index) {
        let lower_bound = smt::dynamic_fresh("support_lower", &sort);
        let lower = smt::dynamic_to_typed_value(lower_bound.clone(), &IRType::Int);
        let upper_bound = smt::dynamic_fresh("support_upper", &sort);
        let upper = smt::dynamic_to_typed_value(upper_bound.clone(), &IRType::Int);
        let in_range = smt::bool_and(&[
            &smt::int_le(lower.as_int()?, &index_value),
            &smt::int_le(&index_value, upper.as_int()?),
        ]);
        let bounded = smt::forall(&[index], &smt::bool_implies(present, &in_range));
        // An integer outside the interval witnesses that an infinite
        // population of keys cannot all be present.
        let missing = smt::exists(&[index], &smt::bool_not(present));
        let finite = smt::exists(&[&lower_bound, &upper_bound], &bounded);
        return Ok(Some(smt::bool_and(&[&missing, &finite])));
    }
    let keys = smt::dynamic_fresh("finite_support_keys", &smt::seq_sort(key)?);
    let key_seq = SmtValue::Dynamic(keys.clone());
    let offset = smt::dynamic_fresh("support_index", &sort);
    let pos = smt::dynamic_to_typed_value(offset.clone(), &IRType::Int);
    let n = smt::seq_length(&key_seq, key)?;
    let selected = smt::seq_index(&key_seq, &pos, key)?;
    let covered = smt::exists(
        &[&offset],
        &smt::bool_and(&[
            &smt::int_ge(pos.as_int()?, &smt::int_lit(0)),
            &smt::int_lt(pos.as_int()?, n.as_int()?),
            &smt::dynamic_eq(&selected.to_dynamic(), index),
        ]),
    );
    Ok(Some(smt::exists(
        &[&keys],
        &smt::forall(&[index], &smt::bool_implies(present, &covered)),
    )))
}

/// Can a native value of this constructor contain something outside the
/// source domain? A nominal recursion edge itself contains no new fields.
fn has_restricted_payload(ctx: &VerifyContext, ty: &IRType) -> bool {
    match ty {
        IRType::Refinement { .. } | IRType::Map { .. } | IRType::Set { .. } => true,
        IRType::Seq { element } => has_restricted_payload(ctx, element),
        IRType::Record { fields, .. } => fields.iter().any(|f| has_restricted_payload(ctx, &f.ty)),
        IRType::Tuple { elements } => elements.iter().any(|e| has_restricted_payload(ctx, e)),
        IRType::Enum { name, variants } => {
            !variants.is_empty()
                && ((!ctx.adt_sorts.contains_key(name)
                    && variants.iter().all(|v| v.fields.is_empty()))
                    || variants
                        .iter()
                        .flat_map(|v| &v.fields)
                        .any(|f| has_restricted_payload(ctx, &f.ty)))
        }
        _ => false,
    }
}

fn append_enum_domains(
    vctx: &VerifyContext,
    ty: &IRType,
    value: &SmtValue,
    constraints: &mut Vec<Bool>,
    collections: DomainTraversal,
    refine: Option<RefinementEncoder<'_>>,
) -> Result<(), String> {
    match ty {
        IRType::Enum { name, .. } => {
            if let (Some(&(min_id, max_id)), SmtValue::Int(var)) =
                (vctx.enum_ranges.get(name), value)
            {
                // With a refinement encoder the caller asks for declared
                // refinements only; the encoding range is not one of them.
                if refine.is_none() {
                    constraints.push(smt::int_ge(var, &smt::int_lit(min_id)));
                    constraints.push(smt::int_le(var, &smt::int_lit(max_id)));
                }
            } else if let Some(sort) = vctx
                .adt_sorts
                .get(name)
                .filter(|_| collections != DomainTraversal::Products)
            {
                let IRType::Enum { variants, .. } = ty else {
                    unreachable!()
                };
                if variants.iter().all(|v| v.fields.is_empty())
                    && collections == DomainTraversal::FiniteInputs
                    && vctx
                        .enum_types
                        .get(name)
                        .is_some_and(|ty| has_restricted_payload(vctx, ty))
                {
                    constraints.push(recursive_input::membership(
                        vctx,
                        name,
                        &value.to_dynamic(),
                        false,
                    )?);
                    return Ok(());
                }
                for (variant, encoded) in variants.iter().zip(&sort.variants) {
                    let mut payload_domains = Vec::new();
                    for (field, accessor) in variant.fields.iter().zip(&encoded.accessors) {
                        let projected = smt::dynamic_to_typed_value(
                            smt::func_decl_apply(accessor, &[&value.to_dynamic()]),
                            &field.ty,
                        );
                        append_enum_domains(
                            vctx,
                            &field.ty,
                            &projected,
                            &mut payload_domains,
                            collections,
                            refine,
                        )?;
                    }
                    if !payload_domains.is_empty() {
                        let active = smt::func_decl_apply(&encoded.tester, &[&value.to_dynamic()]);
                        let active =
                            smt::dynamic_as_bool(&active).expect("boolean constructor tester");
                        let refs: Vec<_> = payload_domains.iter().collect();
                        constraints.push(smt::bool_implies(&active, &smt::bool_and(&refs)));
                    }
                }
            }
        }
        IRType::Map {
            key,
            value: value_ty,
        } if collections != DomainTraversal::Products || fieldless_key(key).is_some() => {
            if refine.is_none() {
                if let Some((support, keys)) =
                    enum_map_support(&vctx.variants, value, key, value_ty)?
                {
                    constraints.push(support);
                    for tag in keys {
                        let mut nested = Vec::new();
                        let selected = smt::map_lookup(value, &tag, value_ty)?;
                        append_enum_domains(
                            vctx,
                            value_ty,
                            &selected,
                            &mut nested,
                            collections,
                            refine,
                        )?;
                        if !nested.is_empty() {
                            let present = smt::map_has(value, &tag, value_ty)?.to_bool()?;
                            constraints.push(smt::bool_implies(
                                &present,
                                &smt::bool_and(&nested.iter().collect::<Vec<_>>()),
                            ));
                        }
                    }
                    return Ok(());
                }
            }
            let index = smt::dynamic_fresh("enum_map_key", &smt::ir_type_to_sort(key)?);
            let key_value = smt::dynamic_to_typed_value(index.clone(), key);
            if collections == DomainTraversal::FiniteInputs {
                let present = smt::map_has(value, &key_value, value_ty)?.to_bool()?;
                if let Some(finite) = finite_input_support(key, &index, &present)? {
                    constraints.push(finite);
                }
            }
            let selected = smt::map_lookup(value, &key_value, value_ty)?;
            let mut domains = Vec::new();
            append_enum_domains(vctx, key, &key_value, &mut domains, collections, refine)?;
            append_enum_domains(vctx, value_ty, &selected, &mut domains, collections, refine)?;
            if !domains.is_empty() {
                let present = smt::map_has(value, &key_value, value_ty)?
                    .to_bool()
                    .expect("boolean map membership");
                let refs: Vec<_> = domains.iter().collect();
                constraints.push(smt::forall(
                    &[&index],
                    &smt::bool_implies(&present, &smt::bool_and(&refs)),
                ));
            }
        }
        IRType::Set { element } if collections != DomainTraversal::Products => {
            let member = smt::dynamic_fresh("enum_set_member", &smt::ir_type_to_sort(element)?);
            let member_value = smt::dynamic_to_typed_value(member.clone(), element);
            if collections == DomainTraversal::FiniteInputs {
                let present = smt::dynamic_as_bool(&value.as_array()?.select(&member))
                    .ok_or_else(|| "expected set membership to have Boolean sort".to_owned())?;
                if let Some(finite) = finite_input_support(element, &member, &present)? {
                    constraints.push(finite);
                }
            }
            let mut domains = Vec::new();
            append_enum_domains(
                vctx,
                element,
                &member_value,
                &mut domains,
                collections,
                refine,
            )?;
            if !domains.is_empty() {
                let selected = value.as_array().expect("typed set array").select(&member);
                let present = smt::dynamic_as_bool(&selected).expect("boolean set membership");
                let refs: Vec<_> = domains.iter().collect();
                constraints.push(smt::forall(
                    &[&member],
                    &smt::bool_implies(&present, &smt::bool_and(&refs)),
                ));
            }
        }
        IRType::Seq { element } if collections != DomainTraversal::Products => {
            let index = smt::dynamic_fresh("enum_domain_index", &smt::sort_int());
            let index_value = smt::dynamic_to_typed_value(index.clone(), &IRType::Int);
            let projected = smt::seq_index(value, &index_value, element)?;
            let mut element_domains = Vec::new();
            append_enum_domains(
                vctx,
                element,
                &projected,
                &mut element_domains,
                collections,
                refine,
            )?;
            if !element_domains.is_empty() {
                let length = smt::seq_length(value, element).expect("sequence length");
                let index_int = index_value.as_int().expect("integer sequence index");
                let in_bounds = smt::bool_and(&[
                    &smt::int_ge(index_int, &smt::int_lit(0)),
                    &smt::int_lt(index_int, length.as_int().expect("integer length")),
                ]);
                let refs: Vec<_> = element_domains.iter().collect();
                constraints.push(smt::forall(
                    &[&index],
                    &smt::bool_implies(&in_bounds, &smt::bool_and(&refs)),
                ));
            }
        }
        IRType::Record { fields, .. } => {
            for field in fields {
                let projected = smt::record_field(value, ty, &field.name)?;
                append_enum_domains(
                    vctx,
                    &field.ty,
                    &projected,
                    constraints,
                    collections,
                    refine,
                )?;
            }
        }
        IRType::Tuple { elements } => {
            let sort = smt::tuple_sort(elements)?;
            for (index, element) in elements.iter().enumerate() {
                let projected = smt::dynamic_to_typed_value(
                    smt::func_decl_apply(
                        &sort.variants[0].accessors[index],
                        &[&value.to_dynamic()],
                    ),
                    element,
                );
                append_enum_domains(vctx, element, &projected, constraints, collections, refine)?;
            }
        }
        IRType::Refinement { base, predicate } => {
            append_enum_domains(vctx, base, value, constraints, collections, refine)?;
            if let Some(refine) = refine {
                constraints.push(refine(predicate, value)?);
            }
        }
        _ => {}
    }
    Ok(())
}

/// Generate initial state constraints.
///
/// All slots start inactive unless an explicit activation binds a named
/// instance to a store slot.
pub fn initial_state_constraints(
    pool: &SlotPool,
    active_slots: &HashSet<(String, usize)>,
) -> Vec<Bool> {
    initial_state_constraints_for_required_slots(pool, active_slots)
}

pub fn initial_state_constraints_with_store_ranges(
    pool: &SlotPool,
    active_slots: &HashSet<(String, usize)>,
    store_ranges: &HashMap<String, VerifyStoreRange>,
) -> Vec<Bool> {
    let required_slots = initial_active_slots_with_store_ranges(active_slots, store_ranges);
    initial_state_constraints_for_required_slots(pool, &required_slots)
}

pub fn initial_active_slots_with_store_ranges(
    active_slots: &HashSet<(String, usize)>,
    store_ranges: &HashMap<String, VerifyStoreRange>,
) -> HashSet<(String, usize)> {
    let mut required_slots = active_slots.clone();
    for range in store_ranges.values() {
        for slot in range.start_slot..range.start_slot + range.min_active {
            required_slots.insert((range.entity_type.clone(), slot));
        }
    }
    required_slots
}

fn initial_state_constraints_for_required_slots(
    pool: &SlotPool,
    active_slots: &HashSet<(String, usize)>,
) -> Vec<Bool> {
    let mut constraints = Vec::new();

    for ((entity, slot), actives) in &pool.active_vars {
        if let SmtValue::Bool(active_t0) = &actives[0] {
            let key = (entity.clone(), *slot);
            if active_slots.contains(&key) {
                constraints.push(active_t0.clone());
            } else {
                constraints.push(smt::bool_not(active_t0));
            }
        }
    }

    constraints
}

pub fn entity_field_initial_constraints(
    pool: &SlotPool,
    vctx: &VerifyContext,
    entities: &[IREntity],
    active_slots: &HashSet<(String, usize)>,
) -> Vec<Bool> {
    try_entity_field_initial_constraints(pool, vctx, entities, active_slots)
        .unwrap_or_else(|msg| panic!("{msg}"))
}

/// Base-state facts shared by verification, theorem induction and its
/// initial falsification and no-stutter probes. Never use at the step.
pub(super) fn try_initial_field_constraints(
    pool: &SlotPool,
    vctx: &VerifyContext,
    entities: &[IREntity],
    systems: &[IRSystem],
    active_slots: &HashSet<(String, usize)>,
) -> Result<Vec<Bool>, String> {
    let mut facts = try_entity_field_initial_constraints(pool, vctx, entities, active_slots)?;
    for system in systems {
        facts.extend(try_system_field_initial_constraints(pool, vctx, system)?);
    }
    Ok(facts)
}

pub fn try_entity_field_initial_constraints(
    pool: &SlotPool,
    vctx: &VerifyContext,
    entities: &[IREntity],
    active_slots: &HashSet<(String, usize)>,
) -> Result<Vec<Bool>, String> {
    let empty_entity_param_types: HashMap<String, String> = HashMap::new();
    let empty_store_param_types: HashMap<String, String> = HashMap::new();
    let mut constraints = Vec::new();

    for entity in entities {
        for slot in 0..pool.slots_for(&entity.name) {
            for field in &entity.fields {
                let Some(field_at_0) = pool.field_at(&entity.name, slot, &field.name, 0) else {
                    continue;
                };
                let ctx = SlotEncodeCtx {
                    pool,
                    vctx,
                    entity: &entity.name,
                    slot,
                    params: HashMap::new(),
                    bindings: HashMap::new(),
                    system_name: "",
                    entity_param_types: &empty_entity_param_types,
                    store_param_types: &empty_store_param_types,
                };
                let Some(initial_condition) =
                    try_encode_field_initial_condition(ctx, field, field_at_0)?
                else {
                    continue;
                };
                if active_slots.contains(&(entity.name.clone(), slot)) {
                    constraints.push(initial_condition);
                } else if let Some(SmtValue::Bool(active)) = pool.active_at(&entity.name, slot, 0) {
                    constraints.push(smt::bool_implies(active, &initial_condition));
                }
            }
        }
    }

    Ok(constraints)
}

pub(super) fn try_encode_field_initial_condition(
    mut ctx: SlotEncodeCtx<'_>,
    field: &IRField,
    initial_value: &SmtValue,
) -> Result<Option<Bool>, String> {
    let saved = crate::verify::call_domains::take();
    let encoded = encode_field_initial_condition(&mut ctx, field, initial_value);
    let obligations = crate::verify::call_domains::take();
    crate::verify::call_domains::restore(saved);
    if !obligations.is_empty() {
        crate::verify::call_domains::violation(&smt::AbideSolver::new(), &obligations)?;
    }
    encoded
}

fn encode_field_initial_condition(
    ctx: &mut SlotEncodeCtx<'_>,
    field: &IRField,
    initial_value: &SmtValue,
) -> Result<Option<Bool>, String> {
    if let Some(predicate) = &field.initial_constraint {
        ctx.params.insert("$".to_owned(), initial_value.clone());
        ctx.params.insert(field.name.clone(), initial_value.clone());
        return match try_encode_slot_expr(ctx, predicate, 0)? {
            SmtValue::Bool(condition) => Ok(Some(condition)),
            _ => Err(format!(
                "initial constraint for `{}` must be boolean",
                field.name
            )),
        };
    }
    let Some(default) = &field.default else {
        return Ok(None);
    };
    let value = try_encode_field_default_expr(ctx, default, &field.ty, 0)?;
    smt::smt_eq(initial_value, &value).map(Some)
}

fn try_encode_field_default_expr(
    ctx: &SlotEncodeCtx<'_>,
    default_expr: &IRExpr,
    field_ty: &IRType,
    step: usize,
) -> Result<SmtValue, String> {
    if let (
        IRExpr::Ctor {
            enum_name,
            ctor,
            args,
            span,
        },
        IRType::Enum { name, .. },
    ) = (default_expr, field_ty)
    {
        if args.is_empty() && !smt::enum_has_payload(field_ty) {
            return ctx
                .vctx
                .variants
                .try_id_of(name, unqualify_ctor_name(ctor))
                .map(smt::int_val);
        }
        if enum_name != name {
            let concrete_ctor = IRExpr::Ctor {
                enum_name: name.clone(),
                ctor: ctor.clone(),
                args: args.clone(),
                span: *span,
            };
            return try_encode_slot_expr(ctx, &concrete_ctor, step);
        }
    }

    if let (IRType::Record { .. }, Some(name)) =
        (field_ty, ctx.vctx.defs.data_initializer_name(default_expr))
    {
        if ctx.vctx.defs.get(name).is_some() {
            if matches!(default_expr, IRExpr::Var { .. })
                && (ctx
                    .pool
                    .system_field_at(ctx.system_name, name, step)
                    .is_some()
                    || ctx
                        .pool
                        .field_at(ctx.entity, ctx.slot, name, step)
                        .is_some())
            {
                return Err(format!(
                    "ambiguous record initializer `{name}` also names a state field"
                ));
            }
            let data = ctx
                .vctx
                .defs
                .nullary_data_value(name)
                .ok_or_else(|| format!("unsupported record initializer `{name}`"))?;
            return try_encode_slot_expr(ctx, &data, step);
        }
    }
    try_encode_slot_expr(ctx, default_expr, step)
}

/// Constrain each explicit store's active population at every encoded step.
///
/// The store bound is identity capacity, so this is normally tautological for
/// contiguous store-owned slots. Keeping it explicit makes the capacity
/// contract local to this helper and protects future encodings that introduce
/// deactivation or non-contiguous store ownership.
pub fn store_active_cardinality_constraints(
    pool: &SlotPool,
    store_ranges: &HashMap<String, VerifyStoreRange>,
) -> Vec<Bool> {
    let mut constraints = Vec::new();
    for range in store_ranges.values() {
        for step in 0..=pool.bound {
            let terms: Vec<_> = (range.start_slot..range.start_slot + range.slot_count)
                // abide-audit: allow-silent-fallback -- iterator intentionally projects supported variants and drops nonmatching shapes
                .filter_map(
                    |slot| match pool.active_at(&range.entity_type, slot, step) {
                        Some(SmtValue::Bool(active)) => {
                            Some(smt::int_ite(active, &smt::int_lit(1), &smt::int_lit(0)))
                        }
                        _ => None,
                    },
                )
                .collect();
            let refs: Vec<_> = terms.iter().collect();
            let active_count = if refs.is_empty() {
                smt::int_lit(0)
            } else {
                smt::int_add(&refs)
            };
            let minimum = i64::try_from(range.min_active).unwrap_or(i64::MAX);
            let capacity = i64::try_from(range.slot_count).unwrap_or(i64::MAX);
            constraints.push(smt::int_ge(&active_count, &smt::int_lit(minimum)));
            constraints.push(smt::int_le(&active_count, &smt::int_lit(capacity)));
        }
    }
    constraints
}

/// Order active slots only within the same store. Two stores of the same
/// entity type have independent populations and observable membership.
pub fn symmetry_breaking_constraints(
    pool: &SlotPool,
    ranges: &HashMap<String, VerifyStoreRange>,
) -> Vec<Bool> {
    let mut constraints = Vec::new();

    // Group slots by entity type
    let mut entities: HashMap<String, usize> = HashMap::new();
    for (entity, _slot) in pool.active_vars.keys() {
        let count = entities.entry(entity.clone()).or_insert(0);
        *count = (*count).max(pool.slots_for(entity));
    }

    for (entity, n_slots) in &entities {
        if *n_slots < 2 {
            continue;
        }
        for slot in 0..(*n_slots - 1) {
            if ranges
                .values()
                .any(|range| &range.entity_type == entity && range.start_slot == slot + 1)
            {
                continue;
            }
            for step in 0..=pool.bound {
                if let (Some(SmtValue::Bool(act_i)), Some(SmtValue::Bool(act_j))) = (
                    pool.active_at(entity, slot, step),
                    pool.active_at(entity, slot + 1, step),
                ) {
                    // ¬active[i] → ¬active[i+1] ≡ active[i+1] → active[i]
                    constraints.push(smt::bool_implies(act_j, act_i));
                }
            }
        }
    }

    constraints
}

/// Transition encoding, occurrence checks and replay read the same typed symbol.
pub(super) fn step_param_symbol(
    param: &IRTransParam,
    step: usize,
    vctx: &VerifyContext,
) -> Result<SmtValue, String> {
    let name = format!("param_{}_{}", param.name, step);
    if matches!(param.ty, IRType::Entity { .. }) {
        return Ok(smt::int_var(&name));
    }
    super::encode::make_z3_var_ctx(&name, &param.ty, Some(vctx))
}

pub(super) fn build_step_params(
    params: &[IRTransParam],
    step: usize,
    vctx: &VerifyContext,
) -> Result<HashMap<String, SmtValue>, String> {
    params
        .iter()
        .map(|param| Ok((param.name.clone(), step_param_symbol(param, step, vctx)?)))
        .collect()
}

pub(super) fn step_param_domain_constraints(
    params: &[IRTransParam],
    step_params: &HashMap<String, SmtValue>,
    vctx: &VerifyContext,
) -> Result<Vec<Bool>, String> {
    let mut constraints = Vec::new();
    for param in params {
        let value = step_params
            .get(&param.name)
            .ok_or_else(|| format!("missing value for command parameter {}", param.name))?;
        append_enum_domains(
            vctx,
            &param.ty,
            value,
            &mut constraints,
            DomainTraversal::FiniteInputs,
            None,
        )?;
    }
    Ok(constraints)
}

// ── Transition relation ─────────────────────────────────────────────

// Generate the full transition relation at a given step.
//
// At each step, exactly one of the following happens:
// - One of the system events fires (disjunction over all events)
// - Stutter (idle — nothing changes), only if `assumption_set.stutter` is on
//
// Build fairness constraints on a lasso loop. Supports weak fairness,
// strong fairness, and per-tuple fairness for entity-typed event params.
// ── Tests ───────────────────────────────────────────────────────────

#[cfg(test)]
#[allow(clippy::cloned_ref_to_slice_refs, clippy::needless_borrow)]
mod tests;

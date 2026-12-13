use super::*;
use crate::verify::encode::unqualify_ctor_name;

/// Encode an entity action as a transition relation for a specific slot.
///
/// Returns a `Bool` formula: `guard(slot, step) AND updates(slot, step, step+1) AND frame(slot, step, step+1)`.
///
/// `params` supplies pre-built Z3 variables for action parameters (from `Apply` args/refs).
#[allow(clippy::implicit_hasher)]
pub fn encode_action(
    pool: &SlotPool,
    vctx: &VerifyContext,
    entity: &IREntity,
    action: &IRTransition,
    slot: usize,
    step: usize,
    params: &HashMap<String, SmtValue>,
) -> Bool {
    try_encode_action(pool, vctx, entity, action, slot, step, params)
        .unwrap_or_else(|msg| panic!("{msg}"))
}

#[allow(clippy::implicit_hasher)]
pub fn try_encode_action(
    pool: &SlotPool,
    vctx: &VerifyContext,
    entity: &IREntity,
    action: &IRTransition,
    slot: usize,
    step: usize,
    params: &HashMap<String, SmtValue>,
) -> Result<Bool, String> {
    action.body_kind.require_atomic_body()?;
    assert!(
        step < pool.bound,
        "step {step} out of bounds for bound {}",
        pool.bound
    );

    let empty_ept: HashMap<String, String> = HashMap::new();
    // Classify the transition's entity-typed inputs so a cross-entity reference
    // in the body (e.g. `m.y` where `m: Marker` is a `ref`) resolves to the
    // referenced entity's slot fields rather than falling back to the current
    // slot's entity. Each `ref` carries its entity type; entity-typed `params`
    // do too. Their slot values are supplied in `params` by
    // `try_build_apply_params`.
    let mut entity_param_types: HashMap<String, String> = HashMap::new();
    for reference in &action.refs {
        entity_param_types.insert(reference.name.clone(), reference.entity.clone());
    }
    for param in &action.params {
        if let IRType::Entity { name } = &param.ty {
            entity_param_types.insert(param.name.clone(), name.clone());
        }
    }
    let ctx = SlotEncodeCtx {
        pool,
        vctx,
        entity: &entity.name,
        slot,
        params: params.clone(),
        bindings: HashMap::new(),
        system_name: "",
        entity_param_types: &entity_param_types,
        store_param_types: &empty_ept,
    };

    // Entity actions are invoked by operations: domains, then requires.
    crate::verify::call_domains::record_operation_contract(
        &format!("{}::{}", entity.name, action.name),
        true,
        &action.param_domains,
        &action.preconditions,
        Vec::new(),
        |expr| try_encode_slot_expr(&ctx, expr, step)?.to_bool(),
    )?;
    let ActionEffects {
        mut conjuncts,
        values,
    } = action_effects(&ctx, entity, action, step)?;
    for (name, value) in values {
        if let Some(next) = pool.field_at(&entity.name, slot, &name, step + 1) {
            conjuncts.push(update_equality(entity, &name, &value, next)?);
        }
    }
    let updated_fields: Vec<String> = action.updates.iter().map(|u| u.field.clone()).collect();
    // Frame: fields NOT in updates stay the same
    for field in &entity.fields {
        if !updated_fields.contains(&field.name) {
            if let (Some(curr), Some(next)) = (
                pool.field_at(&entity.name, slot, &field.name, step),
                pool.field_at(&entity.name, slot, &field.name, step + 1),
            ) {
                conjuncts.push(smt::smt_eq(curr, next)?);
            }
        }
    }

    // Active flag stays true (action doesn't deactivate)
    if let (Some(SmtValue::Bool(act_curr)), Some(SmtValue::Bool(act_next))) = (
        pool.active_at(&entity.name, slot, step),
        pool.active_at(&entity.name, slot, step + 1),
    ) {
        conjuncts.push(act_curr.clone()); // must be active to act
        conjuncts.push(act_next.clone()); // stays active after
    }

    // enforce fsm transition validity. For each
    // fsm declared on this entity whose field this action mutates,
    // assert `(old == new) OR (old, new) ∈ fsm.transitions`. Identity
    // updates (`field' = field`) are exempted per — only
    // actual changes are checked. The verifier reports a counterexample
    // for any action that drives the field along an edge not in the
    // table.
    for fsm in &entity.fsm_decls {
        if !updated_fields.contains(&fsm.field) {
            continue;
        }
        let Some(old_val) = pool.field_at(&entity.name, slot, &fsm.field, step) else {
            continue;
        };
        let Some(new_val) = pool.field_at(&entity.name, slot, &fsm.field, step + 1) else {
            continue;
        };
        let mut allowed: Vec<Bool> = Vec::new();
        // Identity case — `field' = field` is always legal regardless
        // of the table.
        if let Ok(eq) = smt::smt_eq(old_val, new_val) {
            allowed.push(eq);
        }
        // Each table entry contributes one `pre == from AND post == to`
        // disjunct. Variant ids come from the shared variant assigner
        // so they agree with how `IRExpr::Ctor` is encoded elsewhere.
        for trans in &fsm.transitions {
            let from_id = vctx.variants.try_id_of(&fsm.enum_name, &trans.from)?;
            let to_id = vctx.variants.try_id_of(&fsm.enum_name, &trans.to)?;
            let from_val = smt::int_val(from_id);
            let to_val = smt::int_val(to_id);
            if let (Ok(pre_eq), Ok(post_eq)) = (
                smt::smt_eq(old_val, &from_val),
                smt::smt_eq(new_val, &to_val),
            ) {
                allowed.push(smt::bool_and(&[&pre_eq, &post_eq]));
            }
        }
        if !allowed.is_empty() {
            let refs: Vec<&Bool> = allowed.iter().collect();
            conjuncts.push(smt::bool_or(&refs));
        }
    }

    let refs: Vec<&Bool> = conjuncts.iter().collect();
    let formula = smt::bool_and(&refs);
    // Two-state postcondition: bare fields at admission (`step`), primed
    // fields at completion (`step + 1`). Checked at this completion only.
    if let Some(postcondition) = &action.postcondition {
        let holds = crate::verify::call_domains::with_guard(formula.clone(), || {
            try_encode_slot_expr(&ctx, postcondition, step)?.to_bool()
        })?;
        crate::verify::call_domains::record_postcondition(
            &formula,
            &holds,
            &format!("{}::{}", entity.name, action.name),
        );
    }
    Ok(formula)
}

/// Encode a transition with explicit read/write variable maps.
///
/// Unlike `encode_action` which reads from `step` and writes to `step+1`,
/// this function reads guards and update value expressions from `read_vars`
/// and writes updates to `write_vars`. Fields not updated are framed from
/// `read_vars` to `write_vars`.
///
/// Used for sequential Apply chaining: first Apply reads from step k and
/// writes to intermediate vars; next Apply reads from those and writes to
/// step k+1.
#[allow(clippy::implicit_hasher)]
pub fn encode_action_with_vars(
    entity: &IREntity,
    action: &IRTransition,
    _slot: usize,
    read_vars: &HashMap<String, SmtValue>,
    write_vars: &HashMap<String, SmtValue>,
    vctx: &VerifyContext,
    params: &HashMap<String, SmtValue>,
) -> Bool {
    try_encode_action_with_vars(entity, action, _slot, read_vars, write_vars, vctx, params)
        .unwrap_or_else(|msg| panic!("{msg}"))
}

#[allow(clippy::implicit_hasher)]
pub fn try_encode_action_with_vars(
    entity: &IREntity,
    action: &IRTransition,
    _slot: usize,
    read_vars: &HashMap<String, SmtValue>,
    write_vars: &HashMap<String, SmtValue>,
    vctx: &VerifyContext,
    params: &HashMap<String, SmtValue>,
) -> Result<Bool, String> {
    action.body_kind.require_atomic_body()?;
    // Symbolic relations neither check nor assume operation postconditions.
    if action.postcondition.is_some() {
        return Err(crate::messages::OPERATION_POSTCONDITION_UNCHECKED.to_owned());
    }
    crate::verify::call_domains::record_operation_contract(
        &format!("{}::{}", entity.name, action.name),
        true,
        &action.param_domains,
        &action.preconditions,
        Vec::new(),
        |expr| try_eval_expr_with_vars(expr, entity, read_vars, vctx, params)?.to_bool(),
    )?;
    // Build a context that resolves field names from read_vars
    let mut conjuncts = Vec::new();

    // Guard: evaluate against read_vars
    let guard = try_eval_expr_with_vars(&action.guard, entity, read_vars, vctx, params)?;
    let guard_bool = guard.to_bool()?;
    conjuncts.push(guard_bool.clone());

    // Updates: evaluate value from read_vars, constrain write_vars. The update
    // only runs when this apply's guard holds, so guard div/mod obligations
    // recorded inside the update values by that guard (mirroring the
    // single-apply `try_encode_action` path).
    let updated_fields: Vec<String> = action.updates.iter().map(|u| u.field.clone()).collect();
    crate::verify::property::push_harness_div_guard(guard_bool);
    let updates_result = (|| {
        for update in &action.updates {
            let eval =
                |expr: &IRExpr| try_eval_expr_with_vars(expr, entity, read_vars, vctx, params);
            let new_val = match sequence_write(entity, action, &update.value, eval)? {
                Some(value) => value,
                None => eval(&update.value)?,
            };
            if let Some(write_val) = write_vars.get(&update.field) {
                conjuncts.push(smt::smt_eq(&new_val, write_val)?);
            }
        }
        Ok::<(), String>(())
    })();
    crate::verify::property::pop_harness_div_guard();
    updates_result?;

    // Frame: fields NOT in updates copied from read to write
    for field in &entity.fields {
        if !updated_fields.contains(&field.name) {
            if let (Some(read_val), Some(write_val)) =
                (read_vars.get(&field.name), write_vars.get(&field.name))
            {
                conjuncts.push(smt::smt_eq(read_val, write_val)?);
            }
        }
    }

    // enforce fsm transition validity in the
    // chained-apply path too. Without this, an event that performs
    // multiple sequential applies on the same entity could bypass the
    // single-apply fsm constraint added in `encode_action`. Each fsm
    // declared on this entity whose field this action mutates gets a
    // `(old == new) OR ⋁ (old == from_i ∧ new == to_i)` constraint
    // built against the chained read/write vars (not the pool, since
    // intermediate state lives in fresh SMT vars). Identity updates
    // are exempt — only actual changes are checked.
    for fsm in &entity.fsm_decls {
        if !updated_fields.contains(&fsm.field) {
            continue;
        }
        let Some(old_val) = read_vars.get(&fsm.field) else {
            continue;
        };
        let Some(new_val) = write_vars.get(&fsm.field) else {
            continue;
        };
        let mut allowed: Vec<Bool> = Vec::new();
        if let Ok(eq) = smt::smt_eq(old_val, new_val) {
            allowed.push(eq);
        }
        for trans in &fsm.transitions {
            let from_id = vctx.variants.try_id_of(&fsm.enum_name, &trans.from)?;
            let to_id = vctx.variants.try_id_of(&fsm.enum_name, &trans.to)?;
            let from_val = smt::int_val(from_id);
            let to_val = smt::int_val(to_id);
            if let (Ok(pre_eq), Ok(post_eq)) = (
                smt::smt_eq(old_val, &from_val),
                smt::smt_eq(new_val, &to_val),
            ) {
                allowed.push(smt::bool_and(&[&pre_eq, &post_eq]));
            }
        }
        if !allowed.is_empty() {
            let refs: Vec<&Bool> = allowed.iter().collect();
            conjuncts.push(smt::bool_or(&refs));
        }
    }

    if conjuncts.is_empty() {
        return Ok(smt::bool_const(true));
    }
    let refs: Vec<&Bool> = conjuncts.iter().collect();
    Ok(smt::bool_and(&refs))
}

/// Evaluate an IR expression using explicit variable maps instead of `SlotPool`.
///
/// Resolves field names from `vars` (a map of `field_name` → `SmtValue`).
/// Falls back to `params` for action parameters.
#[allow(clippy::only_used_in_recursion)]
#[allow(dead_code)]
fn eval_expr_with_vars(
    expr: &IRExpr,
    entity: &IREntity,
    vars: &HashMap<String, SmtValue>,
    vctx: &VerifyContext,
    params: &HashMap<String, SmtValue>,
) -> SmtValue {
    try_eval_expr_with_vars(expr, entity, vars, vctx, params).unwrap_or_else(|msg| panic!("{msg}"))
}

#[allow(clippy::only_used_in_recursion)]
pub(super) fn try_eval_expr_with_vars(
    expr: &IRExpr,
    entity: &IREntity,
    vars: &HashMap<String, SmtValue>,
    vctx: &VerifyContext,
    params: &HashMap<String, SmtValue>,
) -> Result<SmtValue, String> {
    match expr {
        IRExpr::Lit { value, .. } => Ok(encode_slot_literal(value)),
        IRExpr::Var { name, .. } => {
            if let Some(val) = params.get(name) {
                return Ok(val.clone());
            }
            if let Some(val) = vars.get(name) {
                return Ok(val.clone());
            }
            Err(format!("variable not found in chained encoding: {name}"))
        }
        IRExpr::Field {
            expr: recv, field, ..
        } => {
            if let IRExpr::Var { name, .. } = recv.as_ref() {
                // Qualified lookup in params (cross-entity or event-level refs)
                let qualified = format!("{name}.{field}");
                if let Some(val) = params.get(&qualified) {
                    return Ok(val.clone());
                }
                // Same-entity field: only resolve from vars (intermediate state)
                if let Some(val) = vars.get(field) {
                    return Ok(val.clone());
                }
                // Check unqualified in params as last resort
                if let Some(val) = params.get(field) {
                    return Ok(val.clone());
                }
            }
            // No blind fallback — strict resolution only
            Err(format!(
                "field {field} not found in chained encoding (vars: {:?}, params: {:?})",
                vars.keys().collect::<Vec<_>>(),
                params.keys().collect::<Vec<_>>()
            ))
        }
        IRExpr::Ctor {
            enum_name, ctor, ..
        } => {
            let id = vctx
                .variants
                .try_id_of(enum_name, unqualify_ctor_name(ctor))?;
            Ok(smt::int_val(id))
        }
        IRExpr::BinOp {
            op, left, right, ..
        } => {
            let l = try_eval_expr_with_vars(left, entity, vars, vctx, params)?;
            let r = try_eval_expr_with_vars(right, entity, vars, vctx, params)?;
            // Integer `/`/`%` in a chained-apply update value is undefined when
            // the divisor is zero. The chained encoder evaluates these directly
            // (not through the shared slot encoder), so record the
            // well-definedness obligation here too, guarded by the current
            // harness path guard, or a div-by-zero in a second-or-later
            // sequential apply would be silently absorbed into solver-total
            // division.
            if matches!(op.as_str(), "OpDiv" | "OpMod") {
                if let SmtValue::Int(_) = &r {
                    crate::verify::property::record_harness_div_obligation(r.clone());
                }
            }
            if matches!(op.as_str(), "OpSeqPrefix" | "OpSeqSuffix" | "OpSeqContains") {
                return crate::verify::collections::encode_transition_sequence(op, &l, &r, left);
            }
            Ok(smt::binop(op, &l, &r)?)
        }
        IRExpr::UnOp { op, operand, .. } => {
            let v = try_eval_expr_with_vars(operand, entity, vars, vctx, params)?;
            Ok(smt::unop(op, &v)?)
        }
        IRExpr::MapUpdate {
            map, key, value, ..
        } => {
            let arr = try_eval_expr_with_vars(map, entity, vars, vctx, params)?;
            let k = try_eval_expr_with_vars(key, entity, vars, vctx, params)?;
            let v = try_eval_expr_with_vars(value, entity, vars, vctx, params)?;
            crate::verify::collections::encode_collection_update_guarded(
                &arr,
                &k,
                &v,
                crate::verify::property::expr_type(map),
                &[crate::verify::property::current_harness_div_guard()],
            )
        }
        IRExpr::Index { map, key, ty, .. } => {
            let arr = try_eval_expr_with_vars(map, entity, vars, vctx, params)?;
            let k = try_eval_expr_with_vars(key, entity, vars, vctx, params)?;
            let map_ty = crate::verify::property::expr_type(map);
            crate::verify::collections::record_slot_map_read(&arr, &k, map_ty)?;
            crate::verify::collections::encode_collection_index(&arr, &k, map_ty, ty)
        }
        _ => Err(format!(
            "unsupported expression in chained action encoding: {:?}",
            std::mem::discriminant(expr)
        )),
    }
}

/// Encode a `create` action: find an inactive slot and activate it.
///
/// Returns a `Bool` formula: `exists slot_i. !active(i, step) AND active(i, step+1) AND fields...`
///
/// Each disjunct also frames all OTHER slots of the same entity so that
/// non-selected slots cannot take arbitrary values.
#[allow(clippy::implicit_hasher)]
pub fn encode_create(
    pool: &SlotPool,
    vctx: &VerifyContext,
    entity_name: &str,
    entity_ir: Option<&IREntity>,
    create_fields: &[(String, IRExpr)],
    step: usize,
    step_params: &HashMap<String, SmtValue>,
) -> Bool {
    try_encode_create(
        pool,
        vctx,
        entity_name,
        entity_ir,
        create_fields,
        step,
        step_params,
    )
    .unwrap_or_else(|msg| panic!("{msg}"))
}

#[allow(clippy::implicit_hasher)]
pub fn try_encode_create(
    pool: &SlotPool,
    vctx: &VerifyContext,
    entity_name: &str,
    entity_ir: Option<&IREntity>,
    create_fields: &[(String, IRExpr)],
    step: usize,
    step_params: &HashMap<String, SmtValue>,
) -> Result<Bool, String> {
    assert!(
        step < pool.bound,
        "step {step} out of bounds for bound {}",
        pool.bound
    );

    let empty_ept: HashMap<String, String> = HashMap::new();
    let n_slots = pool.slots_for(entity_name);
    let mut slot_disjuncts = Vec::new();

    for slot in 0..n_slots {
        let ctx = SlotEncodeCtx {
            pool,
            vctx,
            entity: entity_name,
            slot,
            params: step_params.clone(),
            bindings: HashMap::new(),
            system_name: "",
            entity_param_types: &empty_ept,
            store_param_types: &empty_ept,
        };

        let mut conjuncts = vec![try_encode_create_at_slot(
            &ctx,
            entity_ir,
            create_fields,
            step,
        )?];

        // Frame all OTHER slots of this entity within the disjunct
        if let Some(ent) = entity_ir {
            let slot_frame = frame_entity_slots_except(pool, ent, slot, step);
            conjuncts.extend(slot_frame);
        }

        let refs: Vec<&Bool> = conjuncts.iter().collect();
        if !refs.is_empty() {
            slot_disjuncts.push(smt::bool_and(&refs));
        }
    }

    // Any slot can be chosen for creation
    let refs: Vec<&Bool> = slot_disjuncts.iter().collect();
    if refs.is_empty() {
        Ok(smt::bool_const(false)) // no slots available
    } else {
        Ok(smt::bool_or(&refs))
    }
}

/// Activate and initialize one selected slot, without framing other slots.
/// Callers supply the selection and frame the slots not selected by the event.
pub(crate) fn try_encode_create_at_slot(
    ctx: &SlotEncodeCtx<'_>,
    entity_ir: Option<&IREntity>,
    create_fields: &[(String, IRExpr)],
    step: usize,
) -> Result<Bool, String> {
    let pool = ctx.pool;
    let entity_name = ctx.entity;
    let slot = ctx.slot;
    assert!(slot < pool.slots_for(entity_name) && step < pool.bound);
    let empty_ept = HashMap::new();
    let mut conjuncts = Vec::new();

    // Slot must be inactive at current step
    if let Some(SmtValue::Bool(act_curr)) = pool.active_at(entity_name, slot, step) {
        conjuncts.push(smt::bool_not(act_curr));
    }
    // Activate at next step
    if let Some(SmtValue::Bool(act_next)) = pool.active_at(entity_name, slot, step + 1) {
        conjuncts.push(act_next.clone());
    }

    // Set field values at next step from create block
    let create_field_names: HashSet<&str> = create_fields.iter().map(|(n, _)| n.as_str()).collect();
    for (field_name, value_expr) in create_fields {
        let (val, value_constraints) = try_encode_macro_value_expr(ctx, value_expr, step)?;
        conjuncts.extend(value_constraints);
        if let Some(field_next) = pool.field_at(entity_name, slot, field_name, step + 1) {
            conjuncts.push(smt::smt_eq(&val, field_next)?);
        }
    }

    // Apply entity defaults for fields NOT specified in the create block.
    // Without this, unconstrained fields could take any value, making the
    // verification overly permissive.
    //
    // When `initial_constraint` is present (from `in {...}` or `where`),
    // assert the constraint with `$` / field name substituted for the
    // field's next-step value, instead of fixing to a single default.
    if let Some(ent) = entity_ir {
        for field in &ent.fields {
            if create_field_names.contains(field.name.as_str()) {
                continue; // already set by create block
            }
            if let Some(ref constraint_expr) = field.initial_constraint {
                // Nondeterministic: encode the constraint with $ bound to field_next.
                if let Some(field_next) = pool.field_at(entity_name, slot, &field.name, step + 1) {
                    let mut params = ctx.params.clone();
                    params.insert("$".to_owned(), field_next.clone());
                    params.insert(field.name.clone(), field_next.clone());
                    let pred_ctx = SlotEncodeCtx {
                        pool: ctx.pool,
                        vctx: ctx.vctx,
                        entity: ctx.entity,
                        slot: ctx.slot,
                        params,
                        bindings: ctx.bindings.clone(),
                        system_name: "",
                        entity_param_types: &empty_ept,
                        store_param_types: &empty_ept,
                    };
                    let val = try_encode_slot_expr(&pred_ctx, constraint_expr, step + 1)?;
                    if let SmtValue::Bool(b) = val {
                        conjuncts.push(b);
                    }
                }
            } else if let Some(ref default_expr) = field.default {
                // Deterministic: field_next == default
                let val = try_encode_field_default_expr(ctx, default_expr, &field.ty, step)?;
                if let Some(field_next) = pool.field_at(entity_name, slot, &field.name, step + 1) {
                    conjuncts.push(smt::smt_eq(&val, field_next)?);
                }
            }
        }
    }

    Ok(smt::bool_and(&conjuncts.iter().collect::<Vec<_>>()))
}

/// Build a `HashMap<String, SmtValue>` mapping action parameter names to Z3 values
/// from the positional `args` and `refs` of an `Apply` action.
///
/// `action.params[i].name` maps to `encode(args[i])`, and `action.refs[i].name` maps
/// to the slot-resolved value for the entity variable name in `refs[i]`.
#[allow(dead_code)]
fn build_apply_params(
    ctx: &SlotEncodeCtx<'_>,
    action: &IRTransition,
    args: &[IRExpr],
    refs: &[String],
    step: usize,
) -> HashMap<String, SmtValue> {
    try_build_apply_params(ctx, action, args, refs, step).unwrap_or_else(|msg| panic!("{msg}"))
}

pub(crate) fn try_build_apply_params(
    ctx: &SlotEncodeCtx<'_>,
    action: &IRTransition,
    args: &[IRExpr],
    refs: &[String],
    step: usize,
) -> Result<HashMap<String, SmtValue>, String> {
    let mut map = HashMap::new();

    // Wire positional args to action params
    for (param, arg_expr) in action.params.iter().zip(args.iter()) {
        let val = try_encode_slot_expr(ctx, arg_expr, step)?;
        map.insert(param.name.clone(), val);
    }

    wire_apply_refs(&mut map, ctx, &action.refs, refs, step);

    Ok(map)
}

/// Wire a transition's `ref` parameters into an apply's params map: bind each
/// caller ref name to the referenced entity's slot value, and carry any
/// pre-resolved qualified field bindings (`m.y`) under the callee's ref name.
///
/// Shared by the single-apply (`try_build_apply_params`) and chained-apply
/// (`legacy_chain_apply_params`) paths so a later apply in a chained bound
/// block that reads a cross-entity ref field (`m.y`) resolves it the same way
/// the first apply does — otherwise the binding is silently dropped and the
/// transition fails to encode ("field y not found in chained encoding").
pub(super) fn wire_apply_refs(
    map: &mut HashMap<String, SmtValue>,
    ctx: &SlotEncodeCtx<'_>,
    action_refs: &[IRTransRef],
    refs: &[String],
    step: usize,
) {
    for (ref_decl, ref_name) in action_refs.iter().zip(refs.iter()) {
        // refs are entity variable names — resolve from params first, then slot fields
        if let Some(val) = ctx.params.get(ref_name) {
            map.insert(ref_decl.name.clone(), val.clone());
        } else if let Some(val) = ctx.pool.field_at(ctx.entity, ctx.slot, ref_name, step) {
            map.insert(ref_decl.name.clone(), val.clone());
        }

        // Carry over any pre-resolved qualified field bindings for this ref
        // (e.g. the caller resolved `m.y` into ctx.params under the outer name
        // `m`). Re-key them under the callee's ref name so the transition body,
        // which references its own ref parameter (`m.y`), can resolve the
        // cross-entity field access without re-deriving the slot.
        let outer_prefix = format!("{ref_name}.");
        for (key, val) in ctx.params.iter() {
            if let Some(field) = key.strip_prefix(&outer_prefix) {
                map.insert(format!("{}.{field}", ref_decl.name), val.clone());
            }
        }
    }
}

pub(super) struct ActionEffects {
    pub(super) conjuncts: Vec<Bool>,
    pub(super) values: Vec<(String, SmtValue)>,
}

// Both the relational encoding and symbolic prefixes evaluate every right
// hand side against the same pre-state, before assigning any field.
pub(super) fn action_effects(
    ctx: &SlotEncodeCtx<'_>,
    entity: &IREntity,
    action: &IRTransition,
    step: usize,
) -> Result<ActionEffects, String> {
    let mut conjuncts = Vec::new();
    let mut values = Vec::new();

    // Guard: encode the requires clause for this slot at this step
    let guard = try_encode_slot_expr(ctx, &action.guard, step)?;
    let guard_bool = guard.to_bool()?;
    conjuncts.push(guard_bool.clone());

    // Updates: for each primed assignment, set the field at step+1. The update
    // only runs when the action's guard holds AND this slot is active (an
    // inactive slot cannot act — see the active-flag conjuncts below), so guard
    // div/mod obligations recorded inside the update values by both conditions.
    // Without the active flag, a div in an inactive slot's update value could be
    // falsely flagged even though that slot's update is never asserted.

    let div_guard = match ctx.pool.active_at(ctx.entity, ctx.slot, step) {
        Some(SmtValue::Bool(act_curr)) => smt::bool_and(&[&guard_bool, act_curr]),
        _ => guard_bool,
    };
    crate::verify::property::push_harness_div_guard(div_guard);
    let updates_result = (|| {
        for update in &action.updates {
            let (new_val, value_constraints) =
                match sequence_write(entity, action, &update.value, |expr| {
                    try_encode_slot_expr(ctx, expr, step)
                })? {
                    Some(value) => (value, Vec::new()),
                    None => try_encode_macro_value_expr(ctx, &update.value, step)?,
                };
            conjuncts.extend(value_constraints);
            values.push((update.field.clone(), new_val));
        }
        Ok::<(), String>(())
    })();
    crate::verify::property::pop_harness_div_guard();
    updates_result?;

    Ok(ActionEffects { conjuncts, values })
}

// Only declared actions participate in the independent prefix proof. Keep
// synthetic actions and nested expressions on the strict local check.
fn sequence_write(
    entity: &IREntity,
    action: &IRTransition,
    expr: &IRExpr,
    eval: impl Fn(&IRExpr) -> Result<SmtValue, String>,
) -> Result<Option<SmtValue>, String> {
    use crate::verify::{call_domains, collections};
    let IRExpr::MapUpdate {
        map,
        key,
        value,
        ty: IRType::Seq { element },
        ..
    } = expr
    else {
        return Ok(None);
    };
    if !entity.transitions.contains(action) {
        return Ok(None);
    }
    let sequence = eval(map)?;
    let index = eval(key)?;
    let replacement = eval(value)?;
    let valid = collections::sequence_update_domain(&sequence, &index, element)?;
    // This is a caller obligation under the active slot and action guard,
    // never an enabling condition or a constraint on successful completions.
    call_domains::record(valid, call_domains::SEQUENCE_WRITE.into());
    smt::seq_update(&sequence, &index, &replacement).map(Some)
}

// A sequence of known length is uniquely determined by its elements. An
// initializer only selects a useful split, never a premise about its length.
fn update_equality(
    entity: &IREntity,
    name: &str,
    value: &SmtValue,
    next: &SmtValue,
) -> Result<Bool, String> {
    let native = smt::smt_eq(value, next)?;
    if crate::verify::solver::active_solver_family() != crate::verify::SolverFamily::Z3 {
        return Ok(native);
    }
    let SmtValue::SeqUpdate {
        original,
        index,
        replacement,
        ..
    } = value
    else {
        return Ok(native);
    };
    let Some(IRField {
        ty: IRType::Seq { element },
        default,
        ..
    }) = entity.fields.iter().find(|f| f.name == name)
    else {
        return Ok(native);
    };
    let fallback = || -> Result<Bool, String> {
        let length = smt::smt_eq(
            &smt::seq_length(value, element)?,
            &smt::seq_length(next, element)?,
        )?;
        Ok(smt::bool_and(&[&native, &length]))
    };
    let Some(IRExpr::SeqLit { elements, .. }) = default else {
        return fallback();
    };
    if **element != IRType::Int || elements.is_empty() || elements.len() > 8 {
        return fallback();
    }
    let n = i64::try_from(elements.len()).map_err(|e| e.to_string())?;
    let size = smt::int_lit(n);
    let guard = smt::bool_and(&[
        &smt::int_eq(smt::seq_length(original, element)?.as_int()?, &size),
        &smt::int_ge(index, &smt::int_lit(0)),
        &smt::int_lt(index, &size),
    ]);
    let mut parts = vec![smt::int_eq(
        smt::seq_length(next, element)?.as_int()?,
        &size,
    )];
    for i in 0..n {
        let pos = smt::int_val(i);
        let old = smt::seq_index(original, &pos, element)?;
        let updated = smt::smt_ite(&smt::int_eq(index, pos.as_int()?), replacement, &old);
        parts.push(smt::smt_eq(
            &smt::seq_index(next, &pos, element)?,
            &updated,
        )?);
    }
    Ok(smt::bool_ite(
        &guard,
        &smt::bool_and(&parts.iter().collect::<Vec<_>>()),
        &native,
    ))
}

#[cfg(test)]
#[test]
fn short_sequence_update_matches_native_at_and_away_from_initial_length() {
    let ir = crate::verify::tests::lower_source_file(
        "buffer.ab",
        include_str!("../../../../abide/tests/fixtures/collection-state/buffer.ab"),
    );
    let entity = &ir.entities[0];
    for n in [1, 2, 3] {
        let input =
            smt::seq_literal(&IRType::Int, &(0..n).map(smt::int_val).collect::<Vec<_>>()).unwrap();
        let next = SmtValue::Dynamic(smt::dynamic_fresh(
            "next",
            &smt::seq_sort(&IRType::Int).unwrap(),
        ));
        for index in -1..=n {
            let update = smt::seq_update(&input, &smt::int_val(index), &smt::int_val(99)).unwrap();
            let native = smt::smt_eq(&update, &next).unwrap();
            let split = update_equality(entity, "xs", &update, &next).unwrap();
            let solver = smt::AbideSolver::new();
            solver.set_timeout(2000);
            solver.assert(smt::bool_xor(&native, &split));
            assert_eq!(
                solver.check(),
                smt::SatResult::Unsat,
                "length {n}, index {index}"
            );
        }
    }
}

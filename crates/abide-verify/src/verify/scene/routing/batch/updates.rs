//! Source-order action calls on stable, pre-existing parameter receivers.
use super::*;
use crate::ir::types::{IRExpr, IRTransition, IRType};

pub(super) struct Update<'a> {
    pub entity: &'a IREntity,
    pub receiver: &'a smt::Int,
    transition: &'a IRTransition,
    args: &'a [IRExpr],
    refs: &'a [String],
}

pub(super) fn resolve<'a>(
    ctx: &'a BatchCtx<'_>,
    body: &'a [IRAction],
) -> Result<Vec<Update<'a>>, String> {
    let mut updates = Vec::new();
    for action in body {
        let IRAction::Apply {
            target,
            transition,
            args,
            refs,
        } = action
        else {
            continue;
        };
        let Some(IRType::Entity { name }) = ctx
            .param_decls
            .iter()
            .find(|param| param.name == *target)
            .map(|param| &param.ty)
        else {
            return Err("scene batch update requires a declared entity parameter".to_owned());
        };
        let Some(SmtValue::Int(receiver)) = ctx.params.get(target) else {
            return Err("scene batch update receiver is missing or not a slot value".to_owned());
        };
        let entity = ctx
            .entities
            .iter()
            .find(|entity| entity.name == *name)
            .ok_or_else(|| format!("scene update entity not found: {name}"))?;
        let transition = entity
            .transitions
            .iter()
            .find(|candidate| candidate.name == *transition)
            .ok_or_else(|| format!("scene update action not found: {name}::{transition}"))?;
        updates.push(Update {
            entity,
            receiver,
            transition,
            args,
            refs,
        });
    }
    Ok(updates)
}

pub(super) fn encode(ctx: &BatchCtx<'_>, updates: &[Update<'_>]) -> Result<Vec<Bool>, String> {
    let mut formulas = Vec::new();
    for entity in ctx.entities {
        let calls = updates
            .iter()
            .filter(|update| update.entity.name == entity.name)
            .collect::<Vec<_>>();
        if calls.is_empty() {
            continue;
        }
        // Every receiver must denote an active member of this type before the event.
        for call in &calls {
            let mut choices = Vec::new();
            for slot in 0..ctx.pool.slots_for(&entity.name) {
                let selected = smt::int_eq(call.receiver, &smt::int_lit(slot as i64));
                choices.push(smt::bool_and(&[
                    &selected,
                    active(ctx, entity, slot, ctx.step)?,
                ]));
            }
            formulas.push(smt::bool_or(&choices.iter().collect::<Vec<_>>()));
        }
        for slot in 0..ctx.pool.slots_for(&entity.name) {
            formulas.extend(encode_slot(ctx, entity, slot, &calls)?);
        }
    }
    Ok(formulas)
}

fn active<'a>(
    ctx: &'a BatchCtx<'_>,
    entity: &IREntity,
    slot: usize,
    step: usize,
) -> Result<&'a Bool, String> {
    ctx.pool
        .active_at(&entity.name, slot, step)
        .ok_or_else(|| {
            format!(
                "scene update active flag missing: {} slot {slot}",
                entity.name
            )
        })?
        .as_bool()
}

fn encode_slot(
    ctx: &BatchCtx<'_>,
    entity: &IREntity,
    slot: usize,
    calls: &[&Update<'_>],
) -> Result<Vec<Bool>, String> {
    let empty = HashMap::new();
    let slot_ctx = ctx.slot_ctx(&entity.name, slot, &empty);
    let mut parts = Vec::new();
    let mut selected_calls = Vec::new();
    let mut values = HashMap::new();
    for field in &entity.fields {
        let value = ctx
            .pool
            .field_at(&entity.name, slot, &field.name, ctx.step)
            .ok_or_else(|| format!("scene update field missing: {}.{}", entity.name, field.name))?;
        values.insert(field.name.clone(), value.clone());
    }
    for call in calls {
        let selected = smt::int_eq(call.receiver, &smt::int_lit(slot as i64));
        let write = entity
            .fields
            .iter()
            .map(|field| {
                let sort = smt::dynamic_sort(&values[&field.name].to_dynamic());
                (
                    field.name.clone(),
                    smt::dynamic_to_typed_value(
                        smt::dynamic_fresh("scene_update_field", &sort),
                        &field.ty,
                    ),
                )
            })
            .collect::<HashMap<_, _>>();
        crate::verify::property::push_harness_div_guard(smt::bool_and(&[
            &selected,
            active(ctx, entity, slot, ctx.step)?,
        ]));
        let update = (|| {
            // Admitted arguments are scalar expressions over command parameters.
            // The entity action itself reads the preceding action's field values.
            let params = harness::try_build_apply_params(
                &slot_ctx,
                call.transition,
                call.args,
                call.refs,
                ctx.step,
            )?;
            if calls.len() == 1 {
                harness::try_encode_action(
                    ctx.pool,
                    ctx.vctx,
                    entity,
                    call.transition,
                    slot,
                    ctx.step,
                    &params,
                )
            } else {
                harness::try_encode_action_with_vars(
                    entity,
                    call.transition,
                    slot,
                    &values,
                    &write,
                    ctx.vctx,
                    &params,
                )
            }
        })();
        crate::verify::property::pop_harness_div_guard();
        parts.push(smt::bool_implies(&selected, &update?));
        if calls.len() > 1 {
            for field in &entity.fields {
                let value = smt::smt_ite(&selected, &write[&field.name], &values[&field.name]);
                values.insert(field.name.clone(), value);
            }
        }
        selected_calls.push(selected);
    }
    let selected = smt::bool_or(&selected_calls.iter().collect::<Vec<_>>());
    parts.push(smt::bool_implies(
        &selected,
        active(ctx, entity, slot, ctx.step + 1)?,
    ));
    if calls.len() > 1 {
        for field in &entity.fields {
            let next = ctx
                .pool
                .field_at(&entity.name, slot, &field.name, ctx.step + 1)
                .ok_or_else(|| {
                    format!(
                        "scene update post-state field missing: {}.{}",
                        entity.name, field.name
                    )
                })?;
            parts.push(smt::bool_implies(
                &selected,
                &smt::smt_eq(&values[&field.name], next)?,
            ));
        }
    }
    // Unselected slots (including create targets) are left to the joint batch frame.
    Ok(parts)
}

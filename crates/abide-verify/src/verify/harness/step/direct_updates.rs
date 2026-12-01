use super::*;

/// Normalize a selected entity's direct update block through the same encoder
/// as an entity action, preserving frames, active slots and FSM constraints.
pub(super) fn encode_bound_updates(
    ctx: &SlotEncodeCtx<'_>,
    entity: &IREntity,
    var: &str,
    ops: &[IRAction],
    step: usize,
) -> Result<Option<Bool>, String> {
    let assignment = |op: &IRAction| {
        matches!(op,
        IRAction::ExprStmt { expr: IRExpr::BinOp { op, left, .. } }
        if op == "OpEq" && matches!(left.as_ref(), IRExpr::Prime { .. }))
    };
    if !ops.iter().any(assignment) {
        return Ok(None);
    }
    if ops
        .iter()
        .any(|op| !matches!(op, IRAction::ExprStmt { .. }))
    {
        return encode_mixed_updates(ctx, entity, var, ops, step).map(Some);
    }
    let mut updates = Vec::new();
    let mut guard = IRExpr::Lit {
        ty: IRType::Bool,
        value: LitVal::Bool { value: true },
        span: None,
    };
    for op in ops {
        let IRAction::ExprStmt { expr } = op else {
            return Err("direct entity updates mixed with action calls or nested blocks are not supported; use an entity action for the update block".to_owned());
        };
        if assignment(op) {
            let IRExpr::BinOp { left, right, .. } = expr else {
                unreachable!()
            };
            let IRExpr::Prime { expr: target, .. } = left.as_ref() else {
                unreachable!()
            };
            let IRExpr::Field {
                expr: receiver,
                field,
                ..
            } = target.as_ref()
            else {
                return Err("direct entity update requires a selected entity field".to_owned());
            };
            if !matches!(receiver.as_ref(), IRExpr::Var { name, .. } if name == var)
                || !entity.fields.iter().any(|f| f.name == *field)
            {
                return Err("direct update target must belong to the selected entity".to_owned());
            }
            updates.push(crate::ir::types::IRUpdate {
                field: field.clone(),
                value: right.as_ref().clone(),
            });
        } else {
            guard = IRExpr::BinOp {
                ty: IRType::Bool,
                op: "OpAnd".to_owned(),
                left: Box::new(guard),
                right: Box::new(expr.clone()),
                span: None,
            };
        }
    }
    let action = IRTransition {
        process_body: None,
        body_kind: abide_core::operation::OperationBodyKind::Atomic,
        preconditions: Vec::new(),
        param_domains: Vec::new(),
        name: "<direct-update>".to_owned(),
        refs: vec![],
        params: vec![],
        guard,
        updates,
        postcondition: None,
    };
    // Field snapshots from an outer binder with the same name must not shadow
    // the selected slot. Its RHS fields are evaluated in the pre-state.
    let prefix = format!("{var}.");
    let params = ctx
        .params
        .iter()
        .filter(|(name, _)| !name.starts_with(&prefix))
        .map(|(name, value)| (name.clone(), value.clone()))
        .collect();
    try_encode_action(ctx.pool, ctx.vctx, entity, &action, ctx.slot, step, &params).map(Some)
}

/// Adjacent assignment constraints form one atomic update. Calls separate those
/// groups, just as consecutive entity actions use intermediate state. The
/// intermediate pool lets the ordinary action encoder enforce the same guards,
/// frames, arithmetic definedness and FSM edges at every stage.
fn encode_mixed_updates(
    ctx: &SlotEncodeCtx<'_>,
    entity: &IREntity,
    var: &str,
    mut ops: &[IRAction],
    step: usize,
) -> Result<Bool, String> {
    if ops.iter().any(|op| {
        !matches!(op, IRAction::ExprStmt { .. })
            && !matches!(op, IRAction::Apply { target, .. } if target == var)
    }) {
        return Err("direct entity updates mixed with nested blocks or calls to other receivers are not supported".to_owned());
    }
    let mut pool = ctx.pool.clone();
    let prefix = format!("{var}.");
    let params: HashMap<_, _> = ctx
        .params
        .iter()
        .filter(|(name, _)| !name.starts_with(&prefix))
        .map(|(name, value)| (name.clone(), value.clone()))
        .collect();
    let mut parts = Vec::new();
    while !ops.is_empty() {
        let count = if matches!(&ops[0], IRAction::ExprStmt { .. }) {
            ops.iter()
                .take_while(|op| matches!(op, IRAction::ExprStmt { .. }))
                .count()
        } else {
            1
        };
        for field in &entity.fields {
            let key = (entity.name.clone(), ctx.slot, field.name.clone());
            let values = pool
                .field_vars
                .get_mut(&key)
                .ok_or_else(|| format!("missing selected field {}", field.name))?;
            values[step + 1] = if count == ops.len() {
                ctx.pool
                    .field_at(&entity.name, ctx.slot, &field.name, step + 1)
                    .ok_or_else(|| format!("missing next selected field {}", field.name))?
                    .clone()
            } else {
                walkers::dynamic_to_smt_value(smt::dynamic_fresh(
                    "direct_stage",
                    &smt::dynamic_sort(&values[step].to_dynamic()),
                ))
            };
        }
        let mut bindings = ctx.bindings.clone();
        bindings.insert(var.to_owned(), (entity.name.clone(), ctx.slot));
        let mut stage_params = params.clone();
        // A second name can denote this very slot. Carry identity bindings,
        // not snapshots, across stages; the innermost binder wins on shadowing.
        for (name, (bound_entity, bound_slot)) in &bindings {
            for ((field_entity, field_slot, field), values) in &pool.field_vars {
                if field_entity == bound_entity && field_slot == bound_slot {
                    stage_params.insert(format!("{name}.{field}"), values[step].clone());
                }
            }
        }
        let stage = SlotEncodeCtx {
            pool: &pool,
            vctx: ctx.vctx,
            entity: ctx.entity,
            slot: ctx.slot,
            params: stage_params,
            bindings,
            system_name: ctx.system_name,
            entity_param_types: ctx.entity_param_types,
            store_param_types: ctx.store_param_types,
        };
        match &ops[0] {
            IRAction::Apply {
                transition,
                args,
                refs,
                ..
            } => {
                let action = entity
                    .transitions
                    .iter()
                    .find(|action| action.name == *transition)
                    .ok_or_else(|| format!("unknown selected entity action {transition}"))?;
                let arguments = try_build_apply_params(&stage, action, args, refs, step)?;
                parts.push(try_encode_action(
                    &pool, ctx.vctx, entity, action, ctx.slot, step, &arguments,
                )?);
            }
            _ => {
                let formula = encode_bound_updates(&stage, entity, var, &ops[..count], step)?
                    .ok_or_else(|| {
                        "mixed update group must contain a primed assignment".to_owned()
                    })?;
                parts.push(formula);
            }
        }
        for field in &entity.fields {
            let values = pool
                .field_vars
                .get_mut(&(entity.name.clone(), ctx.slot, field.name.clone()))
                .ok_or_else(|| format!("missing selected field {}", field.name))?;
            values[step] = values[step + 1].clone();
        }
        ops = &ops[count..];
    }
    Ok(smt::bool_and(&parts.iter().collect::<Vec<_>>()))
}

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

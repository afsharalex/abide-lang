//! One coherent pre-state witness for a create-only selection body.
use super::CommandExprCtx;
use crate::ir::types::{IRAction, IRExpr};
use crate::verify::{property, smt};
use smt::{Bool, SmtValue};
use std::collections::HashMap;

pub(super) fn prepare(
    var: &str,
    entity: &str,
    filter: &IRExpr,
    body: &mut [IRAction],
    ctx: &CommandExprCtx<'_>,
    params: &mut HashMap<String, SmtValue>,
) -> Result<Bool, String> {
    let selector = smt::dynamic_as_int(&smt::dynamic_fresh("scene_choose_slot", &smt::sort_int()))
        .ok_or_else(|| "scene choose selector is not an integer".to_owned())?;
    let mut candidates = Vec::new();
    let mut matches = Vec::new();
    let mut constraints = Vec::new();
    for slot in 0..ctx.pool.slots_for(entity) {
        let selected = smt::int_eq(&selector, &smt::int_lit(slot as i64));
        let property = ctx.property.with_binding(var, entity, slot);
        let filter = property::encode_prop_expr_with_ctx(
            ctx.pool, ctx.vctx, ctx.defs, &property, filter, ctx.step,
        )?;
        let active = ctx
            .pool
            .active_at(entity, slot, ctx.step)
            .ok_or_else(|| format!("scene choose activity missing: {entity}[{slot}]"))?;
        let SmtValue::Bool(active) = active else {
            return Err("scene choose activity is not Boolean".to_owned());
        };
        matches.push(smt::bool_and(&[&selected, active, &filter]));
        candidates.push((selected, property));
    }
    for action in body {
        let IRAction::Create { fields, .. } = action else {
            return Err("scene choose requires a create-only body".to_owned());
        };
        for field in fields {
            field.value = super::map_initializer_reads(&field.value, &mut |expr, ty| {
                let mut merged = None;
                for (selected, property) in &candidates {
                    let (value, witnesses) = property::encode_prop_value_with_ctx(
                        ctx.pool, ctx.vctx, ctx.defs, property, expr, ctx.step,
                    )?;
                    for witness in witnesses {
                        constraints.push(smt::bool_implies(selected, &witness));
                    }
                    merged = Some(match merged {
                        Some(previous) => smt::smt_ite(selected, &value, &previous),
                        None => value,
                    });
                }
                // An empty pool makes the selection guard false. A typed dead
                // value still lets the ordinary body encoder handle optional skips.
                let value = if let Some(value) = merged {
                    value
                } else {
                    // SlotPool still represents standalone entity enum fields
                    // with integer variant IDs. Preserve that pooled sort for
                    // this unreachable placeholder; pure record payloads use ADTs.
                    let sort = if matches!(ty, crate::ir::types::IRType::Enum { .. }) {
                        smt::sort_int()
                    } else {
                        smt::ir_type_to_sort(ty)?
                    };
                    smt::dynamic_to_typed_value(
                        smt::dynamic_fresh("scene_empty_selection", &sort),
                        ty,
                    )
                };
                Ok(super::bind_value(value, ty.clone(), expr, params))
            })?;
        }
    }
    constraints.push(smt::bool_or(&matches.iter().collect::<Vec<_>>()));
    Ok(smt::bool_and(&constraints.iter().collect::<Vec<_>>()))
}

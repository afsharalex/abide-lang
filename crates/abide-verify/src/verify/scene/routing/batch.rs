//! Atomic create-only scene bodies with one distinct slot per create.
use crate::ir::types::{IRAction, IREntity};
use crate::verify::{context::VerifyContext, harness, smt};
use smt::{Bool, SmtValue};
use std::collections::HashMap;
use std::ops::Range;

pub(super) struct BatchCtx<'a> {
    pub pool: &'a harness::SlotPool,
    pub vctx: &'a VerifyContext,
    pub entities: &'a [IREntity],
    pub params: &'a HashMap<String, SmtValue>,
    pub step: usize,
}

pub(super) fn encode(
    ctx: &BatchCtx<'_>,
    body: &[IRAction],
    targets: &[(String, Range<usize>)],
) -> Result<Bool, String> {
    if body.len() != targets.len() {
        return Err("scene create target count mismatch".to_owned());
    }
    let mut formulas = Vec::new();
    let mut selectors = Vec::new();
    let empty = HashMap::new();
    for (action, (entity, range)) in body.iter().zip(targets) {
        let IRAction::Create {
            entity: created,
            fields,
            ..
        } = action
        else {
            return Err("create-only body required".to_owned());
        };
        if created != entity || range.end > ctx.pool.slots_for(entity) {
            return Err("scene create target is outside its entity pool".to_owned());
        }
        let entity_ir = ctx
            .entities
            .iter()
            .find(|item| item.name == *entity)
            .ok_or_else(|| format!("scene create entity not found: {entity}"))?;
        let selector =
            smt::dynamic_as_int(&smt::dynamic_fresh("scene_create_slot", &smt::sort_int()))
                .ok_or_else(|| "scene create selector is not an integer".to_owned())?;
        for ((previous_entity, _), previous) in targets.iter().zip(&selectors) {
            if previous_entity == entity {
                formulas.push(smt::bool_not(&smt::int_eq(&selector, previous)));
            }
        }
        let fields = fields
            .iter()
            .map(|field| (field.name.clone(), field.value.clone()))
            .collect::<Vec<_>>();
        let mut choices = Vec::new();
        for slot in range.clone() {
            let selected = smt::int_eq(&selector, &smt::int_lit(slot as i64));
            let slot_ctx = harness::SlotEncodeCtx {
                pool: ctx.pool,
                vctx: ctx.vctx,
                entity,
                slot,
                params: ctx.params.clone(),
                bindings: HashMap::new(),
                system_name: "",
                entity_param_types: &empty,
                store_param_types: &empty,
            };
            crate::verify::property::push_harness_div_guard(selected.clone());
            let activation =
                harness::try_encode_create_at_slot(&slot_ctx, Some(entity_ir), &fields, ctx.step);
            crate::verify::property::pop_harness_div_guard();
            choices.push(smt::bool_and(&[&selected, &activation?]));
        }
        formulas.push(smt::bool_or(&choices.iter().collect::<Vec<_>>()));
        selectors.push(selector);
    }
    let entities = targets
        .iter()
        .map(|(entity, _)| entity)
        .collect::<std::collections::HashSet<_>>();
    for entity in entities {
        for slot in 0..ctx.pool.slots_for(entity) {
            let selected = targets
                .iter()
                .zip(&selectors)
                .filter(|((name, _), _)| name == entity)
                .map(|(_, selector)| smt::int_eq(selector, &smt::int_lit(slot as i64)))
                .collect::<Vec<_>>();
            let frame = harness::frame_specific_slots(
                ctx.pool,
                ctx.entities,
                &std::collections::HashSet::from([(entity.clone(), slot)]),
                ctx.step,
            );
            formulas.push(smt::bool_implies(
                &smt::bool_not(&smt::bool_or(&selected.iter().collect::<Vec<_>>())),
                &smt::bool_and(&frame.iter().collect::<Vec<_>>()),
            ));
        }
    }
    Ok(smt::bool_and(&formulas.iter().collect::<Vec<_>>()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use smt::{AbideSolver, SatResult};

    fn check_creates(capacity: usize, second: i64) -> SatResult {
        let ir = crate::verify::tests::lower_source_file(
            "batch.ab",
            &format!(
                r"
module T
entity Item {{ value: int = 0 }}
system Items(target: Store<Item>) {{
 command add() {{ create Item in target {{ value = 7 }} create Item in target {{ value = {second} }} }}
}}
"
            ),
        );
        let pool = harness::create_slot_pool_with_systems(
            &ir.entities,
            &HashMap::from([("Item".to_owned(), capacity)]),
            1,
            &ir.systems,
        );
        let vctx = VerifyContext::from_ir(&ir);
        let params = HashMap::new();
        let solver = AbideSolver::new();
        for slot in 0..capacity {
            let Some(SmtValue::Bool(active)) = pool.active_at("Item", slot, 0) else {
                panic!("active flag")
            };
            solver.assert(smt::bool_not(active));
        }
        solver.assert(
            encode(
                &BatchCtx {
                    pool: &pool,
                    vctx: &vctx,
                    entities: &ir.entities,
                    params: &params,
                    step: 0,
                },
                &ir.systems[0].actions[0].body,
                &[
                    ("Item".to_owned(), 0..capacity),
                    ("Item".to_owned(), 0..capacity),
                ],
            )
            .unwrap(),
        );
        solver.check()
    }

    #[test]
    fn scene_batch_creates_can_initialize_two_different_members() {
        assert_eq!(check_creates(2, 9), SatResult::Sat);
    }

    #[test]
    fn scene_batch_creates_cannot_reuse_one_slot_even_with_identical_fields() {
        assert_eq!(check_creates(1, 7), SatResult::Unsat);
    }
}

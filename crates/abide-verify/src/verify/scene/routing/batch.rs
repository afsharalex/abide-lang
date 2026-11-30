//! Atomic scene creates and parameter updates with a joint slot frame.
use crate::ir::types::{IRAction, IREntity, IRTransParam};

mod updates;
use crate::verify::{context::VerifyContext, harness, smt};
use smt::{Bool, SmtValue};
use std::collections::{HashMap, HashSet};
use std::ops::Range;

pub(super) struct BatchCtx<'a> {
    pub pool: &'a harness::SlotPool,
    pub vctx: &'a VerifyContext,
    pub entities: &'a [IREntity],
    pub params: &'a HashMap<String, SmtValue>,
    pub param_decls: &'a [IRTransParam],
    pub step: usize,
}

impl BatchCtx<'_> {
    fn slot_ctx<'a>(
        &'a self,
        entity: &'a str,
        slot: usize,
        empty: &'a HashMap<String, String>,
    ) -> harness::SlotEncodeCtx<'a> {
        harness::SlotEncodeCtx {
            pool: self.pool,
            vctx: self.vctx,
            entity,
            slot,
            params: self.params.clone(),
            bindings: HashMap::new(),
            system_name: "",
            // The routing support check admits scalar Apply arguments and no refs.
            entity_param_types: empty,
            store_param_types: empty,
        }
    }
}

pub(super) struct BatchEncoding {
    pub formula: Bool,
    pub touched: HashSet<(String, usize)>,
}

pub(super) fn encode(
    ctx: &BatchCtx<'_>,
    body: &[IRAction],
    targets: &[(String, Range<usize>)],
) -> Result<BatchEncoding, String> {
    let creates = body
        .iter()
        .filter(|action| matches!(action, IRAction::Create { .. }))
        .collect::<Vec<_>>();
    if creates.len() != targets.len() {
        return Err("scene create target count mismatch".to_owned());
    }
    if body
        .iter()
        .any(|action| !matches!(action, IRAction::Create { .. } | IRAction::Apply { .. }))
    {
        return Err("scene batch requires creates and parameter updates".to_owned());
    }
    let mut formulas = Vec::new();
    let mut selectors: Vec<(String, smt::Int)> = Vec::new();
    let empty = HashMap::new();
    for (action, (entity, range)) in creates.into_iter().zip(targets) {
        let IRAction::Create {
            entity: created,
            fields,
            ..
        } = action
        else {
            unreachable!("create projection")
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
        for (previous_entity, previous) in &selectors {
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
            let slot_ctx = ctx.slot_ctx(entity, slot, &empty);
            crate::verify::property::push_harness_div_guard(selected.clone());
            let activation =
                harness::try_encode_create_at_slot(&slot_ctx, Some(entity_ir), &fields, ctx.step);
            crate::verify::property::pop_harness_div_guard();
            choices.push(smt::bool_and(&[&selected, &activation?]));
        }
        formulas.push(smt::bool_or(&choices.iter().collect::<Vec<_>>()));
        selectors.push((entity.clone(), selector));
    }
    // Creates require inactive pre-state slots; actions require active ones.
    // Their selectors therefore cannot overlap, regardless of source order.
    let updates = updates::resolve(ctx, body)?;
    for update in &updates {
        selectors.push((update.entity.name.clone(), update.receiver.clone()));
    }
    formulas.extend(updates::encode(ctx, &updates)?);
    let entities = selectors
        .iter()
        .map(|(entity, _)| entity)
        .collect::<HashSet<_>>();
    let mut touched = HashSet::new();
    for entity in entities {
        for slot in 0..ctx.pool.slots_for(entity) {
            let selected = selectors
                .iter()
                .filter(|(name, _)| name == entity)
                .map(|(_, selector)| smt::int_eq(selector, &smt::int_lit(slot as i64)))
                .collect::<Vec<_>>();
            let framed_slot = HashSet::from([(entity.clone(), slot)]);
            let frame =
                harness::frame_specific_slots(ctx.pool, ctx.entities, &framed_slot, ctx.step);
            formulas.push(smt::bool_implies(
                &smt::bool_not(&smt::bool_or(&selected.iter().collect::<Vec<_>>())),
                &smt::bool_and(&frame.iter().collect::<Vec<_>>()),
            ));
            touched.extend(framed_slot);
        }
    }
    Ok(BatchEncoding {
        formula: smt::bool_and(&formulas.iter().collect::<Vec<_>>()),
        touched,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use smt::{AbideSolver, SatResult};

    #[test]
    fn scene_batch_repeated_updates_sequence_aliases_and_frame_other_slots() {
        let ir = crate::verify::tests::lower_source_file(
            "repeated_batch.ab",
            r"
module T;
entity Item { value: int = 0; action add(n: int) = { value' = (value + n); } }
system Items(target: Store<Item>) {
 command add(a: Item, b: Item) = { a.add(1); create Item in target { value = 7; } b.add(2); }
}
",
        );
        let pool = harness::create_slot_pool_with_systems(
            &ir.entities,
            &HashMap::from([("Item".to_owned(), 4)]),
            1,
            &ir.systems,
        )
        .expect("valid test encoding");
        let vctx = VerifyContext::from_ir(&ir);
        for (receiver, after, expected) in [
            (0, [3, 0, 7, 13], SatResult::Sat),
            (1, [1, 2, 7, 13], SatResult::Sat),
            (0, [1, 0, 7, 13], SatResult::Unsat),
            (0, [3, 1, 7, 13], SatResult::Unsat),
            (0, [3, 0, 7, 14], SatResult::Unsat),
            (2, [1, 0, 7, 13], SatResult::Unsat),
            (-1, [1, 0, 7, 13], SatResult::Unsat),
            (4, [1, 0, 7, 13], SatResult::Unsat),
        ] {
            let params = HashMap::from([
                ("a".to_owned(), smt::int_val(0)),
                ("b".to_owned(), smt::int_val(receiver)),
            ]);
            let solver = AbideSolver::new();
            let encoded = encode(
                &BatchCtx {
                    pool: &pool,
                    vctx: &vctx,
                    entities: &ir.entities,
                    params: &params,
                    param_decls: &ir.systems[0].actions[0].params,
                    step: 0,
                },
                &ir.systems[0].actions[0].body,
                &[("Item".to_owned(), 2..4)],
            )
            .unwrap();
            assert_eq!(encoded.touched.len(), 4);
            solver.assert(encoded.formula);
            for slot in 0..4 {
                for (step, active, value) in [
                    (0, slot < 2, [0, 0, 11, 13][slot]),
                    (1, slot < 3, after[slot]),
                ] {
                    let flag = pool
                        .active_at("Item", slot, step)
                        .unwrap()
                        .as_bool()
                        .unwrap();
                    solver.assert(if active {
                        flag.clone()
                    } else {
                        smt::bool_not(flag)
                    });
                    solver.assert(
                        smt::smt_eq(
                            pool.field_at("Item", slot, "value", step).unwrap(),
                            &smt::int_val(value),
                        )
                        .unwrap(),
                    );
                }
            }
            assert_eq!(
                solver.check(),
                expected,
                "receiver {receiver}, post-state {after:?}"
            );
        }
    }

    fn check_creates(capacity: usize, second: i64) -> SatResult {
        let ir = crate::verify::tests::lower_source_file(
            "batch.ab",
            &format!(
                r"
module T;
entity Item {{ value: int = 0; }}
system Items(target: Store<Item>) {{
 command add() = {{ create Item in target {{ value = 7; }} create Item in target {{ value = {second}; }} }}
}}
"
            ),
        );
        let pool = harness::create_slot_pool_with_systems(
            &ir.entities,
            &HashMap::from([("Item".to_owned(), capacity)]),
            1,
            &ir.systems,
        )
        .expect("valid test encoding");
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
                    param_decls: &[],
                    step: 0,
                },
                &ir.systems[0].actions[0].body,
                &[
                    ("Item".to_owned(), 0..capacity),
                    ("Item".to_owned(), 0..capacity),
                ],
            )
            .unwrap()
            .formula,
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

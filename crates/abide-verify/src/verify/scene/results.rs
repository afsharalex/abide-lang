//! Candidate bindings for the exact member activated by a scene event.
use super::*;

pub(super) struct ResultDomain {
    pub event_index: usize,
    pub entity: String,
    pub slots: std::ops::Range<usize>,
}

pub(super) fn referenced(scene: &IRScene, name: &str) -> bool {
    let mut refs = referenced_scene_event_vars(scene);
    for expr in scene
        .assertions
        .iter()
        .chain(&scene.given_constraints)
        .chain(scene.givens.iter().map(|given| &given.constraint))
    {
        collect_var_refs_in_expr(expr, &mut refs);
    }
    refs.contains(name)
}

// A single result denotes one mandatory activation, never an arbitrary member
// of an optional or repeated event's output. Initial-state references cannot
// name a member that has not been activated yet.
pub(super) fn supported_reference(scene: &IRScene, event: &IRSceneEvent) -> bool {
    use crate::ir::types::Cardinality;
    if !matches!(&event.cardinality, Cardinality::Named(name) if name == "one")
        && !matches!(event.cardinality, Cardinality::Exact { exactly: 1 })
    {
        return false;
    }
    let names = scene
        .events
        .iter()
        .map(|event| event.var.clone())
        .collect::<Vec<_>>();
    let indices = scene_var_to_idx(&names);
    let mut xor = HashSet::new();
    for expr in &scene.ordering {
        collect_xor_event_indices(expr, &indices, &mut xor);
    }
    let mut initial_refs = HashSet::new();
    for expr in scene
        .given_constraints
        .iter()
        .chain(scene.givens.iter().map(|given| &given.constraint))
    {
        collect_var_refs_in_expr(expr, &mut initial_refs);
    }
    !xor.contains(&indices[event.var.as_str()])
        && !initial_refs.contains(&event.var)
        && !scene.givens.iter().any(|given| given.var == event.var)
        && !scene
            .activations
            .iter()
            .any(|activation| activation.instances.contains(&event.var))
        && names.iter().filter(|name| **name == event.var).count() == 1
}

pub(super) fn result_domains(scene: &IRScene, systems: &[IRSystem]) -> Vec<ResultDomain> {
    scene
        .events
        .iter()
        .enumerate()
        .filter_map(|(event_index, event)| {
            if !referenced(scene, &event.var) {
                return None;
            }
            let system = systems.iter().find(|system| system.name == event.system)?;
            let mut actions = system
                .actions
                .iter()
                .filter(|action| action.name == event.event);
            let action = actions.next()?;
            if actions.next().is_some() {
                return None;
            }
            let (entity, slots) = routing::create_target(scene, event, system, action)?;
            Some(ResultDomain {
                event_index,
                entity,
                slots,
            })
        })
        .collect()
}

fn newly_active(
    pool: &harness::SlotPool,
    entity: &str,
    slot: usize,
    step: usize,
) -> Result<Bool, String> {
    match (
        pool.active_at(entity, slot, step),
        pool.active_at(entity, slot, step + 1),
    ) {
        (Some(SmtValue::Bool(before)), Some(SmtValue::Bool(after))) => {
            Ok(smt::bool_and(&[&smt::bool_not(before), after]))
        }
        _ => Err("scene result slot is outside its pool".to_owned()),
    }
}

pub(super) fn assert_activation(
    ctx: &SceneTransitionCtx<'_>,
    plan: &SceneFiringPlan<'_>,
    domains: &[ResultDomain],
) -> SceneCheckResult<()> {
    for domain in domains {
        let event = &ctx.scene.events[domain.event_index];
        let (_, slot) = &ctx.given_bindings[&event.var];
        let instances = &plan.event_instance_ranges[domain.event_index];
        let instance = &plan.instances[instances.start];
        for consumer in &plan.instances {
            let mut refs = HashSet::new();
            for arg in &ctx.scene.events[consumer.event_idx].args {
                collect_var_refs_in_expr(arg, &mut refs);
            }
            if refs.contains(&event.var) {
                ctx.solver
                    .assert(result_precedes_consumer(&instance.step_var, consumer));
            }
        }
        for step in 0..ctx.bound {
            let activation = newly_active(ctx.pool, &domain.entity, *slot, step)
                .map_err(|msg| scene_encoding_error(ctx.scene, msg, None))?;
            ctx.solver.assert(smt::bool_implies(
                &smt::int_eq(&instance.step_var, &smt::int_lit(step as i64)),
                &activation,
            ));
        }
    }
    Ok(())
}

fn result_precedes_consumer(producer: &Int, consumer: &FiringInst) -> Bool {
    let precedes = smt::int_lt(producer, &consumer.step_var);
    match &consumer.fires_var {
        Some(fires) => smt::bool_implies(fires, &precedes),
        None => precedes,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scene_result_domains_include_assertion_references_and_target_offsets() {
        let ir = crate::verify::tests::lower_source_file(
            "result.ab",
            r"
module T;
entity Item { identity id; present: bool = true; }
system Items(target: Store<Item>) { command add() = { create Item in target {} } }
scene selected {
 given { store left: Item[1]; store right: Item[0..2]; let sys = Items { target: right }; }
 when { let made = sys.add(); }
 then { assert made.present == true; }
}
",
        );
        let domains = result_domains(&ir.scenes[0], &ir.systems);
        assert_eq!(domains.len(), 1, "then assertions need result bindings too");
        assert_eq!(domains[0].event_index, 0);
        assert_eq!(domains[0].entity, "Item");
        assert_eq!(domains[0].slots, 1..3);
    }

    #[test]
    fn scene_result_must_be_newly_active_not_an_existing_member() {
        let ir = crate::verify::tests::lower_source_file(
            "activation.ab",
            "module T; entity Item { present: bool = true; }",
        );
        let pool = create_slot_pool_with_systems(
            &ir.entities,
            &HashMap::from([("Item".to_owned(), 1)]),
            1,
            &[],
        )
        .expect("valid test encoding");
        for initially_active in [true, false] {
            let solver = AbideSolver::new();
            let Some(SmtValue::Bool(before)) = pool.active_at("Item", 0, 0) else {
                panic!("active flag")
            };
            solver.assert(if initially_active {
                before.clone()
            } else {
                smt::bool_not(before)
            });
            solver.assert(newly_active(&pool, "Item", 0, 0).unwrap());
            assert_eq!(
                solver.check(),
                if initially_active {
                    SatResult::Unsat
                } else {
                    SatResult::Sat
                }
            );
        }
        assert!(newly_active(&pool, "Item", 1, 0).is_err());
    }
    #[test]
    fn scene_result_dependency_requires_strict_order_only_when_consumed() {
        for (producer, consumer, fires, expected) in [
            (1, 0, true, SatResult::Unsat),
            (0, 0, true, SatResult::Unsat),
            (0, 1, true, SatResult::Sat),
            (1, 0, false, SatResult::Sat),
        ] {
            let solver = AbideSolver::new();
            let consumer = FiringInst {
                event_idx: 1,
                inst_idx: 0,
                step_var: smt::int_lit(consumer),
                fires_var: Some(smt::bool_const(fires)),
            };
            solver.assert(result_precedes_consumer(&smt::int_lit(producer), &consumer));
            assert_eq!(solver.check(), expected);
        }
    }
}

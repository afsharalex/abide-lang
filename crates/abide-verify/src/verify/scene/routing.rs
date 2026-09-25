//! Scene activation support checks shared by backend entry points.
use super::{IRProgram, IRScene, VerificationResult};

/// Multi-store activation currently supports direct explicit creates with
/// known instance wiring. Other shapes retain an unsupported diagnostic.
/// Inspect potentially firing events only; this is a structural support check,
/// not a claim that any particular branch or guard is reachable.
pub(in crate::verify) fn unsupported_activation_routing(
    ir: &IRProgram,
    scene: &IRScene,
) -> Option<VerificationResult> {
    use crate::ir::types::Cardinality;
    for event in &scene.events {
        if matches!(&event.cardinality, Cardinality::Named(name) if name == "no")
            || matches!(event.cardinality, Cardinality::Exact { exactly: 0 })
        {
            continue;
        }
        let Some(system) = ir.systems.iter().find(|system| system.name == event.system) else {
            // Existing event validation reports missing systems and commands.
            continue;
        };
        for step in system
            .actions
            .iter()
            .filter(|step| step.name == event.event)
        {
            for entity in super::scan_event_creates(&step.body, &ir.systems) {
                let stores = scene
                    .stores
                    .iter()
                    .filter(|store| store.entity_type == entity)
                    .map(|store| store.name.as_str())
                    .collect::<Vec<_>>();
                if stores.len() > 1 && direct_create_target(scene, event, system, step).is_none() {
                    return Some(VerificationResult::SceneUnknown {
                        name: scene.name.clone(),
                        reason: format!("unsupported scene activation routing: `{}::{}` may create `{entity}`, which has multiple stores ({}); target-store activation is not yet supported for this scene",
                            event.system, event.event, stores.join(", ")),
                        span: scene.span,
                        file: scene.file.clone(),
                    });
                }
            }
        }
    }
    None
}

/// Resolve only a direct explicit create with unambiguous instance wiring.
/// Compound creation and references to the created result need separate support.
fn direct_create_target(
    scene: &IRScene,
    event: &super::IRSceneEvent,
    system: &super::IRSystem,
    action: &super::IRSystemAction,
) -> Option<(String, std::ops::Range<usize>)> {
    use crate::ir::types::IRAction;
    let [IRAction::Create {
        entity,
        store: Some(parameter),
        fields,
    }] = action.body.as_slice()
    else {
        return None;
    };
    if !system.let_bindings.is_empty()
        || !routing_expr_supported(&action.guard, &action.params)
        || fields
            .iter()
            .any(|field| !routing_expr_supported(&field.value, &action.params))
        || action
            .return_expr
            .as_ref()
            .is_some_and(|expr| !routing_expr_supported(expr, &action.params))
    {
        return None;
    }
    let params = system
        .store_params
        .iter()
        .filter(|p| p.name == *parameter)
        .collect::<Vec<_>>();
    if params.len() != 1 || params[0].entity_type != *entity {
        return None;
    }
    let bindings = event
        .store_bindings
        .iter()
        .filter(|(p, _)| p == parameter)
        .collect::<Vec<_>>();
    if bindings.len() != 1 {
        return None;
    }
    let target = &bindings[0].1;
    let stores = scene
        .stores
        .iter()
        .filter(|store| store.name == *target)
        .collect::<Vec<_>>();
    if stores.len() != 1 || stores[0].entity_type != *entity {
        return None;
    }
    let mut referenced = super::referenced_scene_event_vars(scene);
    for expr in scene.assertions.iter().chain(&scene.given_constraints) {
        super::collect_var_refs_in_expr(expr, &mut referenced);
    }
    if referenced.contains(&event.var) {
        return None;
    }
    let ranges = super::scene_store_ranges(scene);
    let (_, start, count) = ranges.raw.get(target)?;
    Some((entity.clone(), *start..start + count))
}

/// Store queries and helper calls need instance-aware expression encoding too.
/// Keep the first activation fragment closed over literal and scalar parameter values.
fn routing_expr_supported(expr: &super::IRExpr, params: &[crate::ir::types::IRTransParam]) -> bool {
    use crate::ir::types::{IRExpr, IRType};
    match expr {
        IRExpr::Lit { .. } => true,
        IRExpr::Var { name, .. } => params.iter().any(|param| {
            param.name == *name
                && matches!(
                    param.ty,
                    IRType::Int
                        | IRType::Bool
                        | IRType::String
                        | IRType::Identity
                        | IRType::Real
                        | IRType::Float
                        | IRType::Enum { .. }
                )
        }),
        IRExpr::BinOp { left, right, .. } => {
            routing_expr_supported(left, params) && routing_expr_supported(right, params)
        }
        IRExpr::UnOp { operand, .. } => routing_expr_supported(operand, params),
        IRExpr::Ctor { args, .. } => args
            .iter()
            .all(|(_, arg)| routing_expr_supported(arg, params)),
        _ => false,
    }
}

/// Native scene encoding still pools by entity; route these scenes to SMT.
pub(in crate::verify) fn needs_smt_activation_routing(ir: &IRProgram, scene: &IRScene) -> bool {
    scene.events.iter().any(|event| {
        if matches!(&event.cardinality, crate::ir::types::Cardinality::Named(name) if name == "no")
            || matches!(
                event.cardinality,
                crate::ir::types::Cardinality::Exact { exactly: 0 }
            )
        {
            return false;
        }
        ir.systems
            .iter()
            .filter(|system| system.name == event.system)
            .any(|system| {
                system
                    .actions
                    .iter()
                    .filter(|action| action.name == event.event)
                    .any(|action| {
                        direct_create_target(scene, event, system, action).is_some_and(
                            |(entity, _)| {
                                scene
                                    .stores
                                    .iter()
                                    .filter(|store| store.entity_type == entity)
                                    .count()
                                    > 1
                            },
                        )
                    })
            })
    })
}

pub(super) fn constrain_event_activation(
    ctx: &super::SceneTransitionCtx<'_>,
    event: &super::IRSceneEvent,
    action: &super::IRSystemAction,
    step: usize,
    formula: super::Bool,
) -> super::Bool {
    if let Some(system) = ctx
        .relevant_systems
        .iter()
        .find(|system| system.name == event.system)
    {
        if let Some((entity, range)) = direct_create_target(ctx.scene, event, system, action) {
            return super::smt::bool_and(&[
                &formula,
                &restrict_activation_to_store(ctx.pool, &entity, range, step),
            ]);
        }
    }
    formula
}

pub(super) fn restrict_activation_to_store(
    pool: &super::harness::SlotPool,
    entity: &str,
    range: std::ops::Range<usize>,
    step: usize,
) -> super::Bool {
    use super::{smt, SmtValue};
    let mut constraints = Vec::new();
    for slot in 0..pool.slots_for(entity) {
        if range.contains(&slot) {
            continue;
        }
        let Some(SmtValue::Bool(before)) = pool.active_at(entity, slot, step) else {
            unreachable!("pool active flag")
        };
        let Some(SmtValue::Bool(after)) = pool.active_at(entity, slot, step + 1) else {
            unreachable!("pool active flag")
        };
        constraints.push(smt::bool_eq(before, after));
    }
    super::bool_and_values(constraints)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn routing_expression_support_rejects_store_and_unknown_names() {
        let expr = super::super::IRExpr::Var {
            name: "target".to_owned(),
            ty: crate::ir::types::IRType::Bool,
            span: None,
        };
        assert!(!routing_expr_supported(&expr, &[]));
    }

    #[test]
    fn activation_range_excludes_slots_before_and_after_target_store() {
        use super::super::{smt, AbideSolver, SatResult, SmtValue};
        let ir = crate::verify::tests::lower_source_file(
            "range.ab",
            "module T entity Item { present: bool = true }",
        );
        let pool = crate::verify::harness::create_slot_pool_with_systems(
            &ir.entities,
            &std::collections::HashMap::from([("Item".to_owned(), 3)]),
            1,
            &[],
        );
        for selected in [0, 1, 2] {
            let solver = AbideSolver::new();
            solver.assert(restrict_activation_to_store(&pool, "Item", 1..2, 0));
            for slot in 0..3 {
                let Some(SmtValue::Bool(before)) = pool.active_at("Item", slot, 0) else {
                    panic!("active")
                };
                let Some(SmtValue::Bool(after)) = pool.active_at("Item", slot, 1) else {
                    panic!("active")
                };
                solver.assert(smt::bool_not(before));
                solver.assert(if slot == selected {
                    after.clone()
                } else {
                    smt::bool_not(after)
                });
            }
            assert!(
                matches!(
                    (selected, solver.check()),
                    (1, SatResult::Sat) | (0 | 2, SatResult::Unsat)
                ),
                "activation must remain in the selected store: slot {selected}"
            );
        }
    }

    #[test]
    fn scene_lowering_preserves_each_event_instance_store_wiring() {
        let ir = crate::verify::tests::lower_source_file(
            "wiring.ab",
            r"
module T
entity Item { present: bool = true }
system Items(target: Store<Item>) { command add() { create Item in target {} } }
scene selected {
 given { store left: Item[0..1] store right: Item[0..1]
   let first = Items { target: left } let second = Items { target: right } }
 when { second.add() let result = first.add() }
 then { assert true }
}
",
        );
        let json = serde_json::to_value(&ir.scenes[0].events).unwrap();
        assert_eq!(
            json[0]["store_bindings"],
            serde_json::json!([["target", "right"]])
        );
        assert_eq!(
            json[1]["store_bindings"],
            serde_json::json!([["target", "left"]])
        );
    }

    #[test]
    fn activation_routing_precheck_reports_ambiguous_entity_and_stores() {
        let ir = crate::verify::tests::lower_source_file(
            "routing.ab",
            r"
module T
entity Item { present: bool = true }
system Items(left: Store<Item>, right: Store<Item>) {
  command make() { create Item in left {} }
  command add() { Items::make() }
}
scene blocked {
  given { store left: Item[0] store right: Item[0..1]
    let sys = Items { left: left, right: right } }
  when { sys.add() }
  then { assert true }
}
",
        );
        let scene = &ir.scenes[0];
        let result = unsupported_activation_routing(&ir, scene);
        assert!(
            matches!(result, Some(VerificationResult::SceneUnknown { reason, span, file, .. })
            if reason.contains("Item") && reason.contains("left") && reason.contains("right")
                && span == scene.span && file == scene.file)
        );
    }
}

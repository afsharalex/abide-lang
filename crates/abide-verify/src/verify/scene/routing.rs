//! Scene activation support checks shared by backend entry points.
use super::{IRProgram, IRScene, VerificationResult};

mod batch;
mod calls;
mod selection;

/// Multi-store activation supports explicit creates and deterministic
/// same-instance delegation. Other shapes retain an unsupported diagnostic.
/// Inspect potentially firing events only; this is a structural support check,
/// not a claim that any particular branch or guard is reachable.
pub(in crate::verify) fn unsupported_activation_routing(
    ir: &IRProgram,
    scene: &IRScene,
) -> Option<VerificationResult> {
    use crate::ir::types::Cardinality;
    for event in &scene.events {
        let referenced_result =
            !event.store_bindings.is_empty() && super::results::referenced(scene, &event.var);
        if !referenced_result
            && (matches!(&event.cardinality, Cardinality::Named(name) if name == "no")
                || matches!(event.cardinality, Cardinality::Exact { exactly: 0 }))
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
                if (stores.len() > 1 || referenced_result)
                    && create_targets(scene, event, system, step).is_none()
                {
                    return Some(VerificationResult::VerificationError {
                        name: scene.name.clone(),
                        category: super::super::VerificationErrorCategory::Unsupported,
                        phase: super::super::VerificationPhase::SceneEncoding,
                        backend: super::super::solver_label(super::super::active_solver_family()).to_owned(),
                        reason: format!("unsupported scene activation routing: `{}::{}` may create `{entity}`, in stores ({}); this activation shape or result binding is not yet supported for this scene",
                            event.system, event.event, stores.join(", ")),
                        completed_results: Vec::new(),
                        span: scene.span,
                        file: scene.file.clone(),
                    });
                }
            }
        }
    }
    None
}

/// Resolve a single result-bearing create. Compound outputs stay unsupported.
pub(super) fn create_target(
    scene: &IRScene,
    event: &super::IRSceneEvent,
    system: &super::IRSystem,
    action: &super::IRSystemAction,
) -> Option<(String, std::ops::Range<usize>)> {
    let mut targets = create_targets(scene, event, system, action)?;
    if targets.len() == 1 {
        targets.pop()
    } else {
        None
    }
}

/// Resolve each explicit create at the end of a deterministic
/// same-instance call chain. Each target uses its own entity-local slot offset.
fn create_targets(
    scene: &IRScene,
    event: &super::IRSceneEvent,
    system: &super::IRSystem,
    action: &super::IRSystemAction,
) -> Option<Vec<(String, std::ops::Range<usize>)>> {
    use crate::ir::types::IRAction;
    let path = calls::creation_path(system, action)?;
    let leaf = path.last()?;
    let ranges = command_store_ranges(scene, event, system)?;
    let supported = |expr: &super::IRExpr, params: &[_]| {
        command_expr_supported(expr, params, &ranges, &std::collections::HashMap::new())
    };
    if calls::creation_selection(leaf).is_some_and(|selection| !supported(&selection, &leaf.params))
        || !system.let_bindings.is_empty()
        || path
            .iter()
            .any(|frame| !supported(&frame.guard, &frame.params))
        || action
            .return_expr
            .as_ref()
            .is_some_and(|expr| !routing_expr_supported(expr, &action.params))
    {
        return None;
    }
    if super::results::referenced(scene, &event.var)
        && (!matches!(leaf.body.as_slice(), [IRAction::Create { .. }])
            || !super::results::supported_reference(scene, event)
            || system
                .actions
                .iter()
                .filter(|step| step.name == event.event)
                .count()
                != 1)
    {
        return None;
    }
    let bound = match leaf.body.as_slice() {
        [IRAction::Choose { var, entity, .. }] => {
            std::collections::HashMap::from([(var.clone(), entity.clone())])
        }
        _ => std::collections::HashMap::new(),
    };
    calls::creation_body(leaf)
        .iter()
        // creation_path has already checked every non-create effect.
        .filter(|action| !matches!(action, IRAction::Apply { .. }))
        .map(|action| {
            let IRAction::Create {
                entity,
                store: Some(parameter),
                fields,
            } = action
            else {
                return None;
            };
            if fields
                .iter()
                .any(|field| !command_expr_supported(&field.value, &leaf.params, &ranges, &bound))
            {
                return None;
            }
            let range = ranges.get(parameter)?;
            if range.entity_type != *entity {
                return None;
            }
            Some((
                entity.clone(),
                range.start_slot..range.start_slot + range.slot_count,
            ))
        })
        .collect()
}

/// Scalar expressions retain the ordinary transition encoder. Return values
/// remain limited to this fragment until result binding supports store queries.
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

/// Only bounded entity queries with known local stores and bound field receivers
/// are admitted. Calls, primed values and arbitrary collection expressions still
/// need their own context propagation and support checks.
fn command_expr_supported(
    expr: &super::IRExpr,
    params: &[crate::ir::types::IRTransParam],
    stores: &std::collections::HashMap<String, super::VerifyStoreRange>,
    bound: &std::collections::HashMap<String, String>,
) -> bool {
    use crate::ir::types::{IRExpr, IRType};
    let supported = |expr| command_expr_supported(expr, params, stores, bound);
    match expr {
        IRExpr::Forall {
            var, domain, body, ..
        }
        | IRExpr::Exists {
            var, domain, body, ..
        }
        | IRExpr::One {
            var, domain, body, ..
        }
        | IRExpr::Lone {
            var, domain, body, ..
        } => {
            let IRType::Entity { name } = domain else {
                return false;
            };
            // Do not allow an outer scalar/store binding to capture the binder.
            if params.iter().any(|p| p.name == *var) || stores.contains_key(var) {
                return false;
            }
            let mut inner = bound.clone();
            inner.insert(var.clone(), name.clone());
            command_expr_supported(body, params, stores, &inner)
        }
        IRExpr::Field { expr, .. } => {
            matches!(expr.as_ref(), IRExpr::Var { name, .. } if bound.contains_key(name))
        }
        IRExpr::Index { map, key, .. } => match (map.as_ref(), key.as_ref()) {
            (IRExpr::Var { name: store, .. }, IRExpr::Var { name: var, .. }) => stores
                .get(store)
                .is_some_and(|range| bound.get(var) == Some(&range.entity_type)),
            _ => false,
        },
        IRExpr::BinOp { left, right, .. } => supported(left) && supported(right),
        IRExpr::UnOp { operand, .. } => supported(operand),
        IRExpr::Ctor { args, .. } => args.iter().all(|(_, arg)| supported(arg)),
        _ => routing_expr_supported(expr, params),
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
                        create_targets(scene, event, system, action).is_some_and(|targets| {
                            targets.len() > 1
                                || calls::creation_path(system, action).is_some_and(|path| {
                                    path.last().is_some_and(|leaf| {
                                        calls::creation_selection(leaf).is_some()
                                            || leaf.body.iter().any(|effect| {
                                                matches!(
                                                    effect,
                                                    crate::ir::types::IRAction::Apply { .. }
                                                )
                                            })
                                    })
                                })
                                || targets.iter().any(|(entity, _)| {
                                    super::results::referenced(scene, &event.var)
                                        || scene
                                            .stores
                                            .iter()
                                            .filter(|store| store.entity_type == *entity)
                                            .count()
                                            > 1
                                })
                        })
                    })
            })
    })
}

/// Share prepared command encoding between ordinary and same-step scene events.
/// Repeated creates and mixed bodies need one joint selection/frame formula.
/// The legacy encoder is retained for other existing paths.
/// Prepared scene actions are clones with materialized queries. Keep them in
/// their explicit declaring system so pointer-based owner lookup remains valid
/// even when multiple systems declare the same command name.
pub(super) fn with_command_owner<T>(
    ctx: &super::SceneTransitionCtx<'_>,
    event: &super::IRSceneEvent,
    original: &super::IRSystemAction,
    prepared: &super::IRSystemAction,
    encode: impl FnOnce(
        &super::harness::SlotPool,
        &[super::IRSystem],
        &super::IRSystemAction,
    ) -> Result<T, String>,
) -> Result<T, String> {
    let system_index = ctx
        .relevant_systems
        .iter()
        .position(|system| system.name == event.system)
        .ok_or_else(|| format!("scene system not found: {}", event.system))?;
    let action_index = ctx.relevant_systems[system_index]
        .actions
        .iter()
        .position(|action| std::ptr::eq(action, original))
        .ok_or_else(|| {
            format!(
                "scene command has no declaring identity: {}::{}",
                event.system, event.event
            )
        })?;
    let mut pool = ctx.pool.clone();
    pool.scene_stores = Some(event_store_ranges(
        ctx.scene,
        event,
        &ctx.relevant_systems[system_index],
    ));
    if prepared == original {
        return encode(&pool, ctx.relevant_systems, original);
    }
    let mut systems = ctx.relevant_systems.to_vec();
    systems[system_index].actions[action_index] = prepared.clone();
    encode(
        &pool,
        &systems,
        &systems[system_index].actions[action_index],
    )
}

pub(super) fn encode_command(
    ctx: &super::SceneTransitionCtx<'_>,
    event: &super::IRSceneEvent,
    action: &super::IRSystemAction,
    step: usize,
    mut params: std::collections::HashMap<String, super::SmtValue>,
) -> Result<(super::Bool, std::collections::HashSet<(String, usize)>), String> {
    let mut prepared = prepare_command_queries(ctx, event, action, step, &mut params)?;
    let targets = ctx
        .relevant_systems
        .iter()
        .find(|system| system.name == event.system)
        .and_then(|system| create_targets(ctx.scene, event, system, action));
    let joint = targets.as_ref().is_some_and(|targets| {
        let mut entities = std::collections::HashSet::new();
        targets.iter().any(|(entity, _)| !entities.insert(entity))
            || prepared
                .body
                .iter()
                .any(|effect| matches!(effect, crate::ir::types::IRAction::Apply { .. }))
    });
    let body = if joint {
        std::mem::take(&mut prepared.body)
    } else {
        Vec::new()
    };
    let (formula, mut touched) =
        with_command_owner(ctx, event, action, &prepared, |pool, systems, owned| {
            super::harness::try_encode_step_inner(
                pool,
                ctx.vctx,
                ctx.relevant_entities,
                systems,
                owned,
                step,
                super::harness::StepEncodingOptions::with_override(0, params.clone()),
            )
        })?;
    if joint {
        let targets = targets.expect("joint scene body has resolved targets");
        crate::verify::property::push_harness_div_guard(formula.clone());
        let activation = batch::encode(
            &batch::BatchCtx {
                pool: ctx.pool,
                vctx: ctx.vctx,
                entities: ctx.relevant_entities,
                params: &params,
                param_decls: &prepared.params,
                step,
            },
            &body,
            &targets,
        );
        crate::verify::property::pop_harness_div_guard();
        let activation = activation?;
        touched.extend(activation.touched);
        Ok((
            super::smt::bool_and(&[&formula, &activation.formula]),
            touched,
        ))
    } else {
        Ok((
            constrain_event_activation(ctx, event, action, step, formula),
            touched,
        ))
    }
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
        if let Some(targets) = create_targets(ctx.scene, event, system, action) {
            let mut constraints = vec![formula];
            for (entity, range) in targets {
                constraints.push(restrict_activation_to_store(ctx.pool, &entity, range, step));
            }
            return super::bool_and_values(constraints);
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

// Generated node calls carry a system type, but the proc still identifies
// the particular instance. Follow just that instance's parameter bindings.
// An unresolved read must fail at lookup, never expand to the whole pool.
fn event_store_ranges(
    scene: &super::IRScene,
    event: &super::IRSceneEvent,
    system: &super::IRSystem,
) -> std::collections::HashMap<String, std::collections::HashMap<String, super::VerifyStoreRange>> {
    use std::collections::HashMap;
    let mut stores = HashMap::new();
    let Some(root) = command_store_ranges(scene, event, system) else {
        return stores;
    };
    let node = system.procs.iter().find_map(|proc| {
        proc.nodes
            .iter()
            .find(|node| crate::ir::lower::proc_step_name(&proc.name, &node.name) == event.event)
    });
    if let Some(binding) =
        node.and_then(|node| system.let_bindings.iter().find(|b| b.name == node.instance))
    {
        let mut local = HashMap::new();
        for (param, target) in &binding.store_bindings {
            let Some(range) = root.get(target) else {
                return stores;
            };
            if local.insert(param.clone(), range.clone()).is_some() {
                return stores;
            }
        }
        stores.insert(binding.system_type.clone(), local);
    }
    stores.insert(system.name.clone(), root);
    stores
}

// Scene command expressions use local store parameter names, not scene names.
fn command_store_ranges(
    scene: &IRScene,
    event: &super::IRSceneEvent,
    system: &super::IRSystem,
) -> Option<std::collections::HashMap<String, super::VerifyStoreRange>> {
    let stores = super::scene_store_ranges(scene);
    let mut ranges = std::collections::HashMap::new();
    for parameter in &system.store_params {
        let bindings = event
            .store_bindings
            .iter()
            .filter(|(name, _)| name == &parameter.name)
            .collect::<Vec<_>>();
        let [(_, target)] = bindings.as_slice() else {
            return None;
        };
        if scene
            .stores
            .iter()
            .filter(|store| store.name == *target)
            .count()
            != 1
        {
            return None;
        }
        let range = stores.property.get(target)?;
        if range.entity_type != parameter.entity_type
            || ranges
                .insert(parameter.name.clone(), range.clone())
                .is_some()
        {
            return None;
        }
    }
    Some(ranges)
}

#[derive(Clone, Copy)]
struct CommandExprCtx<'a> {
    pool: &'a super::harness::SlotPool,
    vctx: &'a super::VerifyContext,
    defs: &'a super::defenv::DefEnv,
    property: &'a super::PropertyCtx,
    step: usize,
}

fn bind_boolean(
    value: super::Bool,
    expr: &super::IRExpr,
    params: &mut std::collections::HashMap<String, super::SmtValue>,
) -> super::IRExpr {
    bind_value(
        super::SmtValue::Bool(value),
        crate::ir::types::IRType::Bool,
        expr,
        params,
    )
}

fn bind_value(
    value: super::SmtValue,
    ty: crate::ir::types::IRType,
    expr: &super::IRExpr,
    params: &mut std::collections::HashMap<String, super::SmtValue>,
) -> super::IRExpr {
    // Internal IR name; avoid even a synthetic parameter collision.
    let mut index = params.len();
    let name = loop {
        let name = format!("$scene_query_{index}");
        if !params.contains_key(&name) {
            break name;
        }
        index += 1;
    };
    params.insert(name.clone(), value);
    super::IRExpr::Var {
        name,
        ty,
        span: super::expr_span(expr),
    }
}

fn materialize_store_queries(
    expr: &super::IRExpr,
    ctx: &CommandExprCtx<'_>,
    params: &mut std::collections::HashMap<String, super::SmtValue>,
) -> Result<super::IRExpr, String> {
    map_initializer_reads(expr, &mut |read, ty| {
        let value = super::encode_prop_expr_with_ctx(
            ctx.pool,
            ctx.vctx,
            ctx.defs,
            ctx.property,
            read,
            ctx.step,
        )?;
        Ok(bind_value(
            super::SmtValue::Bool(value),
            ty.clone(),
            read,
            params,
        ))
    })
}

/// Keep arithmetic and constructors in the transition encoder. Only external
/// pre-state reads are replaced, using the caller's binding context.
fn map_initializer_reads(
    expr: &super::IRExpr,
    read: &mut impl FnMut(&super::IRExpr, &crate::ir::types::IRType) -> Result<super::IRExpr, String>,
) -> Result<super::IRExpr, String> {
    use crate::ir::types::{IRExpr, IRType};
    let mut result = expr.clone();
    match &mut result {
        IRExpr::Forall { .. }
        | IRExpr::Exists { .. }
        | IRExpr::One { .. }
        | IRExpr::Lone { .. } => {
            result = read(expr, &IRType::Bool)?;
        }
        IRExpr::Field { ty, .. } | IRExpr::Index { ty, .. } => {
            result = read(expr, ty)?;
        }
        IRExpr::BinOp { left, right, .. } => {
            **left = map_initializer_reads(left, read)?;
            **right = map_initializer_reads(right, read)?;
        }
        IRExpr::UnOp { operand, .. } => **operand = map_initializer_reads(operand, read)?,
        IRExpr::Ctor { args, .. } => {
            for (_, arg) in args {
                *arg = map_initializer_reads(arg, read)?;
            }
        }
        _ => {}
    }
    Ok(result)
}

fn materialize_create_initializers(
    body: &mut [crate::ir::types::IRAction],
    ctx: &CommandExprCtx<'_>,
    params: &mut std::collections::HashMap<String, super::SmtValue>,
) -> Result<(), String> {
    for action in body {
        let fields = match action {
            crate::ir::types::IRAction::Create { fields, .. } => fields,
            // Approved Apply arguments are scalar and need no query binding.
            crate::ir::types::IRAction::Apply { .. } => continue,
            _ => return Err("unsupported scene creation initializer body".to_owned()),
        };
        for field in fields {
            field.value = materialize_store_queries(&field.value, ctx, params)?;
        }
    }
    Ok(())
}

/// Bind store queries once in the event's pre-state using the shared scene
/// property encoder. The transition encoder consumes these Boolean values as
/// ordinary parameters, preserving its activation, defaults and frame rules.
pub(super) fn prepare_command_queries(
    ctx: &super::SceneTransitionCtx<'_>,
    event: &super::IRSceneEvent,
    action: &super::IRSystemAction,
    step: usize,
    params: &mut std::collections::HashMap<String, super::SmtValue>,
) -> Result<super::IRSystemAction, String> {
    let prepared = action.clone();
    let Some(system) = ctx
        .relevant_systems
        .iter()
        .find(|system| system.name == event.system)
    else {
        return Ok(prepared);
    };
    if create_targets(ctx.scene, event, system, action).is_none() {
        return Ok(prepared);
    }
    let ranges = command_store_ranges(ctx.scene, event, system)
        .ok_or_else(|| "scene command store wiring is missing or ambiguous".to_owned())?;
    let mut property = super::PropertyCtx::new().with_store_ranges(ranges);
    property.locals.clone_from(params);
    let expr_ctx = CommandExprCtx {
        pool: ctx.pool,
        vctx: ctx.vctx,
        defs: ctx.defs,
        property: &property,
        step,
    };
    let path = calls::creation_path(system, action)
        .ok_or_else(|| "scene command delegation is unsupported".to_owned())?;
    calls::prepare_delegation(&path, &expr_ctx, params)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scene_choice_uses_the_event_store_and_current_activity() {
        use super::super::{harness, smt, AbideSolver, SatResult};
        use std::collections::HashMap;
        let ir = crate::verify::tests::lower_source_file(
            "publish.ab",
            r"
module T;
entity Repo { tip: int = 0; action advance() = { tip' = 1; } }
system Refs(target: Store<Repo>) {
 command publish() = { choose r: Repo where r in target and r.tip == 0 { r.advance(); } }
}
scene publish {
 given { store a: Repo[0..1]; store b: Repo[0..1];
  let left = Refs { target: a }; let right = Refs { target: b }; }
 when { left.publish(); right.publish(); } then { assert true; }
}
",
        );
        let scene = &ir.scenes[0];
        let pool = harness::create_slot_pool_with_systems(
            &ir.entities,
            &HashMap::from([("Repo".to_owned(), 2)]),
            2,
            &ir.systems,
        )
        .unwrap();
        let vctx = super::super::VerifyContext::from_ir(&ir);
        let defs = super::super::defenv::DefEnv::from_ir(&ir);
        for (event, selected, active, expected) in [
            (0, 0, true, SatResult::Sat),
            (0, 1, true, SatResult::Unsat),
            (1, 1, true, SatResult::Sat),
            (1, 0, true, SatResult::Unsat),
            (1, 1, false, SatResult::Unsat),
        ] {
            let solver = AbideSolver::new();
            let ctx = super::super::SceneTransitionCtx {
                scene,
                pool: &pool,
                vctx: &vctx,
                defs: &defs,
                solver: &solver,
                relevant_entities: &ir.entities,
                relevant_systems: &ir.systems,
                store_ranges: &super::super::scene_store_ranges(scene).property,
                given_bindings: &HashMap::new(),
                bound: 2,
            };
            let (transition, _) = encode_command(
                &ctx,
                &scene.events[event],
                &ir.systems[0].actions[0],
                1,
                HashMap::new(),
            )
            .unwrap();
            solver.assert(transition);
            for slot in 0..2 {
                for (step, enabled) in [(0, false), (1, slot != event || active)] {
                    solver.assert(
                        smt::smt_eq(
                            pool.active_at("Repo", slot, step).unwrap(),
                            &smt::bool_val(enabled),
                        )
                        .unwrap(),
                    );
                }
                solver.assert(
                    smt::smt_eq(
                        pool.field_at("Repo", slot, "tip", 1).unwrap(),
                        &smt::int_val(0),
                    )
                    .unwrap(),
                );
                solver.assert(
                    smt::smt_eq(
                        pool.field_at("Repo", slot, "tip", 2).unwrap(),
                        &smt::int_val(i64::from(slot == selected)),
                    )
                    .unwrap(),
                );
            }
            assert_eq!(
                solver.check(),
                expected,
                "event {event}, selected {selected}, active {active}"
            );
        }
    }

    #[test]
    fn scene_choose_create_preparation_uses_active_source_members_at_the_current_step() {
        use super::super::{harness, smt, AbideSolver, SatResult, SmtValue};
        use std::collections::HashMap;
        let ir = crate::verify::tests::lower_source_file(
            "choose_prepare.ab",
            r"
module T;
entity Item { value: int = 0; }
system Items(source: Store<Item>, target: Store<Item>) {
 command add() = { choose selected: Item where selected in source and selected.value == 0 {
  create Item in target { value = 7; }
 } }
}
scene selected {
 given { store archive: Item[0..1]; store inbox: Item[0..1];
  let sys = Items { source: archive, target: inbox }; }
 when { sys.add(); } then { assert true; }
}
",
        );
        let scene = &ir.scenes[0];
        let pool = harness::create_slot_pool_with_systems(
            &ir.entities,
            &HashMap::from([("Item".to_owned(), 2)]),
            1,
            &ir.systems,
        )
        .expect("valid test encoding");
        let vctx = super::super::VerifyContext::from_ir(&ir);
        let defs = super::super::defenv::DefEnv::from_ir(&ir);
        for (source_active, source_value, step, expected) in [
            (false, 0, 0, SatResult::Unsat),
            (true, 0, 0, SatResult::Sat),
            (true, 1, 0, SatResult::Unsat),
            (false, 0, 1, SatResult::Sat),
        ] {
            let solver = AbideSolver::new();
            let ctx = super::super::SceneTransitionCtx {
                scene,
                pool: &pool,
                vctx: &vctx,
                defs: &defs,
                solver: &solver,
                relevant_entities: &ir.entities,
                relevant_systems: &ir.systems,
                store_ranges: &super::super::scene_store_ranges(scene).property,
                given_bindings: &HashMap::new(),
                bound: 1,
            };
            let mut params = HashMap::new();
            let prepared = prepare_command_queries(
                &ctx,
                &scene.events[0],
                &ir.systems[0].actions[0],
                step,
                &mut params,
            )
            .unwrap();
            let guard = harness::try_encode_guard_expr(
                &pool,
                &vctx,
                &prepared.guard,
                &params,
                &HashMap::new(),
                step,
            )
            .unwrap();
            solver.assert(guard);
            for slot in 0..2 {
                for t in 0..=1 {
                    let active = slot == 1 || t == 1 || source_active;
                    solver.assert(
                        smt::smt_eq(
                            pool.active_at("Item", slot, t).unwrap(),
                            &smt::bool_val(active),
                        )
                        .unwrap(),
                    );
                    let value = if slot == 0 && t == 0 { source_value } else { 0 };
                    solver.assert(
                        smt::smt_eq(
                            pool.field_at("Item", slot, "value", t).unwrap(),
                            &smt::int_val(value),
                        )
                        .unwrap(),
                    );
                }
            }
            assert_eq!(
                solver.check(),
                expected,
                "active {source_active}, value {source_value}, step {step}"
            );
            assert!(matches!(
                prepared.body.as_slice(),
                [crate::ir::types::IRAction::Create { .. }]
            ));
            assert!(params
                .values()
                .any(|value| matches!(value, SmtValue::Bool(_))));
        }
        assert_eq!(
            create_targets(
                scene,
                &scene.events[0],
                &ir.systems[0],
                &ir.systems[0].actions[0]
            ),
            Some(vec![("Item".to_owned(), 1..2)])
        );
    }

    #[test]
    fn scene_command_query_materialization_uses_store_range_and_current_step() {
        use super::super::{smt, AbideSolver, SatResult, SmtValue, VerifyStoreRange};
        use std::collections::HashMap;
        let ir = crate::verify::tests::lower_source_file(
            "query.ab",
            r"
module T;
entity Item { present: bool = true; }
system Items(target: Store<Item>) {
 command add() when (not (exists i: Item in target | true)) = { create Item in target {} }
}
",
        );
        let pool = super::super::harness::create_slot_pool_with_systems(
            &ir.entities,
            &HashMap::from([("Item".to_owned(), 2)]),
            1,
            &ir.systems,
        )
        .expect("valid test encoding");
        let vctx = super::super::VerifyContext::from_ir(&ir);
        let defs = super::super::defenv::DefEnv::from_ir(&ir);
        let property = super::super::PropertyCtx::new().with_store_ranges(HashMap::from([(
            "target".to_owned(),
            VerifyStoreRange {
                entity_type: "Item".to_owned(),
                start_slot: 1,
                slot_count: 1,
                min_active: 0,
            },
        )]));
        for (step, expected) in [(0, SatResult::Sat), (1, SatResult::Unsat)] {
            let mut params = HashMap::new();
            let expr = materialize_store_queries(
                &ir.systems[0].actions[0].guard,
                &CommandExprCtx {
                    pool: &pool,
                    vctx: &vctx,
                    defs: &defs,
                    property: &property,
                    step,
                },
                &mut params,
            )
            .unwrap();
            let guard = super::super::harness::try_encode_guard_expr(
                &pool,
                &vctx,
                &expr,
                &params,
                &HashMap::from([("target".to_owned(), "Item".to_owned())]),
                step,
            )
            .unwrap();
            let solver = AbideSolver::new();
            solver.assert(guard);
            for t in 0..=1 {
                for slot in 0..2 {
                    let Some(SmtValue::Bool(active)) = pool.active_at("Item", slot, t) else {
                        panic!("active flag")
                    };
                    solver.assert(if slot == 0 || t == 1 {
                        active.clone()
                    } else {
                        smt::bool_not(active)
                    });
                }
            }
            assert_eq!(
                solver.check(),
                expected,
                "query must read only target slot at step {step}"
            );
        }
    }

    #[test]
    fn scene_command_ranges_follow_each_instance_and_reject_missing_wiring() {
        let mut ir = crate::verify::tests::lower_source_file(
            "ranges.ab",
            r"
module T;
entity Item { present: bool = true; }
system Items(target: Store<Item>) { command add() = { create Item in target {} } }
scene selected {
 given { store left: Item[1]; store right: Item[0..2];
   let first = Items { target: left }; let second = Items { target: right }; }
 when { second.add(); first.add(); }
 then { assert true; }
}
",
        );
        let scene = &ir.scenes[0];
        let system = &ir.systems[0];
        for (idx, start, count) in [(0, 1, 2), (1, 0, 1)] {
            let ranges = command_store_ranges(scene, &scene.events[idx], system).unwrap();
            assert_eq!(
                ranges.len(),
                1,
                "only local store parameter names belong in command scope"
            );
            let range = &ranges["target"];
            assert_eq!((range.start_slot, range.slot_count), (start, count));
        }
        ir.scenes[0].events[0].store_bindings.clear();
        let scene = &ir.scenes[0];
        assert!(command_store_ranges(scene, &scene.events[0], &ir.systems[0]).is_none());
    }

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
            "module T; entity Item { present: bool = true; }",
        );
        let pool = crate::verify::harness::create_slot_pool_with_systems(
            &ir.entities,
            &std::collections::HashMap::from([("Item".to_owned(), 3)]),
            1,
            &[],
        )
        .expect("valid test encoding");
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
module T;
entity Item { present: bool = true; }
system Items(target: Store<Item>) { command add() = { create Item in target {} } }
scene selected {
 given { store left: Item[0..1]; store right: Item[0..1];
   let first = Items { target: left }; let second = Items { target: right }; }
 when { second.add(); let result = first.add(); }
 then { assert true; }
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
module T;
entity Item { present: bool = true; }
system Items(left: Store<Item>, right: Store<Item>) {
  command noop() = {} command make() = { create Item in left {} Items::noop(); }
  command add() = { Items::make(); }
}
scene blocked {
  given { store left: Item[0]; store right: Item[0..1];
    let sys = Items { left: left, right: right }; }
  when { sys.add(); }
  then { assert true; }
}
",
        );
        let scene = &ir.scenes[0];
        let result = unsupported_activation_routing(&ir, scene);
        assert!(
            matches!(result, Some(VerificationResult::VerificationError { reason, span, file, .. })
            if reason.contains("Item") && reason.contains("left") && reason.contains("right")
                && span == scene.span && file == scene.file)
        );
    }
    #[test]
    fn scene_result_precheck_rejects_optional_reference_even_with_one_store() {
        let ir = crate::verify::tests::lower_source_file(
            "optional.ab",
            r"
module T;
entity Item { present: bool = true; }
system Items(target: Store<Item>) { command add() = { create Item in target {} } }
scene selected {
 given { store items: Item[0..1]; let sys = Items { target: items }; }
 when { let made = sys.add() {lone}; }
 then { assert made.present; }
}
",
        );
        assert!(matches!(
            unsupported_activation_routing(&ir, &ir.scenes[0]),
            Some(VerificationResult::VerificationError { .. })
        ));
    }
    #[test]
    fn scene_compound_targets_keep_independent_entity_offsets_and_wiring() {
        let ir = crate::verify::tests::lower_source_file(
            "compound.ab",
            r"
module T;
entity Item { present: bool = true; }
entity Audit { recorded: bool = true; }
system Items(items: Store<Item>, audits: Store<Audit>) {
 command add() = { create Item in items {} create Audit in audits {} }
}
scene selected {
 given { store archive: Item[2]; store inbox: Item[0..1];
   store history: Audit[3]; store log: Audit[0..2];
   let sys = Items { items: inbox, audits: log }; }
 when { sys.add(); }
 then { assert true; }
}
",
        );
        let scene = &ir.scenes[0];
        let targets = create_targets(
            scene,
            &scene.events[0],
            &ir.systems[0],
            &ir.systems[0].actions[0],
        );
        assert_eq!(
            targets,
            Some(vec![("Item".to_owned(), 2..3), ("Audit".to_owned(), 3..5)])
        );
    }

    #[test]
    fn scene_compound_initializers_materialize_every_query_at_the_requested_step() {
        use super::super::{smt, AbideSolver, SatResult, SmtValue, VerifyStoreRange};
        use std::collections::HashMap;
        let ir = crate::verify::tests::lower_source_file(
            "compound_queries.ab",
            r"
module T;
entity Item { present: bool = true; }
entity Audit { recorded: bool = true; }
system Items(items: Store<Item>, audits: Store<Audit>) {
 command add() = {
   create Item in items { present = (not (exists a: Audit in audits | true)); }
   create Audit in audits { recorded = (not (exists i: Item in items | true)); }
 }
}
",
        );
        let pool = super::super::harness::create_slot_pool_with_systems(
            &ir.entities,
            &HashMap::from([("Item".to_owned(), 1), ("Audit".to_owned(), 1)]),
            1,
            &ir.systems,
        )
        .expect("valid test encoding");
        let vctx = super::super::VerifyContext::from_ir(&ir);
        let defs = super::super::defenv::DefEnv::from_ir(&ir);
        let property = super::super::PropertyCtx::new().with_store_ranges(
            [("items", "Item"), ("audits", "Audit")]
                .into_iter()
                .map(|(name, entity)| {
                    (
                        name.to_owned(),
                        VerifyStoreRange {
                            entity_type: entity.to_owned(),
                            start_slot: 0,
                            slot_count: 1,
                            min_active: 0,
                        },
                    )
                })
                .collect(),
        );
        for (step, expected) in [(0, SatResult::Sat), (1, SatResult::Unsat)] {
            let mut body = ir.systems[0].actions[0].body.clone();
            let mut params = HashMap::new();
            materialize_create_initializers(
                &mut body,
                &CommandExprCtx {
                    pool: &pool,
                    vctx: &vctx,
                    defs: &defs,
                    property: &property,
                    step,
                },
                &mut params,
            )
            .unwrap();
            let solver = AbideSolver::new();
            for action in body {
                let crate::ir::types::IRAction::Create { fields, .. } = action else {
                    panic!("create")
                };
                for field in fields {
                    solver.assert(
                        super::super::harness::try_encode_guard_expr(
                            &pool,
                            &vctx,
                            &field.value,
                            &params,
                            &HashMap::new(),
                            step,
                        )
                        .expect("every create initializer must be prepared"),
                    );
                }
            }
            for entity in ["Item", "Audit"] {
                for t in 0..=1 {
                    let Some(SmtValue::Bool(active)) = pool.active_at(entity, 0, t) else {
                        panic!("active flag")
                    };
                    solver.assert(if t == 0 {
                        smt::bool_not(active)
                    } else {
                        active.clone()
                    });
                }
            }
            assert_eq!(solver.check(), expected);
        }
    }
    #[test]
    fn scene_mixed_targets_exclude_the_update_and_keep_create_offsets() {
        let ir = crate::verify::tests::lower_source_file(
            "mixed_targets.ab",
            r"
module T;
entity Item { value: int = 0; }
entity Marker { done: bool = false; action mark() = { done' = true; } }
system Items(target: Store<Item>) {
 command add(m: Marker) = { m.mark(); create Item in target {} }
}
scene selected {
 given { store archive: Item[2]; store inbox: Item[0..1]; store markers: Marker[1];
   let marker = one Marker in markers where true; let sys = Items { target: inbox }; }
 when { sys.add(marker); }
 then { assert true; }
}
",
        );
        let scene = &ir.scenes[0];
        assert_eq!(
            create_targets(
                scene,
                &scene.events[0],
                &ir.systems[0],
                &ir.systems[0].actions[0]
            ),
            Some(vec![("Item".to_owned(), 2..3)])
        );
    }

    #[test]
    fn scene_mixed_batch_preserves_update_formula_and_touched_slots() {
        use super::super::{harness, smt, AbideSolver, SatResult, SmtValue};
        use std::collections::HashMap;
        let ir = crate::verify::tests::lower_source_file(
            "mixed_batch.ab",
            r"
module T;
entity Item { value: int = 0; }
entity Marker { done: bool = false; action mark() when not done = { done' = true; } }
system Items(target: Store<Item>) {
 command add(m: Marker) = { create Item in target {} m.mark(); create Item in target {} }
}
scene selected {
 given { store inbox: Item[0..2]; store markers: Marker[1];
   let marker = one Marker in markers where true; let sys = Items { target: inbox }; }
 when { sys.add(marker); }
 then { assert true; }
}
",
        );
        let scene = &ir.scenes[0];
        let pool = harness::create_slot_pool_with_systems(
            &ir.entities,
            &HashMap::from([("Item".to_owned(), 2), ("Marker".to_owned(), 1)]),
            1,
            &ir.systems,
        )
        .expect("valid test encoding");
        let vctx = super::super::VerifyContext::from_ir(&ir);
        let defs = super::super::defenv::DefEnv::from_ir(&ir);
        for (done, expected) in [(true, SatResult::Sat), (false, SatResult::Unsat)] {
            let solver = AbideSolver::new();
            let ctx = super::super::SceneTransitionCtx {
                scene,
                pool: &pool,
                vctx: &vctx,
                defs: &defs,
                solver: &solver,
                relevant_entities: &ir.entities,
                relevant_systems: &ir.systems,
                store_ranges: &super::super::scene_store_ranges(scene).property,
                given_bindings: &HashMap::new(),
                bound: 1,
            };
            let (formula, touched) = encode_command(
                &ctx,
                &scene.events[0],
                &ir.systems[0].actions[0],
                0,
                HashMap::from([("m".to_owned(), smt::int_val(0))]),
            )
            .expect("mixed command encoding");
            assert_eq!(
                touched,
                std::collections::HashSet::from([
                    ("Item".to_owned(), 0),
                    ("Item".to_owned(), 1),
                    ("Marker".to_owned(), 0)
                ])
            );
            solver.assert(formula);
            for (entity, slot, active) in
                [("Item", 0, false), ("Item", 1, false), ("Marker", 0, true)]
            {
                let Some(SmtValue::Bool(value)) = pool.active_at(entity, slot, 0) else {
                    panic!("active")
                };
                solver.assert(if active {
                    value.clone()
                } else {
                    smt::bool_not(value)
                });
            }
            for (step, value) in [(0, false), (1, done)] {
                let Some(SmtValue::Bool(field)) = pool.field_at("Marker", 0, "done", step) else {
                    panic!("done")
                };
                solver.assert(if value {
                    field.clone()
                } else {
                    smt::bool_not(field)
                });
            }
            assert_eq!(
                solver.check(),
                expected,
                "the Apply effect must survive batch creation"
            );
        }
    }
    #[test]
    fn scene_same_type_batch_combines_effects_and_frames_unselected_active_and_inactive_slots() {
        use super::super::{harness, smt, AbideSolver, SatResult, SmtValue};
        use std::collections::HashMap;
        let ir = crate::verify::tests::lower_source_file(
            "same_type_batch.ab",
            r"
module T;
entity Item { value: int = 0; action mark(n: int) when value == 0 = { value' = n; } }
system Items(target: Store<Item>) {
 command add(old: Item, n: int) = { old.mark(n); create Item in target { value = 7; } }
}
scene selected {
 given { store archive: Item[0..2]; store inbox: Item[0..2];
   let old = one Item in archive where old.value == 0; let sys = Items { target: inbox }; }
 when { sys.add(old, 1); }
 then { assert true; }
}
",
        );
        let scene = &ir.scenes[0];
        let pool = harness::create_slot_pool_with_systems(
            &ir.entities,
            &HashMap::from([("Item".to_owned(), 4)]),
            1,
            &ir.systems,
        )
        .expect("valid test encoding");
        let vctx = super::super::VerifyContext::from_ir(&ir);
        let defs = super::super::defenv::DefEnv::from_ir(&ir);
        for (after, expected) in [
            ([1, 3, 7, 13], SatResult::Sat),
            ([0, 3, 7, 13], SatResult::Unsat),
            ([1, 4, 7, 13], SatResult::Unsat),
            ([1, 3, 7, 14], SatResult::Unsat),
            ([1, 3, 8, 13], SatResult::Unsat),
        ] {
            let solver = AbideSolver::new();
            let ctx = super::super::SceneTransitionCtx {
                scene,
                pool: &pool,
                vctx: &vctx,
                defs: &defs,
                solver: &solver,
                relevant_entities: &ir.entities,
                relevant_systems: &ir.systems,
                store_ranges: &super::super::scene_store_ranges(scene).property,
                given_bindings: &HashMap::new(),
                bound: 1,
            };
            let (formula, touched) = encode_command(
                &ctx,
                &scene.events[0],
                &ir.systems[0].actions[0],
                0,
                HashMap::from([
                    ("old".to_owned(), smt::int_val(0)),
                    ("n".to_owned(), smt::int_val(1)),
                ]),
            )
            .unwrap();
            assert_eq!(touched.len(), 4);
            solver.assert(formula);
            // Model a pre-state with two existing members and two inactive slots.
            for slot in 0..4 {
                for (step, active, value) in [
                    (0, slot < 2, [0, 3, 11, 13][slot]),
                    (1, slot < 3, after[slot]),
                ] {
                    let Some(SmtValue::Bool(flag)) = pool.active_at("Item", slot, step) else {
                        panic!("active")
                    };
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
            assert_eq!(solver.check(), expected, "post-state {after:?}");
        }
    }
}

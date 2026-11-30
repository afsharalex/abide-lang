//! Deterministic same-instance delegation for scene activation.
use super::CommandExprCtx;
use crate::ir::types::{IRAction, IRExpr, IRSystem, IRSystemAction};
use crate::verify::smt::SmtValue;
use std::collections::HashMap;

pub(super) fn creation_path<'a>(
    system: &'a IRSystem,
    action: &'a IRSystemAction,
) -> Option<Vec<&'a IRSystemAction>> {
    let mut path = Vec::new();
    let mut seen = std::collections::HashSet::new();
    let mut current = action;
    loop {
        if !seen.insert(current.name.as_str()) {
            return None;
        }
        path.push(current);
        match current.body.as_slice() {
            _ if supported_leaf(current) => {
                if path.len() > 1 && current.return_expr.is_some() {
                    return None;
                }
                return Some(path);
            }
            [IRAction::CrossCall {
                system: target,
                command,
                args,
            }] => {
                if target != &system.name || current.return_expr.is_some() {
                    return None;
                }
                let targets = system
                    .actions
                    .iter()
                    .filter(|a| a.name == *command)
                    .collect::<Vec<_>>();
                let [callee] = targets.as_slice() else {
                    return None;
                };
                if callee.params.len() != args.len()
                    || callee.params.iter().zip(args).any(|(param, arg)| {
                        !delegated_argument_supported(arg, &param.ty, &current.params)
                    })
                {
                    return None;
                }
                current = callee;
            }
            _ => return None,
        }
    }
}

// Entity slot values are meaningful only with their declared entity type.
// Forward existing bindings; leave arbitrary entity expressions unsupported.
fn delegated_argument_supported(
    arg: &IRExpr,
    expected: &crate::ir::types::IRType,
    caller_params: &[crate::ir::types::IRTransParam],
) -> bool {
    if matches!(expected, crate::ir::types::IRType::Entity { .. }) {
        matches!(arg, IRExpr::Var { name, .. } if caller_params.iter().any(|param| {
            param.name == *name && param.ty == *expected
        }))
    } else {
        super::routing_expr_supported(arg, caller_params)
    }
}

/// A single selection may bind a witness throughout a create-only body.
/// Its filter is validated as an existential query before this body is prepared.
pub(super) fn creation_body(action: &IRSystemAction) -> &[IRAction] {
    match action.body.as_slice() {
        [IRAction::Choose { ops, .. }] => ops,
        body => body,
    }
}

pub(super) fn creation_selection(action: &IRSystemAction) -> Option<IRExpr> {
    let [IRAction::Choose {
        var,
        entity,
        filter,
        ..
    }] = action.body.as_slice()
    else {
        return None;
    };
    Some(IRExpr::Exists {
        var: var.clone(),
        domain: crate::ir::types::IRType::Entity {
            name: entity.clone(),
        },
        body: filter.clone(),
        span: super::super::expr_span(filter),
    })
}

// The batch encoder sequences parameter updates and jointly frames creates.
fn supported_leaf(action: &IRSystemAction) -> bool {
    let body = creation_body(action);
    if matches!(action.body.as_slice(), [IRAction::Choose { .. }]) {
        return !body.is_empty()
            && body
                .iter()
                .all(|effect| matches!(effect, IRAction::Create { .. }));
    }
    let has_create = body
        .iter()
        .any(|effect| matches!(effect, IRAction::Create { .. }));
    has_create
        && body.iter().all(|effect| match effect {
            IRAction::Create { .. } => true,
            IRAction::Apply {
                target, refs, args, ..
            } => {
                let Some(crate::ir::types::IRType::Entity { .. }) = action
                    .params
                    .iter()
                    .find(|param| param.name == *target)
                    .map(|param| &param.ty)
                else {
                    return false;
                };
                refs.is_empty()
                    && args
                        .iter()
                        .all(|arg| super::routing_expr_supported(arg, &action.params))
            }
            _ => false,
        })
}

fn bind_arguments(
    callee: &IRSystemAction,
    args: &[IRExpr],
    ctx: &CommandExprCtx<'_>,
) -> Result<HashMap<String, SmtValue>, String> {
    if callee.params.len() != args.len() {
        return Err("scene delegated command argument count mismatch".to_owned());
    }
    let mut params = HashMap::new();
    for (param, arg) in callee.params.iter().zip(args) {
        let (value, constraints) = crate::verify::property::encode_prop_value_with_ctx(
            ctx.pool,
            ctx.vctx,
            ctx.defs,
            ctx.property,
            arg,
            ctx.step,
        )?;
        if !constraints.is_empty() {
            return Err(
                "scene delegated arguments require unsupported witness constraints".to_owned(),
            );
        }
        if params.insert(param.name.clone(), value).is_some() {
            return Err("scene delegated command has duplicate parameters".to_owned());
        }
    }
    Ok(params)
}

/// There are no mutations before the leaf creates, so every guard and argument
/// reads the event pre-state. Each call receives a fresh parameter environment.
pub(super) fn prepare_delegation(
    path: &[&IRSystemAction],
    ctx: &CommandExprCtx<'_>,
    params: &mut HashMap<String, SmtValue>,
) -> Result<IRSystemAction, String> {
    let mut prepared = path[0].clone();
    let mut locals = params.clone();
    let mut guards = Vec::new();
    for (index, frame) in path.iter().enumerate() {
        let mut property = crate::verify::property::PropertyCtx::new()
            .with_store_ranges(ctx.property.store_ranges.clone());
        property.locals.clone_from(&locals);
        let frame_ctx = CommandExprCtx {
            property: &property,
            ..*ctx
        };
        let guard = super::materialize_store_queries(&frame.guard, &frame_ctx, &mut locals)?;
        guards.push(crate::verify::harness::try_encode_guard_expr(
            ctx.pool,
            ctx.vctx,
            &guard,
            &locals,
            &HashMap::new(),
            ctx.step,
        )?);
        if let Some(callee) = path.get(index + 1) {
            let [IRAction::CrossCall { args, .. }] = frame.body.as_slice() else {
                return Err("invalid scene delegation path".to_owned());
            };
            locals = bind_arguments(callee, args, &frame_ctx)?;
        } else {
            prepared.params.clone_from(&frame.params);
            prepared.body = creation_body(frame).to_vec();
            if let [IRAction::Choose {
                var,
                entity,
                filter,
                ..
            }] = frame.body.as_slice()
            {
                guards.push(super::selection::prepare(
                    var,
                    entity,
                    filter,
                    &mut prepared.body,
                    &frame_ctx,
                    &mut locals,
                )?);
            } else {
                super::materialize_create_initializers(
                    &mut prepared.body,
                    &frame_ctx,
                    &mut locals,
                )?;
            }
        }
    }
    prepared.guard = super::bind_boolean(
        crate::verify::smt::bool_and(&guards.iter().collect::<Vec<_>>()),
        &path[0].guard,
        &mut locals,
    );
    *params = locals;
    Ok(prepared)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::verify::{
        context::VerifyContext,
        defenv::DefEnv,
        harness,
        property::PropertyCtx,
        smt::{self, AbideSolver, SatResult},
    };

    #[test]
    fn scene_chosen_initializers_bind_one_active_pre_state_member() {
        let ir = crate::verify::tests::lower_source_file(
            "chosen.ab",
            r"
module T;
entity Item { value: int; tag: int; }
system Items {
 command copy() = { choose selected: Item where selected.value > 0 {
  create Item { value = selected.value; tag = selected.tag; }
  create Item { value = selected.value; tag = selected.tag; }
 } }
}
",
        );
        let pool = harness::create_slot_pool_with_systems(
            &ir.entities,
            &HashMap::from([("Item".to_owned(), 2)]),
            1,
            &ir.systems,
        )
        .expect("valid test encoding");
        let vctx = VerifyContext::from_ir(&ir);
        let defs = DefEnv::from_ir(&ir);
        let property = PropertyCtx::new();
        for (step, first, second, expected) in [
            (0, (3, 30), (3, 30), SatResult::Sat),
            (0, (7, 70), (7, 70), SatResult::Sat),
            (0, (3, 70), (3, 70), SatResult::Unsat),
            (0, (3, 30), (7, 70), SatResult::Unsat),
            (1, (7, 70), (7, 70), SatResult::Unsat),
            (1, (9, 90), (9, 90), SatResult::Sat),
        ] {
            let ctx = CommandExprCtx {
                pool: &pool,
                vctx: &vctx,
                defs: &defs,
                property: &property,
                step,
            };
            let mut params = HashMap::new();
            let prepared =
                prepare_delegation(&[&ir.systems[0].actions[0]], &ctx, &mut params).unwrap();
            let solver = AbideSolver::new();
            for (slot, t, active, value, tag) in [
                (0, 0, true, 3, 30),
                (1, 0, true, 7, 70),
                (0, 1, true, 9, 90),
                (1, 1, false, 7, 70),
            ] {
                for (actual, expected) in [
                    (
                        pool.active_at("Item", slot, t).unwrap(),
                        smt::bool_val(active),
                    ),
                    (
                        pool.field_at("Item", slot, "value", t).unwrap(),
                        smt::int_val(value),
                    ),
                    (
                        pool.field_at("Item", slot, "tag", t).unwrap(),
                        smt::int_val(tag),
                    ),
                ] {
                    solver.assert(smt::smt_eq(actual, &expected).unwrap());
                }
            }
            solver.assert(
                harness::try_encode_guard_expr(
                    &pool,
                    &vctx,
                    &prepared.guard,
                    &params,
                    &HashMap::new(),
                    step,
                )
                .unwrap(),
            );
            let mut values_ctx = PropertyCtx::new();
            values_ctx.locals = params;
            for (effect, pair) in prepared.body.iter().zip([first, second]) {
                let IRAction::Create { fields, .. } = effect else {
                    panic!("create")
                };
                for (field, expected) in fields.iter().zip([pair.0, pair.1]) {
                    let (value, constraints) = crate::verify::property::encode_prop_value_with_ctx(
                        &pool,
                        &vctx,
                        &defs,
                        &values_ctx,
                        &field.value,
                        step,
                    )
                    .unwrap();
                    for constraint in constraints {
                        solver.assert(constraint);
                    }
                    solver.assert(smt::smt_eq(&value, &smt::int_val(expected)).unwrap());
                }
            }
            assert_eq!(
                solver.check(),
                expected,
                "step {step}: {first:?}, {second:?}"
            );
        }
    }

    fn calls_ir() -> crate::ir::types::IRProgram {
        crate::verify::tests::lower_source_file(
            "calls.ab",
            r"
module T;
entity Item { present: bool = true; }
system Items(target: Store<Item>) {
 command make(a: int, b: int) when a < b = { create Item in target { present = (a == 7); } }
 command middle(a: int, b: int) = { Items::make(b, a); }
 command add() = { Items::middle(9, 7); }
}
",
        )
    }

    #[test]
    fn scene_creation_path_follows_single_calls_and_rejects_cycles_and_mixed_bodies() {
        use crate::ir::types::IRAction;
        let mut ir = calls_ir();
        let system = &ir.systems[0];
        let root = system.actions.iter().find(|a| a.name == "add").unwrap();
        let path = creation_path(system, root).unwrap();
        assert_eq!(
            path.iter().map(|a| a.name.as_str()).collect::<Vec<_>>(),
            ["add", "middle", "make"]
        );
        let index = system
            .actions
            .iter()
            .position(|a| a.name == "make")
            .unwrap();
        ir.systems[0].actions[index].body = vec![IRAction::CrossCall {
            system: "Items".to_owned(),
            command: "add".to_owned(),
            args: vec![],
        }];
        let system = &ir.systems[0];
        let root = system.actions.iter().find(|a| a.name == "add").unwrap();
        assert!(creation_path(system, root).is_none());
        let mut ir = calls_ir();
        let leaf = &mut ir.systems[0].actions[index];
        leaf.body.push(IRAction::CrossCall {
            system: "Items".to_owned(),
            command: "add".to_owned(),
            args: vec![],
        });
        let system = &ir.systems[0];
        assert!(creation_path(system, &system.actions[2]).is_none());
    }

    #[test]
    fn scene_nested_arguments_are_simultaneous_and_local_to_the_callee() {
        use crate::ir::types::IRAction;
        let ir = calls_ir();
        let system = &ir.systems[0];
        let callee = &system.actions[0];
        let [IRAction::CrossCall { args, .. }] = system.actions[1].body.as_slice() else {
            panic!("call")
        };
        let pool = harness::create_slot_pool_with_systems(
            &ir.entities,
            &HashMap::from([("Item".to_owned(), 1)]),
            1,
            &ir.systems,
        )
        .expect("valid test encoding");
        let vctx = VerifyContext::from_ir(&ir);
        let defs = DefEnv::from_ir(&ir);
        let property = PropertyCtx::new()
            .with_local("a", smt::int_val(9))
            .with_local("b", smt::int_val(7))
            .with_local("caller_only", smt::int_val(42));
        let ctx = CommandExprCtx {
            pool: &pool,
            vctx: &vctx,
            defs: &defs,
            property: &property,
            step: 0,
        };
        let params = bind_arguments(callee, args, &ctx).unwrap();
        let solver = AbideSolver::new();
        solver.assert(smt::smt_eq(&params["a"], &smt::int_val(7)).unwrap());
        solver.assert(smt::smt_eq(&params["b"], &smt::int_val(9)).unwrap());
        assert_eq!(
            solver.check(),
            SatResult::Sat,
            "arguments must read the original caller scope"
        );
        assert_eq!(params.len(), 2, "caller locals cannot leak into callee");
        assert!(bind_arguments(callee, &args[..1], &ctx).is_err());
    }
    #[test]
    fn scene_creation_path_accepts_distinct_entity_creates_at_the_leaf() {
        let ir = crate::verify::tests::lower_source_file(
            "compound_path.ab",
            r"
module T;
entity Item { present: bool = true; }
entity Audit { recorded: bool = true; }
system Items(items: Store<Item>, audits: Store<Audit>) {
 command make() = { create Item in items {} create Audit in audits {} }
 command add() = { Items::make(); }
}
",
        );
        let system = &ir.systems[0];
        let path = creation_path(system, &system.actions[1]);
        assert_eq!(
            path.map(|path| path
                .iter()
                .map(|action| action.name.as_str())
                .collect::<Vec<_>>()),
            Some(vec!["add", "make"])
        );
    }
    #[test]
    fn scene_creation_path_accepts_repeated_parameter_updates() {
        let mut ir = crate::verify::tests::lower_source_file(
            "mixed.ab",
            r"
module T;
entity Item { value: int = 0; action mark() = { value' = 1; } }
entity Marker { done: bool = false; action mark() = { done' = true; } }
system Items(target: Store<Item>) {
 command add(m: Marker) = { m.mark(); create Item in target {} }
}
",
        );
        let system = &ir.systems[0];
        assert!(
            creation_path(system, &system.actions[0]).is_some(),
            "disjoint parameter update is supported"
        );
        ir.systems[0].actions[0].params[0].ty = crate::ir::types::IRType::Entity {
            name: "Item".to_owned(),
        };
        let system = &ir.systems[0];
        assert!(
            creation_path(system, &system.actions[0]).is_some(),
            "one update may share its entity type with creates"
        );
        ir.systems[0].actions[0].params[0].ty = crate::ir::types::IRType::Entity {
            name: "Marker".to_owned(),
        };
        let apply = ir.systems[0].actions[0].body[0].clone();
        ir.systems[0].actions[0].body.push(apply);
        let system = &ir.systems[0];
        assert!(
            creation_path(system, &system.actions[0]).is_some(),
            "repeated updates use sequential action composition and joint framing"
        );
    }
    #[test]
    fn scene_creation_path_accepts_only_matching_entity_parameter_forwarding() {
        let ir = crate::verify::tests::lower_source_file(
            "entity_calls.ab",
            r"
module T;
entity Item { value: int = 0; }
entity Marker { done: bool = false; action mark() = { done' = true; } }
system Items(target: Store<Item>) {
 command make(m: Marker, n: int) = { m.mark(); create Item in target { value = n; } }
 command add(m: Marker, n: int) = { Items::make(m, n); }
}
",
        );
        let system = &ir.systems[0];
        assert!(
            creation_path(system, &system.actions[1]).is_some(),
            "declared entity parameters can be forwarded"
        );
        // A slot number alone is not an entity reference of the expected type.
        let mut wrong_type = ir.clone();
        wrong_type.systems[0].actions[1].params[0].ty = crate::ir::types::IRType::Entity {
            name: "Item".to_owned(),
        };
        let system = &wrong_type.systems[0];
        assert!(creation_path(system, &system.actions[1]).is_none());
        let mut scalar = ir.clone();
        scalar.systems[0].actions[1].params[0].ty = crate::ir::types::IRType::Int;
        let system = &scalar.systems[0];
        assert!(creation_path(system, &system.actions[1]).is_none());
        let mut undeclared = ir.clone();
        undeclared.systems[0].actions[1].params.remove(0);
        let system = &undeclared.systems[0];
        assert!(creation_path(system, &system.actions[1]).is_none());
        let mut expression = ir;
        let IRAction::CrossCall { args, .. } = &mut expression.systems[0].actions[1].body[0] else {
            panic!("call")
        };
        args[0] = args[1].clone();
        let system = &expression.systems[0];
        assert!(creation_path(system, &system.actions[1]).is_none());
    }
}

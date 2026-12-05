//! A field with an unconstrained initial identity, no writes and no reads
//! is independent of the transition graph. Every projected run lifts by
//! choosing an arbitrary value for each such field, including equal values.
//! The enabled events, their fairness and the checked observations are unchanged.

use crate::ir::types::{IRAction, IRExpr, IRField, IRProgram, IRType, IRVerify};
use std::collections::HashSet;

fn candidate(field: &IRField) -> bool {
    field.ty == IRType::Identity
        && !field.is_identity
        && field.default.is_none()
        && field.initial_constraint.is_none()
}

// Accept only constructs for which all field reads are explicit. In particular,
// calls into user functions and record/pattern destructuring need their own
// dependency analysis. An unrecognized node delegates to the original route.
fn independent(expr: &IRExpr, fields: &HashSet<&str>) -> bool {
    let simple_domain = |ty: &IRType| {
        matches!(
            ty,
            IRType::Int | IRType::Bool | IRType::Entity { .. } | IRType::Enum { .. }
        )
    };
    match expr {
        IRExpr::Forall { domain, .. } | IRExpr::SetComp { domain, .. }
            if !simple_domain(domain) =>
        {
            return false
        }
        IRExpr::RelComp { bindings, .. } if !bindings.iter().all(|b| simple_domain(&b.domain)) => {
            return false
        }
        IRExpr::BinOp { op, right, .. }
            if op == "OpRelationField" && !matches!(right.as_ref(), IRExpr::Var { .. }) =>
        {
            return false
        }
        IRExpr::Var { name, .. } if fields.contains(name.rsplit("::").next().unwrap_or(name)) => {
            return false
        }
        IRExpr::Field { field, .. } if fields.contains(field.as_str()) => return false,
        IRExpr::Var { .. }
        | IRExpr::Field { .. }
        | IRExpr::Lit { .. }
        | IRExpr::Ctor { .. }
        | IRExpr::BinOp { .. }
        | IRExpr::UnOp { .. }
        | IRExpr::Always { .. }
        | IRExpr::Eventually { .. }
        | IRExpr::Until { .. }
        | IRExpr::SetComp { .. }
        | IRExpr::RelComp { .. }
        | IRExpr::Forall { .. }
        | IRExpr::SetLit { .. }
        | IRExpr::Tuple { .. } => (),
        _ => return false,
    }
    let mut ok = true;
    expr.for_each_child(&mut |child| ok = ok && independent(child, fields));
    ok
}

fn independent_action(action: &IRAction, fields: &HashSet<&str>) -> bool {
    match action {
        IRAction::Choose { filter, ops, .. } => {
            independent(filter, fields) && ops.iter().all(|op| independent_action(op, fields))
        }
        IRAction::Create {
            fields: updates, ..
        } => updates.iter().all(|update| {
            !fields.contains(update.name.as_str()) && independent(&update.value, fields)
        }),
        IRAction::Apply { args, .. } => args.iter().all(|arg| independent(arg, fields)),
        _ => false,
    }
}

/// Return the reduced program only for the store-and-atomic-action fragment
/// whose observations and entire transition relation have been checked here.
pub(super) fn project(ir: &IRProgram, verify: &IRVerify) -> Option<IRProgram> {
    let fields: HashSet<_> = ir
        .entities
        .iter()
        .flat_map(|e| &e.fields)
        .filter(|f| candidate(f))
        .map(|f| f.name.as_str())
        .collect();
    if fields.is_empty() || ir.require_atomic_operations().is_err()
        || !ir.interfaces.is_empty() || !ir.functions.is_empty() || !ir.constants.is_empty() || !ir.axioms.is_empty()
        || !ir.lemmas.is_empty() || !ir.theorems.is_empty()
        || !ir.types.iter().all(|d| matches!(&d.ty, IRType::Enum {variants, ..} if variants.iter().all(|v| v.fields.is_empty())))
        || !verify.initial_constraints.iter().chain(&verify.asserts).all(|expr| independent(expr, &fields))
    {
        return None;
    }
    for entity in &ir.entities {
        if !entity.derived_fields.is_empty()
            || !entity.fsm_decls.is_empty()
            || !entity.invariants.is_empty()
            || !entity.fields.iter().all(|f| {
                candidate(f)
                    || (!fields.contains(f.name.as_str())
                        && matches!(f.ty, IRType::Enum { .. } | IRType::Bool | IRType::Int)
                        && f.initial_constraint.is_none()
                        && f.default.as_ref().is_none_or(|e| independent(e, &fields)))
            })
        {
            return None;
        }
        for action in &entity.transitions {
            if !action.params.is_empty()
                || !action.refs.is_empty()
                || action.process_body.is_some()
                || !action
                    .preconditions
                    .iter()
                    .chain(&action.param_domains)
                    .chain(&action.postcondition)
                    .chain([&action.guard])
                    .all(|e| independent(e, &fields))
                || !action
                    .updates
                    .iter()
                    .all(|u| !fields.contains(u.field.as_str()) && independent(&u.value, &fields))
            {
                return None;
            }
        }
    }
    for system in &ir.systems {
        if !system.fields.is_empty()
            || !system.procs.is_empty()
            || !system.let_bindings.is_empty()
            || !system.fsm_decls.is_empty()
            || !system.invariants.is_empty()
            || !system.derived_fields.is_empty()
            || !system.queries.is_empty()
            || !system.preds.is_empty()
        {
            return None;
        }
        for cmd in &system.commands {
            if !cmd.params.is_empty()
                || cmd.return_type.is_some()
                || !cmd
                    .guards
                    .iter()
                    .chain(&cmd.preconditions)
                    .all(|e| independent(e, &fields))
            {
                return None;
            }
        }
        for action in &system.actions {
            if !action.params.is_empty()
                || !action
                    .preconditions
                    .iter()
                    .chain(&action.param_domains)
                    .chain(&action.postcondition)
                    .chain(&action.return_expr)
                    .chain([&action.guard])
                    .all(|e| independent(e, &fields))
                || !action.body.iter().all(|op| independent_action(op, &fields))
            {
                return None;
            }
        }
    }
    let mut reduced = ir.clone();
    for entity in &mut reduced.entities {
        entity.fields.retain(|f| !candidate(f));
    }
    Some(reduced)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::verify::tests::lower_source_file;

    #[test]
    fn identity_projection_refuses_reads_writes_guards_and_effective_assertions() {
        let original = include_str!("../../tests/fixtures/tutorial/job-progress.ab");
        let ir = lower_source_file("jobs.ab", original);
        assert!(project(&ir, &ir.verifies[0]).is_some());
        for (text, change) in [
            ("job.status == @Queued {", "job.id == job.id {"),
            ("when status == @Queued", "when id == id"),
            ("status' = @Running;", "id' = id;"),
            (
                "create Job {}",
                "choose j: Job where true { create Job { id = j.id; } }",
            ),
        ] {
            let source = original.replace(text, change);
            assert_ne!(source, original);
            let edited = lower_source_file("observed.ab", &source);
            assert!(project(&edited, &edited.verifies[0]).is_none(), "{change}");
        }
        let observed =
            original.replace("job.status == @Queued implies", "job.id == job.id implies");
        let edited = lower_source_file("effective.ab", &observed);
        assert!(project(&ir, &edited.verifies[0]).is_none());
        let fs = include_str!("../../tests/fixtures/tutorial/filesystem-comprehensions.ab");
        let observed = fs
            .replace("n.name) |", "n.id) |")
            .replace("FsNode::name", "FsNode::id");
        let edited = lower_source_file("field_relation.ab", &observed);
        assert!(project(&edited, &edited.verifies[2]).is_none());
    }
}

//! A deliberately narrow bridge from imperative bodies to pure transition terms.
//!
//! A Hoare post-state alone is an overapproximation and cannot define scenes or
//! concrete counterexamples. Publish only a complete result equality, proved
//! against the original terminating body for *every* typed input. In particular,
//! do not export a domain-conditional summary into transition encoders that do
//! not yet discharge call-site preconditions. Original contracts remain intact.

use std::collections::HashSet;

use crate::ir::types::{IRExpr, IRFunction, IRType};

use super::{context::VerifyContext, defenv::DefEnv, fn_verify, walkers};

pub(super) fn prove(function: &IRFunction, vctx: &VerifyContext, defs: &DefEnv) -> Option<IRExpr> {
    let entry = defs.get(&function.name)?;
    if !walkers::contains_imperative(&entry.body) {
        return None;
    }
    let params: HashSet<_> = entry.params.iter().map(|(name, _)| name.clone()).collect();
    if params.contains("result")
        || !entry.params.iter().all(|(_, ty)| scalar(ty))
        || !total_body(&entry.body, &params)
        || !super::defenv::free_vars(&entry.body).is_subset(&params)
    {
        return None;
    }
    let (equality, value) = function.ensures.iter().find_map(|ensures| {
        let IRExpr::BinOp {
            op, left, right, ..
        } = ensures
        else {
            return None;
        };
        if op != "OpEq" {
            return None;
        }
        let value = if matches!(left.as_ref(), IRExpr::Var { name, .. } if name == "result") {
            right.as_ref()
        } else if matches!(right.as_ref(), IRExpr::Var { name, .. } if name == "result") {
            left.as_ref()
        } else {
            return None;
        };
        (pure(value) && super::defenv::free_vars(value).is_subset(&params))
            .then_some((ensures, value))
    })?;

    // This is an additional equivalence obligation, not a weakening of the
    // user's contract. Its failure leaves the original unsupported body intact.
    // Parameter mutation is excluded below because ensures uses the post-body
    // environment, whereas the replacement expression uses call-entry values.
    let mut equivalence = function.clone();
    equivalence.requires.clear();
    equivalence.ensures = vec![equality.clone()];
    fn_verify::verify_single_fn_contract(&equivalence, vctx, defs).ok()?;
    Some(value.clone())
}

fn scalar(ty: &IRType) -> bool {
    matches!(ty, IRType::Int | IRType::Real | IRType::Bool)
}

/// Closed, total expression fragment. Calls, axioms, collections, division,
/// floating point and admissions deliberately require a future extension with
/// their own exactness/definedness evidence; unknown nodes fail closed.
fn pure(expr: &IRExpr) -> bool {
    match expr {
        IRExpr::Lit { ty, .. } | IRExpr::Var { ty, .. } => scalar(ty),
        IRExpr::BinOp {
            op,
            left,
            right,
            ty,
            ..
        } => {
            matches!(
                op.as_str(),
                "OpAdd"
                    | "OpSub"
                    | "OpMul"
                    | "OpEq"
                    | "OpNEq"
                    | "OpLt"
                    | "OpLe"
                    | "OpGt"
                    | "OpGe"
                    | "OpAnd"
                    | "OpOr"
                    | "OpImplies"
                    | "OpIff"
            ) && scalar(ty)
                && pure(left)
                && pure(right)
        }
        IRExpr::UnOp {
            op, operand, ty, ..
        } => matches!(op.as_str(), "OpNeg" | "OpNot") && scalar(ty) && pure(operand),
        IRExpr::IfElse {
            cond,
            then_body,
            else_body: Some(other),
            ..
        } => pure(cond) && pure(then_body) && pure(other),
        IRExpr::Let { bindings, body, .. } => {
            bindings.iter().all(|b| scalar(&b.ty) && pure(&b.expr)) && pure(body)
        }
        IRExpr::Block { exprs, .. } => !exprs.is_empty() && exprs.iter().all(pure),
        _ => false,
    }
}

fn total_body(expr: &IRExpr, params: &HashSet<String>) -> bool {
    match expr {
        // Terminated statements explicitly produce unit. This permits that
        // inert result, not arbitrary tuple values or skipped computations:
        // enclosing blocks still check every expression and the equivalence
        // obligation still proves the original body's exact scalar result.
        IRExpr::Tuple { elements, ty, .. } => {
            elements.is_empty() && matches!(ty, IRType::Tuple { elements } if elements.is_empty())
        }
        IRExpr::VarDecl {
            name,
            ty,
            init,
            rest,
            ..
        } => !params.contains(name) && scalar(ty) && pure(init) && total_body(rest, params),
        IRExpr::BinOp {
            op, left, right, ..
        } if op == "OpAssign" => {
            matches!(left.as_ref(), IRExpr::Var { name, ty, .. } if !params.contains(name) && scalar(ty))
                && pure(right)
        }
        IRExpr::Block { exprs, .. } => {
            !exprs.is_empty() && exprs.iter().all(|e| total_body(e, params))
        }
        IRExpr::IfElse {
            cond,
            then_body,
            else_body,
            ..
        } => {
            pure(cond)
                && total_body(then_body, params)
                && else_body.as_ref().is_none_or(|e| total_body(e, params))
        }
        IRExpr::While {
            cond,
            invariants,
            decreases,
            body,
            ..
        } => {
            pure(cond)
                && invariants.iter().all(pure)
                && decreases.as_ref().is_some_and(|d| {
                    !d.star && !d.measures.is_empty() && d.measures.iter().all(pure)
                })
                && total_body(body, params)
        }
        IRExpr::Assert { expr, .. } => pure(expr),
        _ => pure(expr),
    }
}

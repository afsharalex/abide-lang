//! Checked contract summaries for non-recursive imperative functions.
//!
//! A summary is published only after the function's complete contract proof
//! succeeded without admissions, every loop carries a checked non-wildcard
//! termination measure, and its postconditions describe entry parameters
//! (the body does not assign them). A call site may then use an
//! uninterpreted result constrained by `requires(args) => ensures(args, r)`.
//! The implication keeps the summary conditional on its proved domain; the
//! call's precondition remains a separate caller obligation.
//!
//! Summaries are consulted only inside function-contract proofs. System,
//! scene and replay encodings keep executing actual bodies, so an abstract
//! result can never be presented as a concrete transition or witness.

use std::collections::HashMap;
use std::rc::Rc;

use super::{defenv, encode, fn_verify, smt, walkers};
use crate::ir::types::{IRExpr, IRFunction};

#[derive(Debug)]
pub(super) struct CheckedSummary {
    function: IRFunction,
    result: SummaryResult,
}

/// Uninterpreted result of a deterministic checked function. Nullary
/// functions use one constant; some backends reject empty function domains.
#[derive(Debug)]
enum SummaryResult {
    Constant(smt::Dynamic),
    Function(smt::FuncDecl),
}

/// Whether a successfully checked function may be reused through its contract.
/// The caller must additionally establish that its proof succeeded without an
/// admission; this predicate covers the remaining structural conditions.
pub(super) fn eligible(function: &IRFunction, defs: &defenv::DefEnv) -> bool {
    let Some(entry) = defs.get(&function.name) else {
        return false;
    };
    !function.is_atomic_computation
        && function.prop_target.is_none()
        && !function.ensures.is_empty()
        && !super::recursive::is_recursive(function)
        && !entry.params.iter().any(|(name, _)| name == "result")
        // Loop-free bodies are always expanded exactly; no summary is needed.
        && contains_loop(&entry.body)
        && !walkers::body_contains_assume(&entry.body)
        && !walkers::body_contains_sorry(&entry.body)
        && !walkers::body_contains_todo(&entry.body)
        && every_loop_has_measure(&entry.body)
        && !assigns_any(&entry.body, &entry.params)
}

pub(super) fn register(function: &IRFunction, defs: &defenv::DefEnv) -> Result<(), String> {
    let entry = defs
        .get(&function.name)
        .ok_or_else(|| "checked definition does not exist".to_owned())?;
    let sorts: Vec<_> = entry
        .params
        .iter()
        .map(|(_, ty)| smt::ir_type_to_sort(ty))
        .collect::<Result<Vec<_>, _>>()?;
    let domain: Vec<_> = sorts.iter().collect();
    let range = smt::ir_type_to_sort(&fn_verify::extract_return_type(&function.ty))?;
    static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let id = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let name = format!("__checked_summary_{id}");
    let result = if domain.is_empty() {
        SummaryResult::Constant(smt::dynamic_fresh(&name, &range))
    } else {
        SummaryResult::Function(smt::func_decl(&name, &domain, &range))
    };
    defs.checked_summaries.borrow_mut().insert(
        function.name.clone(),
        Rc::new(CheckedSummary {
            function: function.clone(),
            result,
        }),
    );
    Ok(())
}

/// Encode a fully applied call through its checked summary. Returns `None`
/// when the callee has no summary or the context is not a contract proof.
pub(super) fn encode_call(
    expr: &IRExpr,
    scope: encode::PureEncodingScope<'_>,
) -> Result<Option<smt::SmtValue>, String> {
    if scope.precheck.is_none() {
        return Ok(None);
    }
    let Some((name, args)) = defenv::decompose_app_chain_public(expr) else {
        return Ok(None);
    };
    let Some(summary) = scope.defs.checked_summaries.borrow().get(&name).cloned() else {
        return Ok(None);
    };
    let entry = scope
        .defs
        .get(&name)
        .ok_or_else(|| format!("missing definition '{name}'"))?;
    if args.len() != entry.params.len() {
        return Ok(None);
    }
    let values = args
        .iter()
        .map(|arg| {
            encode::encode_pure_expr_inner(arg, scope.env, scope.vctx, scope.defs, scope.precheck)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let dynamics: Vec<_> = values.iter().map(smt::SmtValue::to_dynamic).collect();
    let refs: Vec<_> = dynamics.iter().collect();
    let applied = match &summary.result {
        SummaryResult::Constant(constant) => constant.clone(),
        SummaryResult::Function(declaration) => smt::func_decl_apply(declaration, &refs),
    };
    let result = smt::dynamic_to_typed_value(
        applied,
        &fn_verify::extract_return_type(&summary.function.ty),
    );
    let mut env: HashMap<_, _> = entry
        .params
        .iter()
        .zip(&values)
        .map(|((param, _), value)| (param.clone(), value.clone()))
        .collect();
    let requirements = entry
        .requires
        .iter()
        .map(|req| encode::encode_pure_expr(req, &env, scope.vctx, scope.defs)?.to_bool())
        .collect::<Result<Vec<_>, String>>()?;
    let domain = smt::bool_and(&requirements.iter().collect::<Vec<_>>());
    env.insert("result".to_owned(), result.clone());
    for postcondition in &summary.function.ensures {
        let postcondition =
            encode::encode_pure_expr(postcondition, &env, scope.vctx, scope.defs)?.to_bool()?;
        fn_verify::push_lambda_axiom(smt::bool_implies(&domain, &postcondition));
    }
    Ok(Some(result))
}

/// Whether an expansion still contains a loop that pure encoding cannot run.
pub(super) fn contains_loop(expr: &IRExpr) -> bool {
    any_subexpr(expr, &|e| matches!(e, IRExpr::While { .. }))
}

fn every_loop_has_measure(expr: &IRExpr) -> bool {
    !any_subexpr(expr, &|e| {
        matches!(e, IRExpr::While { decreases, .. }
            if decreases.as_ref().is_none_or(|dec| dec.star || dec.measures.is_empty()))
    })
}

fn assigns_any(expr: &IRExpr, params: &[(String, crate::ir::types::IRType)]) -> bool {
    any_subexpr(expr, &|e| match e {
        IRExpr::BinOp { op, left, .. } if op == "OpAssign" => match left.as_ref() {
            IRExpr::Var { name, .. } => params.iter().any(|(param, _)| param == name),
            // Unknown assignment targets are not entry-relative.
            _ => true,
        },
        _ => false,
    })
}

fn any_subexpr(expr: &IRExpr, predicate: &dyn Fn(&IRExpr) -> bool) -> bool {
    if predicate(expr) {
        return true;
    }
    let mut found = false;
    for_each_child(expr, &mut |child| {
        found = found || any_subexpr(child, predicate);
    });
    found
}

pub(super) fn for_each_child<'a>(expr: &'a IRExpr, visit: &mut dyn FnMut(&'a IRExpr)) {
    match expr {
        IRExpr::Lit { .. } | IRExpr::Var { .. } | IRExpr::Sorry { .. } | IRExpr::Todo { .. } => {}
        IRExpr::Ctor { args, .. } => args.iter().for_each(|(_, arg)| visit(arg)),
        IRExpr::BinOp { left, right, .. }
        | IRExpr::Until { left, right, .. }
        | IRExpr::Since { left, right, .. } => {
            visit(left);
            visit(right);
        }
        IRExpr::UnOp { operand: e, .. }
        | IRExpr::Lam { body: e, .. }
        | IRExpr::Forall { body: e, .. }
        | IRExpr::Exists { body: e, .. }
        | IRExpr::One { body: e, .. }
        | IRExpr::Lone { body: e, .. }
        | IRExpr::Field { expr: e, .. }
        | IRExpr::Prime { expr: e, .. }
        | IRExpr::Always { body: e, .. }
        | IRExpr::Eventually { body: e, .. }
        | IRExpr::Historically { body: e, .. }
        | IRExpr::Once { body: e, .. }
        | IRExpr::Previously { body: e, .. }
        | IRExpr::Card { expr: e, .. }
        | IRExpr::Assert { expr: e, .. }
        | IRExpr::Assume { expr: e, .. } => visit(e),
        IRExpr::App { func, arg, .. } => {
            visit(func);
            visit(arg);
        }
        IRExpr::Let { bindings, body, .. } => {
            bindings.iter().for_each(|binding| visit(&binding.expr));
            visit(body);
        }
        IRExpr::Aggregate {
            body, in_filter, ..
        } => {
            visit(body);
            if let Some(filter) = in_filter {
                visit(filter);
            }
        }
        IRExpr::Saw { args, .. } => args.iter().flatten().for_each(|arg| visit(arg)),
        IRExpr::Match {
            scrutinee, arms, ..
        } => {
            visit(scrutinee);
            for arm in arms {
                if let Some(guard) = &arm.guard {
                    visit(guard);
                }
                visit(&arm.body);
            }
        }
        IRExpr::Choose { predicate, .. } => {
            if let Some(predicate) = predicate {
                visit(predicate);
            }
        }
        IRExpr::MapUpdate {
            map, key, value, ..
        } => {
            visit(map);
            visit(key);
            visit(value);
        }
        IRExpr::Index { map, key, .. } => {
            visit(map);
            visit(key);
        }
        IRExpr::SetLit { elements, .. }
        | IRExpr::SeqLit { elements, .. }
        | IRExpr::Tuple { elements, .. }
        | IRExpr::Block {
            exprs: elements, ..
        } => {
            for element in elements {
                visit(element);
            }
        }
        IRExpr::MapLit { entries, .. } => entries.iter().for_each(|(key, value)| {
            visit(key);
            visit(value);
        }),
        IRExpr::SetComp {
            source,
            filter,
            projection,
            ..
        } => {
            if let Some(source) = source {
                visit(source);
            }
            visit(filter);
            if let Some(projection) = projection {
                visit(projection);
            }
        }
        IRExpr::RelComp {
            projection,
            bindings,
            filter,
            ..
        } => {
            visit(projection);
            for binding in bindings {
                if let Some(source) = &binding.source {
                    visit(source);
                }
            }
            visit(filter);
        }
        IRExpr::VarDecl { init, rest, .. } => {
            visit(init);
            visit(rest);
        }
        IRExpr::While {
            cond,
            invariants,
            decreases,
            body,
            ..
        } => {
            visit(cond);
            for invariant in invariants {
                visit(invariant);
            }
            if let Some(dec) = decreases {
                for measure in &dec.measures {
                    visit(measure);
                }
            }
            visit(body);
        }
        IRExpr::IfElse {
            cond,
            then_body,
            else_body,
            ..
        } => {
            visit(cond);
            visit(then_body);
            if let Some(other) = else_body {
                visit(other);
            }
        }
    }
}

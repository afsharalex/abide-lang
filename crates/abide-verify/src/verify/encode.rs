//! Pure expression encoding — maps IR expressions to Z3 AST in a local variable environment.

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};

use super::smt::{AbideSolver, Bool, Dynamic, FuncDecl, SatResult, Sort};

use crate::ir::types::{IRExpr, IRType};

use super::collections;
use super::context::VerifyContext;
use super::defenv;
use super::smt::{self, SmtValue};
use super::walkers::dynamic_to_smt_value;

/// Counter for generating unique lambda function names.
static LAMBDA_COUNTER: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

thread_local! {
    static FN_PRECONDITION_FAILURE_SPAN: RefCell<Option<crate::span::Span>> =
        const { RefCell::new(None) };
}

pub(super) fn clear_fn_precondition_failure_span() {
    FN_PRECONDITION_FAILURE_SPAN.with(|span| *span.borrow_mut() = None);
}

pub(super) fn take_fn_precondition_failure_span() -> Option<crate::span::Span> {
    FN_PRECONDITION_FAILURE_SPAN.with(|span| span.borrow_mut().take())
}

fn record_fn_precondition_failure_span(span: Option<crate::span::Span>) {
    FN_PRECONDITION_FAILURE_SPAN.with(|slot| {
        let mut slot = slot.borrow_mut();
        if slot.is_none() {
            *slot = span;
        }
    });
}

// ── Z3 variable creation ────────────────────────────────────────────

pub(super) fn make_z3_var_from_smt(name: &str, template: &SmtValue) -> SmtValue {
    match template {
        SmtValue::Int(_) => smt::int_var(name),
        SmtValue::Bool(_) => smt::bool_var(name),
        SmtValue::Real(_) => smt::real_var(name),
        SmtValue::Float(_) => smt::float_var(name),
        SmtValue::Array(_) => {
            // For arrays/dynamic/func, fall back to int (best effort)
            smt::int_var(name)
        }
        SmtValue::Tuple { value, .. }
        | SmtValue::SeqUpdate { value, .. }
        | SmtValue::SeqView { value, .. } => {
            SmtValue::Dynamic(smt::dynamic_const(name, &smt::dynamic_sort(value)))
        }
        SmtValue::Dynamic(d) => SmtValue::Dynamic(smt::dynamic_const(name, &smt::dynamic_sort(d))),
        SmtValue::Func(_) => {
            // For arrays/dynamic/func, fall back to int (best effort)
            smt::int_var(name)
        }
    }
}

/// Create a Z3 variable for a given IR type.
/// Check that a function call's arguments satisfy the callee's preconditions.
pub(super) fn make_z3_var(name: &str, ty: &crate::ir::types::IRType) -> Result<SmtValue, String> {
    make_z3_var_ctx(name, ty, None)
}

pub(super) fn make_z3_bound_var_ctx(
    name: &str,
    ty: &crate::ir::types::IRType,
    vctx: Option<&VerifyContext>,
) -> Result<SmtValue, String> {
    use crate::ir::types::IRType;
    let sort = match ty {
        IRType::Enum {
            name: enum_name, ..
        } => vctx
            .and_then(|ctx| ctx.adt_sorts.get(enum_name))
            .map_or_else(smt::sort_int, |dt| dt.sort()),
        IRType::Refinement { base, .. } => return make_z3_bound_var_ctx(name, base, vctx),
        _ => smt::ir_type_to_sort(ty)?,
    };
    // A fresh constant is legal in an independent definedness query. Both
    // backends abstract that same constant when constructing the quantifier.
    Ok(dynamic_to_smt_value(smt::dynamic_fresh(name, &sort)))
}

pub(super) fn make_z3_var_ctx(
    name: &str,
    ty: &crate::ir::types::IRType,
    vctx: Option<&VerifyContext>,
) -> Result<SmtValue, String> {
    use crate::ir::types::IRType;
    match ty {
        IRType::Int | IRType::Identity | IRType::String => {
            super::solver::checked(super::solver::active_solver_family(), "term", || {
                Ok(smt::int_var(name))
            })
            .map_err(String::from)
        }
        IRType::Bool => Ok(smt::bool_var(name)),
        IRType::Real => Ok(smt::real_var(name)),
        IRType::Float => Ok(smt::float_var(name)),
        IRType::Enum {
            name: enum_name, ..
        } => {
            // Use ADT sort if the enum has constructor fields
            if let Some(ctx) = vctx {
                if let Some(dt) = ctx.adt_sorts.get(enum_name) {
                    let dt_sort = dt.sort();
                    let var = smt::dynamic_const(name, &dt_sort);
                    return Ok(SmtValue::Dynamic(var));
                }
            }
            Ok(smt::int_var(name))
        }
        IRType::Refinement { base, .. } => make_z3_var_ctx(name, base, vctx),
        IRType::Set { .. } | IRType::Map { .. } => smt::array_var(name, ty),
        IRType::Seq { element } => Ok(SmtValue::Dynamic(smt::dynamic_const(
            name,
            &smt::seq_sort(element)?,
        ))),
        IRType::Record {
            name: record_name,
            fields,
        } => Ok(SmtValue::Dynamic(smt::dynamic_const(
            name,
            &smt::record_sort(record_name, fields)?.sort(),
        ))),
        IRType::Tuple { elements } => Ok(SmtValue::Dynamic(smt::dynamic_const(
            name,
            &smt::tuple_sort(elements)?.sort(),
        ))),
        _ => Err(format!(
            "unsupported parameter type for fn contract verification: {ty:?}"
        )),
    }
}

fn expr_type(expr: &IRExpr) -> Option<&IRType> {
    match expr {
        IRExpr::Lit { ty, .. }
        | IRExpr::Var { ty, .. }
        | IRExpr::BinOp { ty, .. }
        | IRExpr::UnOp { ty, .. }
        | IRExpr::App { ty, .. }
        | IRExpr::Field { ty, .. }
        | IRExpr::Choose { ty, .. }
        | IRExpr::MapUpdate { ty, .. }
        | IRExpr::Index { ty, .. }
        | IRExpr::SetLit { ty, .. }
        | IRExpr::SeqLit { ty, .. }
        | IRExpr::Tuple { ty, .. }
        | IRExpr::MapLit { ty, .. }
        | IRExpr::SetComp { ty, .. } => Some(ty),
        IRExpr::Prime { expr, .. } => expr_type(expr),
        IRExpr::Let { body, .. } => expr_type(body),
        IRExpr::Ctor { .. } => None,
        _ => None,
    }
}

pub(crate) fn unqualify_ctor_name(ctor: &str) -> &str {
    ctor.rsplit_once("::").map_or(ctor, |(_, name)| name)
}

pub(crate) fn ctor_name_matches(enum_name: &str, declared_ctor: &str, candidate: &str) -> bool {
    declared_ctor == candidate
        || declared_ctor == unqualify_ctor_name(candidate)
        || format!("{enum_name}::{declared_ctor}") == candidate
}

fn expr_mentions_var(expr: &IRExpr, target: &str) -> bool {
    match expr {
        IRExpr::Var { name, .. } => name == target,
        IRExpr::Lit { .. } | IRExpr::Sorry { .. } | IRExpr::Todo { .. } => false,
        IRExpr::Prime { expr, .. }
        | IRExpr::Assert { expr, .. }
        | IRExpr::Assume { expr, .. }
        | IRExpr::Field { expr, .. }
        | IRExpr::Card { expr, .. }
        | IRExpr::UnOp { operand: expr, .. } => expr_mentions_var(expr, target),
        IRExpr::BinOp { left, right, .. }
        | IRExpr::Until { left, right, .. }
        | IRExpr::Since { left, right, .. } => {
            expr_mentions_var(left, target) || expr_mentions_var(right, target)
        }
        IRExpr::App { func, arg, .. } => {
            expr_mentions_var(func, target) || expr_mentions_var(arg, target)
        }
        IRExpr::Let { bindings, body, .. } => {
            bindings
                .iter()
                .any(|binding| expr_mentions_var(&binding.expr, target))
                || expr_mentions_var(body, target)
        }
        IRExpr::IfElse {
            cond,
            then_body,
            else_body,
            ..
        } => {
            expr_mentions_var(cond, target)
                || expr_mentions_var(then_body, target)
                || else_body
                    .as_ref()
                    .is_some_and(|body| expr_mentions_var(body, target))
        }
        IRExpr::Ctor { args, .. } => args.iter().any(|(_, arg)| expr_mentions_var(arg, target)),
        IRExpr::MapUpdate {
            map, key, value, ..
        } => {
            expr_mentions_var(map, target)
                || expr_mentions_var(key, target)
                || expr_mentions_var(value, target)
        }
        IRExpr::Index { map, key, .. } => {
            expr_mentions_var(map, target) || expr_mentions_var(key, target)
        }
        IRExpr::SetLit {
            elements: items, ..
        }
        | IRExpr::SeqLit {
            elements: items, ..
        }
        | IRExpr::Tuple {
            elements: items, ..
        } => items.iter().any(|item| expr_mentions_var(item, target)),
        IRExpr::MapLit { entries, .. } => entries
            .iter()
            .any(|(key, value)| expr_mentions_var(key, target) || expr_mentions_var(value, target)),
        _ => true,
    }
}

fn direct_choose_witness_expr<'a>(var: &str, predicate: &'a IRExpr) -> Option<&'a IRExpr> {
    let IRExpr::BinOp {
        op, left, right, ..
    } = predicate
    else {
        return None;
    };
    if op != "OpEq" {
        return None;
    }
    match (left.as_ref(), right.as_ref()) {
        (IRExpr::Var { name, .. }, candidate) if name == var => Some(candidate),
        (candidate, IRExpr::Var { name, .. }) if name == var => Some(candidate),
        _ => None,
    }
}

// ── Precondition context ────────────────────────────────────────────

/// Context for call-site precondition checking inside `encode_pure_expr`.
///
/// When present, every `App` expansion checks that the callee's `requires`
/// hold in the current context (`fn_requires` + `extra_assumptions`).
#[derive(Clone, Copy)]
pub(super) struct PrecheckCtx<'a> {
    pub(super) fn_requires: &'a [IRExpr],
    pub(super) extra_assumptions: &'a [Bool],
    /// The function being verified — recursive self-calls are not expanded
    /// but instead return a fresh variable constrained by the function's ensures.
    pub(super) self_fn: Option<&'a crate::ir::types::IRFunction>,
    /// Frozen caller-entry measures for well-founded recursive hypotheses.
    pub(super) self_measures: Option<&'a [SmtValue]>,
}

#[derive(Clone, Copy)]
pub(super) struct PureEncodingScope<'a> {
    pub(super) env: &'a HashMap<String, SmtValue>,
    pub(super) vctx: &'a VerifyContext,
    pub(super) defs: &'a defenv::DefEnv,
    pub(super) precheck: Option<&'a PrecheckCtx<'a>>,
}

impl<'a> PureEncodingScope<'a> {
    fn with_env<'b>(&'b self, env: &'b HashMap<String, SmtValue>) -> PureEncodingScope<'b>
    where
        'a: 'b,
    {
        PureEncodingScope {
            env,
            vctx: self.vctx,
            defs: self.defs,
            precheck: self.precheck,
        }
    }
}

// ── Pure expression entry points ────────────────────────────────────

pub(super) fn encode_pure_expr(
    expr: &IRExpr,
    env: &HashMap<String, SmtValue>,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
) -> Result<SmtValue, String> {
    encode_pure_expr_inner(expr, env, vctx, defs, None)
}

pub(super) fn encode_pure_expr_checked(
    expr: &IRExpr,
    env: &HashMap<String, SmtValue>,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    precheck: &PrecheckCtx<'_>,
) -> Result<SmtValue, String> {
    encode_pure_expr_inner(expr, env, vctx, defs, Some(precheck))
}

// ── Core expression encoder ─────────────────────────────────────────

pub(super) fn encode_pure_expr_inner(
    expr: &IRExpr,
    env: &HashMap<String, SmtValue>,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    precheck: Option<&PrecheckCtx<'_>>,
) -> Result<SmtValue, String> {
    if let Some(value) = collections::finite_map_predicate(&vctx.variants, expr, |child| {
        encode_pure_expr_inner(child, env, vctx, defs, precheck)
    })? {
        return Ok(SmtValue::Bool(value));
    }

    match expr {
        IRExpr::Lit { value, ty, .. } => encode_pure_lit(value, ty),

        IRExpr::Var { name, .. } => {
            if let Some(val) = env.get(name) {
                return Ok(val.clone());
            }
            if defs.mutual_members.contains_key(name) {
                let scope = PureEncodingScope { env, vctx, defs, precheck };
                verify_call_preconditions(expr, scope)?;
                if let Some(value) = encode_recursive_app(expr, scope)? {
                    return Ok(value);
                }
                return super::recursive::encode_call(expr, scope)?.ok_or_else(||
                    format!("mutually recursive function '{name}' requires a full checked application"));
            }
            if let Some(expanded) = defs.expand_var(name) {
                return encode_pure_expr_inner(&expanded, env, vctx, defs, precheck);
            }
            Err(format!("unbound variable in fn contract: '{name}'"))
        }
        IRExpr::Choose {
            var, predicate, ..
        } => {
            let Some(predicate) = predicate.as_deref() else {
                return Err(
                    "choose expression is not yet supported in verifier encoding".to_owned(),
                );
            };
            let Some(witness) = direct_choose_witness_expr(var, predicate) else {
                return Err(
                    "choose expression is not yet supported in verifier encoding".to_owned(),
                );
            };
            if expr_mentions_var(witness, var) {
                return Err(
                    "choose expression is not yet supported in verifier encoding".to_owned(),
                );
            }
            encode_pure_expr_inner(witness, env, vctx, defs, precheck)
        }
        IRExpr::RelComp { .. } => {
            Err("relation comprehension is not supported in fn contract encoding".to_owned())
        }
        IRExpr::Tuple { elements, ty, span } => {
            let encoded = elements
                .iter()
                .map(|element| encode_pure_expr_inner(element, env, vctx, defs, precheck))
                .collect::<Result<Vec<_>, _>>()?;
            // A record literal must establish each field's declared domain.
            if let (Some(ctx), IRType::Record { name, fields }) = (precheck, ty) {
                for (field, value) in fields.iter().zip(&encoded) {
                    check_fn_field_domain(
                        (name, &field.name, &field.ty),
                        value,
                        PureEncodingScope { env, vctx, defs, precheck },
                        ctx,
                        *span,
                    )?;
                }
            }
            smt::product_value(ty, encoded)
        }

        IRExpr::Ctor {
            enum_name, ctor, args, ..
        } => encode_pure_ctor(
            enum_name,
            ctor,
            args,
            PureEncodingScope {
                env,
                vctx,
                defs,
                precheck,
            },
        ),

        IRExpr::BinOp {
            op, left, right, ..
        } if op == "OpSeqConcat" => {
            let lhs = encode_pure_expr_inner(left, env, vctx, defs, precheck)?;
            let rhs = encode_pure_expr_inner(right, env, vctx, defs, precheck)?;
            let Some(IRType::Seq { element }) = expr_type(left) else {
                return Err("Seq::concat requires sequence operands".to_owned());
            };
            smt::seq_concat(&lhs, &rhs, element)
        }
        IRExpr::BinOp { op, left, right, span, .. } if matches!(op.as_str(), "OpSeqPrefix" | "OpSeqSuffix" | "OpSeqContains") => {
            let lhs = encode_pure_expr_inner(left, env, vctx, defs, precheck)?;
            let rhs = encode_pure_expr_inner(right, env, vctx, defs, precheck)?;
            collections::encode_sequence_operation(op, &lhs, &rhs, expr_type(left), |valid| {
                check_collection_read(valid, super::call_domains::SLICE_DOMAIN, *span, PureEncodingScope {env,vctx,defs,precheck})
            })
        }
        IRExpr::BinOp { op, left, right, .. } if op == "OpMapHas" => {
            let map_val = encode_pure_expr_inner(left, env, vctx, defs, precheck)?;
            let key_val = encode_pure_expr_inner(right, env, vctx, defs, precheck)?;
            let Some(IRType::Map { value, .. }) = expr_type(left) else {
                return Err("Map::has requires a map-typed left operand".to_owned());
            };
            smt::map_has(&map_val, &key_val, value)
        }
        IRExpr::BinOp { op, left, right, .. } if op == "OpMapMerge" => {
            let left_val = encode_pure_expr_inner(left, env, vctx, defs, precheck)?;
            let right_val = encode_pure_expr_inner(right, env, vctx, defs, precheck)?;
            let Some(IRType::Map { key, value }) = expr_type(left) else {
                return Err("Map::merge requires map operands".to_owned());
            };
            smt::map_merge(&left_val, &right_val, key, value)
        }
        IRExpr::BinOp { op, left, right, .. } if matches!(op.as_str(), "OpAnd" | "OpOr" | "OpImplies") => {
            let lhs = encode_pure_expr_inner(left, env, vctx, defs, precheck)?;
            let guard = if op == "OpOr" { smt::bool_not(&lhs.to_bool()?) } else { lhs.to_bool()? };
            let rhs = encode_pure_guarded(right, PureEncodingScope { env, vctx, defs, precheck }, &guard)?;
            smt::binop(op, &lhs, &rhs)
        }
        IRExpr::BinOp {
            op,
            left,
            right,
            span,
            ..
        } => {
            let lhs = encode_pure_expr_inner(left, env, vctx, defs, precheck)?;
            let rhs = encode_pure_expr_inner(right, env, vctx, defs, precheck)?;
            // In the checked (fn-contract) encoding, numeric `/`/`%` operations
            // with undefined zero-divisor cases carry a well-definedness
            // obligation: the divisor must be provably non-zero under the
            // function's preconditions, otherwise the contract would be proved
            // on solver-total arithmetic.
            if super::property::div_mod_requires_nonzero(op.as_str(), &rhs) {
                if let Some(ctx) = precheck {
                    check_fn_div_well_defined(&rhs, env, vctx, defs, ctx, *span)?;
                }
            }
            smt::binop(op, &lhs, &rhs)
        }

        IRExpr::UnOp { op, operand, .. } if op == "OpSeqHead" => {
            let val = encode_pure_expr_inner(operand, env, vctx, defs, precheck)?;
            let Some(IRType::Seq { element }) = expr_type(operand) else {
                return smt::unop(op, &val);
            };
            smt::seq_head(&val, element)
        }
        IRExpr::UnOp { op, operand, .. } if op == "OpSeqTail" => {
            if let IRExpr::SeqLit { elements, ty, .. } = operand.as_ref() {
                let tail = IRExpr::SeqLit {
                    elements: elements.iter().skip(1).cloned().collect(),
                    ty: ty.clone(),
                    span: None,
                };
                return encode_pure_expr_inner(&tail, env, vctx, defs, precheck);
            }
            let val = encode_pure_expr_inner(operand, env, vctx, defs, precheck)?;
            let Some(IRType::Seq { element }) = expr_type(operand) else {
                return smt::unop(op, &val);
            };
            let tail = smt::seq_tail(&val, element)?;
            if let Some(fact) = smt::native_tail_decomposition(&tail) {
                super::fn_verify::push_tail_identity(fact);
            }
            Ok(tail)
        }
        IRExpr::UnOp { op, operand, .. } if op == "OpSeqLength" => {
            let val = encode_pure_expr_inner(operand, env, vctx, defs, precheck)?;
            let Some(IRType::Seq { element }) = expr_type(operand) else {
                let card = IRExpr::Card {
                    expr: operand.clone(),
                    span: None,
                };
                return encode_pure_expr_inner(&card, env, vctx, defs, precheck);
            };
            smt::seq_length(&val, element)
        }
        IRExpr::UnOp { op, operand, .. } if op == "OpSeqEmpty" => {
            let len = if let Some(IRType::Seq { element }) = expr_type(operand) {
                let val = encode_pure_expr_inner(operand, env, vctx, defs, precheck)?;
                smt::seq_length(&val, element)?
            } else {
                let card = IRExpr::Card {
                    expr: operand.clone(),
                    span: None,
                };
                encode_pure_expr_inner(&card, env, vctx, defs, precheck)?
            };
            Ok(SmtValue::Bool(smt::smt_eq(&len, &smt::int_val(0))?))
        }
        IRExpr::UnOp { op, operand, .. } if op == "OpMapDomain" => {
            if let IRExpr::MapLit { entries, .. } = operand.as_ref() {
                let set_lit = IRExpr::SetLit {
                    elements: entries.iter().map(|(k, _)| k.clone()).collect(),
                    ty: IRType::Set {
                        element: Box::new(match expr_type(operand) {
                            Some(IRType::Map { key, .. }) => key.as_ref().clone(),
                            _ => IRType::Int,
                        }),
                    },
                    span: None,
                };
                return encode_pure_expr_inner(&set_lit, env, vctx, defs, precheck);
            }
            let map_val = encode_pure_expr_inner(operand, env, vctx, defs, precheck)?;
            let Some(IRType::Map { key, value }) = expr_type(operand) else {
                return Err("Map::domain requires a map operand".to_owned());
            };
            smt::map_domain(&map_val, key, value)
        }
        IRExpr::UnOp { op, operand, .. } if op == "OpMapRange" => {
            if let IRExpr::MapLit { entries, .. } = operand.as_ref() {
                let set_lit = IRExpr::SetLit {
                    elements: entries.iter().map(|(_, v)| v.clone()).collect(),
                    ty: IRType::Set {
                        element: Box::new(match expr_type(operand) {
                            Some(IRType::Map { value, .. }) => value.as_ref().clone(),
                            _ => IRType::Int,
                        }),
                    },
                    span: None,
                };
                return encode_pure_expr_inner(&set_lit, env, vctx, defs, precheck);
            }
            let map_val = encode_pure_expr_inner(operand, env, vctx, defs, precheck)?;
            let Some(IRType::Map { key, value }) = expr_type(operand) else {
                return Err("Map::range requires a map operand".to_owned());
            };
            smt::map_range(&map_val, key, value)
        }
        IRExpr::UnOp { op, operand, .. } => {
            let val = encode_pure_expr_inner(operand, env, vctx, defs, precheck)?;
            smt::unop(op, &val)
        }

        IRExpr::App { .. } => encode_pure_app(
            expr,
            PureEncodingScope {
                env,
                vctx,
                defs,
                precheck,
            },
        ),

        IRExpr::Let { bindings, body, .. } => {
            let mut extended_env = env.clone();
            for b in bindings {
                let val = encode_pure_expr_inner(&b.expr, &extended_env, vctx, defs, precheck)?;
                extended_env.insert(b.name.clone(), val);
            }
            encode_pure_expr_inner(body, &extended_env, vctx, defs, precheck)
        }

        IRExpr::IfElse {
            cond,
            then_body,
            else_body,
            ..
        } => {
            let cond_val = encode_pure_expr_inner(cond, env, vctx, defs, precheck)?;
            let cond_bool = cond_val.to_bool()?;
            let scope = PureEncodingScope { env, vctx, defs, precheck };
            let then_val = encode_pure_guarded(then_body, scope, &cond_bool)?;
            if let Some(eb) = else_body {
                let else_val = encode_pure_guarded(eb, scope, &smt::bool_not(&cond_bool))?;
                encode_ite(&cond_bool, &then_val, &else_val)
            } else {
                let then_bool = then_val.to_bool()?;
                Ok(SmtValue::Bool(smt::bool_implies(&cond_bool, &then_bool)))
            }
        }

        IRExpr::Match {
            scrutinee, arms, ..
        } => {
            let scrut_val = encode_pure_expr_inner(scrutinee, env, vctx, defs, precheck)?;
            encode_pure_match(&scrut_val, arms, env, vctx, defs, precheck)
        }

        IRExpr::Forall {
            var, domain, body, ..
        } => encode_z3_quantifier(
            true,
            var,
            domain,
            body,
            PureEncodingScope {
                env,
                vctx,
                defs,
                precheck,
            },
        ),

        IRExpr::Exists {
            var, domain, body, ..
        } => encode_z3_quantifier(
            false,
            var,
            domain,
            body,
            PureEncodingScope {
                env,
                vctx,
                defs,
                precheck,
            },
        ),

        IRExpr::One {
            var, domain, body, ..
        } => encode_z3_one(
            var,
            domain,
            body,
            PureEncodingScope {
                env,
                vctx,
                defs,
                precheck,
            },
        ),

        IRExpr::Lone {
            var, domain, body, ..
        } => encode_z3_lone(
            var,
            domain,
            body,
            PureEncodingScope {
                env,
                vctx,
                defs,
                precheck,
            },
        ),

        IRExpr::Index { map, key, ty, span } => {
            let map_val = encode_pure_expr_inner(map, env, vctx, defs, precheck)?;
            let key_val = encode_pure_expr_inner(key, env, vctx, defs, precheck)?;
            if let Some(IRType::Map { value, .. }) = expr_type(map) {
                let present = smt::map_has(&map_val, &key_val, value)?.to_bool()?;
                check_collection_read(present, super::call_domains::MAP_KEY_DOMAIN, *span,
                    PureEncodingScope { env, vctx, defs, precheck })?;
            }
            let selected = collections::encode_collection_index(&map_val, &key_val, expr_type(map), ty)?;
            // Ground instances of sequence element domains avoid asking the
            // solver to discover the index instantiation in every call-domain
            // or postcondition obligation. Out-of-bounds nth remains arbitrary.
            if let Some(IRType::Seq { element }) = expr_type(map) {
                let mut domains = Vec::new();
                super::harness::append_value_enum_domains(vctx, element, &selected, &mut domains)?;
                if !domains.is_empty() {
                    let length = smt::seq_length(&map_val, element)?;
                    let in_bounds = smt::bool_and(&[
                        &smt::int_ge(key_val.as_int()?, &smt::int_lit(0)),
                        &smt::int_lt(key_val.as_int()?, length.as_int()?),
                    ]);
                    let refs: Vec<_> = domains.iter().collect();
                    super::push_lambda_axiom(smt::bool_implies(&in_bounds, &smt::bool_and(&refs)));
                }
            }
            if let Some(IRType::Map { value, .. }) = expr_type(map) {
                let mut domains = Vec::new();
                super::harness::append_value_enum_domains(vctx, value, &selected, &mut domains)?;
                if !domains.is_empty() {
                    let present = smt::map_has(&map_val, &key_val, value)?.to_bool()?;
                    let refs: Vec<_> = domains.iter().collect();
                    super::push_lambda_axiom(smt::bool_implies(&present, &smt::bool_and(&refs)));
                }
            }
            super::recursive::unfold_selected_domain(ty, &selected, vctx, defs)?;
            Ok(selected)
        }

        IRExpr::MapUpdate {
            map, key, value, ..
        } => {
            let map_val = encode_pure_expr_inner(map, env, vctx, defs, precheck)?;
            let key_val = encode_pure_expr_inner(key, env, vctx, defs, precheck)?;
            let val = encode_pure_expr_inner(value, env, vctx, defs, precheck)?;
            let mut assumptions = Vec::new();
            if let Some(ctx) = precheck {
                for req in ctx.fn_requires { assumptions.push(encode_pure_expr(req, env, vctx, defs)?.to_bool()?); }
                assumptions.extend_from_slice(ctx.extra_assumptions);
            }
            collections::encode_collection_update_guarded(&map_val, &key_val, &val, expr_type(map), &assumptions)
        }

        IRExpr::SetLit { elements, ty, .. } => {
            let literal_ty = match ty {
                IRType::Set { .. } => ty.clone(),
                _ => IRType::Set {
                    element: Box::new(IRType::Int),
                },
            };
            collections::encode_set_literal(elements, &literal_ty, |elem| {
                encode_pure_expr_inner(elem, env, vctx, defs, precheck)
            })
        }

        IRExpr::SeqLit { elements, ty, .. } => {
            let literal_ty = match ty {
                IRType::Seq { .. } => ty.clone(),
                _ => IRType::Seq {
                    element: Box::new(IRType::Int),
                },
            };
            collections::encode_seq_literal(elements, &literal_ty, |elem| {
                encode_pure_expr_inner(elem, env, vctx, defs, precheck)
            })
        }

        IRExpr::MapLit { entries, ty, .. } => {
            let literal_ty = match ty {
                IRType::Map { .. } => ty.clone(),
                _ => IRType::Map {
                    key: Box::new(IRType::Int),
                    value: Box::new(IRType::Bool),
                },
            };
            collections::encode_map_literal(entries, &literal_ty, |expr| {
                encode_pure_expr_inner(expr, env, vctx, defs, precheck)
            })
        }

        IRExpr::Card { expr: inner, .. } => encode_pure_card(
            inner,
            PureEncodingScope {
                env,
                vctx,
                defs,
                precheck,
            },
        ),
 // Set comprehension: { x: T where P(x) }
 // Encode as Z3 lambda array with domain restriction:
 // simple: λx. domain_pred(x) ∧ P(x)
 // projection: λy. ∃x. domain_pred(x) ∧ P(x) ∧ f(x) == y
        IRExpr::SetComp {
            var,
            domain,
            source,
            filter,
            projection,
            ..
        } => encode_pure_set_comp(
            var,
            domain,
            source.as_deref(),
            filter,
            projection.as_deref(),
            PureEncodingScope {
                env,
                vctx,
                defs,
                precheck,
            },
        ),
        IRExpr::Always { .. }
        | IRExpr::Eventually { .. }
        | IRExpr::Until { .. }
        | IRExpr::Historically { .. }
        | IRExpr::Once { .. }
        | IRExpr::Previously { .. }
        | IRExpr::Since { .. } => {
            Err("temporal operators not allowed in fn contracts".to_owned())
        }
        IRExpr::Saw { .. } => Err(crate::messages::SAW_NOT_ALLOWED_IN_FN_BODY.to_owned()),
        IRExpr::Prime { .. } => Err("prime (next-state) not allowed in fn contracts".to_owned()),
        IRExpr::Field { expr: receiver, field, .. } => {
            let ty = expr_type(receiver).ok_or_else(|| "record receiver has no resolved type".to_owned())?;
            if !matches!(ty, IRType::Record { .. } | IRType::Tuple { .. }) {
                return Err("entity field access not allowed in fn contracts".to_owned());
            }
            let value = encode_pure_expr_inner(receiver, env, vctx, defs, precheck)?;
            smt::product_field(&value, ty, field)
        }
        IRExpr::Lam { .. } => {
            encode_lambda(expr, env, vctx, defs, precheck)
        }

        IRExpr::Block { exprs, .. } => {
            if exprs.is_empty() {
                return Ok(smt::bool_val(true));
            }
            let mut last = smt::bool_val(true);
            for e in exprs {
                last = encode_pure_expr_inner(e, env, vctx, defs, precheck)?;
            }
            Ok(last)
        }

        IRExpr::VarDecl {
            name, init, rest, ..
        } => {
            let val = encode_pure_expr_inner(init, env, vctx, defs, precheck)?;
            let mut extended_env = env.clone();
            extended_env.insert(name.clone(), val);
            encode_pure_expr_inner(rest, &extended_env, vctx, defs, precheck)
        }

        IRExpr::While { .. } => {
            Err(crate::messages::FN_LOOP_NO_INVARIANT.to_owned())
        }

        IRExpr::Assert { .. } => {
            Err("assert in pure expression context — assert is an imperative statement and must appear in a function body block".to_owned())
        }
        IRExpr::Assume { .. } => {
            Err("assume in pure expression context — assume is an imperative statement and must appear in a function body block".to_owned())
        }

        IRExpr::Aggregate {
            kind,
            var,
            domain,
            body,
            in_filter,
            ..
        } => encode_pure_aggregate(
            *kind,
            var,
            domain,
            body,
            in_filter.as_deref(),
            PureEncodingScope {
                env,
                vctx,
                defs,
                precheck,
            },
        ),
        IRExpr::Sorry { .. } => Err("sorry expression in pure proof context".to_owned()),
        IRExpr::Todo { .. } => Err("todo expression in fn contract body".to_owned()),
    }
}

fn encode_pure_ctor(
    enum_name: &str,
    ctor: &str,
    args: &[(String, IRExpr)],
    scope: PureEncodingScope<'_>,
) -> Result<SmtValue, String> {
    if let Some(dt) = scope.vctx.adt_sorts.get(enum_name) {
        for variant in &dt.variants {
            if ctor_name_matches(enum_name, &smt::func_decl_name(&variant.constructor), ctor) {
                return encode_adt_ctor(enum_name, ctor, args, variant, scope);
            }
        }
    }
    let id = scope
        .vctx
        .variants
        .try_id_of(enum_name, unqualify_ctor_name(ctor))?;
    Ok(smt::int_val(id))
}

fn encode_adt_ctor(
    enum_name: &str,
    ctor: &str,
    args: &[(String, IRExpr)],
    variant: &super::solver::DatatypeVariant<FuncDecl>,
    scope: PureEncodingScope<'_>,
) -> Result<SmtValue, String> {
    let arity = variant.accessors.len();
    if arity > 0 && args.is_empty() {
        return Err(format!(
            "constructor '{ctor}' of '{enum_name}' requires {arity} \
             field argument(s) — use @{enum_name}::{ctor} {{ ... }}"
        ));
    }
    if args.is_empty() {
        let result = smt::func_decl_apply(&variant.constructor, &[]);
        return Ok(dynamic_to_smt_value(result));
    }

    let declared_names: Vec<String> = variant.accessors.iter().map(smt::func_decl_name).collect();
    validate_ctor_fields(enum_name, ctor, args, &declared_names)?;

    let args_map: HashMap<&str, &IRExpr> = args.iter().map(|(n, e)| (n.as_str(), e)).collect();
    let mut z3_args = Vec::new();
    for decl_name in &declared_names {
        let field_expr = args_map[decl_name.as_str()];
        let val = encode_pure_expr_inner(
            field_expr,
            scope.env,
            scope.vctx,
            scope.defs,
            scope.precheck,
        )?;
        // A constructor must establish each payload field's declared domain.
        if let (Some(ctx), Some(field_ty)) = (
            scope.precheck,
            declared_payload_type(scope.vctx, enum_name, ctor, decl_name),
        ) {
            check_fn_field_domain(
                (enum_name, decl_name, field_ty),
                &val,
                scope,
                ctx,
                super::expr_span(field_expr),
            )?;
        }
        z3_args.push(val.to_dynamic());
    }

    let arg_refs: Vec<&Dynamic> = z3_args.iter().collect();
    let result = smt::func_decl_apply(&variant.constructor, &arg_refs);
    Ok(dynamic_to_smt_value(result))
}

fn validate_ctor_fields(
    enum_name: &str,
    ctor: &str,
    args: &[(String, IRExpr)],
    declared_names: &[String],
) -> Result<(), String> {
    for (field_name, _) in args {
        if !declared_names.iter().any(|d| d == field_name) {
            return Err(format!(
                "unknown field '{field_name}' in constructor '{ctor}' \
                 of '{enum_name}' — declared fields: {}",
                declared_names.join(", ")
            ));
        }
    }

    let mut seen = std::collections::HashSet::new();
    for (field_name, _) in args {
        if !seen.insert(field_name.as_str()) {
            return Err(format!(
                "duplicate field '{field_name}' in constructor '{ctor}'"
            ));
        }
    }

    let arity = declared_names.len();
    if args.len() != arity {
        let missing: Vec<&str> = declared_names
            .iter()
            .filter(|d| !args.iter().any(|(n, _)| n == d.as_str()))
            .map(String::as_str)
            .collect();
        return Err(format!(
            "constructor '{ctor}' of '{enum_name}' requires {arity} \
             field(s) but got {} — missing: {}",
            args.len(),
            missing.join(", ")
        ));
    }
    Ok(())
}

fn encode_pure_app(expr: &IRExpr, scope: PureEncodingScope<'_>) -> Result<SmtValue, String> {
    // Evaluate actual arguments in the caller's context before entering the
    // callee. Bind their values under fresh names so beta-reduction neither
    // drops obligations nor moves them beneath the callee's branch guards.
    if let Some((name, args)) = defenv::decompose_app_chain_public(expr) {
        if let Some(entry) = scope.defs.get(&name) {
            if args.len() == entry.params.len() {
                let mut env = scope.env.clone();
                let mut variables = Vec::new();
                for (argument, (_, ty)) in args.iter().zip(&entry.params) {
                    // Closed literal values have no evaluation obligations to
                    // lose or move. Keeping them lets exact body execution
                    // determine shapes such as a literal sequence's length.
                    if is_closed_value(argument) {
                        variables.push(argument.clone());
                        continue;
                    }
                    let value = encode_pure_expr_inner(
                        argument,
                        scope.env,
                        scope.vctx,
                        scope.defs,
                        scope.precheck,
                    )?;
                    let id = LAMBDA_COUNTER.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    let name = format!("$call_argument_{id}");
                    env.insert(name.clone(), value);
                    variables.push(IRExpr::Var {
                        name,
                        ty: ty.clone(),
                        span: super::expr_span(argument),
                    });
                }
                let mut call = expr.clone();
                let mut cursor = &mut call;
                for variable in variables.into_iter().rev() {
                    let IRExpr::App { func, arg, .. } = cursor else {
                        unreachable!("decomposed application retains its arity")
                    };
                    **arg = variable;
                    cursor = func;
                }
                return encode_pure_app_values(&call, PureEncodingScope { env: &env, ..scope });
            }
        }
    }
    encode_pure_app_values(expr, scope)
}

/// Literal data built only from literals and literal constructors. Such a value
/// is total: evaluating it has no definedness or call obligations.
pub(super) fn is_closed_value(expr: &IRExpr) -> bool {
    match expr {
        IRExpr::Lit { .. } => true,
        IRExpr::SeqLit { elements, .. }
        | IRExpr::SetLit { elements, .. }
        | IRExpr::Tuple { elements, .. } => elements.iter().all(is_closed_value),
        IRExpr::Ctor { args, .. } => args.iter().all(|(_, arg)| is_closed_value(arg)),
        IRExpr::MapLit { entries, .. } => entries
            .iter()
            .all(|(key, value)| is_closed_value(key) && is_closed_value(value)),
        _ => false,
    }
}

fn encode_pure_app_values(expr: &IRExpr, scope: PureEncodingScope<'_>) -> Result<SmtValue, String> {
    // Bind the input once. On failure the witness must come from the exact
    // term used in the failed range check, even for a computed argument.
    if let (Some(ctx), IRExpr::App { func, arg, .. }) = (scope.precheck, expr) {
        if let IRExpr::Var { name, .. } = func.as_ref() {
            if let Some(width) = crate::ir::word_constructor_width(name) {
                let entry = scope
                    .defs
                    .get(name)
                    .ok_or("missing checked word constructor")?;
                let ([(param, IRType::Int)], [domain]) =
                    (entry.params.as_slice(), entry.requires.as_slice())
                else {
                    return Err("invalid checked word constructor".into());
                };
                let value =
                    encode_pure_expr_inner(arg, scope.env, scope.vctx, scope.defs, scope.precheck)?;
                let mut env = scope.env.clone();
                env.insert(param.clone(), value.clone());
                check_call_domains(
                    expr,
                    scope.with_env(&env),
                    ctx,
                    std::slice::from_ref(domain),
                    Some((width, &value)),
                )?;
                return Ok(value);
            }
        }
    }
    verify_call_preconditions(expr, scope)?;
    if let Some(value) = encode_recursive_app(expr, scope)? {
        return Ok(value);
    }
    if let Some(value) = super::recursive::encode_call(expr, scope)? {
        return Ok(value);
    }
    if let Some(value) = encode_func_application(expr, scope)? {
        return Ok(value);
    }
    if let Some(expanded) = scope.defs.expand_app(expr) {
        // Prefer exact body execution. If a loop remains, a contract proof may
        // reuse only the callee's checked summary; never its unchecked contract.
        if scope.precheck.is_some() && super::summaries::contains_loop(&expanded) {
            if let Some(value) = super::summaries::encode_call(expr, scope)? {
                return Ok(value);
            }
            let name = defenv::decompose_app_chain_name(expr)
                .ok_or("expanded call has no function name")?;
            return Err(format!(
                "called function '{name}' {}",
                crate::messages::FN_CALL_IMPERATIVE_WITHOUT_SUMMARY
            ));
        }
        return encode_pure_expr_inner(
            &expanded,
            scope.env,
            scope.vctx,
            scope.defs,
            scope.precheck,
        );
    }
    Err("could not expand function application in fn contract".to_string())
}

fn verify_call_preconditions(expr: &IRExpr, scope: PureEncodingScope<'_>) -> Result<(), String> {
    let is_self_call = scope
        .precheck
        .and_then(|ctx| ctx.self_fn)
        .and_then(|sf| defenv::decompose_app_chain_name(expr).filter(|name| name == &sf.name))
        .is_some();
    if is_self_call {
        return Ok(());
    }

    let Some(ctx) = scope.precheck else {
        return Ok(());
    };
    let Some(preconditions) = scope.defs.call_preconditions(expr) else {
        return Ok(());
    };
    if preconditions.is_empty() {
        return Ok(());
    }
    check_call_domains(expr, scope, ctx, &preconditions, None)
}

fn check_call_domains(
    expr: &IRExpr,
    scope: PureEncodingScope<'_>,
    ctx: &PrecheckCtx<'_>,
    preconditions: &[IRExpr],
    word: Option<(u16, &SmtValue)>,
) -> Result<(), String> {
    let mut context_bools = Vec::new();
    for req in ctx.fn_requires {
        let req_val = encode_pure_expr(req, scope.env, scope.vctx, scope.defs)?;
        context_bools.push(req_val.to_bool()?);
    }
    for assumption in ctx.extra_assumptions {
        context_bools.push(assumption.clone());
    }
    for pre in preconditions {
        // Nested calls in a precondition still execute in the caller's
        // context. In particular, an inlined sequence update needs its bounds.
        let pre_val = encode_pure_expr_inner(pre, scope.env, scope.vctx, scope.defs, Some(ctx))?;
        let pre_bool = pre_val.to_bool()?;
        let vc_solver = AbideSolver::new();
        super::assert_lambda_axioms_on(&vc_solver);
        for ctx_bool in &context_bools {
            vc_solver.assert(ctx_bool);
        }
        vc_solver.assert(smt::bool_not(&pre_bool));
        let result = super::fn_verify::check_with_fn_domains(&vc_solver);
        if result != SatResult::Unsat {
            record_fn_precondition_failure_span(super::expr_span(expr));
            if let Some((width, value)) = word {
                if result == SatResult::Sat {
                    let input = value.as_int()?;
                    if let Some(n) = vc_solver
                        .get_model()
                        .and_then(|model| model.eval(input, true))
                        .and_then(|n| n.as_integer())
                    {
                        return Err(crate::ir::word_fit_error(width, &n));
                    }
                }
                return Err(format!(
                    "could not establish that the input fits bv<{width}>"
                ));
            }
            return Err(crate::messages::FN_CALL_PRECONDITION_FAILED.to_owned());
        }
    }
    Ok(())
}

/// Well-definedness check for a numeric `/`/`%` in the checked (fn-contract)
/// encoding: the divisor `d` must be provably non-zero under the function's
/// preconditions and accumulated assumptions. If `d == 0` is satisfiable, the
/// division is undefined and the contract must not be proved.
fn declared_payload_type<'a>(
    vctx: &'a VerifyContext,
    enum_name: &str,
    ctor: &str,
    field: &str,
) -> Option<&'a IRType> {
    let IRType::Enum { variants, .. } = vctx.enum_types.get(enum_name)? else {
        return None;
    };
    let ctor = unqualify_ctor_name(ctor);
    variants
        .iter()
        .find(|variant| variant.name == ctor)?
        .fields
        .iter()
        .find(|declared| declared.name == field)
        .map(|declared| &declared.ty)
}

/// Prove that a constructor field value lies in the field's declared domain
/// under the assumptions reaching the construction. `field` is the owning
/// type name, the field name and the field's declared type.
fn check_fn_field_domain(
    field: (&str, &str, &IRType),
    value: &SmtValue,
    scope: PureEncodingScope<'_>,
    ctx: &PrecheckCtx<'_>,
    span: Option<crate::span::Span>,
) -> Result<(), String> {
    let (type_name, field_name, field_ty) = field;
    let refine = |predicate: &IRExpr, subject: &SmtValue| {
        let mut bound = scope.env.clone();
        bound.insert("$".to_owned(), subject.clone());
        encode_pure_expr(predicate, &bound, scope.vctx, scope.defs)?.to_bool()
    };
    let mut domains = Vec::new();
    super::harness::append_declared_refinements(
        scope.vctx,
        field_ty,
        value,
        &mut domains,
        &refine,
    )?;
    if domains.is_empty() {
        return Ok(());
    }
    let vc = super::fn_verify::new_timed_solver();
    super::assert_lambda_axioms_on(&vc);
    for req in ctx.fn_requires {
        let req_val = encode_pure_expr(req, scope.env, scope.vctx, scope.defs)?;
        vc.assert(req_val.to_bool()?);
    }
    for assumption in ctx.extra_assumptions {
        vc.assert(assumption);
    }
    let refs: Vec<_> = domains.iter().collect();
    vc.assert(smt::bool_not(&smt::bool_and(&refs)));
    if super::fn_verify::check_with_fn_domains(&vc) != SatResult::Unsat {
        record_fn_precondition_failure_span(span);
        return Err(crate::messages::constructor_field_outside_domain(
            type_name, field_name,
        ));
    }
    Ok(())
}

fn check_fn_div_well_defined(
    divisor: &SmtValue,
    env: &HashMap<String, SmtValue>,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    ctx: &PrecheckCtx<'_>,
    span: Option<crate::span::Span>,
) -> Result<(), String> {
    let vc = AbideSolver::new();
    super::assert_lambda_axioms_on(&vc);
    for req in ctx.fn_requires {
        let req_val = encode_pure_expr(req, env, vctx, defs)?;
        vc.assert(req_val.to_bool()?);
    }
    for assumption in ctx.extra_assumptions {
        vc.assert(assumption);
    }
    let Some(is_zero) = super::property::divisor_zero_condition(divisor) else {
        return Ok(());
    };
    vc.assert(is_zero);
    if super::fn_verify::check_with_fn_domains(&vc) != SatResult::Unsat {
        record_fn_precondition_failure_span(span);
        return Err(crate::messages::FN_DIVISION_BY_ZERO.to_owned());
    }
    Ok(())
}

fn encode_recursive_app(
    expr: &IRExpr,
    scope: PureEncodingScope<'_>,
) -> Result<Option<SmtValue>, String> {
    let Some(ctx) = scope.precheck else {
        return Ok(None);
    };
    let Some(self_f) = ctx.self_fn else {
        return Ok(None);
    };
    let Some((call_name, call_args)) = scope.defs.proof_application(expr) else {
        return Ok(None);
    };
    let callee = if call_name == self_f.name {
        self_f
    } else if let Some((group, member)) = scope.defs.mutual_members.get(&call_name) {
        if !scope
            .defs
            .mutual_members
            .get(&self_f.name)
            .is_some_and(|(caller, _)| caller == group)
        {
            return Ok(None);
        }
        member
    } else {
        return Ok(None);
    };
    super::encode_recursive_self_call(callee, &call_args, scope)
        .inspect_err(|_| record_fn_precondition_failure_span(super::expr_span(expr)))
        .map(Some)
}

fn encode_func_application(
    expr: &IRExpr,
    scope: PureEncodingScope<'_>,
) -> Result<Option<SmtValue>, String> {
    let (base, arg_exprs) = decompose_curried_app(expr);
    let func_result =
        encode_pure_expr_inner(base, scope.env, scope.vctx, scope.defs, scope.precheck);
    let Ok(SmtValue::Func(ref ft)) = func_result else {
        return Ok(None);
    };

    let (ref func_decl, ref param_sorts, ref range_sort) = **ft;
    let arity = param_sorts.len();
    let mut z3_args = Vec::new();
    for arg_expr in &arg_exprs {
        let val =
            encode_pure_expr_inner(arg_expr, scope.env, scope.vctx, scope.defs, scope.precheck)?;
        z3_args.push(val.to_dynamic());
    }

    if arg_exprs.len() == arity {
        let arg_refs: Vec<&Dynamic> = z3_args.iter().collect();
        let result = smt::func_decl_apply(func_decl, &arg_refs);
        return Ok(Some(dynamic_to_smt_value(result)));
    }
    if arg_exprs.len() < arity {
        return encode_partial_application(func_decl, param_sorts, range_sort, &z3_args).map(Some);
    }
    Err(format!(
        "too many arguments — function expects {arity} but got {}",
        arg_exprs.len()
    ))
}

fn decompose_curried_app(expr: &IRExpr) -> (&IRExpr, Vec<&IRExpr>) {
    let mut base = expr;
    let mut arg_exprs = Vec::new();
    while let IRExpr::App { func, arg, .. } = base {
        arg_exprs.push(arg.as_ref());
        base = func;
    }
    arg_exprs.reverse();
    (base, arg_exprs)
}

fn encode_pure_card(inner: &IRExpr, scope: PureEncodingScope<'_>) -> Result<SmtValue, String> {
    match inner {
        IRExpr::SetLit { .. } | IRExpr::MapLit { .. } | IRExpr::SeqLit { .. } => {
            super::collections::encode_literal_count(inner, |expr| {
                encode_pure_expr_inner(expr, scope.env, scope.vctx, scope.defs, scope.precheck)
            })
        }
        _ => encode_nonliteral_cardinality(inner, scope),
    }
}

fn encode_nonliteral_cardinality(
    inner: &IRExpr,
    scope: PureEncodingScope<'_>,
) -> Result<SmtValue, String> {
    if let Some(IRType::Seq { element }) = expr_type(inner) {
        let seq = encode_pure_expr_inner(inner, scope.env, scope.vctx, scope.defs, scope.precheck)?;
        smt::seq_length(&seq, element)
    } else {
        Err(
            "cardinality (#) of non-literal collections not supported in fn contracts — \
             use #Set(...), #Seq(...), or #Map(...)"
                .to_owned(),
        )
    }
}

fn encode_pure_set_comp(
    var: &str,
    domain: &IRType,
    source: Option<&IRExpr>,
    filter: &IRExpr,
    projection: Option<&IRExpr>,
    scope: PureEncodingScope<'_>,
) -> Result<SmtValue, String> {
    let bound_var = make_z3_var(var, domain)?;
    let mut inner_env = scope.env.clone();
    inner_env.insert(var.to_owned(), bound_var.clone());
    let inner_scope = scope.with_env(&inner_env);

    let filter_val = encode_pure_expr_inner(
        filter,
        inner_scope.env,
        inner_scope.vctx,
        inner_scope.defs,
        inner_scope.precheck,
    )?;
    let filter_bool = filter_val.to_bool()?;
    let domain_pred = build_domain_predicate(domain, &bound_var, inner_scope)?;
    let source_pred = encode_set_comp_source_pred(source, &bound_var, scope)?;
    let restricted_filter = combine_set_comp_restrictions(filter_bool, domain_pred, source_pred);

    if let Some(proj) = projection {
        encode_projected_set_comp(var, proj, &bound_var, &restricted_filter, inner_scope)
    } else {
        let body_dyn = smt::bool_to_dynamic(&restricted_filter);
        let var_dyn = bound_var.to_dynamic();
        Ok(SmtValue::Array(smt::lambda(&[&var_dyn], &body_dyn)))
    }
}

fn encode_set_comp_source_pred(
    source: Option<&IRExpr>,
    bound_var: &SmtValue,
    scope: PureEncodingScope<'_>,
) -> Result<Option<Bool>, String> {
    let Some(source) = source else {
        return Ok(None);
    };
    match expr_type(source) {
        Some(IRType::Set { .. }) => {
            let source_val =
                encode_pure_expr_inner(source, scope.env, scope.vctx, scope.defs, scope.precheck)?;
            let source_arr = source_val.as_array()?;
            let selected = source_arr.select(&bound_var.to_dynamic());
            Ok(Some(
                smt::dynamic_to_typed_value(selected, &IRType::Bool).to_bool()?,
            ))
        }
        Some(other) => Err(format!(
            "sourced set comprehension verification currently supports Set sources, got {other:?}"
        )),
        None => Err("sourced set comprehension verification requires a typed source".to_owned()),
    }
}

fn combine_set_comp_restrictions(
    filter_bool: Bool,
    domain_pred: Option<Bool>,
    source_pred: Option<Bool>,
) -> Bool {
    let mut restrictions = vec![filter_bool];
    if let Some(dp) = domain_pred {
        restrictions.push(dp);
    }
    if let Some(sp) = source_pred {
        restrictions.push(sp);
    }
    let refs = restrictions.iter().collect::<Vec<_>>();
    if refs.len() == 1 {
        restrictions[0].clone()
    } else {
        smt::bool_and(&refs)
    }
}

fn encode_projected_set_comp(
    var: &str,
    projection: &IRExpr,
    bound_var: &SmtValue,
    restricted_filter: &Bool,
    scope: PureEncodingScope<'_>,
) -> Result<SmtValue, String> {
    let proj_val = encode_pure_expr_inner(
        projection,
        scope.env,
        scope.vctx,
        scope.defs,
        scope.precheck,
    )?;
    let proj_var_name = format!("{var}__proj");
    let proj_bound = make_z3_var_from_smt(&proj_var_name, &proj_val);
    let eq = smt::smt_eq(&proj_val, &proj_bound)?;
    let body = smt::bool_and(&[restricted_filter, &eq]);
    let bound_dyn = bound_var.to_dynamic();
    let exists_body = smt::exists(&[&bound_dyn], &body);
    let body_dyn = smt::bool_to_dynamic(&exists_body);
    let proj_dyn = proj_bound.to_dynamic();
    Ok(SmtValue::Array(smt::lambda(&[&proj_dyn], &body_dyn)))
}

// ── Domain predicates ───────────────────────────────────────────────

/// Build a domain predicate for restricted types (enum, refinement).
/// Returns `None` for unrestricted types (Int, Bool, Real, etc.).
///
/// Used by both quantifier encoding and set comprehension encoding to
/// constrain bound variables to their declared domain.
pub(super) fn build_domain_predicate(
    domain: &crate::ir::types::IRType,
    bound_var: &SmtValue,
    scope: PureEncodingScope<'_>,
) -> Result<Option<Bool>, String> {
    use crate::ir::types::IRType;
    match domain {
        IRType::Enum { name, variants: vs } => {
            // ADT-encoded enums (Dynamic): Z3's ADT sort already constrains
            // the variable to valid constructors — no domain predicate needed.
            if matches!(bound_var, SmtValue::Dynamic(_)) {
                return Ok(None);
            }
            // Flat Int-encoded enums: restrict to valid variant ID range.
            let var_int = bound_var.as_int()?;
            let ids: Vec<i64> = vs
                .iter()
                .map(|v| scope.vctx.variants.try_id_of(name, &v.name))
                .collect::<Result<_, _>>()?;
            let min_id = ids
                .iter()
                .min()
                .copied()
                .ok_or_else(|| format!("enum `{name}` has no variants to bound"))?;
            let max_id = ids
                .iter()
                .max()
                .copied()
                .ok_or_else(|| format!("enum `{name}` has no variants to bound"))?;
            let lo = smt::int_val(min_id);
            let hi = smt::int_val(max_id);
            Ok(Some(smt::bool_and(&[
                &smt::int_ge(var_int, lo.as_int()?),
                &smt::int_le(var_int, hi.as_int()?),
            ])))
        }
        IRType::Refinement { predicate, .. } => {
            let mut pred_env = scope.env.clone();
            pred_env.insert("$".to_owned(), bound_var.clone());
            let pred_val = encode_pure_expr_inner(
                predicate,
                &pred_env,
                scope.vctx,
                scope.defs,
                scope.precheck,
            )?;
            Ok(Some(pred_val.to_bool()?))
        }
        _ => Ok(None),
    }
}

// ── Aggregation ─────────────────────────────────────────────────────

/// encode an aggregate in the pure-expression
/// context (fn contracts). Supports fieldless enums and Bool domains
/// via finite unfolding. Other domains are rejected with an error.
pub(super) fn encode_pure_aggregate(
    kind: crate::ir::types::IRAggKind,
    var: &str,
    domain: &crate::ir::types::IRType,
    body: &IRExpr,
    in_filter: Option<&IRExpr>,
    scope: PureEncodingScope<'_>,
) -> Result<SmtValue, String> {
    use crate::ir::types::IRAggKind;

    super::property::check_float_aggregate_support(var, body, in_filter, |name| {
        matches!(scope.env.get(name), Some(SmtValue::Float(_)))
    })?;

    // Collect the domain values to iterate over.
    let values: Vec<SmtValue> = match domain {
        crate::ir::types::IRType::Bool => {
            vec![smt::bool_val(false), smt::bool_val(true)]
        }
        crate::ir::types::IRType::Enum { name, variants } if !smt::enum_has_payload(domain) => {
            scope.vctx.variants.constructor_values(name, variants)?
        }
        _ => {
            return Err(format!(
                "{kind:?} aggregator over `{domain:?}` domain is not supported in \
                 fn contracts — use a fieldless enum or Bool domain"
            ));
        }
    };

    if values.is_empty() {
        return match kind {
            IRAggKind::Sum | IRAggKind::Count => Ok(smt::int_val(0)),
            IRAggKind::Product => Ok(smt::int_val(1)),
            IRAggKind::Min | IRAggKind::Max => Err(format!("{kind:?} over empty domain")),
        };
    }

    // Collect (filter_flag, body_value) for each domain element.
    let mut slot_data: Vec<(Bool, SmtValue)> = Vec::new();
    let mut inner_env = scope.env.clone();
    for v in &values {
        inner_env.insert(var.to_owned(), v.clone());
        let mut flag = smt::bool_const(true);
        if let Some(filter_expr) = in_filter {
            let membership = encode_pure_expr_inner(
                filter_expr,
                &inner_env,
                scope.vctx,
                scope.defs,
                scope.precheck,
            )?;
            flag = membership.to_bool()?;
        }
        if kind == IRAggKind::Count {
            let pred =
                encode_pure_expr_inner(body, &inner_env, scope.vctx, scope.defs, scope.precheck)?;
            let pred_bool = pred.to_bool()?;
            slot_data.push((smt::bool_and(&[&flag, &pred_bool]), smt::int_val(1)));
        } else {
            let val =
                encode_pure_expr_inner(body, &inner_env, scope.vctx, scope.defs, scope.precheck)?;
            slot_data.push((flag, val));
        }
    }

    match kind {
        IRAggKind::Sum | IRAggKind::Count => {
            let zero = slot_data.first().map_or_else(
                || super::agg_zero_from_ir(body),
                |(_, v)| super::agg_zero(v),
            );
            let mut acc = zero;
            for (cond, val) in &slot_data {
                let z = super::agg_zero(val);
                acc = smt::binop("OpAdd", &acc, &super::ite_value(cond, val, &z))?;
            }
            Ok(acc)
        }
        IRAggKind::Product => {
            let one = slot_data
                .first()
                .map_or_else(|| super::agg_one_from_ir(body), |(_, v)| super::agg_one(v));
            let mut acc = one;
            for (cond, val) in &slot_data {
                let o = super::agg_one(val);
                acc = smt::binop("OpMul", &acc, &super::ite_value(cond, val, &o))?;
            }
            Ok(acc)
        }
        IRAggKind::Min | IRAggKind::Max => {
            if slot_data.is_empty() {
                return Err(format!("{kind:?} over empty domain"));
            }
            let is_min = kind == IRAggKind::Min;
            let op = if is_min { "OpLt" } else { "OpGt" };
            let mut acc = slot_data[0].1.clone();
            let mut any_active = slot_data[0].0.clone();
            for (cond, val) in slot_data.iter().skip(1) {
                let better = smt::binop(op, val, &acc)?.to_bool()?;
                let take = smt::bool_and(&[cond, &better]);
                acc = super::ite_value(&take, val, &acc);
                let first_active = smt::bool_and(&[cond, &smt::bool_not(&any_active)]);
                acc = super::ite_value(&first_active, val, &acc);
                any_active = smt::bool_or(&[&any_active, cond]);
            }
            let undef_name = format!(
                "__agg_{}_pure_{var}_undef",
                if is_min { "min" } else { "max" }
            );
            let undef = if super::ir_expr_is_real(body) {
                smt::real_var(&undef_name)
            } else {
                smt::int_var(&undef_name)
            };
            acc = super::ite_value(&any_active, &acc, &undef);
            Ok(acc)
        }
    }
}

// ── Quantifiers ─────────────────────────────────────────────────────

/// Encode a Z3 native quantifier (forall / exists) for non-entity domains.
///
/// Creates a fresh Z3 constant for the bound variable, encodes the body with
/// that variable in scope, then wraps with `smt::forall` or
/// `smt::exists`. No patterns/triggers — Z3 uses MBQI automatically.
///
/// For restricted domains (enums, refinement types), the body is guarded by
/// a domain predicate:
/// - forall y: E | P(y) → forall y: Int | (y ∈ E) implies P(y)
/// - exists y: E | P(y) → exists y: Int | (y ∈ E) and P(y)
pub(super) fn encode_z3_quantifier(
    is_forall: bool,
    var: &str,
    domain: &crate::ir::types::IRType,
    body: &IRExpr,
    scope: PureEncodingScope<'_>,
) -> Result<SmtValue, String> {
    // A fixed finite map cannot contain every mathematical integer.
    // Keep restricted key binders and key-dependent maps on the ordinary path.
    if is_forall && matches!(domain, IRType::Int) {
        if let IRExpr::BinOp {
            op, left, right, ..
        } = body
        {
            if op == "OpMapHas"
                && matches!(&**left, IRExpr::Var { name, ty: IRType::Map {..}, .. } if name != var && scope.env.contains_key(name))
                && matches!(&**right, IRExpr::Var { name,.. } if name == var)
            {
                return Ok(smt::bool_val(false));
            }
        }
    }
    if is_forall && var.starts_with("$domain_") {
        if let Some(value) = literal_map_domain(var, domain, body, scope)? {
            return Ok(value);
        }
    }
    let result = quantify_value(is_forall, var, domain, scope.vctx, |bound| {
        let mut env = scope.env.clone();
        env.insert(var.to_owned(), bound.clone());
        let inner = scope.with_env(&env);
        let body = encode_pure_expr_inner(body, &env, inner.vctx, inner.defs, inner.precheck)?
            .to_bool()?;
        Ok(match build_domain_predicate(domain, &bound, inner)? {
            Some(guard) if is_forall => smt::bool_implies(&guard, &body),
            Some(guard) => smt::bool_and(&[&guard, &body]),
            None => body,
        })
    })?;
    Ok(SmtValue::Bool(result))
}

/// Instantiate a generated membership implication at every key written
/// to a literal map. Only an exactly empty base makes this list exhaustive.
/// Re-read the final map, so overwrites and equal keys retain their meaning.
fn literal_map_domain(
    var: &str,
    domain: &IRType,
    body: &IRExpr,
    scope: PureEncodingScope<'_>,
) -> Result<Option<SmtValue>, String> {
    let IRExpr::BinOp { op, left, .. } = body else {
        return Ok(None);
    };
    let IRExpr::BinOp {
        op: test,
        left: map,
        right: key,
        ..
    } = &**left
    else {
        return Ok(None);
    };
    let IRExpr::Var {
        name,
        ty: ty @ IRType::Map { .. },
        ..
    } = &**map
    else {
        return Ok(None);
    };
    if op != "OpImplies"
        || test != "OpMapHas"
        || name == var
        || !matches!(&**key,IRExpr::Var {name,..} if name==var)
    {
        return Ok(None);
    }
    let Some(value) = scope.env.get(name) else {
        return Ok(None);
    };
    let mut base = value.to_dynamic().reduce_literal()?;
    let mut keys = Vec::new();
    while let Some((rest, key)) = base.array_store_parts()? {
        keys.push(key);
        base = rest;
    }
    if !base.same_term(&smt::default_dynamic(ty)?) {
        return Ok(None);
    }
    let mut clauses = Vec::new();
    for key in keys {
        let mut env = scope.env.clone();
        env.insert(var.to_owned(), smt::dynamic_to_typed_value(key, domain));
        clauses.push(
            encode_pure_expr_inner(body, &env, scope.vctx, scope.defs, scope.precheck)?
                .to_bool()?,
        );
    }
    Ok(Some(SmtValue::Bool(smt::bool_and(
        &clauses.iter().collect::<Vec<_>>(),
    ))))
}

/// A map over N enum constructors is in bijection with N optional cells.
/// Binding the cells directly avoids quantifying over all integer-indexed
/// arrays and asking the solver to rediscover finite support.
pub(super) fn quantify_value(
    is_forall: bool,
    var: &str,
    domain: &IRType,
    vctx: &VerifyContext,
    body: impl FnOnce(SmtValue) -> Result<Bool, String>,
) -> Result<Bool, String> {
    if let IRType::Map { key, value } = domain {
        if let Some(keys) = super::harness::enum_map_keys(&vctx.variants, key)? {
            let absent = smt::map_none_dynamic(value)?;
            let sort = smt::dynamic_sort(&absent);
            let mut array = smt::const_array(&smt::ir_type_to_sort(key)?, &absent);
            let mut cells = Vec::with_capacity(keys.len());
            for key in keys {
                let cell = smt::dynamic_fresh(var, &sort);
                array = array.store(&key.to_dynamic(), &cell);
                cells.push(cell);
            }
            let formula = body(SmtValue::Array(array))?;
            let bounds: Vec<_> = cells.iter().collect();
            return Ok(if is_forall {
                smt::forall(&bounds, &formula)
            } else {
                smt::exists(&bounds, &formula)
            });
        }
    }
    let var_value = make_z3_bound_var_ctx(var, domain, Some(vctx))?;
    let formula = body(var_value.clone())?;
    build_z3_quantifier(is_forall, &var_value, &formula, var, domain)
}

/// Build a Z3 quantifier (`exists_const` or `forall_const`) from a bound variable
/// and body. Dispatches on the `SmtValue` variant to extract the Z3 AST node.
pub(super) fn build_z3_quantifier(
    is_forall: bool,
    bound_var: &SmtValue,
    body: &Bool,
    _var: &str,
    _domain: &crate::ir::types::IRType,
) -> Result<Bool, String> {
    let dyn_bound = bound_var.to_dynamic();
    let bounds: &[&Dynamic] = &[&dyn_bound];
    if is_forall {
        Ok(smt::forall(bounds, body))
    } else {
        Ok(smt::exists(bounds, body))
    }
}

// ── Cardinality quantifiers ─────────────────────────────────────────

/// Encode `one x: T | P(x)` — exactly one x satisfies P.
///
/// Semantics: ∃x. D(x) ∧ P(x) ∧ ∀y. D(y) ∧ P(y) → y = x
///
/// where D is the domain predicate (enum range, refinement guard, etc.)
pub(super) fn encode_z3_one(
    var: &str,
    domain: &crate::ir::types::IRType,
    body: &IRExpr,
    scope: PureEncodingScope<'_>,
) -> Result<SmtValue, String> {
    // Create bound variable x (ADT-aware via vctx)
    let x_var = make_z3_bound_var_ctx(var, domain, Some(scope.vctx))?;
    let mut x_env = scope.env.clone();
    x_env.insert(var.to_owned(), x_var.clone());
    let x_scope = scope.with_env(&x_env);

    // Encode P(x)
    let p_x = encode_pure_expr_inner(
        body,
        x_scope.env,
        x_scope.vctx,
        x_scope.defs,
        x_scope.precheck,
    )?
    .to_bool()?;

    // Domain predicate for x
    let d_x = build_domain_predicate(domain, &x_var, x_scope)?;

    // D(x) ∧ P(x)
    let x_satisfies = match &d_x {
        Some(dp) => smt::bool_and(&[dp, &p_x]),
        None => p_x.clone(),
    };

    // Create a fresh bound variable y (different Z3 name, ADT-aware)
    let y_name = format!("{var}__unique");
    let y_var = make_z3_bound_var_ctx(&y_name, domain, Some(scope.vctx))?;
    let mut y_env = scope.env.clone();
    y_env.insert(var.to_owned(), y_var.clone());
    let y_scope = scope.with_env(&y_env);

    // Encode P(y) — same body, but with y bound to the quantifier variable
    let p_y = encode_pure_expr_inner(
        body,
        y_scope.env,
        y_scope.vctx,
        y_scope.defs,
        y_scope.precheck,
    )?
    .to_bool()?;

    // Domain predicate for y
    let d_y = build_domain_predicate(domain, &y_var, y_scope)?;

    // D(y) ∧ P(y) → y = x
    let y_satisfies = match &d_y {
        Some(dp) => smt::bool_and(&[dp, &p_y]),
        None => p_y,
    };
    let y_eq_x = smt::smt_eq(&y_var, &x_var)?;
    let uniqueness_body = smt::bool_implies(&y_satisfies, &y_eq_x);

    // ∀y. D(y) ∧ P(y) → y = x
    let forall_unique = build_z3_quantifier(true, &y_var, &uniqueness_body, &y_name, domain)?;

    // ∃x. D(x) ∧ P(x) ∧ (∀y. D(y) ∧ P(y) → y = x)
    let exists_body = smt::bool_and(&[&x_satisfies, &forall_unique]);
    let result = build_z3_quantifier(false, &x_var, &exists_body, var, domain)?;

    Ok(SmtValue::Bool(result))
}

/// Encode `lone x: T | P(x)` — at most one x satisfies P.
///
/// Semantics: ∀x, y. D(x) ∧ D(y) ∧ P(x) ∧ P(y) → x = y
///
/// where D is the domain predicate (enum range, refinement guard, etc.)
pub(super) fn encode_z3_lone(
    var: &str,
    domain: &crate::ir::types::IRType,
    body: &IRExpr,
    scope: PureEncodingScope<'_>,
) -> Result<SmtValue, String> {
    // Create bound variable x (ADT-aware via vctx)
    let x_var = make_z3_bound_var_ctx(var, domain, Some(scope.vctx))?;
    let mut x_env = scope.env.clone();
    x_env.insert(var.to_owned(), x_var.clone());
    let x_scope = scope.with_env(&x_env);

    // Create bound variable y (different Z3 name, ADT-aware)
    let y_name = format!("{var}__unique");
    let y_var = make_z3_bound_var_ctx(&y_name, domain, Some(scope.vctx))?;
    let mut y_env = scope.env.clone();
    y_env.insert(var.to_owned(), y_var.clone());
    let y_scope = scope.with_env(&y_env);

    // Encode P(x) and P(y)
    let p_x = encode_pure_expr_inner(
        body,
        x_scope.env,
        x_scope.vctx,
        x_scope.defs,
        x_scope.precheck,
    )?
    .to_bool()?;
    let p_y = encode_pure_expr_inner(
        body,
        y_scope.env,
        y_scope.vctx,
        y_scope.defs,
        y_scope.precheck,
    )?
    .to_bool()?;

    // Domain predicates
    let d_x = build_domain_predicate(domain, &x_var, x_scope)?;
    let d_y = build_domain_predicate(domain, &y_var, y_scope)?;

    // D(x) ∧ D(y) ∧ P(x) ∧ P(y)
    let mut antecedents = Vec::new();
    if let Some(dp) = &d_x {
        antecedents.push(dp.clone());
    }
    if let Some(dp) = &d_y {
        antecedents.push(dp.clone());
    }
    antecedents.push(p_x);
    antecedents.push(p_y);
    let antecedent_refs: Vec<&Bool> = antecedents.iter().collect();
    let lhs = smt::bool_and(&antecedent_refs);

    // x = y
    let x_eq_y = smt::smt_eq(&x_var, &y_var)?;

    // D(x) ∧ D(y) ∧ P(x) ∧ P(y) → x = y
    let forall_body = smt::bool_implies(&lhs, &x_eq_y);

    // ∀y. [body]
    let inner = build_z3_quantifier(true, &y_var, &forall_body, &y_name, domain)?;
    // ∀x. ∀y. [body]
    let result = build_z3_quantifier(true, &x_var, &inner, var, domain)?;

    Ok(SmtValue::Bool(result))
}

// ── Lambda encoding ─────────────────────────────────────────────────

/// Encode a lambda expression as a Z3 uninterpreted function with a
/// definitional axiom.
///
/// For `fn(x: T): R => body`:
/// 1. Uncurry nested Lams to get all parameters
/// 2. Create `smt::func_decl("__lambda_N", domain_sorts, range_sort)`
/// 3. Create Z3 bound variables for each parameter
/// 4. Encode the body with parameters in scope
/// 5. Assert definitional axiom: `forall params. f(params) == body`
/// 6. Return `SmtValue::Func(func_decl)`
///
/// Handles curried lambdas: `Lam(x, Lam(y, body))` → `f(x, y) == body`.
fn encode_lambda(
    expr: &IRExpr,
    env: &HashMap<String, SmtValue>,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    precheck: Option<&PrecheckCtx<'_>>,
) -> Result<SmtValue, String> {
    // Uncurry: collect all nested Lam parameters
    let mut params: Vec<(&str, &crate::ir::types::IRType)> = Vec::new();
    let mut current = expr;
    while let IRExpr::Lam {
        param,
        param_type,
        body,
        ..
    } = current
    {
        params.push((param.as_str(), param_type));
        current = body;
    }
    let body_expr = current;

    if params.is_empty() {
        return Err("empty lambda (no parameters)".to_owned());
    }

    // Create Z3 variables for parameters (ADT-aware via vctx)
    let mut inner_env = env.clone();
    let mut bound_vars: Vec<SmtValue> = Vec::new();
    let mut domain_sorts: Vec<Sort> = Vec::new();
    for (pname, pty) in &params {
        let var = make_z3_bound_var_ctx(pname, pty, Some(vctx))?;
        // Extract the sort from the created variable
        let sort = smt::dynamic_sort(&var.to_dynamic());
        domain_sorts.push(sort);
        inner_env.insert((*pname).to_owned(), var.clone());
        bound_vars.push(var);
    }
    let domain_refs: Vec<&Sort> = domain_sorts.iter().collect();

    // Encode the body with all params in scope
    let body_val = encode_pure_expr_inner(body_expr, &inner_env, vctx, defs, precheck)?;

    // Determine range sort from the encoded body value
    let range_sort = smt::dynamic_sort(&body_val.to_dynamic());

    // Create the uninterpreted function
    let lambda_id = LAMBDA_COUNTER.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let func_name = format!("__lambda_{lambda_id}");
    let func_decl = smt::func_decl(func_name.as_str(), &domain_refs, &range_sort);

    // Build the definitional axiom: forall params. f(params) == body
    // Use Dynamic for all parameter types (works for scalars and ADTs)
    let bound_dyns: Vec<Dynamic> = bound_vars.iter().map(SmtValue::to_dynamic).collect();
    let app_args: Vec<&Dynamic> = bound_dyns.iter().collect();
    let app_result = smt::func_decl_apply(&func_decl, &app_args);
    let app_smt = dynamic_to_smt_value(app_result);
    let eq = smt::smt_eq(&app_smt, &body_val)?;

    // Quantify over all parameters using Dynamic binders
    let bounds: Vec<&Dynamic> = bound_dyns.iter().collect();
    let axiom = smt::forall(&bounds, &eq);

    super::push_lambda_axiom(axiom);

    Ok(SmtValue::Func(std::rc::Rc::new((
        func_decl,
        domain_sorts,
        range_sort,
    ))))
}

/// Encode a partial application as a new uninterpreted function.
///
/// Given `f(a1,..., ak)` where `f` has arity `n > k`, creates a fresh
/// function `g(x_{k+1},..., x_n)` with axiom:
/// `forall x_{k+1},..., x_n. g(x_{k+1},..., x_n) = f(a1,..., ak, x_{k+1},..., x_n)`
///
/// This models currying: `add(1)` creates `inc(y) = add(1, y)`.
fn encode_partial_application(
    orig_func: &FuncDecl,
    param_sorts: &[Sort],
    range_sort: &Sort,
    bound_args: &[Dynamic],
) -> Result<SmtValue, String> {
    let remaining_param_sorts: Vec<Sort> = param_sorts[bound_args.len()..].to_vec();
    let remaining_sort_refs: Vec<&Sort> = remaining_param_sorts.iter().collect();

    // Create fresh function symbol for the partial application
    let partial_id = LAMBDA_COUNTER.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let partial_name = format!("__partial_{partial_id}");
    let partial_func = smt::func_decl(partial_name.as_str(), &remaining_sort_refs, range_sort);

    // Create bound variables for the remaining parameters
    let mut remaining_vars: Vec<Dynamic> = Vec::new();
    for (i, sort) in remaining_param_sorts.iter().enumerate() {
        let var_name = format!("__parg_{partial_id}_{i}");
        remaining_vars.push(smt::dynamic_const(var_name.as_str(), sort));
    }

    // Build: g(x_{k+1},..., x_n)
    let partial_arg_refs: Vec<&Dynamic> = remaining_vars.iter().collect();
    let partial_app = smt::func_decl_apply(&partial_func, &partial_arg_refs);

    // Build: f(a1,..., ak, x_{k+1},..., x_n)
    let mut full_args: Vec<Dynamic> = bound_args.to_vec();
    full_args.extend(remaining_vars.iter().cloned());
    let full_arg_refs: Vec<&Dynamic> = full_args.iter().collect();
    let full_app = smt::func_decl_apply(orig_func, &full_arg_refs);

    // Definitional axiom: g(remaining) == f(bound, remaining)
    let eq = smt::dynamic_eq(&partial_app, &full_app);

    // Quantify over remaining parameters
    let bounds: Vec<&Dynamic> = remaining_vars.iter().collect();
    let axiom = if bounds.is_empty() {
        eq
    } else {
        smt::forall(&bounds, &eq)
    };

    super::push_lambda_axiom(axiom);

    Ok(SmtValue::Func(std::rc::Rc::new((
        partial_func,
        remaining_param_sorts,
        range_sort.clone(),
    ))))
}

fn check_collection_read(
    valid: Bool,
    message: &str,
    span: Option<crate::span::Span>,
    scope: PureEncodingScope<'_>,
) -> Result<(), String> {
    let PureEncodingScope {
        env,
        vctx,
        defs,
        precheck,
    } = scope;
    let solver = super::fn_verify::new_timed_solver();
    super::assert_lambda_axioms_on(&solver);
    solver.assert(super::property::current_harness_div_guard());
    if let Some(ctx) = precheck {
        for req in ctx.fn_requires {
            solver.assert(encode_pure_expr(req, env, vctx, defs)?.to_bool()?);
        }
        for assumption in ctx.extra_assumptions {
            solver.assert(assumption);
        }
    }
    solver.assert(smt::bool_not(&valid));
    if super::fn_verify::check_with_fn_domains(&solver) != SatResult::Unsat {
        record_fn_precondition_failure_span(span);
        return Err(message.to_owned());
    }
    Ok(())
}

fn encode_pure_guarded(
    expr: &IRExpr,
    scope: PureEncodingScope<'_>,
    guard: &Bool,
) -> Result<SmtValue, String> {
    super::call_domains::with_guard(guard.clone(), || {
        let Some(ctx) = scope.precheck else {
            return encode_pure_expr(expr, scope.env, scope.vctx, scope.defs);
        };
        let mut assumptions = ctx.extra_assumptions.to_vec();
        assumptions.push(guard.clone());
        let guarded = PrecheckCtx {
            extra_assumptions: &assumptions,
            ..*ctx
        };
        encode_pure_expr_checked(expr, scope.env, scope.vctx, scope.defs, &guarded)
    })
}

// ── Literal, ITE, match ─────────────────────────────────────────────

/// Encode a literal value to Z3.
pub(super) fn encode_pure_lit(
    value: &crate::ir::types::LitVal,
    _ty: &crate::ir::types::IRType,
) -> Result<SmtValue, String> {
    use crate::ir::types::LitVal;
    match value {
        LitVal::Int { value } => Ok(smt::int_val(*value)),
        LitVal::BigInt { value } => Ok(smt::big_int_val(value)),
        LitVal::Bool { value } => Ok(smt::bool_val(*value)),
        LitVal::Real { value } => Ok(smt::real_literal(*value)),
        // `float` is IEEE-754 binary64, a distinct sort from `real` (DDR-059).
        LitVal::Float { value } => Ok(smt::float_lit(*value)),
        LitVal::Str { value } => {
            // Strings are encoded as Int (see smt::ir_type_to_sort).
            Ok(smt::int_val(crate::verify::literal::string_literal_id(
                value,
            )))
        }
    }
}

/// Encode an if-then-else at the `SmtValue` level.
pub(super) fn encode_ite(
    cond: &Bool,
    then_val: &SmtValue,
    else_val: &SmtValue,
) -> Result<SmtValue, String> {
    if matches!(
        then_val,
        SmtValue::SeqView { .. } | SmtValue::SeqUpdate { .. }
    ) || matches!(
        else_val,
        SmtValue::SeqView { .. } | SmtValue::SeqUpdate { .. }
    ) {
        return Ok(smt::smt_ite(cond, then_val, else_val));
    }
    match (then_val, else_val) {
        (SmtValue::Int(t), SmtValue::Int(e)) => Ok(SmtValue::Int(smt::int_ite(cond, t, e))),
        (SmtValue::Bool(t), SmtValue::Bool(e)) => Ok(SmtValue::Bool(smt::bool_ite(cond, t, e))),
        (SmtValue::Real(t), SmtValue::Real(e)) => Ok(SmtValue::Real(smt::real_ite(cond, t, e))),
        (SmtValue::Array(t), SmtValue::Array(e)) => Ok(SmtValue::Array(smt::array_ite(cond, t, e))),
        (SmtValue::Dynamic(t), SmtValue::Dynamic(e)) => {
            Ok(SmtValue::Dynamic(smt::dynamic_ite(cond, t, e)))
        }
        // Cross-variant: coerce to Dynamic
        _ => {
            let t_dyn = then_val.to_dynamic();
            let e_dyn = else_val.to_dynamic();
            Ok(SmtValue::Dynamic(smt::dynamic_ite(cond, &t_dyn, &e_dyn)))
        }
    }
}

pub(super) fn generated_domain_arm(arm: &crate::ir::types::IRMatchArm) -> bool {
    use crate::ir::types::IRPattern;
    let IRPattern::PCtor { fields, .. } = &arm.pattern else {
        return false;
    };
    fields.iter().any(
        |field| matches!(&field.pattern, IRPattern::PVar { name } if name.starts_with("$domain_")),
    )
}

/// Encode a match expression in the pure context.
///
/// Each arm is encoded as an ITE chain:
/// match e { P1 => b1, P2 => b2, _ => b3 }
/// → ite(P1(e), b1, ite(P2(e), b2, b3))
pub(super) fn encode_pure_match(
    scrut: &SmtValue,
    arms: &[crate::ir::types::IRMatchArm],
    env: &HashMap<String, SmtValue>,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    precheck: Option<&PrecheckCtx<'_>>,
) -> Result<SmtValue, String> {
    if arms.is_empty() {
        return Err("empty match expression".to_owned());
    }

    let mut prior = smt::bool_const(true);
    let mut branches = Vec::new();
    for (index, arm) in arms.iter().enumerate() {
        let arm_cond = encode_pattern_cond(scrut, &arm.pattern, env, vctx)?;
        // Generated field-domain matches need only the applicable constructor.
        // In particular, do not unfold a quantified collection on a different arm.
        if generated_domain_arm(arm)
            && index + 1 < arms.len()
            && smt::bool_to_dynamic(&arm_cond)
                .reduce_literal()?
                .as_bool()
                .and_then(|b| b.as_bool())
                == Some(false)
        {
            continue;
        }
        let mut arm_env = env.clone();
        bind_pattern_vars(&arm.pattern, scrut, &mut arm_env, vctx)?;
        let scope = PureEncodingScope {
            env: &arm_env,
            vctx,
            defs,
            precheck,
        };
        let reached = smt::bool_and(&[&prior, &arm_cond]);
        let full_cond = if let Some(guard) = &arm.guard {
            let guard_bool = encode_pure_guarded(guard, scope, &reached)?.to_bool()?;
            smt::bool_and(&[&arm_cond, &guard_bool])
        } else {
            arm_cond
        };
        // The existing term uses the last arm as the default. Do not assume
        // its pattern/guard when proving that default body's obligations.
        let body_guard = if index + 1 == arms.len() {
            prior.clone()
        } else {
            smt::bool_and(&[&prior, &full_cond])
        };
        let body = encode_pure_guarded(&arm.body, scope, &body_guard)?;
        prior = smt::bool_and(&[&prior, &smt::bool_not(&full_cond)]);
        branches.push((full_cond, body));
    }
    let mut result = None;
    for (condition, body) in branches.into_iter().rev() {
        result = Some(match result {
            Some(otherwise) => encode_ite(&condition, &body, &otherwise)?,
            None => body,
        });
    }

    result.ok_or_else(|| "empty match".to_owned())
}

// ── Pattern matching helpers ────────────────────────────────────────

/// Find the ADT sort that matches a scrutinee's Z3 sort.
/// Returns `(enum_name, &DatatypeSort)` if found.
pub(super) fn resolve_scrut_adt<'a>(
    scrut: &SmtValue,
    vctx: &'a VerifyContext,
) -> Option<(&'a str, &'a smt::DatatypeSort)> {
    if let SmtValue::Dynamic(d) = scrut {
        let scrut_sort = smt::sort_name(&smt::dynamic_sort(d));
        for (name, dt) in &vctx.adt_sorts {
            if smt::sort_name(&dt.sort()) == scrut_sort {
                return Some((name.as_str(), dt));
            }
        }
    }
    None
}

/// Encode a pattern match condition as a Z3 Bool.
///
/// Constructor patterns are resolved against the scrutinee's ADT sort
/// (type-directed), not by scanning all ADTs globally.
pub(super) fn encode_pattern_cond(
    scrut: &SmtValue,
    pattern: &crate::ir::types::IRPattern,
    _env: &HashMap<String, SmtValue>,
    vctx: &VerifyContext,
) -> Result<Bool, String> {
    use crate::ir::types::IRPattern;
    match pattern {
        IRPattern::PWild | IRPattern::PVar { .. } => Ok(smt::bool_const(true)),
        IRPattern::PCtor { name, fields } => {
            // Type-directed: resolve against the scrutinee's ADT sort
            if let Some((_enum_name, dt)) = resolve_scrut_adt(scrut, vctx) {
                for variant in &dt.variants {
                    let ctor_name = smt::func_decl_name(&variant.constructor);
                    if ctor_name == *name || format!("{_enum_name}::{ctor_name}") == *name {
                        let scrut_dyn = scrut.to_dynamic();
                        let result = smt::func_decl_apply(&variant.tester, &[&scrut_dyn]);
                        let mut cond = smt::dynamic_as_bool(&result)
                            .ok_or_else(|| format!("ADT tester did not return Bool for {name}"))?;
                        // A constructor pattern matches only if the nested field
                        // patterns also match: extract each field via its
                        // accessor and conjoin the field's own match condition.
                        // Without this, `A { inner: X }` would match any `A`.
                        for field_pat in fields {
                            let accessor = variant
                                .accessors
                                .iter()
                                .find(|a| smt::func_decl_name(a) == field_pat.name)
                                .ok_or_else(|| {
                                    format!(
                                        "unknown field '{}' in pattern for constructor '{name}'",
                                        field_pat.name
                                    )
                                })?;
                            let field_val = smt::func_decl_apply(accessor, &[&scrut_dyn]);
                            let field_smt = dynamic_to_smt_value(field_val);
                            let field_cond =
                                encode_pattern_cond(&field_smt, &field_pat.pattern, _env, vctx)?;
                            cond = smt::bool_and(&[&cond, &field_cond]);
                        }
                        return Ok(cond);
                    }
                }
                return Err(format!(
                    "unknown constructor '{name}' for enum '{_enum_name}'"
                ));
            }
            // Fallback: flat Int encoding for fieldless enums (no nested fields).
            let scrut_int = scrut.as_int()?;
            for ((type_name, variant_name), id) in &vctx.variants.to_id {
                if variant_name == name || format!("{type_name}::{variant_name}") == *name {
                    return Ok(smt::int_eq(scrut_int, &smt::int_lit(*id)));
                }
            }
            Err(format!("unknown constructor pattern: {name}"))
        }
        IRPattern::POr { left, right } => {
            let l = encode_pattern_cond(scrut, left, _env, vctx)?;
            let r = encode_pattern_cond(scrut, right, _env, vctx)?;
            Ok(smt::bool_or(&[&l, &r]))
        }
    }
}

/// Bind pattern variables into the environment.
///
/// For ADT-encoded enums with constructor fields, extracts field values
/// using Z3 datatype accessor functions. For fieldless enums, no bindings
/// are needed from the constructor itself.
pub(super) fn bind_pattern_vars(
    pattern: &crate::ir::types::IRPattern,
    scrut: &SmtValue,
    env: &mut HashMap<String, SmtValue>,
    vctx: &VerifyContext,
) -> Result<(), String> {
    use crate::ir::types::IRPattern;
    match pattern {
        IRPattern::PVar { name } => {
            env.insert(name.clone(), scrut.clone());
            Ok(())
        }
        IRPattern::PWild => Ok(()),
        IRPattern::PCtor { name, fields } => {
            if fields.is_empty() {
                return Ok(());
            }
            // Type-directed: resolve against the scrutinee's ADT sort
            if let Some((_enum_name, dt)) = resolve_scrut_adt(scrut, vctx) {
                for variant in &dt.variants {
                    let ctor_name = smt::func_decl_name(&variant.constructor);
                    if ctor_name == *name
                        || !_enum_name.is_empty() && format!("{_enum_name}::{ctor_name}") == *name
                    {
                        // Extract fields by name — match each pattern field to
                        // the accessor with the same name, not by position.
                        let scrut_dyn = scrut.to_dynamic();
                        for field_pat in fields {
                            let accessor = variant
                                .accessors
                                .iter()
                                .find(|a| smt::func_decl_name(a) == field_pat.name)
                                .ok_or_else(|| {
                                    format!(
                                        "unknown field '{}' in pattern for constructor '{name}'",
                                        field_pat.name
                                    )
                                })?;
                            let field_val = smt::func_decl_apply(accessor, &[&scrut_dyn]);
                            let smt_val = dynamic_to_smt_value(field_val);
                            bind_pattern_vars(&field_pat.pattern, &smt_val, env, vctx)?;
                        }
                        return Ok(());
                    }
                }
            }
            Err(format!(
                "constructor field destructuring requires algebraic datatype encoding — \
                 enum variant '{name}' not found in registered ADT sorts"
            ))
        }
        IRPattern::POr { left, right } => {
            bind_pattern_vars(left, scrut, env, vctx)?;
            bind_pattern_vars(right, scrut, env, vctx)
        }
    }
}

/// Restore lexical pattern bindings without reverting unrelated mutations.
pub(super) fn restore_pattern_bindings<T: Clone>(
    previous: &HashMap<String, T>,
    pattern: &crate::ir::types::IRPattern,
    current: &mut HashMap<String, T>,
) {
    let mut names = HashSet::new();
    collect_pattern_binders(pattern, &mut names);
    for name in names {
        if let Some(value) = previous.get(&name) {
            current.insert(name, value.clone());
        } else {
            current.remove(&name);
        }
    }
}

/// Collect variable names bound by a pattern (for binder-aware traversal).
pub(super) fn collect_pattern_binders(
    pat: &crate::ir::types::IRPattern,
    bound: &mut HashSet<String>,
) {
    match pat {
        crate::ir::types::IRPattern::PVar { name } => {
            bound.insert(name.clone());
        }
        crate::ir::types::IRPattern::PCtor { fields, .. } => {
            for f in fields {
                collect_pattern_binders(&f.pattern, bound);
            }
        }
        crate::ir::types::IRPattern::POr { left, right } => {
            collect_pattern_binders(left, bound);
            collect_pattern_binders(right, bound);
        }
        crate::ir::types::IRPattern::PWild => {}
    }
}

#[cfg(test)]
#[allow(clippy::needless_borrows_for_generic_args)]
mod tests {
    use super::*;
    use crate::ir::types::{
        IRExpr, IRFunction, IRMatchArm, IRPattern, IRProgram, IRType, IRTypeEntry, IRVariant,
        LitVal,
    };
    use crate::verify::unsupported_corpus;

    fn empty_ir() -> IRProgram {
        IRProgram {
            interfaces: vec![],
            types: vec![],
            constants: vec![],
            functions: vec![],
            entities: vec![],
            systems: vec![],
            verifies: vec![],
            theorems: vec![],
            axioms: vec![],
            lemmas: vec![],
            scenes: vec![],
        }
    }

    fn enum_ir() -> IRProgram {
        IRProgram {
            interfaces: vec![],
            types: vec![IRTypeEntry {
                name: "Status".to_owned(),
                ty: IRType::Enum {
                    name: "Status".to_owned(),
                    variants: vec![IRVariant::simple("Pending"), IRVariant::simple("Done")],
                },
            }],
            ..empty_ir()
        }
    }

    #[test]
    fn sequence_slice_encoder_checks_bounds_before_native_extraction() {
        let ir =
            super::super::tests::lower_source_file("prefix.ab", "fn pair(): Seq<int> = Seq(2, 4);");
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let pair = &defs.get("pair").unwrap().body;
        let prefix = |value| {
            encode_pure_expr(
                &IRExpr::BinOp {
                    op: "OpSeqPrefix".into(),
                    left: Box::new(pair.clone()),
                    right: Box::new(IRExpr::Lit {
                        ty: IRType::Int,
                        value: LitVal::Int { value },
                        span: None,
                    }),
                    ty: IRType::Seq {
                        element: Box::new(IRType::Int),
                    },
                    span: None,
                },
                &HashMap::new(),
                &vctx,
                &defs,
            )
        };
        assert!(prefix(3).is_err_and(|e| e.contains("slice")));
        assert!(prefix(2).is_ok());
    }

    #[test]
    fn symbolic_tail_supplies_a_valid_decomposition_for_recursive_proofs() {
        use super::super::fn_verify::{clear_lambda_axioms, clone_lambda_axioms};
        let ir = super::super::tests::lower_source_file(
            "tail.ab",
            "fn tail_of(xs: Seq<int>): Seq<int> = Seq::tail(xs);",
        );
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let entry = defs.get("tail_of").unwrap();
        let xs = make_z3_var_ctx("xs", &entry.params[0].1, Some(&vctx)).unwrap();
        clear_lambda_axioms();
        encode_pure_expr(
            &entry.body,
            &HashMap::from([("xs".into(), xs)]),
            &vctx,
            &defs,
        )
        .unwrap();
        let facts = clone_lambda_axioms();
        clear_lambda_axioms();
        assert_eq!(facts.len(), 1, "expected a ground head/tail decomposition");
        // Discharge the encoder's fact independently, including the empty case.
        let solver = AbideSolver::new();
        solver.assert(smt::bool_not(&facts[0]));
        assert_eq!(solver.check(), SatResult::Unsat);
    }

    #[test]
    fn record_payload_sort_agrees_with_enum_parameter_sort() {
        use crate::verify::solver::{set_active_solver_family, SolverFamily};
        for family in [SolverFamily::Z3, SolverFamily::Cvc5] {
            set_active_solver_family(family).unwrap();
            let ty = IRType::Enum {
                name: "Value".to_owned(),
                variants: vec![IRVariant {
                    name: "Data".to_owned(),
                    fields: vec![crate::ir::types::IRVariantField {
                        name: "value".to_owned(),
                        ty: IRType::Int,
                    }],
                }],
            };
            let ir = IRProgram {
                types: vec![IRTypeEntry {
                    name: "Value".to_owned(),
                    ty: ty.clone(),
                }],
                ..empty_ir()
            };
            let vctx = VerifyContext::from_ir(&ir);
            let value = make_z3_var_ctx("payload", &ty, Some(&vctx)).unwrap();
            assert_eq!(
                smt::sort_name(&smt::ir_type_to_sort(&ty).expect("valid test encoding")),
                smt::sort_name(&smt::dynamic_sort(&value.to_dynamic()))
            );
        }
        set_active_solver_family(SolverFamily::Z3).unwrap();
    }

    #[test]
    fn record_product_encoding_preserves_named_projection() {
        use crate::verify::solver::{set_active_solver_family, SolverFamily};
        for family in [SolverFamily::Z3, SolverFamily::Cvc5] {
            set_active_solver_family(family).unwrap();
            let ir = empty_ir();
            let vctx = VerifyContext::from_ir(&ir);
            let defs = defenv::DefEnv::from_ir(&ir);
            let ty = IRType::Record {
                name: "Point".to_owned(),
                fields: vec![crate::ir::types::IRRecordField {
                    name: "x".to_owned(),
                    ty: IRType::Int,
                }],
            };
            let value = IRExpr::Tuple {
                ty,
                elements: vec![IRExpr::Lit {
                    ty: IRType::Int,
                    value: LitVal::Int { value: 7 },
                    span: None,
                }],
                span: None,
            };
            let expr = IRExpr::Field {
                expr: Box::new(value),
                field: "x".to_owned(),
                ty: IRType::Int,
                span: None,
            };
            let result =
                encode_pure_expr(&expr, &HashMap::new(), &vctx, &defs).expect("record projection");
            let solver = AbideSolver::new();
            solver.assert(&smt::bool_not(&smt::int_eq(
                result.as_int().unwrap(),
                &smt::int_lit(7),
            )));
            assert_eq!(solver.check(), SatResult::Unsat);
        }
        set_active_solver_family(SolverFamily::Z3).unwrap();
    }

    #[test]
    fn pure_encoder_rejects_shared_unsupported_ir_corpus() {
        let ir = empty_ir();
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let env = HashMap::new();

        for case in unsupported_corpus::pure_expression_rejection_cases() {
            encode_pure_expr(&case.expr, &env, &vctx, &defs).expect_err(
                "unsupported pure corpus case must not encode to a successful SMT value",
            );
        }
    }

    #[test]
    fn make_z3_var_covers_supported_and_unsupported_types() {
        assert!(matches!(
            make_z3_var("x", &IRType::Int),
            Ok(SmtValue::Int(_))
        ));
        assert!(matches!(
            make_z3_var("b", &IRType::Bool),
            Ok(SmtValue::Bool(_))
        ));
        assert!(matches!(
            make_z3_var("r", &IRType::Real),
            Ok(SmtValue::Real(_))
        ));
        assert!(matches!(
            make_z3_var(
                "s",
                &IRType::Set {
                    element: Box::new(IRType::Int)
                }
            ),
            Ok(SmtValue::Array(_))
        ));
        assert!(matches!(
            make_z3_var(
                "x",
                &IRType::Refinement {
                    base: Box::new(IRType::Int),
                    predicate: Box::new(IRExpr::Lit {
                        ty: IRType::Bool,
                        value: LitVal::Bool { value: true },
                        span: None,
                    }),
                }
            ),
            Ok(SmtValue::Int(_))
        ));
        assert!(make_z3_var(
            "e",
            &IRType::Entity {
                name: "Order".to_owned()
            }
        )
        .is_err());
    }

    #[test]
    fn encode_pure_lit_and_ite_cover_all_literal_kinds() {
        assert!(matches!(
            encode_pure_lit(&LitVal::Int { value: 3 }, &IRType::Int),
            Ok(SmtValue::Int(_))
        ));
        assert!(matches!(
            encode_pure_lit(&LitVal::Bool { value: true }, &IRType::Bool),
            Ok(SmtValue::Bool(_))
        ));
        assert!(matches!(
            encode_pure_lit(
                &LitVal::Real {
                    value: "1.5".parse().unwrap()
                },
                &IRType::Real
            ),
            Ok(SmtValue::Real(_))
        ));
        assert!(matches!(
            encode_pure_lit(&LitVal::Float { value: 2.5 }, &IRType::Float),
            Ok(SmtValue::Float(_))
        ));
        let string_lit = encode_pure_lit(
            &LitVal::Str {
                value: "abc".to_owned(),
            },
            &IRType::String,
        )
        .expect("string literal");
        assert_eq!(
            string_lit.as_int().expect("string int").as_i64(),
            Some(crate::verify::literal::string_literal_id("abc"))
        );

        let cond = smt::bool_const(true);
        assert!(matches!(
            encode_ite(&cond, &smt::int_val(1), &smt::int_val(2)),
            Ok(SmtValue::Int(_))
        ));
        assert!(matches!(
            encode_ite(&cond, &smt::bool_val(true), &smt::bool_val(false)),
            Ok(SmtValue::Bool(_))
        ));
        assert!(matches!(
            encode_ite(&cond, &smt::real_val(1, 1), &smt::real_val(2, 1)),
            Ok(SmtValue::Real(_))
        ));
        assert!(matches!(
            encode_ite(&cond, &smt::int_val(1), &smt::bool_val(false)),
            Ok(SmtValue::Dynamic(_))
        ));
    }

    #[test]
    fn real_literal_encoding_keeps_seventh_decimal_place() {
        let encoded = encode_pure_lit(
            &LitVal::Real {
                value: "0.0000009".parse().unwrap(),
            },
            &IRType::Real,
        )
        .unwrap();
        let solver = smt::AbideSolver::new();
        solver.assert(smt::bool_not(
            &smt::smt_eq(&encoded, &smt::real_val(9, 10_000_000)).unwrap(),
        ));
        assert_eq!(solver.check(), smt::SatResult::Unsat);
    }

    #[test]
    fn enum_map_quantifiers_admit_independent_optional_cells() {
        use crate::verify::solver::{set_active_solver_family, SolverFamily};
        let ir = crate::verify::tests::lower_source_file(
            "both.ab", "enum Color = Red | Blue; fn both(): bool { exists m:Map<Color,int> | @Red in m and @Blue in m }");
        for family in [SolverFamily::Cvc5, SolverFamily::Z3] {
            set_active_solver_family(family).unwrap();
            let vctx = VerifyContext::from_ir(&ir);
            let defs = defenv::DefEnv::from_ir(&ir);
            let exists = encode_pure_expr(&ir.functions[0].body, &HashMap::new(), &vctx, &defs)
                .unwrap()
                .to_bool()
                .unwrap();
            let solver = AbideSolver::new();
            solver.set_timeout(2000);
            solver.assert(smt::bool_not(&exists));
            assert_eq!(solver.check(), SatResult::Unsat, "{family:?}");
        }
    }

    #[test]
    fn quantified_enum_map_support_excludes_nonconstructor_slots() {
        let ir = crate::verify::tests::lower_source_file(
            "keys.ab",
            "enum Color = Red | Blue; fn exists_map(): bool { exists m: Map<Color,int> | true }",
        );
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let IRExpr::Exists { var, body, .. } = &ir.functions[0].body else {
            panic!("expected map binder")
        };
        let red = vctx.variants.try_id_of("Color", "Red").unwrap();
        let absent = smt::map_none_dynamic(&IRType::Int).unwrap();
        let present = smt::map_some_dynamic(&IRType::Int, &smt::int_val(7)).unwrap();
        let empty = smt::const_array(&smt::ir_type_to_sort(&IRType::Int).unwrap(), &absent);
        for (tag, valid) in [(red, true), (-1, false)] {
            let map = SmtValue::Array(empty.store(&smt::int_val(tag).to_dynamic(), &present));
            let env = HashMap::from([(var.clone(), map)]);
            let admitted = encode_pure_expr(body, &env, &vctx, &defs)
                .unwrap()
                .to_bool()
                .unwrap();
            let solver = smt::AbideSolver::new();
            solver.set_timeout(1500);
            solver.assert(if valid {
                smt::bool_not(&admitted)
            } else {
                admitted
            });
            assert_eq!(
                solver.check(),
                smt::SatResult::Unsat,
                "constructor tag {tag}"
            );
        }
    }

    #[test]
    fn build_domain_predicate_handles_enum_and_refinement() {
        let ir = enum_ir();
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);

        let enum_ty = IRType::Enum {
            name: "Status".to_owned(),
            variants: vec![IRVariant::simple("Pending"), IRVariant::simple("Done")],
        };
        let bound = smt::int_var("status");
        let env = HashMap::new();
        let pred = build_domain_predicate(
            &enum_ty,
            &bound,
            PureEncodingScope {
                env: &env,
                vctx: &vctx,
                defs: &defs,
                precheck: None,
            },
        )
        .expect("enum predicate")
        .expect("flat enum domain predicate");

        let solver = AbideSolver::new();
        solver.assert(&pred);
        solver.assert(&smt::int_eq(
            bound.as_int().expect("int bound"),
            &smt::int_lit(2),
        ));
        assert_eq!(solver.check(), SatResult::Unsat);

        let refinement = IRType::Refinement {
            base: Box::new(IRType::Int),
            predicate: Box::new(IRExpr::BinOp {
                op: "OpGt".to_owned(),
                left: Box::new(IRExpr::Var {
                    name: "$".to_owned(),
                    ty: IRType::Int,
                    span: None,
                }),
                right: Box::new(IRExpr::Lit {
                    ty: IRType::Int,
                    value: LitVal::Int { value: 0 },
                    span: None,
                }),
                ty: IRType::Bool,
                span: None,
            }),
        };
        let refinement_pred = build_domain_predicate(
            &refinement,
            &smt::int_val(1),
            PureEncodingScope {
                env: &env,
                vctx: &vctx,
                defs: &defs,
                precheck: None,
            },
        )
        .expect("refinement predicate")
        .expect("refinement guard");
        let solver = AbideSolver::new();
        solver.assert(&smt::bool_not(&refinement_pred));
        assert_eq!(solver.check(), SatResult::Unsat);
    }

    #[test]
    fn build_domain_predicate_reports_empty_enum_domain_without_panicking() {
        let ir = IRProgram {
            interfaces: vec![],
            types: vec![IRTypeEntry {
                name: "Empty".to_owned(),
                ty: IRType::Enum {
                    name: "Empty".to_owned(),
                    variants: vec![],
                },
            }],
            ..empty_ir()
        };
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let empty_ty = IRType::Enum {
            name: "Empty".to_owned(),
            variants: vec![],
        };

        let result = build_domain_predicate(
            &empty_ty,
            &smt::int_var("empty"),
            PureEncodingScope {
                env: &HashMap::new(),
                vctx: &vctx,
                defs: &defs,
                precheck: None,
            },
        );

        assert!(
            matches!(result, Err(ref reason) if reason.contains("has no variants")),
            "expected structured empty-enum domain error, got: {result:?}"
        );
    }

    #[test]
    fn encode_pure_aggregate_covers_bool_and_enum_domains() {
        let ir = enum_ir();
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let env = HashMap::new();

        let count_true = encode_pure_aggregate(
            crate::ir::types::IRAggKind::Count,
            "b",
            &IRType::Bool,
            &IRExpr::Var {
                name: "b".to_owned(),
                ty: IRType::Bool,
                span: None,
            },
            None,
            PureEncodingScope {
                env: &env,
                vctx: &vctx,
                defs: &defs,
                precheck: None,
            },
        )
        .expect("count aggregate");
        let solver = AbideSolver::new();
        solver.assert(&smt::bool_not(&smt::int_eq(
            count_true.as_int().expect("count int"),
            &smt::int_lit(1),
        )));
        assert_eq!(solver.check(), SatResult::Unsat);

        let sum_enum_ids = encode_pure_aggregate(
            crate::ir::types::IRAggKind::Sum,
            "s",
            &IRType::Enum {
                name: "Status".to_owned(),
                variants: vec![IRVariant::simple("Pending"), IRVariant::simple("Done")],
            },
            &IRExpr::Var {
                name: "s".to_owned(),
                ty: IRType::Int,
                span: None,
            },
            None,
            PureEncodingScope {
                env: &env,
                vctx: &vctx,
                defs: &defs,
                precheck: None,
            },
        )
        .expect("sum aggregate");
        let solver = AbideSolver::new();
        solver.assert(&smt::bool_not(&smt::int_eq(
            sum_enum_ids.as_int().expect("sum int"),
            &smt::int_lit(1),
        )));
        assert_eq!(solver.check(), SatResult::Unsat);
    }

    #[test]
    fn encode_pattern_and_match_helpers_cover_common_cases() {
        let ir = enum_ir();
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let env = HashMap::from([("x".to_owned(), smt::int_val(1))]);

        let match_expr = IRExpr::Match {
            scrutinee: Box::new(IRExpr::Var {
                name: "x".to_owned(),
                ty: IRType::Int,
                span: None,
            }),
            arms: vec![
                IRMatchArm {
                    pattern: IRPattern::PCtor {
                        name: "Done".to_owned(),
                        fields: vec![],
                    },
                    guard: None,
                    body: IRExpr::Lit {
                        ty: IRType::Int,
                        value: LitVal::Int { value: 1 },
                        span: None,
                    },
                },
                IRMatchArm {
                    pattern: IRPattern::PWild,
                    guard: None,
                    body: IRExpr::Lit {
                        ty: IRType::Int,
                        value: LitVal::Int { value: 0 },
                        span: None,
                    },
                },
            ],
            span: None,
        };
        let result = encode_pure_expr(&match_expr, &env, &vctx, &defs).expect("match encoding");
        let solver = AbideSolver::new();
        solver.assert(&smt::bool_not(&smt::int_eq(
            result.as_int().expect("match int"),
            &smt::int_lit(1),
        )));
        assert_eq!(solver.check(), SatResult::Unsat);

        let cond = encode_pattern_cond(
            &smt::int_val(0),
            &IRPattern::POr {
                left: Box::new(IRPattern::PCtor {
                    name: "Pending".to_owned(),
                    fields: vec![],
                }),
                right: Box::new(IRPattern::PWild),
            },
            &HashMap::new(),
            &vctx,
        )
        .expect("pattern cond");
        let solver = AbideSolver::new();
        solver.assert(&smt::bool_not(&cond));
        assert_eq!(solver.check(), SatResult::Unsat);

        let mut binders = HashSet::new();
        collect_pattern_binders(
            &IRPattern::POr {
                left: Box::new(IRPattern::PVar {
                    name: "lhs".to_owned(),
                }),
                right: Box::new(IRPattern::PVar {
                    name: "rhs".to_owned(),
                }),
            },
            &mut binders,
        );
        assert!(binders.contains("lhs"));
        assert!(binders.contains("rhs"));

        let mut bound_env = HashMap::new();
        bind_pattern_vars(
            &IRPattern::PVar {
                name: "captured".to_owned(),
            },
            &smt::int_val(7),
            &mut bound_env,
            &vctx,
        )
        .expect("bind pattern var");
        assert!(matches!(bound_env.get("captured"), Some(SmtValue::Int(_))));
    }

    #[test]
    fn encode_pure_expr_supports_direct_choose_equality_witness() {
        let ir = empty_ir();
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let env = HashMap::from([("x".to_owned(), smt::int_var("x"))]);
        let choose = IRExpr::Choose {
            var: "candidate".to_owned(),
            domain: IRType::Int,
            predicate: Some(Box::new(IRExpr::BinOp {
                op: "OpEq".to_owned(),
                left: Box::new(IRExpr::Var {
                    name: "candidate".to_owned(),
                    ty: IRType::Int,
                    span: None,
                }),
                right: Box::new(IRExpr::BinOp {
                    op: "OpAdd".to_owned(),
                    left: Box::new(IRExpr::Var {
                        name: "x".to_owned(),
                        ty: IRType::Int,
                        span: None,
                    }),
                    right: Box::new(IRExpr::Lit {
                        ty: IRType::Int,
                        value: LitVal::Int { value: 1 },
                        span: None,
                    }),
                    ty: IRType::Int,
                    span: None,
                }),
                ty: IRType::Bool,
                span: None,
            })),
            ty: IRType::Int,
            span: None,
        };

        let result = encode_pure_expr(&choose, &env, &vctx, &defs)
            .expect("direct choose equality witness should encode");
        let solver = AbideSolver::new();
        solver.assert(&smt::bool_not(&smt::int_eq(
            result.as_int().expect("choose int"),
            &smt::int_add(&[smt::int_var("x").as_int().expect("x int"), &smt::int_lit(1)]),
        )));
        assert_eq!(solver.check(), SatResult::Unsat);
    }

    #[test]
    fn encode_pure_expr_checked_rejects_falsifiable_preconditions() {
        let function = IRFunction {
            name: "positive".to_owned(),
            ty: IRType::Fn {
                param: Box::new(IRType::Int),
                result: Box::new(IRType::Int),
            },
            requires: vec![IRExpr::BinOp {
                op: "OpGt".to_owned(),
                left: Box::new(IRExpr::Var {
                    name: "x".to_owned(),
                    ty: IRType::Int,
                    span: None,
                }),
                right: Box::new(IRExpr::Lit {
                    ty: IRType::Int,
                    value: LitVal::Int { value: 0 },
                    span: None,
                }),
                ty: IRType::Bool,
                span: None,
            }],
            ensures: vec![],
            decreases: None,
            body: IRExpr::Lam {
                param: "x".to_owned(),
                param_type: IRType::Int,
                body: Box::new(IRExpr::Var {
                    name: "x".to_owned(),
                    ty: IRType::Int,
                    span: None,
                }),
                span: None,
            },
            is_atomic_computation: false,
            prop_target: None,
            span: None,
            file: None,
        };
        let ir = IRProgram {
            interfaces: vec![],
            functions: vec![function],
            ..empty_ir()
        };
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let env = HashMap::new();
        let precheck = PrecheckCtx {
            fn_requires: &[],
            extra_assumptions: &[],
            self_fn: None,
            self_measures: None,
        };
        let app = IRExpr::App {
            func: Box::new(IRExpr::Var {
                name: "positive".to_owned(),
                ty: IRType::Fn {
                    param: Box::new(IRType::Int),
                    result: Box::new(IRType::Int),
                },
                span: None,
            }),
            arg: Box::new(IRExpr::Lit {
                ty: IRType::Int,
                value: LitVal::Int { value: 0 },
                span: None,
            }),
            ty: IRType::Int,
            span: None,
        };
        let err = encode_pure_expr_checked(&app, &env, &vctx, &defs, &precheck)
            .expect_err("falsifiable precondition should be rejected");
        assert_eq!(err, crate::messages::FN_CALL_PRECONDITION_FAILED);
    }
}

#[cfg(test)]
mod operational_scope_tests {
    use super::*;
    #[test]
    fn typed_match_scope_restores_shadowed_and_removes_fresh_bindings() {
        let previous = HashMap::from([("saved".into(), 7), ("outer".into(), 1)]);
        let mut current = HashMap::from([
            ("saved".into(), 3),
            ("outer".into(), 2),
            ("fresh".into(), 9),
        ]);
        let pattern = crate::ir::types::IRPattern::PCtor {
            name: "Got".into(),
            fields: vec![
                crate::ir::types::IRFieldPat {
                    name: "value".into(),
                    pattern: crate::ir::types::IRPattern::PVar {
                        name: "saved".into(),
                    },
                },
                crate::ir::types::IRFieldPat {
                    name: "extra".into(),
                    pattern: crate::ir::types::IRPattern::PVar {
                        name: "fresh".into(),
                    },
                },
            ],
        };
        restore_pattern_bindings(&previous, &pattern, &mut current);
        assert_eq!(
            current,
            HashMap::from([("saved".into(), 7), ("outer".into(), 2)])
        );
    }
}

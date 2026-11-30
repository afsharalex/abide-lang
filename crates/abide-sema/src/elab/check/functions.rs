//! Check value-flow boundaries before a function contract reaches a prover.
use super::{
    types_compatible, unwrap_real_target, BuiltinTy, EExpr, EFn, ElabError, ErrorKind, Ty,
};
use crate::elab::resolve::validate::walk_expr;

#[derive(Clone, Copy)]
struct ValueSite<'a> {
    name: &'a str,
    span: Option<crate::span::Span>,
    file: Option<&'a String>,
}

pub(super) fn check_operation_value(
    expr: &EExpr,
    expected: &Ty,
    name: &str,
    span: Option<crate::span::Span>,
) -> Vec<ElabError> {
    let mut errors = Vec::new();
    check_value(
        expr,
        expected,
        ValueSite {
            name,
            span,
            file: None,
        },
        &mut errors,
    );
    errors
}

fn check_value(expr: &EExpr, expected: &Ty, site: ValueSite<'_>, errors: &mut Vec<ElabError>) {
    // Check every returning path, not just the representative type annotation.
    match expr {
        EExpr::Let(_, body, _) | EExpr::VarDecl(_, _, _, body, _) => {
            check_value(body, expected, site, errors);
        }
        EExpr::Block(items, _) => {
            if let Some(last) = items.last() {
                check_value(last, expected, site, errors);
            }
        }
        EExpr::IfElse(_, yes, no, _) => {
            check_value(yes, expected, site, errors);
            if let Some(no) = no {
                check_value(no, expected, site, errors);
            }
        }
        EExpr::Match(_, arms, _) => {
            for (_, _, body) in arms {
                check_value(body, expected, site, errors);
            }
        }
        _ => {
            let actual = expr.ty();
            // Mathematical integers embed exactly into reals. No narrowing or
            // implicit conversion between mathematical and machine numbers.
            let embedding = matches!(
                (unwrap_real_target(&actual), unwrap_real_target(expected)),
                (Some(BuiltinTy::Int), Some(BuiltinTy::Real))
            );
            if !types_compatible(&actual, expected) && !embedding {
                let mut error = ElabError::new(
                    ErrorKind::TypeMismatch,
                    format!(
                        "function result type mismatch: expected {}, found {}",
                        expected.name(),
                        actual.name()
                    ),
                    site.name,
                );
                error.span = expr.span().or(site.span);
                error.file = site.file.cloned();
                errors.push(error);
            }
        }
    }
}

pub(super) fn check_result_sorts(f: &EFn) -> Vec<ElabError> {
    let mut errors = Vec::new();
    let site = ValueSite {
        name: &f.name,
        span: f.span,
        file: f.file.as_ref(),
    };
    let expected = match &f.ret_ty {
        Ty::Newtype(_, inner) if f.is_newtype_constructor => inner.as_ref(),
        other => other,
    };
    check_value(&f.body, expected, site, &mut errors);
    // Local annotations, assignments and argument bindings must not conceal a
    // mismatched result behind a variable or a helper's declared return type.
    walk_expr(&f.body, &mut |expr| match expr {
        EExpr::Let(bindings, _, _) => {
            for (_, ty, value) in bindings {
                if let Some(ty) = ty {
                    check_value(value, ty, site, &mut errors);
                }
            }
        }
        EExpr::VarDecl(_, Some(ty), value, _, _) => check_value(value, ty, site, &mut errors),
        EExpr::Assign(_, lhs, rhs, _) => check_value(rhs, &lhs.ty(), site, &mut errors),
        EExpr::Call(_, callee, args, _) => {
            let mut ty = callee.ty();
            for arg in args {
                if let Ty::Fn(param, result) = ty {
                    check_value(arg, &param, site, &mut errors);
                    ty = *result;
                } else {
                    break;
                }
            }
        }
        _ => {}
    });
    errors
}

//! Check value-flow boundaries before a function contract reaches a prover.
use super::{
    types_compatible, unwrap_real_target, BuiltinTy, EExpr, EFn, ElabError, ErrorKind, Ty,
};
use crate::elab::resolve::validate::walk_expr;

fn check_value(expr: &EExpr, expected: &Ty, f: &EFn, errors: &mut Vec<ElabError>) {
    // Check every returning path, not just the representative type annotation.
    match expr {
        EExpr::Let(_, body, _) | EExpr::VarDecl(_, _, _, body, _) => {
            check_value(body, expected, f, errors);
        }
        EExpr::Block(items, _) => {
            if let Some(last) = items.last() {
                check_value(last, expected, f, errors);
            }
        }
        EExpr::IfElse(_, yes, no, _) => {
            check_value(yes, expected, f, errors);
            if let Some(no) = no {
                check_value(no, expected, f, errors);
            }
        }
        EExpr::Match(_, arms, _) => {
            for (_, _, body) in arms {
                check_value(body, expected, f, errors);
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
                    &f.name,
                );
                error.span = expr.span().or(f.span);
                error.file.clone_from(&f.file);
                errors.push(error);
            }
        }
    }
}

pub(super) fn check_result_sorts(f: &EFn) -> Vec<ElabError> {
    let mut errors = Vec::new();
    let expected = match &f.ret_ty {
        Ty::Newtype(_, inner) if f.is_newtype_constructor => inner.as_ref(),
        other => other,
    };
    check_value(&f.body, expected, f, &mut errors);
    // Local annotations, assignments and argument bindings must not conceal a
    // mismatched result behind a variable or a helper's declared return type.
    walk_expr(&f.body, &mut |expr| match expr {
        EExpr::Let(bindings, _, _) => {
            for (_, ty, value) in bindings {
                if let Some(ty) = ty {
                    check_value(value, ty, f, &mut errors);
                }
            }
        }
        EExpr::VarDecl(_, Some(ty), value, _, _) => check_value(value, ty, f, &mut errors),
        EExpr::Assign(_, lhs, rhs, _) => check_value(rhs, &lhs.ty(), f, &mut errors),
        EExpr::Call(_, callee, args, _) => {
            let mut ty = callee.ty();
            for arg in args {
                if let Ty::Fn(param, result) = ty {
                    check_value(arg, &param, f, &mut errors);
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

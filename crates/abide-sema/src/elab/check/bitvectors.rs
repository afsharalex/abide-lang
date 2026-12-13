//! Bitvector checks must precede erasure to mathematical integer residues.
use super::{BuiltinTy, EExpr, ElabError, ErrorKind, Literal, Ty};
use crate::elab::types::{BinOp, UnOp};

fn label(ty: &Ty) -> String {
    match ty.word_width() {
        Some(width) => format!("bv<{width}>"),
        None => ty.name().to_owned(),
    }
}

pub(super) fn check(expr: &EExpr, errors: &mut Vec<ElabError>) {
    let message = match expr {
        // An index can hide a mismatched element from the type checker of
        // the surrounding expression. Check each literal at its own node.
        EExpr::SeqLit(_, xs, _) | EExpr::SetLit(_, xs, _)
            if xs.windows(2).any(|p| incompatible(&p[0].ty(), &p[1].ty())) =>
        {
            "collection elements have incompatible bitvector types".into()
        }
        EExpr::MapLit(_, pairs, _)
            if pairs.windows(2).any(|p| {
                incompatible(&p[0].0.ty(), &p[1].0.ty()) || incompatible(&p[0].1.ty(), &p[1].1.ty())
            }) =>
        {
            "map entries have incompatible bitvector types".into()
        }
        EExpr::Index(_, collection, key, _) | EExpr::MapUpdate(_, collection, key, _, _)
            if wrong_index(&collection.ty(), &key.ty()) =>
        {
            "index has incompatible bitvector type".into()
        }
        EExpr::QualCall(_, owner, op, args, _)
            if args.len() == 2
                && match (owner.as_str(), op.as_str()) {
                    ("Seq", "concat")
                    | ("Map", "merge")
                    | ("Set", "union" | "intersect" | "diff" | "subset" | "disjoint") => {
                        incompatible(&args[0].ty(), &args[1].ty())
                    }
                    ("Map", "has") => wrong_index(&args[0].ty(), &args[1].ty()),
                    _ => false,
                } =>
        {
            "collection operation has incompatible bitvector arguments".into()
        }
        EExpr::UnOp(_, UnOp::Not, x, _) | EExpr::IfElse(x, _, _, _) | EExpr::While(x, _, _, _)
            if x.ty().word_width().is_some() =>
        {
            "a bitvector cannot be used as a condition".into()
        }
        EExpr::BinOp(_, BinOp::And | BinOp::Or | BinOp::Implies, x, y, _)
            if x.ty().word_width().is_some() || y.ty().word_width().is_some() =>
        {
            "a bitvector cannot be used as a Boolean operand".into()
        }
        EExpr::IfElse(_, a, Some(b), _) if incompatible(&a.ty(), &b.ty()) => {
            "branches have incompatible bitvector types".into()
        }
        EExpr::Match(_, arms, _)
            if arms
                .iter()
                .any(|(_, _, x)| incompatible(&expr.ty(), &x.ty())) =>
        {
            "match arms have incompatible bitvector types".into()
        }
        EExpr::Call(_, callee, args, _) => {
            let mut ty = callee.ty();
            for arg in args {
                let Ty::Fn(param, result) = ty else { break };
                if incompatible(&param, &arg.ty()) {
                    let mut error = ElabError::new(
                        ErrorKind::TypeMismatch,
                        format!(
                            "bitvector argument expects {}, found {}",
                            label(&param),
                            label(&arg.ty())
                        ),
                        "bitvector",
                    );
                    error.span = arg.span();
                    errors.push(error);
                }
                ty = *result;
            }
            return;
        }
        EExpr::QualCall(ty, ns, name, args, _)
            if ns == crate::elab::types::WORD_CONVERSION_SCOPE =>
        {
            match (ty.word_width(), args.as_slice()) {
                (Some(width), [arg]) => {
                    match crate::elab::types::check_word_conversion(name, width, &arg.ty()) {
                        Ok(()) => return,
                        Err(message) => message,
                    }
                }
                _ => "malformed bitvector conversion".into(),
            }
        }
        EExpr::QualCall(_, ns, name, args, _) if ns == crate::elab::types::WORD_SCOPE => {
            match crate::elab::types::word_result(name, args) {
                Some(Err(message)) => message,
                _ => return,
            }
        }
        EExpr::Lit(Ty::Builtin(BuiltinTy::BitVector(width)), literal, _) => {
            let fits = match literal {
                Literal::Int(n) => *n >= 0 && i64::BITS - n.leading_zeros() <= u32::from(*width),
                Literal::BigInt(n) => {
                    n.as_bigint() >= &0.into() && n.as_bigint().bits() <= u64::from(*width)
                }
                _ => false,
            };
            if fits {
                return;
            }
            format!("integer literal is outside bitvector range for bv<{width}>")
        }
        EExpr::BinOp(_, _, left, right, _) | EExpr::Assign(_, left, right, _) => {
            let (a, b) = (left.ty(), right.ty());
            if !incompatible(&a, &b) {
                return;
            }
            format!(
                "bitvector operands must have the same width, found {} and {}",
                label(&a),
                label(&b)
            )
        }
        _ => return,
    };
    let mut error = ElabError::new(ErrorKind::TypeMismatch, message, "bitvector");
    error.span = expr.span();
    errors.push(error);
}

fn wrong_index(collection: &Ty, key: &Ty) -> bool {
    match super::peel_membership_collection_ty(collection) {
        Ty::Map(expected, _) => incompatible(expected, key),
        Ty::Seq(_) => key.word_width().is_some(),
        _ => false,
    }
}

fn contains_word(ty: &Ty) -> bool {
    match ty {
        Ty::Builtin(BuiltinTy::BitVector(_)) => true,
        Ty::Alias(_, inner)
        | Ty::Refinement(inner, _)
        | Ty::Newtype(_, inner)
        | Ty::Seq(inner)
        | Ty::Set(inner) => contains_word(inner),
        Ty::Map(k, v) | Ty::Fn(k, v) => contains_word(k) || contains_word(v),
        Ty::Tuple(items) | Ty::Relation(items) | Ty::Param(_, items) => {
            items.iter().any(contains_word)
        }
        _ => false,
    }
}

fn incompatible(left: &Ty, right: &Ty) -> bool {
    left.word_width() != right.word_width()
        || ((contains_word(left) || contains_word(right)) && !super::types_compatible(left, right))
}

pub(super) fn check_default(field: &crate::elab::types::EField, errors: &mut Vec<ElabError>) {
    use crate::elab::types::EFieldDefault;
    let values = match &field.default {
        Some(EFieldDefault::In(values)) => values.as_slice(),
        Some(EFieldDefault::Value(value)) => std::slice::from_ref(value),
        _ => return,
    };
    for value in values {
        if incompatible(&field.ty, &value.ty()) {
            let mut error = ElabError::new(
                ErrorKind::TypeMismatch,
                format!(
                    "bitvector field {} expects {}, found {}",
                    field.name,
                    label(&field.ty),
                    label(&value.ty())
                ),
                &field.name,
            );
            error.span = value.span().or(field.span);
            errors.push(error);
        }
    }
}

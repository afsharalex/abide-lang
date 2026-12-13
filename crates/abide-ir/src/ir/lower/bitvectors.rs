//! Words use the existing exact-integer carrier. Their domain is mandatory at
//! binders and value boundaries. Reduce each arithmetic node before enclosing
//! expressions see it, including intermediates observed by division/comparison.
use super::{IRExpr, IRType, E};
use crate::span::Span;

fn modulus(width: u16) -> E::Literal {
    use abide_core::integer::{BigInt, LargeInt};
    if width < 63 {
        E::Literal::Int(1_i64 << width)
    } else {
        E::Literal::BigInt(
            LargeInt::try_from(BigInt::from(1) << usize::from(width))
                .expect("two raised to at least 63 is outside i64"),
        )
    }
}

pub(super) fn domain(value: E::EExpr, width: u16) -> E::EExpr {
    let lit = |n| E::EExpr::Lit(E::Ty::Builtin(E::BuiltinTy::Int), n, None);
    let compare = |op, a, b| {
        E::EExpr::BinOp(
            E::Ty::Builtin(E::BuiltinTy::Bool),
            op,
            Box::new(a),
            Box::new(b),
            None,
        )
    };
    compare(
        E::BinOp::And,
        compare(E::BinOp::Ge, value.clone(), lit(E::Literal::Int(0))),
        compare(E::BinOp::Lt, value, lit(modulus(width))),
    )
}

pub(super) fn reduce(expr: IRExpr, width: u16, span: Option<Span>) -> IRExpr {
    IRExpr::BinOp {
        op: "OpMod".into(),
        left: Box::new(expr),
        right: Box::new(IRExpr::Lit {
            ty: IRType::Int,
            value: super::expr::lower_lit(&modulus(width)),
            span,
        }),
        ty: IRType::Int,
        span,
    }
}

fn power(n: u16) -> IRExpr {
    IRExpr::Lit {
        ty: IRType::Int,
        value: super::expr::lower_lit(&modulus(n)),
        span: None,
    }
}

fn binary(op: &str, x: IRExpr, y: IRExpr) -> IRExpr {
    IRExpr::BinOp {
        op: op.into(),
        left: Box::new(x),
        right: Box::new(y),
        ty: IRType::Int,
        span: None,
    }
}

// Shifting the residue by half a word before reduction gives a signed value
// in [-2^(n-1),2^(n-1)). The argument occurs exactly once.
fn signed(x: IRExpr, width: u16) -> IRExpr {
    let half = power(width - 1);
    binary(
        "OpSub",
        reduce(binary("OpAdd", x, half.clone()), width, None),
        half,
    )
}

fn bit(x: &IRExpr, index: u16) -> IRExpr {
    binary("OpMod", binary("OpDiv", x.clone(), power(index)), power(1))
}

// Keep depth logarithmic and bind each operand once, even for nested masks.
fn mask(name: &str, x: &IRExpr, y: &IRExpr, start: u16, len: u16) -> IRExpr {
    if len == 1 {
        let (a, b) = (bit(x, start), bit(y, start));
        let value = match name {
            "bit_and" => binary("OpMul", a, b),
            "bit_or" => binary(
                "OpDiv",
                binary("OpAdd", binary("OpAdd", a, b), power(0)),
                power(1),
            ),
            _ => binary("OpMod", binary("OpAdd", a, b), power(1)),
        };
        return binary("OpMul", value, power(start));
    }
    let half = len / 2;
    binary(
        "OpAdd",
        mask(name, x, y, start, half),
        mask(name, x, y, start + half, len - half),
    )
}

fn bind(name: &str, expr: IRExpr, body: impl FnOnce(IRExpr) -> IRExpr) -> IRExpr {
    let var = IRExpr::Var {
        name: name.into(),
        ty: IRType::Int,
        span: None,
    };
    IRExpr::Let {
        bindings: vec![super::super::types::LetBinding {
            name: name.into(),
            ty: IRType::Int,
            expr,
        }],
        body: Box::new(body(var)),
        span: None,
    }
}

pub(super) fn lower_call(
    name: &str,
    args: &[E::EExpr],
    span: Option<Span>,
    ctx: &super::LowerCtx<'_>,
) -> IRExpr {
    let invalid = || {
        ctx.push_error(format!("invalid bitvector operation {name}"), span);
        IRExpr::Var {
            name: "$invalid_word".into(),
            ty: IRType::Int,
            span,
        }
    };
    if !matches!(E::word_result(name, args), Some(Ok(_))) {
        return invalid();
    }
    let Some(width) = args[0].ty().word_width().filter(|width| *width > 0) else {
        return invalid();
    };
    let x = super::lower_expr(&args[0], ctx);
    match name {
        "unsigned" => x,
        "signed" => signed(x, width),
        "bit_not" => binary("OpSub", binary("OpSub", power(width), power(0)), x),
        "bit_and" | "bit_or" | "bit_xor" => {
            let y = super::lower_expr(&args[1], ctx);
            bind("$word_left", x, |left| {
                bind("$word_right", y, |right| {
                    mask(name, &left, &right, 0, width)
                })
            })
        }
        _ => {
            let E::EExpr::Lit(_, E::Literal::Int(count), _) = args[1] else {
                return invalid();
            };
            let count = count as u16;
            match name {
                "shl" => reduce(binary("OpMul", x, power(count)), width, span),
                "shr" => binary("OpDiv", x, power(count)),
                "ashr" => reduce(binary("OpDiv", signed(x, width), power(count)), width, span),
                "rotl" | "rotr" => {
                    let n = if name == "rotl" { count } else { width - count };
                    bind("$word_rotate", x, |v| {
                        reduce(
                            binary(
                                "OpAdd",
                                binary("OpMul", v.clone(), power(n)),
                                binary("OpDiv", v, power(width - n)),
                            ),
                            width,
                            span,
                        )
                    })
                }
                _ => invalid(),
            }
        }
    }
}

fn constructor_name(width: u16) -> String {
    format!("$bv<{width}>")
}

fn constructor_type() -> IRType {
    IRType::Fn {
        param: Box::new(IRType::Int),
        result: Box::new(IRType::Int),
    }
}

pub(super) fn constructor(width: u16, ctx: &super::LowerCtx<'_>) -> super::IRFunction {
    let parameter = "$word_input".to_owned();
    let input = E::EExpr::Var(E::Ty::Builtin(E::BuiltinTy::Int), parameter.clone(), None);
    super::IRFunction {
        name: constructor_name(width),
        ty: constructor_type(),
        body: IRExpr::Lam {
            param: parameter,
            param_type: IRType::Int,
            body: Box::new(super::lower_expr(&input, ctx)),
            span: None,
        },
        requires: vec![super::lower_expr(&domain(input, width), ctx)],
        ensures: Vec::new(),
        decreases: None,
        prop_target: None,
        is_nullary_fn: false,
        is_atomic_computation: false,
        file: None,
        span: None,
    }
}

pub(super) fn conversion(
    name: &str,
    ty: &E::Ty,
    args: &[E::EExpr],
    span: Option<Span>,
    ctx: &super::LowerCtx<'_>,
) -> IRExpr {
    let invalid = || {
        ctx.push_error(format!("invalid bitvector conversion {name}"), span);
        IRExpr::Var {
            name: "$invalid_word".into(),
            ty: IRType::Int,
            span,
        }
    };
    let (Some(width), [arg]) = (ty.word_width(), args) else {
        return invalid();
    };
    if width == 0 || E::check_word_conversion(name, width, &arg.ty()).is_err() {
        return invalid();
    }
    let value = super::lower_expr(arg, ctx);
    match name {
        "bv" => {
            ctx.word_constructors.borrow_mut().insert(width);
            IRExpr::App {
                func: Box::new(IRExpr::Var {
                    name: constructor_name(width),
                    ty: constructor_type(),
                    span,
                }),
                arg: Some(Box::new(value)),
                ty: IRType::Int,
                span,
            }
        }
        "truncate" => reduce(value, width, span),
        "zero_extend" => value,
        "sign_extend" => match arg.ty().word_width() {
            Some(source) if source > 0 => reduce(signed(value, source), width, span),
            _ => invalid(),
        },
        _ => invalid(),
    }
}

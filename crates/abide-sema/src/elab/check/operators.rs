//! Operand-type rules for value operators.
//!
//! Arithmetic and ordering are defined for numeric operands (and `+`, `-`,
//! `*` and the comparison operators for two sets or relations). Applying them to any other value type has
//! no specified meaning, so it is rejected here instead of reaching a backend
//! that would encode, for example, interned strings or constructor indices as
//! integers and prove arbitrary facts about them.

use super::super::env::Env;
use super::super::error::{ElabError, ErrorKind};
use super::super::types::{BinOp, BuiltinTy, EExpr, Ty, UnOp};
use crate::messages;

/// How an operand type relates to the value operators.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum OperandClass {
    /// `int`, `real` or `float`.
    Numeric,
    /// A set or relation: `+`, `-`, `*` are union, difference, intersection,
    /// and the comparison operators are inclusion.
    RelationLike,
    /// A sequence or map (collection, but not relation-like).
    OtherCollection,
    /// A scalar or structured value with no arithmetic or ordering.
    NonNumeric,
    /// Not known precisely enough to judge (already-reported errors,
    /// unresolved names, type parameters, function values).
    Unknown,
}

const MAX_TYPE_DEPTH: usize = 64;

/// The type a value has once aliases, refinements, nominal wrappers and
/// resolvable names are looked through.
fn underlying<'a>(ty: &'a Ty, env: &'a Env) -> &'a Ty {
    let mut current = ty;
    for _ in 0..MAX_TYPE_DEPTH {
        current = match current {
            Ty::Alias(_, inner) | Ty::Newtype(_, inner) | Ty::Refinement(inner, _) => inner,
            Ty::Named(name) => match env.types.get(name) {
                Some(Ty::Named(same)) if same == name => return current,
                Some(resolved) => resolved,
                None => return current,
            },
            _ => return current,
        };
    }
    current
}

fn classify(ty: &Ty) -> OperandClass {
    match ty {
        Ty::Builtin(
            BuiltinTy::Int | BuiltinTy::Real | BuiltinTy::Float | BuiltinTy::BitVector(_),
        ) => OperandClass::Numeric,
        // A store is the set of its active entity instances.
        Ty::Set(_) | Ty::Relation(_) | Ty::Store(_) => OperandClass::RelationLike,
        Ty::Seq(_) | Ty::Map(_, _) => OperandClass::OtherCollection,
        Ty::Builtin(BuiltinTy::String | BuiltinTy::Bool | BuiltinTy::Identity)
        | Ty::Enum(_, _)
        | Ty::Record(_, _)
        | Ty::Entity(_)
        | Ty::Tuple(_) => OperandClass::NonNumeric,
        Ty::Error
        | Ty::Named(_)
        | Ty::Param(_, _)
        | Ty::Fn(_, _)
        | Ty::Alias(_, _)
        | Ty::Newtype(_, _)
        | Ty::Refinement(_, _) => OperandClass::Unknown,
    }
}

fn is_scalar(ty: &Ty) -> bool {
    matches!(ty, Ty::Builtin(_) | Ty::Enum(_, _))
}

fn binary_operator_symbol(op: BinOp) -> Option<&'static str> {
    Some(match op {
        BinOp::Add => "+",
        BinOp::Sub => "-",
        BinOp::Mul => "*",
        BinOp::Div => "/",
        BinOp::Mod => "%",
        BinOp::Lt => "<",
        BinOp::Gt => ">",
        BinOp::Le => "<=",
        BinOp::Ge => ">=",
        BinOp::Diamond => "<>",
        BinOp::SeqPrefix
        | BinOp::SeqSuffix
        | BinOp::Eq
        | BinOp::NEq
        | BinOp::And
        | BinOp::Or
        | BinOp::Implies
        | BinOp::Unord
        | BinOp::Conc
        | BinOp::Xor
        | BinOp::Disjoint => return None,
    })
}

/// Whether `op` has a specified meaning for an operand of this class.
fn binary_operand_allowed(op: BinOp, ty: &Ty) -> bool {
    let class = classify(ty);
    if class == OperandClass::Unknown {
        return true;
    }
    match op {
        BinOp::Add | BinOp::Sub | BinOp::Mul => {
            matches!(class, OperandClass::Numeric | OperandClass::RelationLike)
        }
        // Comparison of two sets or relations is inclusion (`a <= b`).
        BinOp::Lt | BinOp::Gt | BinOp::Le | BinOp::Ge => {
            matches!(class, OperandClass::Numeric | OperandClass::RelationLike)
        }
        BinOp::Div | BinOp::Mod => class == OperandClass::Numeric,
        BinOp::Diamond => matches!(
            class,
            OperandClass::RelationLike | OperandClass::OtherCollection
        ),
        _ => true,
    }
}

fn help_for(operator: &str, ty: &Ty) -> &'static str {
    if matches!(ty, Ty::Builtin(BuiltinTy::String)) {
        messages::HELP_STRING_OPERATORS
    } else {
        match operator {
            "<>" => messages::HELP_DIAMOND_OPERANDS,
            "#" | "[]" => messages::HELP_COLLECTION_OPERAND,
            _ => messages::HELP_ARITHMETIC_OPERANDS,
        }
    }
}

fn undefined_operator(
    operator: &str,
    source_ty: &Ty,
    value_ty: &Ty,
    span: Option<crate::span::Span>,
) -> ElabError {
    let mut error = ElabError::new(
        ErrorKind::TypeMismatch,
        messages::operator_undefined_for_type(operator, source_ty.name(), Some(value_ty.name())),
        "operator",
    );
    error.span = span;
    error.help = Some(help_for(operator, value_ty).into());
    error
}

/// Report a value operator applied to an operand type it is not defined for.
/// Checks only the node itself; the caller walks the expression tree.
pub(super) fn check_operator_operands(expr: &EExpr, env: &Env, errors: &mut Vec<ElabError>) {
    match expr {
        EExpr::BinOp(_, BinOp::SeqPrefix | BinOp::SeqSuffix, base, bound, span) => {
            let base_ty = base.ty();
            let bound_ty = bound.ty();
            let message = if !matches!(underlying(&base_ty, env), Ty::Seq(_) | Ty::Error) {
                format!("sequence slice requires a Seq, got `{}`", base_ty.name())
            } else if !matches!(
                underlying(&bound_ty, env),
                Ty::Builtin(BuiltinTy::Int) | Ty::Error
            ) {
                format!(
                    "sequence slice endpoint must be an int, got `{}`",
                    bound_ty.name()
                )
            } else {
                return;
            };
            let mut err = ElabError::new(ErrorKind::TypeMismatch, message, "slice");
            err.span = *span;
            errors.push(err);
        }
        EExpr::BinOp(_, op, left, right, span) => {
            let Some(symbol) = binary_operator_symbol(*op) else {
                return;
            };
            // One diagnostic per operator: the first offending operand names it.
            for operand in [left, right] {
                let source_ty = operand.ty();
                let value_ty = underlying(&source_ty, env);
                if !binary_operand_allowed(*op, value_ty) {
                    errors.push(undefined_operator(symbol, &source_ty, value_ty, *span));
                    return;
                }
            }
        }
        EExpr::UnOp(_, UnOp::Neg, operand, span) => {
            let source_ty = operand.ty();
            let value_ty = underlying(&source_ty, env);
            if !matches!(
                classify(value_ty),
                OperandClass::Numeric | OperandClass::Unknown
            ) {
                errors.push(undefined_operator("-", &source_ty, value_ty, *span));
            }
        }
        EExpr::Card(_, operand, span) => {
            let source_ty = operand.ty();
            let value_ty = underlying(&source_ty, env);
            if is_scalar(value_ty) {
                errors.push(undefined_operator("#", &source_ty, value_ty, *span));
            }
        }
        EExpr::Index(_, base, _, span) => {
            let source_ty = base.ty();
            let value_ty = underlying(&source_ty, env);
            if is_scalar(value_ty) {
                errors.push(undefined_operator("[]", &source_ty, value_ty, *span));
            }
        }
        _ => {}
    }
}

/// Built-in collection operations: namespace, name, argument count.
const COLLECTION_OPERATIONS: &[(&str, &str, usize)] = &[
    ("Set", "union", 2),
    ("Set", "intersect", 2),
    ("Set", "diff", 2),
    ("Set", "member", 2),
    ("Set", "subset", 2),
    ("Set", "disjoint", 2),
    ("Seq", "head", 1),
    ("Seq", "tail", 1),
    ("Seq", "length", 1),
    ("Seq", "empty", 1),
    ("Seq", "concat", 2),
    ("Map", "has", 2),
    ("Map", "domain", 1),
    ("Map", "range", 1),
    ("Map", "merge", 2),
];

/// Report a call into a built-in collection namespace that names no
/// operation, or passes the wrong number of arguments. Without this the call
/// has no type and fails later with an unrelated lowering diagnostic.
pub(super) fn check_collection_operation(expr: &EExpr, errors: &mut Vec<ElabError>) {
    let EExpr::QualCall(_, namespace, name, args, span) = expr else {
        return;
    };
    if !matches!(namespace.as_str(), "Set" | "Seq" | "Map") {
        return;
    }
    let message = match COLLECTION_OPERATIONS
        .iter()
        .find(|(owner, operation, _)| owner == namespace && operation == name)
    {
        Some((_, _, arity)) if *arity == args.len() => return,
        Some((_, _, arity)) => {
            messages::collection_operation_arity(namespace, name, *arity, args.len())
        }
        None => {
            let available = COLLECTION_OPERATIONS
                .iter()
                .filter(|(owner, _, _)| owner == namespace)
                .map(|(_, operation, _)| format!("`{operation}`"))
                .collect::<Vec<_>>()
                .join(", ");
            messages::unknown_collection_operation(namespace, name, &available)
        }
    };
    let mut error = ElabError::new(ErrorKind::TypeMismatch, message, "collection operation");
    error.span = *span;
    errors.push(error);
}

/// Report a step-composition operator applied to a plain value. Call only on
/// pure definitions (functions, predicates, lemmas, constants), where there
/// are no steps to compose; in scenes and workflows an operand names a step
/// whatever its result type.
pub(super) fn check_composition_operands(expr: &EExpr, env: &Env, errors: &mut Vec<ElabError>) {
    let (symbol, left, right, span) = match expr {
        EExpr::BinOp(_, BinOp::Unord, left, right, span) => ("|", left, right, span),
        EExpr::BinOp(_, BinOp::Conc, left, right, span) => ("||", left, right, span),
        EExpr::BinOp(_, BinOp::Xor, left, right, span) => ("^|", left, right, span),
        EExpr::SameStep(_, left, right, span) => ("&", left, right, span),
        EExpr::Seq(_, left, right, span) => ("->", left, right, span),
        _ => return,
    };
    for operand in [left, right] {
        let source_ty = operand.ty();
        let value_ty = underlying(&source_ty, env);
        let is_condition = matches!(value_ty, Ty::Builtin(BuiltinTy::Bool));
        if !is_condition && classify(value_ty) != OperandClass::Unknown {
            let mut error = ElabError::new(
                ErrorKind::TypeMismatch,
                messages::composition_operator_on_value(symbol, source_ty.name()),
                "operator",
            );
            error.span = *span;
            error.help = Some(messages::HELP_COMPOSITION_OPERANDS.into());
            errors.push(error);
            return;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::elab::types::Literal;

    fn string_ty() -> Ty {
        Ty::Builtin(BuiltinTy::String)
    }
    fn int_ty() -> Ty {
        Ty::Builtin(BuiltinTy::Int)
    }
    fn var(ty: Ty, name: &str) -> EExpr {
        EExpr::Var(ty, name.to_owned(), None)
    }
    fn binop(op: BinOp, left: EExpr, right: EExpr) -> EExpr {
        EExpr::BinOp(
            left.ty(),
            op,
            Box::new(left),
            Box::new(right),
            Some(crate::span::Span { start: 3, end: 9 }),
        )
    }
    fn messages_for(expr: &EExpr, env: &Env) -> Vec<String> {
        let mut errors = Vec::new();
        check_operator_operands(expr, env, &mut errors);
        for error in &errors {
            assert_eq!(error.kind, ErrorKind::TypeMismatch);
            assert_eq!(error.span, Some(crate::span::Span { start: 3, end: 9 }));
            assert!(error.help.is_some());
        }
        errors.into_iter().map(|error| error.message).collect()
    }

    #[test]
    fn arithmetic_ordering_and_concatenation_reject_string_operands() {
        let env = Env::new();
        for (op, symbol) in [
            (BinOp::Add, "+"),
            (BinOp::Sub, "-"),
            (BinOp::Mul, "*"),
            (BinOp::Div, "/"),
            (BinOp::Mod, "%"),
            (BinOp::Lt, "<"),
            (BinOp::Gt, ">"),
            (BinOp::Le, "<="),
            (BinOp::Ge, ">="),
            (BinOp::Diamond, "<>"),
        ] {
            let both = binop(
                op,
                EExpr::Lit(string_ty(), Literal::Str("ab".into()), None),
                var(string_ty(), "b"),
            );
            assert_eq!(
                messages_for(&both, &env),
                vec![format!(
                    "operator `{symbol}` is not defined for an operand of type `string`"
                )]
            );
            // A single string operand is enough, on either side.
            for mixed in [
                binop(op, var(string_ty(), "a"), var(int_ty(), "n")),
                binop(op, var(int_ty(), "n"), var(string_ty(), "a")),
            ] {
                assert_eq!(messages_for(&mixed, &env).len(), 1, "{symbol}");
            }
        }
    }

    #[test]
    fn string_equality_and_logical_operators_are_not_operand_checked() {
        let env = Env::new();
        for op in [BinOp::Eq, BinOp::NEq, BinOp::And, BinOp::Or, BinOp::Implies] {
            let expr = binop(op, var(string_ty(), "a"), var(string_ty(), "b"));
            assert!(messages_for(&expr, &env).is_empty(), "{op:?}");
        }
    }

    #[test]
    fn aliases_refinements_wrappers_and_named_types_are_looked_through() {
        let mut env = Env::new();
        env.types.insert("Name".to_owned(), string_ty());
        let predicate = EExpr::Lit(Ty::Builtin(BuiltinTy::Bool), Literal::Bool(true), None);
        for (source_ty, shown) in [
            (Ty::Alias("Name".into(), Box::new(string_ty())), "Name"),
            (
                Ty::Newtype("UserId".into(), Box::new(string_ty())),
                "UserId",
            ),
            (Ty::Named("Name".into()), "Name"),
        ] {
            let expr = binop(BinOp::Lt, var(source_ty.clone(), "a"), var(source_ty, "b"));
            assert_eq!(
                messages_for(&expr, &env),
                vec![format!(
                    "operator `<` is not defined for an operand of type `{shown}` (`string`)"
                )]
            );
        }
        let refined = Ty::Refinement(Box::new(string_ty()), Box::new(predicate));
        let expr = binop(BinOp::Add, var(refined.clone(), "a"), var(refined, "b"));
        assert_eq!(messages_for(&expr, &env).len(), 1);
        // A self-referential name terminates and stays unjudged.
        env.types
            .insert("Loop".to_owned(), Ty::Named("Loop".to_owned()));
        let looped = Ty::Named("Loop".into());
        let expr = binop(BinOp::Add, var(looped.clone(), "a"), var(looped, "b"));
        assert!(messages_for(&expr, &env).is_empty());
    }

    #[test]
    fn numeric_set_and_unknown_operands_keep_their_operators() {
        let env = Env::new();
        let real = Ty::Builtin(BuiltinTy::Real);
        let float = Ty::Builtin(BuiltinTy::Float);
        let positive = Ty::Refinement(
            Box::new(int_ty()),
            Box::new(EExpr::Lit(
                Ty::Builtin(BuiltinTy::Bool),
                Literal::Bool(true),
                None,
            )),
        );
        for op in [
            BinOp::Add,
            BinOp::Sub,
            BinOp::Mul,
            BinOp::Div,
            BinOp::Mod,
            BinOp::Lt,
            BinOp::Ge,
        ] {
            for (left, right) in [
                (int_ty(), int_ty()),
                (real.clone(), int_ty()),
                (float.clone(), float.clone()),
                (positive.clone(), int_ty()),
                (Ty::Error, string_ty()),
                (Ty::Named("Unresolved".into()), int_ty()),
                (Ty::Param("T".into(), vec![]), int_ty()),
            ] {
                let expr = binop(op, var(left.clone(), "a"), var(right.clone(), "b"));
                let expected_errors = usize::from(matches!(right, Ty::Builtin(BuiltinTy::String)));
                assert_eq!(
                    messages_for(&expr, &env).len(),
                    expected_errors,
                    "{op:?} {left:?} {right:?}"
                );
            }
        }
        let strings = Ty::Set(Box::new(string_ty()));
        let pairs = Ty::Relation(vec![string_ty(), int_ty()]);
        for op in [BinOp::Add, BinOp::Sub, BinOp::Mul] {
            for ty in [strings.clone(), pairs.clone()] {
                let expr = binop(op, var(ty.clone(), "a"), var(ty, "b"));
                assert!(messages_for(&expr, &env).is_empty(), "{op:?}");
            }
        }
        // Set comparison is inclusion, whatever the element type; a store
        // compares as the set of its instances.
        for op in [BinOp::Lt, BinOp::Le, BinOp::Gt, BinOp::Ge] {
            let expr = binop(op, var(strings.clone(), "a"), var(strings.clone(), "b"));
            assert!(messages_for(&expr, &env).is_empty(), "{op:?}");
            let expr = binop(
                op,
                var(Ty::Set(Box::new(Ty::Entity("Order".into()))), "projected"),
                var(Ty::Store("Order".into()), "orders"),
            );
            assert!(messages_for(&expr, &env).is_empty(), "{op:?}");
        }
        // Sets are not divided, and sequences are neither added nor ordered.
        for (op, ty) in [
            (BinOp::Div, strings.clone()),
            (BinOp::Mod, strings.clone()),
            (BinOp::Le, Ty::Seq(Box::new(int_ty()))),
            (BinOp::Add, Ty::Seq(Box::new(int_ty()))),
        ] {
            let expr = binop(op, var(ty.clone(), "a"), var(ty, "b"));
            assert_eq!(messages_for(&expr, &env).len(), 1, "{op:?}");
        }
        for ty in [
            strings,
            Ty::Seq(Box::new(string_ty())),
            Ty::Map(Box::new(string_ty()), Box::new(int_ty())),
        ] {
            let expr = binop(BinOp::Diamond, var(ty.clone(), "a"), var(ty, "b"));
            assert!(messages_for(&expr, &env).is_empty());
        }
    }

    #[test]
    fn enums_identities_booleans_and_records_have_no_arithmetic_or_order() {
        let env = Env::new();
        for ty in [
            Ty::Enum("Color".into(), vec!["Red".into(), "Green".into()]),
            Ty::Builtin(BuiltinTy::Identity),
            Ty::Builtin(BuiltinTy::Bool),
            Ty::Record("Point".into(), vec![("x".into(), int_ty())]),
            Ty::Entity("Order".into()),
        ] {
            for op in [BinOp::Add, BinOp::Lt] {
                let expr = binop(op, var(ty.clone(), "a"), var(ty.clone(), "b"));
                assert_eq!(messages_for(&expr, &env).len(), 1, "{op:?} {ty:?}");
            }
            let equal = binop(BinOp::Eq, var(ty.clone(), "a"), var(ty, "b"));
            assert!(messages_for(&equal, &env).is_empty());
        }
    }

    #[test]
    fn negation_length_and_indexing_reject_scalar_operands() {
        let env = Env::new();
        let span = Some(crate::span::Span { start: 3, end: 9 });
        let text = var(string_ty(), "s");
        let negated = EExpr::UnOp(string_ty(), UnOp::Neg, Box::new(text.clone()), span);
        assert_eq!(
            messages_for(&negated, &env),
            vec!["operator `-` is not defined for an operand of type `string`"]
        );
        let length = EExpr::Card(int_ty(), Box::new(text.clone()), span);
        assert_eq!(
            messages_for(&length, &env),
            vec!["operator `#` is not defined for an operand of type `string`"]
        );
        let indexed = EExpr::Index(
            string_ty(),
            Box::new(text),
            Box::new(var(int_ty(), "i")),
            span,
        );
        assert_eq!(
            messages_for(&indexed, &env),
            vec!["operator `[]` is not defined for an operand of type `string`"]
        );

        let names = var(Ty::Seq(Box::new(string_ty())), "xs");
        let length = EExpr::Card(int_ty(), Box::new(names.clone()), span);
        assert!(messages_for(&length, &env).is_empty());
        let indexed = EExpr::Index(
            string_ty(),
            Box::new(names),
            Box::new(var(int_ty(), "i")),
            span,
        );
        assert!(messages_for(&indexed, &env).is_empty());
        let negated = EExpr::UnOp(int_ty(), UnOp::Neg, Box::new(var(int_ty(), "n")), span);
        assert!(messages_for(&negated, &env).is_empty());
        let not = EExpr::UnOp(
            Ty::Builtin(BuiltinTy::Bool),
            UnOp::Not,
            Box::new(var(Ty::Builtin(BuiltinTy::Bool), "p")),
            span,
        );
        assert!(messages_for(&not, &env).is_empty());
    }

    #[test]
    fn composition_operators_reject_plain_values_in_pure_definitions() {
        let env = Env::new();
        let span = Some(crate::span::Span { start: 3, end: 9 });
        let compose = |symbol: &str, ty: Ty| {
            let left = Box::new(var(ty.clone(), "a"));
            let right = Box::new(var(ty.clone(), "b"));
            match symbol {
                "&" => EExpr::SameStep(ty, left, right, span),
                "->" => EExpr::Seq(ty, left, right, span),
                "|" => EExpr::BinOp(ty, BinOp::Unord, left, right, span),
                "||" => EExpr::BinOp(ty, BinOp::Conc, left, right, span),
                _ => EExpr::BinOp(ty, BinOp::Xor, left, right, span),
            }
        };
        for symbol in ["&", "->", "|", "||", "^|"] {
            for ty in [int_ty(), string_ty(), Ty::Seq(Box::new(int_ty()))] {
                let mut errors = Vec::new();
                check_composition_operands(&compose(symbol, ty.clone()), &env, &mut errors);
                assert_eq!(errors.len(), 1, "{symbol} {ty:?}");
                assert!(errors[0].message.contains(&format!("`{symbol}`")));
                assert!(errors[0].message.contains("composes"));
                assert_eq!(errors[0].span, span);
            }
            for ty in [
                Ty::Builtin(BuiltinTy::Bool),
                Ty::Error,
                Ty::Named("Step".into()),
            ] {
                let mut errors = Vec::new();
                check_composition_operands(&compose(symbol, ty.clone()), &env, &mut errors);
                assert!(errors.is_empty(), "{symbol} {ty:?}");
            }
        }
        // Ordinary operators are not this rule's concern.
        let mut errors = Vec::new();
        check_composition_operands(
            &binop(BinOp::Add, var(int_ty(), "a"), var(int_ty(), "b")),
            &env,
            &mut errors,
        );
        assert!(errors.is_empty());
    }

    #[test]
    fn collection_namespaces_reject_unknown_operations_and_wrong_arity() {
        let call = |namespace: &str, name: &str, count: usize| {
            EExpr::QualCall(
                Ty::Error,
                namespace.to_owned(),
                name.to_owned(),
                vec![var(Ty::Seq(Box::new(int_ty())), "xs"); count],
                Some(crate::span::Span { start: 3, end: 9 }),
            )
        };
        let messages = |expr: &EExpr| {
            let mut errors = Vec::new();
            check_collection_operation(expr, &mut errors);
            errors.into_iter().map(|e| e.message).collect::<Vec<_>>()
        };
        for (namespace, name, arity) in COLLECTION_OPERATIONS {
            assert!(
                messages(&call(namespace, name, *arity)).is_empty(),
                "{namespace}::{name}"
            );
            assert_eq!(messages(&call(namespace, name, arity + 1)).len(), 1);
        }
        assert_eq!(
            messages(&call("Seq", "slice", 3)),
            vec!["`Seq::slice` is not a collection operation; `Seq` provides `head`, `tail`, `length`, `empty`, `concat`"]
        );
        assert_eq!(
            messages(&call("Seq", "tail", 2)),
            vec!["`Seq::tail` takes 1 argument, got 2"]
        );
        // Other namespaces (relations, user types) are not this rule's concern.
        assert!(messages(&call("Rel", "slice", 3)).is_empty());
        assert!(messages(&call("Ledger", "total", 1)).is_empty());
    }
}

#[cfg(test)]
#[test]
fn bitvector_mixed_widths_and_bad_literals_are_not_integers() {
    for expression in ["x == y", "x + y == x", "x == 16", "x < z"] {
        let ast = abide_syntax::parse::parse_string(&format!(
            "fn test(x: bv<4>, y: bv<8>, z: int): bool {{ {expression} }}"
        ))
        .unwrap();
        let (_, errors) = crate::elab::elaborate(&ast);
        assert!(
            errors.iter().any(|e| e.message.contains("bitvector")),
            "{expression} {errors:?}"
        );
    }
}

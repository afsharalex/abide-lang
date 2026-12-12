//! Exercise the resolved-expression check independently of parsing, lowering
//! and solver selection. A nested bad call should be reported exactly once.
use abide_sema::elab::{
    check::check,
    env::Env,
    error::{ElabError, ErrorKind, Severity},
    types::{BuiltinTy, EExpr, EFn, Literal, Ty},
};
use abide_sema::span::Span;

const CALL: Span = Span { start: 24, end: 41 };

fn check_nested_sequence_call(name: &str, indices: &[i64]) -> Vec<ElabError> {
    let int = Ty::Builtin(BuiltinTy::Int);
    let seq = Ty::Seq(Box::new(int.clone()));
    let mut args = vec![EExpr::Var(seq.clone(), "xs".into(), None)];
    args.extend(
        indices
            .iter()
            .map(|n| EExpr::Lit(int.clone(), Literal::Int(*n), None)),
    );
    let inner = EExpr::QualCall(seq.clone(), "Seq".into(), name.into(), args, Some(CALL));
    let mut env = Env::new();
    env.insert_fn(
        "size",
        EFn {
            is_atomic_computation: false,
            is_newtype_constructor: false,
            name: "size".into(),
            module: None,
            params: vec![("xs".into(), seq)],
            ret_ty: int.clone(),
            contracts: vec![],
            body: EExpr::QualCall(int, "Seq".into(), "length".into(), vec![inner], None),
            span: None,
            file: None,
        },
    );
    check(&env).1
}

fn expect_one_error(errors: &[ElabError], message: &str) {
    let [error] = errors else {
        panic!("expected one collection diagnostic, got {errors:?}")
    };
    assert_eq!(error.kind, ErrorKind::TypeMismatch);
    assert_eq!(error.severity, Severity::Error);
    assert_eq!(error.span, Some(CALL));
    assert_eq!(error.message, message);
}

#[test]
fn nested_unknown_operation_is_rejected_at_the_call() {
    expect_one_error(&check_nested_sequence_call("slice", &[0, 2]),
        "`Seq::slice` is not a collection operation; `Seq` provides `head`, `tail`, `length`, `empty`, `concat`");
}

#[test]
fn nested_wrong_arity_is_rejected_at_the_call() {
    expect_one_error(
        &check_nested_sequence_call("tail", &[1]),
        "`Seq::tail` takes 1 argument, got 2",
    );
}

#[test]
fn nested_valid_operation_is_accepted() {
    let errors = check_nested_sequence_call("tail", &[]);
    assert!(errors.is_empty(), "{errors:?}");
}

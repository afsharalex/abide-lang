mod support;
use sequent_core::bmc::Bmc;
use sequent_core::execution::{Backend, Budget, CancelToken, Check, RunError};
use sequent_core::finite::{
    Assignment, Expr, Item, Sort, Specification, Transition, Value, VarId, Variable,
};
use sequent_core::{Outcome, Status};
use std::time::Duration;
use support::TinyEngine;

fn lit(b: bool) -> Expr {
    Expr::Literal(Value::Bool(b))
}
fn item(initial: bool, stutter: bool) -> Item<&'static str> {
    Item::new(
        Specification {
            enums: vec![],
            variables: vec![Variable {
                name: "bad".into(),
                sort: Sort::Bool,
            }],
            init: Expr::Eq(Box::new(Expr::Var(VarId(0))), Box::new(lit(initial))),
            invariant: Expr::Not(Box::new(Expr::Var(VarId(0)))),
            transitions: vec![Transition {
                name: "break".into(),
                guard: lit(true),
                updates: vec![Assignment {
                    target: VarId(0),
                    value: lit(true),
                }],
            }],
            stutter,
        },
        "test.ab:1",
    )
    .unwrap()
}
fn budget(depth: usize) -> Budget {
    Budget {
        max_depth: depth,
        check_timeout: Some(Duration::from_secs(1)),
        wall_timeout: None,
    }
}
fn status(item: &Item<&str>, depth: usize) -> Outcome<&'static str, sequent_core::bmc::Trace> {
    // These fixtures use static provenance; clone it explicitly for the return.
    let owned = Item::new(item.specification().clone(), "test.ab:1").unwrap();
    Bmc(TinyEngine::default())
        .solve(&owned, budget(depth), &CancelToken::default())
        .unwrap()
        .into()
}
#[test]
fn every_prefix_including_zero_is_checked() {
    assert_eq!(
        status(&item(true, false), 0).status(),
        Status::Counterexample
    );
    assert_eq!(status(&item(false, false), 0).status(), Status::Checked);
    assert_eq!(
        status(&item(false, false), 1).status(),
        Status::Counterexample
    );
    assert_eq!(status(&item(false, false), 3).depth(), Some(1));
}
#[test]
fn unknown_error_and_cancellation_cannot_be_checked() {
    for error in [
        RunError::Engine("injected".into()),
        RunError::Unsupported("injected".into()),
    ] {
        let engine = TinyEngine {
            inject: Some((1, Err(error.clone()))),
            ..TinyEngine::default()
        };
        assert_eq!(
            Bmc(engine).solve(&item(false, true), budget(2), &CancelToken::default()),
            Err(error)
        );
    }
    let engine = TinyEngine {
        inject: Some((2, Ok(Check::Unknown("limit".into())))),
        ..TinyEngine::default()
    };
    assert_eq!(
        Bmc(engine).solve(&item(false, true), budget(2), &CancelToken::default()),
        Err(RunError::SolverUnknown("limit".into()))
    );
    let engine = TinyEngine {
        cancel_on_check: true,
        ..TinyEngine::default()
    };
    assert_eq!(
        Bmc(engine).solve(&item(false, true), budget(2), &CancelToken::default()),
        Err(RunError::Cancelled)
    );
}
#[test]
fn inconsistent_initial_model_is_not_checked() {
    let mut spec = item(false, true).specification().clone();
    spec.init = lit(false);
    assert_eq!(
        Bmc(TinyEngine::default()).solve(
            &Item::new(spec, ()).unwrap(),
            budget(2),
            &CancelToken::default()
        ),
        Err(RunError::InconsistentInitial)
    );
}
#[test]
fn corrupted_counterexample_is_rejected() {
    let engine = TinyEngine {
        corrupt_model: true,
        ..TinyEngine::default()
    };
    assert!(matches!(
        Bmc(engine).solve(&item(true, true), budget(0), &CancelToken::default()),
        Err(RunError::InvalidWitness(_))
    ));
}
#[test]
fn expired_or_precancelled_attempt_does_not_start_solving() {
    let engine = TinyEngine::default();
    let checks = engine.checks.clone();
    let cancel = CancelToken::default();
    cancel.cancel();
    assert_eq!(
        Bmc(engine).solve(&item(false, true), budget(0), &cancel),
        Err(RunError::Cancelled)
    );
    assert_eq!(checks.get(), 0);
    let mut expired = budget(0);
    expired.wall_timeout = Some(Duration::ZERO);
    assert_eq!(
        Bmc(TinyEngine::default()).solve(&item(false, true), expired, &CancelToken::default()),
        Err(RunError::Timeout)
    );
}

#[test]
fn deadlock_is_checked_before_extending_the_prefix_and_stutter_prevents_it() {
    let mut spec = item(false, false).specification().clone();
    spec.invariant = lit(true);
    spec.transitions[0].guard = Expr::Not(Box::new(Expr::Var(VarId(0))));
    let model = Item::new(spec.clone(), "test.ab:1").unwrap();
    assert_eq!(status(&model, 1).status(), Status::Checked);
    let deadlock = status(&model, 2);
    assert_eq!(deadlock.status(), Status::Deadlock);
    assert_eq!(deadlock.depth(), Some(1));
    spec.stutter = true;
    assert_eq!(
        status(&Item::new(spec, "test.ab:1").unwrap(), 2).status(),
        Status::Checked
    );
}

#[test]
fn entity_style_simultaneous_updates_and_untouched_frames_are_exact() {
    let mut spec = item(false, true).specification().clone();
    spec.variables.push(Variable {
        name: "other".into(),
        sort: Sort::Bool,
    });
    spec.variables.push(Variable {
        name: "frame".into(),
        sort: Sort::Bool,
    });
    spec.init = Expr::And(vec![
        Expr::Not(Box::new(Expr::Var(VarId(0)))),
        Expr::Var(VarId(1)),
        Expr::Not(Box::new(Expr::Var(VarId(2)))),
    ]);
    spec.transitions[0].updates = vec![
        Assignment {
            target: VarId(0),
            value: Expr::Var(VarId(1)),
        },
        Assignment {
            target: VarId(1),
            value: Expr::Var(VarId(0)),
        },
    ];
    spec.invariant = Expr::And(vec![
        Expr::Not(Box::new(Expr::Eq(
            Box::new(Expr::Var(VarId(0))),
            Box::new(Expr::Var(VarId(1))),
        ))),
        Expr::Not(Box::new(Expr::Var(VarId(2)))),
    ]);
    assert_eq!(
        status(&Item::new(spec, "test.ab:1").unwrap(), 2).status(),
        Status::Checked
    );
}

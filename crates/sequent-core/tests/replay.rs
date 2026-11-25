use sequent_core::bmc::{Step, Trace};
use sequent_core::finite::*;
use sequent_core::replay::{validate, Claim};
fn value(b: bool) -> Value {
    Value::Bool(b)
}
fn lit(b: bool) -> Expr {
    Expr::Literal(value(b))
}
fn fixture() -> Item<()> {
    Item::new(
        Specification {
            enums: vec![],
            variables: vec![
                Variable {
                    name: "bad".into(),
                    sort: Sort::Bool,
                },
                Variable {
                    name: "frame".into(),
                    sort: Sort::Bool,
                },
            ],
            init: Expr::And(vec![
                Expr::Not(Box::new(Expr::Var(VarId(0)))),
                Expr::Not(Box::new(Expr::Var(VarId(1)))),
            ]),
            invariant: Expr::Not(Box::new(Expr::Var(VarId(0)))),
            transitions: vec![Transition {
                name: "break".into(),
                guard: Expr::Not(Box::new(Expr::Var(VarId(0)))),
                updates: vec![Assignment {
                    target: VarId(0),
                    value: lit(true),
                }],
            }],
            stutter: false,
        },
        (),
    )
    .unwrap()
}
fn trace() -> Trace {
    Trace {
        states: vec![
            vec![value(false), value(false)],
            vec![value(true), value(false)],
        ],
        steps: vec![Step::Transition(TransitionId(0))],
    }
}
#[test]
fn replay_rejects_corrupt_initial_update_frame_domain_identity_and_claim() {
    let item = fixture();
    assert_eq!(validate(&item, &trace(), Claim::Counterexample, 1), Ok(()));
    for variant in 0..7 {
        let mut bad = trace();
        match variant {
            0 => bad.states[0][0] = value(true),
            1 => bad.states[1][0] = value(false),
            2 => bad.states[1][1] = value(true),
            3 => {
                bad.states[1][0] = Value::Enum {
                    domain: EnumId(0),
                    variant: 0,
                }
            }
            4 => bad.steps[0] = Step::Transition(TransitionId(8)),
            5 => bad.steps[0] = Step::Stutter,
            _ => {
                bad.states.push(bad.states[1].clone());
                bad.steps.push(Step::Transition(TransitionId(0)));
            }
        }
        assert!(
            validate(&item, &bad, Claim::Counterexample, 2).is_err(),
            "accepted corrupt witness {variant}"
        );
    }
    assert!(validate(&item, &trace(), Claim::Counterexample, 0).is_err());
    assert!(
        validate(&item, &trace(), Claim::Deadlock, 1).is_err(),
        "frontier cannot claim a checked deadlock"
    );
    assert_eq!(validate(&item, &trace(), Claim::Deadlock, 2), Ok(()));
}

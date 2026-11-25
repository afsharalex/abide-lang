use sequent_core::finite::{
    Assignment, EnumDomain, EnumId, Expr, Item, Sort, Specification, Transition, Value, VarId,
    Variable,
};

fn fixture() -> Specification {
    Specification {
        enums: vec![EnumDomain {
            name: "Status".into(),
            variants: vec!["Pending".into(), "Paid".into()],
        }],
        variables: vec![
            Variable {
                name: "approved".into(),
                sort: Sort::Bool,
            },
            Variable {
                name: "status".into(),
                sort: Sort::Enum(EnumId(0)),
            },
        ],
        init: Expr::Not(Box::new(Expr::Var(VarId(0)))),
        transitions: vec![Transition {
            name: "pay".into(),
            guard: Expr::Var(VarId(0)),
            updates: vec![Assignment {
                target: VarId(1),
                value: Expr::Literal(Value::Enum {
                    domain: EnumId(0),
                    variant: 1,
                }),
            }],
        }],
        invariant: Expr::Implies(
            Box::new(Expr::Eq(
                Box::new(Expr::Var(VarId(1))),
                Box::new(Expr::Literal(Value::Enum {
                    domain: EnumId(0),
                    variant: 1,
                })),
            )),
            Box::new(Expr::Var(VarId(0))),
        ),
        stutter: false,
    }
}

#[test]
fn invalid_assignment_cannot_cross_the_public_execution_boundary() {
    let mut invalid = fixture();
    invalid.transitions[0].updates[0].value = Expr::Literal(Value::Bool(true));
    let mut executed = false;
    let result = Item::new(invalid, "payment.ab:12").map(|item| {
        executed = true;
        assert_eq!(item.provenance(), &"payment.ab:12");
    });
    assert!(!executed, "ill-sorted update reached the backend");
    let error = result.expect_err("invalid input must be rejected before execution");
    assert_eq!(error.location, "transitions[0].updates[0]");
}

#[test]
fn valid_input_preserves_domains_frames_stutter_and_source_provenance() {
    let input = fixture();
    let item = Item::new(input.clone(), ("payment.ab", 12..29)).unwrap();
    assert_eq!(item.specification(), &input);
    assert_eq!(item.provenance(), &("payment.ab", 12..29));
    let mut renamed = input;
    renamed.variables[1].name = renamed.variables[0].name.clone();
    renamed.stutter = true;
    assert!(
        Item::new(renamed, ()).is_ok(),
        "display names are not identities"
    );
}

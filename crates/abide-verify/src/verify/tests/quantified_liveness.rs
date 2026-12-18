use super::*;

fn fixed_lasso(
    property: &str,
    active: [bool; 3],
    paid: [bool; 3],
    shipped: [bool; 3],
) -> smt::SatResult {
    let source = format!(
        r"entity Order {{ paid: bool = false; shipped: bool = false; }}
system Shop(orders: Store<Order>) {{ command idle() = {{}} }}
verify v {{ assume {{ store orders: Order[0..1]; let shop = Shop {{ orders: orders }}; }} assert {property}; }}"
    );
    let ir = lower_source_file("fixed_lasso.ab", &source);
    let vctx = VerifyContext::from_ir(&ir);
    let defs = defenv::DefEnv::from_ir(&ir);
    let pool =
        harness::create_slot_pool(&ir.entities, &HashMap::from([("Order".to_owned(), 1)]), 2)
            .expect("valid test encoding");
    let solver = smt::AbideSolver::new();
    for step in 0..3 {
        for (value, expected) in [
            (pool.active_at("Order", 0, step).unwrap(), active[step]),
            (pool.field_at("Order", 0, "paid", step).unwrap(), paid[step]),
            (
                pool.field_at("Order", 0, "shipped", step).unwrap(),
                shipped[step],
            ),
        ] {
            solver.assert(smt::bool_eq(
                value.as_bool().unwrap(),
                &smt::bool_const(expected),
            ));
        }
    }
    let expr = expand_through_defs(&ir.verifies[0].asserts[0], &defs);
    let violation = encode_lasso_liveness_violation(
        &pool,
        &vctx,
        &defs,
        &expr,
        &[smt::bool_const(false), smt::bool_const(true)],
        2,
        &PropertyCtx::new(),
    )
    .unwrap();
    solver.assert(&violation);
    solver.check()
}

#[test]
fn quantified_lasso_ignores_inactive_trigger_values() {
    assert_eq!(
        fixed_lasso(
            "always all o: Order | o.paid implies eventually o.shipped",
            [false, true, true],
            [true, false, false],
            [false; 3]
        ),
        smt::SatResult::Unsat
    );
}

#[test]
fn quantified_lasso_detects_later_active_trigger() {
    assert_eq!(
        fixed_lasso(
            "always all o: Order | o.paid implies eventually o.shipped",
            [false, true, true],
            [false, true, true],
            [false; 3]
        ),
        smt::SatResult::Sat
    );
}

#[test]
fn quantified_lasso_preserves_initial_quantifier_scope() {
    assert_eq!(
        fixed_lasso(
            "all o: Order | always (o.paid implies eventually o.shipped)",
            [false, true, true],
            [false, true, true],
            [false; 3]
        ),
        smt::SatResult::Unsat
    );
}

#[test]
fn quantified_lasso_accepts_satisfied_response() {
    assert_eq!(
        fixed_lasso(
            "always all o: Order | o.paid implies eventually o.shipped",
            [true; 3],
            [true, false, false],
            [false, true, true]
        ),
        smt::SatResult::Unsat
    );
}

#[test]
fn quantified_lasso_matches_independent_two_state_truth_table_on_both_solvers() {
    let previous = active_solver_family();
    for family in [SolverFamily::Z3, SolverFamily::Cvc5] {
        set_active_solver_family(family).unwrap();
        // Prefix state 0, self-looping state 1 (state 2 duplicates state 1).
        // All monotone activation histories and all Boolean field valuations.
        for active in [[false; 3], [false, true, true], [true; 3]] {
            for bits in 0u8..16 {
                let p0 = bits & 1 != 0;
                let p1 = bits & 2 != 0;
                let q0 = bits & 4 != 0;
                let q1 = bits & 8 != 0;
                let response_violation =
                    (active[0] && p0 && !q0 && !q1) || (active[1] && p1 && !q1);
                let initial_scope_violation = active[0] && ((p0 && !q0 && !q1) || (p1 && !q1));
                let eventual_all_violation = (active[0] && !q0) && (active[1] && !q1);
                let until_violation = active[0] && !(p0 || (!q0 && p1));
                for (property, violated) in [
                    (
                        "always all o: Order | o.paid implies eventually o.shipped",
                        response_violation,
                    ),
                    (
                        "all o: Order | always (o.paid implies eventually o.shipped)",
                        initial_scope_violation,
                    ),
                    (
                        "eventually all o: Order | eventually o.shipped",
                        eventual_all_violation,
                    ),
                    (
                        "all o: Order | (not o.shipped) until o.paid",
                        until_violation,
                    ),
                ] {
                    let actual = fixed_lasso(property, active, [p0, p1, p1], [q0, q1, q1]);
                    assert_eq!(
                        actual,
                        if violated {
                            smt::SatResult::Sat
                        } else {
                            smt::SatResult::Unsat
                        },
                        "{family:?} {property}, active={active:?}, bits={bits}"
                    );
                }
            }
        }
    }
    set_active_solver_family(previous).unwrap();
}

#[test]
fn lasso_verify_assertions_include_later_active_members() {
    let ir = lower_source_file(
        "global_lasso.ab",
        r"entity Job { done: bool = false; }
system Queue(jobs: Store<Job>) { command spawn() = { create Job {} } }
verify v [depth: 2] { assume { store jobs: Job[0..1]; let queue = Queue { jobs: jobs }; } assert all j: Job | eventually j.done; }",
    );
    let vctx = VerifyContext::from_ir(&ir);
    let defs = defenv::DefEnv::from_ir(&ir);
    let config = VerifyConfig {
        bmc_timeout_ms: 5000,
        ..VerifyConfig::default()
    };
    let result = check_verify_block_lasso(&ir, &vctx, &defs, &ir.verifies[0], &config);
    assert!(
        matches!(result, VerificationResult::LivenessViolation { .. }),
        "globally scoped verify assertion must include later activation: {result:?}"
    );
}

use super::*;

const INITIAL_ONLY: &str = r"
module InitialOnly;
entity Cell { ok: bool = true; }
system Cells(cells: Store<Cell>) {}
verify initial [depth: 0] {
  assume { store cells: Cell[4]; let sys = Cells { cells: cells }; no stutter; }
  assert always all c: Cell | c.ok;
}
";

#[test]
fn ordinary_cvc5_proof_search_uses_symbolic_induction() {
    let ir = lower_source_file(
        "ledger.ab",
        r"
        system Ledger { total: int = 0;
          command post(a: int) when a > 0 = { total' = total + a; }
        }
        verify start { assume { let l = Ledger {}; } assert always total >= 0; }
    ",
    );
    let config = VerifyConfig {
        solver_selection: SolverSelection::Cvc5,
        unbounded_only: true,
        no_ic3: true,
        cvc5_sygus: false,
        ..short_solver_regression_config()
    };
    let results = verify_all(&ir, &config);
    assert!(
        matches!(results.as_slice(), [VerificationResult::Proved { method, .. }] if method == "1-induction"),
        "{results:?}"
    );
}

#[test]
fn induction_base_uses_the_declared_system_balance_only_at_zero() {
    for (initial, expected) in [("7", true), ("-1", false)] {
        let source = format!(
            r"
        system Ledger {{ total: int = {initial};
          command post(a: int) when a > 0 = {{ total' = total + a; }}
        }}
        verify start {{ assume {{ let l = Ledger {{}}; }} assert always total >= 7; }}
        "
        );
        let ir = lower_source_file("ledger.ab", &source);
        let vctx = VerifyContext::from_ir(&ir);
        let spec =
            transition::TransitionSafetySpec::for_verify(&ir, &vctx, &ir.verifies[0], &vctx.defs)
                .unwrap();
        let config = short_solver_regression_config();
        assert_eq!(
            prove_induction_base(&spec, &vctx, &vctx.defs, &config).unwrap(),
            Some(expected)
        );
        assert_eq!(
            prove_induction_step(&spec, &vctx, &vctx.defs, &config),
            Some(true)
        );
    }
}

#[test]
fn initial_feasibility_precedes_successor_and_property_checks() {
    for (depth, mode) in [(0, "stutter"), (1, "no stutter")] {
        let source = format!(
            r"
            system Counter {{ n: int = 0; command step() = {{ n' = 1; }} }}
            verify start [depth: {depth}] {{
              assume {{ let c = Counter {{}}; assume c.n == 1; {mode}; }}
              assert always false;
            }}"
        );
        let ir = lower_source_file("start.ab", &source);
        let vctx = VerifyContext::from_ir(&ir);
        let config = VerifyConfig {
            bounded_only: true,
            ..short_solver_regression_config()
        };
        let result =
            check_verify_block_tiered(&ir, &vctx, &vctx.defs, &ir.verifies[0], &config, None);
        assert!(
            matches!(&result, VerificationResult::VerificationError { reason, .. }
            if reason.contains("no initial state")),
            "{result:?}"
        );
    }
}

#[test]
fn incompatible_predicates_over_an_uninitialized_field_cannot_report_deadlock() {
    let ir = lower_source_file(
        "contradiction.ab",
        r"
        system Counter { n: int; command tick() when false = {} }
        verify start [depth: 1] {
          assume { let c = Counter {}; assume c.n > 0; assume c.n < 0; no stutter; }
          assert always true;
        }",
    );
    let vctx = VerifyContext::from_ir(&ir);
    let config = VerifyConfig {
        bounded_only: true,
        ..short_solver_regression_config()
    };
    let result = check_verify_block_tiered(&ir, &vctx, &vctx.defs, &ir.verifies[0], &config, None);
    assert!(
        matches!(&result, VerificationResult::VerificationError { reason, .. }
        if reason.contains("no initial state")),
        "{result:?}"
    );
}

#[test]
fn static_verification_checks_the_initial_predicate_before_the_assertion() {
    let ir = lower_source_file(
        "empty.ab",
        "verify empty [depth: 0] { assume { assume false; } assert false; }",
    );
    assert_eq!(ir.verifies[0].initial_constraints.len(), 1);
    let vctx = VerifyContext::from_ir(&ir);
    let config = short_solver_regression_config();
    let result = check_verify_block_tiered(&ir, &vctx, &vctx.defs, &ir.verifies[0], &config, None);
    assert!(
        matches!(&result, VerificationResult::VerificationError { reason, .. }
        if reason.contains("no initial state")),
        "{result:?}"
    );
}

#[test]
fn undefined_initial_predicate_cannot_justify_its_own_domain() {
    let ir = lower_source_file(
        "partial.ab",
        r"
        system S { n: int = 0; command noop() = {} }
        verify start [depth: 0] {
          assume { let s = S {}; assume 1 / s.n != 1 / s.n; stutter; }
          assert always false;
        }",
    );
    let vctx = VerifyContext::from_ir(&ir);
    let config = VerifyConfig {
        bounded_only: true,
        ..short_solver_regression_config()
    };
    let result = check_verify_block_tiered(&ir, &vctx, &vctx.defs, &ir.verifies[0], &config, None);
    assert!(
        matches!(&result, VerificationResult::Unprovable { hint, .. }
        if hint.contains("division/modulo by zero")),
        "{result:?}"
    );
}

#[test]
fn initial_deadlock_probe_respects_zero_transition_horizon() {
    let ir = lower_source_file("initial_only.ab", INITIAL_ONLY);
    let vctx = VerifyContext::from_ir(&ir);
    let config = short_solver_regression_config();
    for depth in [0, 1] {
        let mut verify = ir.verifies[0].clone();
        verify.depth = Some(depth);
        let result = check_for_deadlock(
            &ir,
            &vctx,
            &verify,
            &config,
            None,
            WitnessSemantics::Operational,
        );
        if depth == 0 {
            assert!(
                result.is_none(),
                "zero transitions require no successor: {result:?}"
            );
        } else {
            assert!(
                matches!(result, Some(VerificationResult::Deadlock { step: 0, .. })),
                "{result:?}"
            );
        }
    }
}

fn finite_depth_source(depth: usize, initial: &str) -> String {
    format!(
        r"
module FiniteDepth;
enum Phase = Ready | Armed | Bad;
entity Cell {{
  phase: Phase = @{initial};
  action arm() when phase == @Ready = {{ phase' = @Armed; }}
  action fail() when phase == @Armed = {{ phase' = @Bad; }}
}}
system Cells(cells: Store<Cell>) {{
  command arm() = {{ choose c: Cell where c.phase == @Ready {{ c.arm(); }} }}
  command fail() = {{ choose c: Cell where c.phase == @Armed {{ c.fail(); }} }}
}}
verify bounded [depth: {depth}] {{
  assume {{ store cells: Cell[4]; let sys = Cells {{ cells: cells }}; stutter; }}
  assert always all c: Cell | c.phase != @Bad;
}}
"
    )
}

#[test]
fn explicit_transition_depth_agrees_across_smt_relational_and_explicit() {
    for (depth, initial, safe) in [
        (0, "Ready", true),
        (1, "Ready", true),
        (2, "Ready", false),
        (0, "Bad", false),
    ] {
        let ir = lower_source_file("finite_depth.ab", &finite_depth_source(depth, initial));
        let verify = &ir.verifies[0];
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let config = VerifyConfig {
            bounded_only: true,
            ..short_solver_regression_config()
        };
        let safety = bmc_safety_spec(&ir, &vctx, &defs, verify).unwrap();
        let bound = safety.system().bound();
        assert_eq!(bound, depth);
        let encoding = bmc_transition_encoding(safety.system(), bound).unwrap();
        assert_eq!(encoding.pool().bound, depth);
        assert_eq!(encoding.pool().slots_for("Cell"), 4);
        let solver = bmc_solver(&config, &encoding);
        assert!(
            matches!(solver.check(), SatResult::Sat),
            "initial state must exist"
        );
        let property = bmc_properties_all_steps(encoding.pool(), &vctx, &defs, &safety).unwrap();
        solver.assert(smt::bool_not(&property));
        assert!(
            matches!(
                (safe, solver.check()),
                (true, SatResult::Unsat) | (false, SatResult::Sat)
            ),
            "SMT depth={depth}, initial={initial}"
        );

        let relational = relational::try_check_verify_block_relational(
            &ir,
            verify,
            bound,
            WitnessSemantics::Relational,
            true,
        )
        .expect("supported relational fragment");
        let relational = materialize_relational_verify_outcome(&ir, verify, bound, relational);
        let explicit =
            explicit::try_check_verify_block_explicit(&ir, &vctx, &defs, verify, &config, None)
                .expect("supported explicit fragment");
        for (backend, result) in [("relational", &relational), ("explicit", &explicit)] {
            if safe {
                assert!(
                    matches!(result, VerificationResult::Checked { depth: actual, .. } if *actual == depth),
                    "{backend}: {result:?}"
                );
            } else {
                assert!(
                    matches!(result, VerificationResult::Counterexample { .. }),
                    "{backend}: {result:?}"
                );
            }
        }
        if !safe {
            let witness = explicit
                .operational_witness()
                .expect("explicit counterexample witness");
            assert_eq!(witness.behavior().transitions().len(), depth);
        }
    }
}

#[test]
fn smt_depth_search_never_checks_beyond_explicit_horizon() {
    for iterative in [false, true] {
        for (depth, initial, safe) in [(0, 0, true), (1, 0, true), (2, 0, false), (0, 2, false)] {
            let source = format!(
                r"
module CounterDepth;
entity Counter {{ value: int = {initial}; action increment() = {{ value' = value + 1; }} }}
system Counters(counters: Store<Counter>) {{
  command increment() = {{ choose c: Counter where true {{ c.increment(); }} }}
}}
verify bounded [depth: {depth}] {{
  assume {{ store counters: Counter[4]; let sys = Counters {{ counters: counters }}; stutter; }}
  assert always all c: Counter | c.value < 2;
}}
"
            );
            let ir = lower_source_file("smt_depth.ab", &source);
            let verify = &ir.verifies[0];
            let vctx = VerifyContext::from_ir(&ir);
            let defs = defenv::DefEnv::from_ir(&ir);
            let config = VerifyConfig {
                bmc_iterative_deepening: iterative,
                ..short_solver_regression_config()
            };
            assert!(
                relational::try_check_verify_block_relational(
                    &ir,
                    verify,
                    depth,
                    WitnessSemantics::Operational,
                    true
                )
                .is_none(),
                "force the SMT path"
            );
            let result = check_verify_block_with_depth_search(&ir, &vctx, &defs, verify, &config);
            if safe {
                assert!(
                    matches!(result, VerificationResult::Checked { depth: actual, .. } if actual == depth),
                    "{result:?}"
                );
            } else {
                assert!(
                    matches!(result, VerificationResult::Counterexample { .. }),
                    "{result:?}"
                );
                let witness = result
                    .operational_witness()
                    .expect("SMT counterexample witness");
                assert_eq!(witness.behavior().transitions().len(), depth);
            }
        }
    }
}

#[test]
fn smt_safety_covers_terminal_prefixes_independently_of_depth_minimization() {
    for iterative in [false, true] {
        for (initial, bound, violation_depth) in [
            (" = @Start", 3, Some(1)),
            ("", 1, Some(0)),
            ("", 3, Some(0)),
            (" = @Start", 0, None),
            ("", 0, Some(0)),
        ] {
            let source = format!(
                r"
module TerminalPrefix;
enum Phase = Start | Live | Dead;
system Branching {{
  phase: Phase{initial};
  marker: int;
  command live() when phase == @Start = {{ phase' = @Live; }}
  command stop() when phase == @Start = {{ phase' = @Dead; }}
  command loop() when phase == @Live = {{ phase' = @Live; }}
}}
verify safety [depth: {bound}] {{
  assume {{ let sys = Branching {{}}; no stutter; }}
  assert always phase != @Dead;
}}
"
            );
            let ir = lower_source_file("terminal.ab", &source);
            let vctx = VerifyContext::from_ir(&ir);
            let defs = defenv::DefEnv::from_ir(&ir);
            let config = VerifyConfig {
                bmc_iterative_deepening: iterative,
                ..short_solver_regression_config()
            };
            let result =
                check_verify_block_with_depth_search(&ir, &vctx, &defs, &ir.verifies[0], &config);
            if let Some(depth) = violation_depth {
                assert!(
                    matches!(result, VerificationResult::Counterexample { .. }),
                    "iterative={iterative}, initial={initial}, bound={bound}: {result:?}"
                );
                assert_eq!(
                    result
                        .operational_witness()
                        .unwrap()
                        .behavior()
                        .transitions()
                        .len(),
                    depth
                );
            } else {
                assert!(
                    matches!(result, VerificationResult::Checked { depth: 0, .. }),
                    "{result:?}"
                );
            }
        }
    }
}

#[test]
fn smt_deadlock_probe_finds_a_dead_branch_with_a_live_sibling() {
    for bound in [0, 1, 2, 3] {
        let source = format!(
            r"
module BranchingDeadlock;
enum Phase = Start | Live | Dead;
system Branching {{
  phase: Phase = @Start;
  marker: int;
  command live() when phase == @Start = {{ phase' = @Live; }}
  command stop() when phase == @Start = {{ phase' = @Dead; }}
  command loop() when phase == @Live = {{ phase' = @Live; }}
}}
verify safety [depth: {bound}] {{
  assume {{ let sys = Branching {{}}; no stutter; }}
  assert always true;
}}
"
        );
        let ir = lower_source_file("branching.ab", &source);
        if bound == 3 {
            let result = check_verify_block_tiered(
                &ir,
                &VerifyContext::from_ir(&ir),
                &defenv::DefEnv::from_ir(&ir),
                &ir.verifies[0],
                &VerifyConfig {
                    unbounded_only: true,
                    ..short_solver_regression_config()
                },
                None,
            );
            assert!(
                matches!(result, VerificationResult::Deadlock { step: 1, .. }),
                "proof mode: {result:?}"
            );
        }
        let result = check_verify_block_with_depth_search(
            &ir,
            &VerifyContext::from_ir(&ir),
            &defenv::DefEnv::from_ir(&ir),
            &ir.verifies[0],
            &short_solver_regression_config(),
        );
        if bound <= 1 {
            assert!(
                matches!(result, VerificationResult::Checked { depth, .. } if depth == bound),
                "{result:?}"
            );
        } else {
            assert!(
                matches!(result, VerificationResult::Deadlock { step: 1, .. }),
                "{result:?}"
            );
            assert_eq!(
                result
                    .operational_witness()
                    .unwrap()
                    .behavior()
                    .transitions()
                    .len(),
                1
            );
        }
    }
}

#[test]
fn smt_deadlock_probe_quantifies_parameters_and_preserves_initial_states() {
    for (initial, destination, deadlock) in [
        (" = @Start", "Dead", Some(1)),
        (" = @Start", "Live", None),
        ("", "Live", Some(0)),
        (" = @Dead", "Live", Some(0)),
    ] {
        let source = format!(
            r"
module ParameterDeadlock;
enum Phase = Start | Live | Dead;
system Branching {{
  phase: Phase{initial};
  marker: int;
  command live(n: int) when phase == @Start and n == marker = {{ phase' = @Live; }}
  command stop() when phase == @Start = {{ phase' = @{destination}; }}
  command loop(n: int) when phase == @Live and n == marker = {{ phase' = @Live; }}
}}
verify safety [depth: 3] {{
  assume {{ let sys = Branching {{}}; no stutter; }}
  assert always true;
}}
"
        );
        let ir = lower_source_file("parameters.ab", &source);
        let result = check_verify_block_with_depth_search(
            &ir,
            &VerifyContext::from_ir(&ir),
            &defenv::DefEnv::from_ir(&ir),
            &ir.verifies[0],
            &short_solver_regression_config(),
        );
        if let Some(expected) = deadlock {
            assert!(
                matches!(result, VerificationResult::Deadlock { step, .. } if step == expected),
                "{result:?}"
            );
            assert_eq!(
                result
                    .operational_witness()
                    .unwrap()
                    .behavior()
                    .transitions()
                    .len(),
                expected
            );
        } else {
            assert!(
                matches!(result, VerificationResult::Checked { depth: 3, .. }),
                "{result:?}"
            );
        }
    }
}

#[test]
fn smt_and_explicit_deadlock_agree_on_finite_branching_matrix() {
    for initial in ["Start", "Dead"] {
        for stutter in ["stutter", "no stutter"] {
            for bound in 0..=3 {
                let source = format!(
                    r"
module FiniteBranching;
enum Phase = Start | Live | Dead;
system Branching {{
  phase: Phase = @{initial};
  command live() when phase == @Start = {{ phase' = @Live; }}
  command stop() when phase == @Start = {{ phase' = @Dead; }}
  command loop() when phase == @Live = {{ phase' = @Live; }}
}}
verify safety [depth: {bound}] {{
  assume {{ let sys = Branching {{}}; {stutter}; }}
  assert always true;
}}
"
                );
                let ir = lower_source_file("finite_branching.ab", &source);
                let vctx = VerifyContext::from_ir(&ir);
                let defs = defenv::DefEnv::from_ir(&ir);
                let config = VerifyConfig {
                    bounded_only: true,
                    ..short_solver_regression_config()
                };
                let symbolic = check_verify_block_with_depth_search(
                    &ir,
                    &vctx,
                    &defs,
                    &ir.verifies[0],
                    &config,
                );
                let explicit = explicit::try_check_verify_block_explicit(
                    &ir,
                    &vctx,
                    &defs,
                    &ir.verifies[0],
                    &config,
                    None,
                )
                .unwrap();
                let dead_depth = usize::from(initial == "Start");
                for result in [symbolic, explicit] {
                    if stutter == "no stutter" && bound > dead_depth {
                        assert!(
                            matches!(result, VerificationResult::Deadlock { step, .. } if step == dead_depth),
                            "{result:?}"
                        );
                        assert_eq!(
                            result
                                .operational_witness()
                                .unwrap()
                                .behavior()
                                .transitions()
                                .len(),
                            dead_depth
                        );
                    } else {
                        assert!(
                            matches!(result, VerificationResult::Checked { depth, .. } if depth == bound),
                            "{result:?}"
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn zero_depth_still_checks_initial_safety_and_unbounded_deadlock() {
    let ir = lower_source_file(
        "initial_false.ab",
        &INITIAL_ONLY.replace("ok: bool = true", "ok: bool = false"),
    );
    let results = verify_all(
        &ir,
        &VerifyConfig {
            bounded_only: true,
            ..short_solver_regression_config()
        },
    );
    assert!(
        matches!(&results[..], [VerificationResult::Counterexample { .. }]),
        "{results:?}"
    );
    assert_eq!(
        results[0]
            .operational_witness()
            .unwrap()
            .behavior()
            .transitions()
            .len(),
        0
    );

    let ir = lower_source_file("initial_proof.ab", INITIAL_ONLY);
    let vctx = VerifyContext::from_ir(&ir);
    let config = VerifyConfig {
        unbounded_only: true,
        ..short_solver_regression_config()
    };
    let result = check_for_deadlock(
        &ir,
        &vctx,
        &ir.verifies[0],
        &config,
        None,
        WitnessSemantics::Operational,
    );
    assert!(
        matches!(result, Some(VerificationResult::Deadlock { step: 0, .. })),
        "{result:?}"
    );
}

fn finite_search(source: &str, config: &VerifyConfig) -> VerificationResult {
    let ir = lower_source_file("finite_search.ab", source);
    let vctx = VerifyContext::from_ir(&ir);
    let defs = defenv::DefEnv::from_ir(&ir);
    explicit::try_check_verify_block_explicit(&ir, &vctx, &defs, &ir.verifies[0], config, None)
        .expect("supported finite search")
}

#[test]
fn ordinary_finite_search_checks_safety_at_the_explicit_frontier() {
    for (depth, initial, safe) in [
        (0, "Ready", true),
        (1, "Ready", true),
        (2, "Ready", false),
        (0, "Bad", false),
    ] {
        let result = finite_search(
            &finite_depth_source(depth, initial),
            &short_solver_regression_config(),
        );
        if safe {
            assert!(
                matches!(&result, VerificationResult::Checked { depth: actual, method: Some(method), .. }
                if *actual == depth && method == "explicit-state bounded search"),
                "{result:?}"
            );
        } else {
            assert!(
                matches!(result, VerificationResult::Counterexample { .. }),
                "{result:?}"
            );
            assert_eq!(
                result
                    .operational_witness()
                    .unwrap()
                    .behavior()
                    .transitions()
                    .len(),
                depth
            );
        }
    }
}

#[test]
fn ordinary_finite_search_proves_only_after_graph_closure() {
    for depth in [0, 1, 2, 3] {
        let source = finite_depth_source(depth, "Ready")
            .replace("Cell[4]", "Cell[1]")
            .replace("c.phase != @Bad", "true");
        let result = finite_search(&source, &short_solver_regression_config());
        if depth < 3 {
            assert!(
                matches!(result, VerificationResult::Checked { depth: actual, .. } if actual == depth),
                "{result:?}"
            );
        } else {
            assert!(
                matches!(&result, VerificationResult::Proved { method, .. }
                if method.starts_with("explicit-state exhaustive search")),
                "{result:?}"
            );
            assert!(result.assumptions().iter().any(|a| matches!(a, TrustedAssumption::FiniteEntityScope { entity, slots: 1 } if entity == "Cell")));
        }
    }
}

#[test]
fn finite_search_keeps_proof_modes_and_omitted_depth_exhaustive() {
    let source = finite_depth_source(1, "Ready").replace("Cell[4]", "Cell[1]");
    let config = short_solver_regression_config();
    let omitted = finite_search(&source.replace(" [depth: 1]", ""), &config);
    assert!(
        matches!(omitted, VerificationResult::Counterexample { .. }),
        "{omitted:?}"
    );
    assert_eq!(
        omitted
            .operational_witness()
            .unwrap()
            .behavior()
            .transitions()
            .len(),
        2
    );
    for proof_config in [
        VerifyConfig {
            unbounded_only: true,
            ..config.clone()
        },
        VerifyConfig {
            no_ic3: false,
            ..config.clone()
        },
        VerifyConfig {
            cvc5_sygus: true,
            ..config.clone()
        },
    ] {
        let result = finite_search(&source, &proof_config);
        assert!(
            matches!(result, VerificationResult::Counterexample { .. }),
            "{result:?}"
        );
        assert_eq!(
            result
                .operational_witness()
                .unwrap()
                .behavior()
                .transitions()
                .len(),
            2
        );
        let bounded = finite_search(
            &source,
            &VerifyConfig {
                bounded_only: true,
                ..proof_config
            },
        );
        assert!(
            matches!(bounded, VerificationResult::Checked { depth: 1, .. }),
            "{bounded:?}"
        );
    }
}

#[test]
fn ordinary_finite_search_reports_deadlock_only_before_the_frontier() {
    let source = finite_depth_source(2, "Ready")
        .replace("Cell[4]", "Cell[1]")
        .replace("c.phase != @Bad", "true")
        .replace(" stutter", " no stutter");
    for depth in [0, 1, 2, 3] {
        let result = finite_search(
            &source.replace("depth: 2", &format!("depth: {depth}")),
            &short_solver_regression_config(),
        );
        if depth < 3 {
            assert!(
                matches!(result, VerificationResult::Checked { depth: actual, .. } if actual == depth),
                "{result:?}"
            );
        } else {
            assert!(
                matches!(result, VerificationResult::Deadlock { step: 2, .. }),
                "{result:?}"
            );
            assert_eq!(
                result
                    .operational_witness()
                    .unwrap()
                    .behavior()
                    .transitions()
                    .len(),
                2
            );
        }
    }
}

#[test]
fn ordinary_finite_liveness_search_does_not_prove_an_unexpanded_frontier() {
    let source =
        finite_depth_source(0, "Ready").replace("c.phase != @Bad", "eventually (c.phase == @Bad)");
    let result = finite_search(&source, &short_solver_regression_config());
    assert!(
        matches!(result, VerificationResult::Checked { depth: 0, .. }),
        "{result:?}"
    );
}

#[test]
fn bmc_unknown_keeps_the_native_backend_and_actual_reason() {
    let original = solver::active_solver_family();
    let ir = lower_source_file("reason.ab", INITIAL_ONLY);
    let config = VerifyConfig {
        bmc_timeout_ms: 1000,
        ..VerifyConfig::default()
    };
    for family in [SolverFamily::Cvc5, SolverFamily::Z3] {
        solver::set_active_solver_family(family).unwrap();
        for reason in ["incomplete", "timeout", ""] {
            let VerificationResult::Unprovable { hint, .. } =
                bmc_unknown_result(&ir.verifies[0], &config, reason)
            else {
                panic!("unknown became a verdict")
            };
            assert!(hint.to_lowercase().contains(solver_label(family)), "{hint}");
            assert_eq!(hint.contains("timed out"), reason == "timeout", "{hint}");
            if reason == "incomplete" {
                assert!(hint.contains(reason), "{hint}");
            }
        }
    }
    solver::set_active_solver_family(original).unwrap();
}

#[test]
fn assertion_preflight_resolves_nested_conditional_helper_calls() {
    let ir = lower_source_file(
        "record.ab",
        include_str!("../../../../abide/tests/fixtures/nested_record_predicate.ab"),
    );
    let ctx = VerifyContext::from_ir(&ir);
    let defs = defenv::DefEnv::from_ir(&ir);
    let verify = &ir.verifies[0];
    let safety = transition::TransitionSafetySpec::for_verify(&ir, &ctx, verify, &defs).unwrap();
    let rejected = validate_bmc_asserts(verify, &safety);
    assert!(rejected.is_none(), "{rejected:?}");
}

#[test]
fn explicit_record_scheduler_checks_every_bounded_temporal_assertion() {
    let ir = lower_source_file(
        "scheduler.ab",
        include_str!("../../../../abide/tests/fixtures/scheduler_record_safety.ab"),
    );
    let ctx = VerifyContext::from_ir(&ir);
    let config = VerifyConfig {
        bounded_only: true,
        ..short_solver_regression_config()
    };
    let result = explicit::try_check_verify_block_explicit(
        &ir,
        &ctx,
        &ctx.defs,
        &ir.verifies[0],
        &config,
        None,
    );
    assert!(
        matches!(result, Some(VerificationResult::Checked { depth: 12, .. })),
        "{result:?}"
    );
}

#[test]
fn proposition_targets_are_preserved_on_both_routes() {
    let ir = lower_source_file(
        "scope.ab",
        r"
        system A { command idle() = {} }
        system B { command noop() = {} }
        prop safe for A, B = always true;
    ",
    );
    let prop = &ir.functions[0];
    let targets = prop.prop_target.as_deref().unwrap();
    assert_eq!(synthetic_prop_theorem(prop, targets).systems, ["A", "B"]);
    let bounded = synthetic_prop_verify(prop, targets, 10);
    assert_eq!(
        bounded
            .systems
            .iter()
            .map(|s| s.name.as_str())
            .collect::<Vec<_>>(),
        ["A", "B"]
    );
}

use super::*;

#[test]
fn explicit_search_reports_bounded_coverage_separately_from_exhaustion() {
    let ir = lower_source_file(
        "approval_safe.ab",
        include_str!("../../../tests/fixtures/adversarial/approval_safe.ab"),
    );
    let vctx = VerifyContext::from_ir(&ir);
    let defs = defenv::DefEnv::from_ir(&ir);
    for (bounded_only, unbounded_only) in [(true, false), (false, false), (false, true)] {
        let result = explicit::try_check_verify_block_explicit(
            &ir,
            &vctx,
            &defs,
            &ir.verifies[2],
            &VerifyConfig {
                bounded_only,
                unbounded_only,
                ..short_solver_regression_config()
            },
            Some(std::time::Instant::now() + std::time::Duration::from_secs(2)),
        )
        .expect("finite approval workflow is supported");
        if !unbounded_only {
            assert!(
                matches!(result, VerificationResult::Checked { depth: 2, ref method, .. }
                    if method.as_deref() == Some("explicit-state bounded search")),
                "bounded prefixes must not be labeled exhaustive: {result:?}"
            );
        } else {
            assert!(
                matches!(result, VerificationResult::Proved { ref method, .. }
                    if method.split(" (finite entity scope: ").next() == Some("explicit-state exhaustive search")),
                "finite state exhaustion retains its distinct proof method: {result:?}"
            );
        }
    }
}

fn growing_counter(entity: bool, constrained: bool, property_holds: bool) -> IRProgram {
    let initialization = if constrained { "where $ == 0" } else { "= 0" };
    let (declarations, population, property) = if entity {
        (
            format!(
                "entity Counter {{ value: int {initialization}; }}\n                 system Inc(counters: Store<Counter>) {{\n                   command inc(c: Counter) = {{ c.value' = c.value + 1; }}\n                 }}"
            ),
            "store counters: Counter[1..1]; let inc = Inc { counters: counters };",
            "all c: Counter | c.value >= 0",
        )
    } else {
        (
            format!(
                "system Inc {{ value: int {initialization};\n                   command inc() = {{ value' = value + 1; }}\n                 }}"
            ),
            "let inc = Inc {};",
            "value >= 0",
        )
    };
    let property = if property_holds {
        property.to_owned()
    } else {
        property.replace(">= 0", ">= 1")
    };
    lower_source_file(
        "growing_counter.ab",
        &format!(
            "module T;\n{declarations}\n\n             verify nonnegative [depth: 3] {{\n               assume {{ {population} stutter; }}\n               assert always ({property});\n             }}"
        ),
    )
}

fn assert_exhaustive_route_declined(entity: bool, constrained: bool) {
    let ir = growing_counter(entity, constrained, true);
    let vctx = VerifyContext::from_ir(&ir);
    let defs = defenv::DefEnv::from_ir(&ir);
    let result = explicit::try_check_verify_block_explicit(
        &ir,
        &vctx,
        &defs,
        &ir.verifies[0],
        &VerifyConfig {
            unbounded_only: true,
            ..VerifyConfig::default()
        },
        // Search may try concrete integer states, but must decline this growing
        // graph at its work budget, never confuse initialization with finiteness.
        Some(std::time::Instant::now() + std::time::Duration::from_secs(10)),
    );
    assert!(
        result.is_none(),
        "initialization does not bound reachable integers; expected route decline, got {result:?}"
    );
}

#[test]
fn exhaustive_explicit_declines_defaulted_system_integer() {
    assert_exhaustive_route_declined(false, false);
}

#[test]
fn exhaustive_explicit_declines_defaulted_entity_integer() {
    assert_exhaustive_route_declined(true, false);
}

#[test]
fn exhaustive_explicit_declines_initially_constrained_system_integer() {
    assert_exhaustive_route_declined(false, true);
}

#[test]
fn exhaustive_explicit_declines_initially_constrained_entity_integer() {
    assert_exhaustive_route_declined(true, true);
}

#[test]
fn bounded_integer_routing_preserves_initial_values_and_checks_properties() {
    for entity in [false, true] {
        for constrained in [false, true] {
            for property_holds in [false, true] {
                let ir = growing_counter(entity, constrained, property_holds);
                let vctx = VerifyContext::from_ir(&ir);
                let defs = defenv::DefEnv::from_ir(&ir);
                let config = VerifyConfig {
                    bounded_only: true,
                    ..short_solver_regression_config()
                };
                let results = if constrained {
                    // Constrained integers use symbolic domains, whose arithmetic
                    // the explicit engine declines; check the bounded fallback.
                    verify_all(&ir, &config)
                } else {
                    vec![explicit::try_check_verify_block_explicit(
                        &ir,
                        &vctx,
                        &defs,
                        &ir.verifies[0],
                        &config,
                        Some(std::time::Instant::now() + std::time::Duration::from_secs(2)),
                    )
                    .expect("bounded defaulted integers remain supported by explicit search")]
                };
                assert_eq!(results.len(), 1, "expected one obligation: {results:?}");
                let result = &results[0];
                if property_holds {
                    assert!(
                        matches!(result, VerificationResult::Checked { depth: 3, .. }),
                        "bounded exploration must check initialized integers (entity={entity}, constrained={constrained}): {result:?}"
                    );
                } else {
                    assert!(
                        matches!(result, VerificationResult::Counterexample { .. }),
                        "initial zero must refute value >= 1 (entity={entity}, constrained={constrained}): {result:?}"
                    );
                }
            }
        }
    }
}

#[test]
fn explicit_search_reports_reachable_postcondition_failures_instead_of_filtering() {
    let source = r"
entity Stage {
  n: int = 0;
  action advance()
    when n < 5
    ensures n' < 4
  = {
    n' = n + 1;
  }
}
system Line(stages: Store<Stage>) {
  command step() = { choose s: Stage where true { s.advance(); } }
}
verify below_four [depth: 6] {
  assume { store stages: Stage[1]; let l = Line { stages: stages }; }
  assert always all s: Stage in stages | s.n < 4;
}
";
    let ir = lower_source_file("postcondition_filter.ab", source);
    let vctx = VerifyContext::from_ir(&ir);
    let defs = defenv::DefEnv::from_ir(&ir);
    for (bounded_only, unbounded_only) in [(true, false), (false, true)] {
        let result = explicit::try_check_verify_block_explicit(
            &ir,
            &vctx,
            &defs,
            &ir.verifies[0],
            &VerifyConfig {
                bounded_only,
                unbounded_only,
                ..short_solver_regression_config()
            },
            Some(std::time::Instant::now() + std::time::Duration::from_secs(2)),
        );
        assert!(
            matches!(&result, Some(VerificationResult::Unprovable { hint, .. })
                if hint.contains("postcondition") && hint.contains("Stage::advance")),
            "a reachable postcondition failure must be reported, not filtered: {result:?}"
        );
    }
}

/// Explicit search agrees with the symbolic obligations on the two-state
/// meaning of command postconditions (bare = admission, primed = completion).
#[test]
fn explicit_search_checks_two_state_command_postconditions() {
    let good = r"
system Switch {
  on: bool = false;
  flips: int = 0;
  command flip() when flips < 3 ensures on' == (not on) and flips' == flips + 1 = { on' = (not on); flips' = flips + 1; }
}
verify v [depth: 4] { assume { let s = Switch {}; } assert always flips <= 3; }
";
    for (source, violated) in [
        (good.to_owned(), false),
        (
            good.replace("ensures on' == (not on)", "ensures on' == on"),
            true,
        ),
        // A bare field reads admission: `flips < 3` holds whenever `flip` runs.
        (
            good.replace("ensures on' == (not on) and", "ensures flips < 3 and"),
            false,
        ),
    ] {
        let ir = lower_source_file("two_state.ab", &source);
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let result = explicit::try_check_verify_block_explicit(
            &ir,
            &vctx,
            &defs,
            &ir.verifies[0],
            &short_solver_regression_config(),
            Some(std::time::Instant::now() + std::time::Duration::from_secs(2)),
        );
        if violated {
            assert!(
                matches!(&result, Some(VerificationResult::Unprovable { hint, .. })
                    if hint.contains("postcondition") && hint.contains("Switch::flip")),
                "{result:?}"
            );
        } else {
            assert!(
                matches!(result, Some(VerificationResult::Proved { .. })),
                "{result:?}"
            );
        }
    }
}

/// Lower a source with interleavable bodies, as `abide verify` does.
fn lower_for_verification(source: &str) -> IRProgram {
    let dir = tempfile::tempdir().expect("tempdir");
    let path = dir.path().join("process.ab");
    std::fs::write(&path, source).expect("write source");
    let (env, load_errors, _) = abide_sema::loader::load_files(&[path]);
    assert!(load_errors.is_empty(), "{load_errors:?}");
    let (result, errors) = abide_sema::elab::elaborate_env_for_verification(env);
    assert!(
        errors
            .iter()
            .all(|e| matches!(e.severity, abide_sema::elab::error::Severity::Warning)),
        "{errors:?}"
    );
    let (ir, diagnostics) = abide_ir::ir::lower::lower_for_verification(&result);
    assert!(diagnostics.diagnostics.is_empty(), "{diagnostics:?}");
    ir
}

/// The process route checks the selected system's declared invariant as an
/// obligation of every claim, the return claim included.
#[test]
fn the_process_route_checks_declared_invariants_for_every_claim() {
    let source = |update: i64| {
        format!(
            "system Job {{
 n: int = 0;
 invariant stays_zero {{ n == 0 }}
 command change() when n == 0 = {{ n' = {update}; }}
 command dormant() when false {{ n' = 0; }}
}}
verify ordinary [depth: 4] {{ assume {{ let j = Job {{}}; stutter; }} assert always n >= 0; }}
verify returned [depth: 4] {{ assume {{ let j = Job {{}}; stutter; }} assert returns Job::change; }}
"
        )
    };
    for (update, broken) in [(1, true), (0, false)] {
        let ir = lower_for_verification(&source(update));
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        for block in &ir.verifies {
            let result = explicit::process::verify::check_verify_block(
                &ir,
                &vctx,
                &defs,
                block,
                &VerifyConfig::default(),
            );
            if broken {
                assert!(
                    matches!(result, VerificationResult::Counterexample { .. }),
                    "{}: {result:?}",
                    block.name
                );
            } else {
                assert!(
                    matches!(result, VerificationResult::Proved { .. }),
                    "{}: {result:?}",
                    block.name
                );
            }
        }
    }
}

#[test]
fn atomic_explicit_monitor_checks_the_response_domain_before_a_verdict() {
    let ir = lower_for_verification("fn valid(x: int): int requires x == 0 { x }
system Job { n: int = 0; command step() when n == 0 = { n' = 1; } }
verify v [depth: 4] { assume { let j = Job {}; fair Job::step; stutter; } assert eventually valid(n) == 1; }");
    let result = explicit::try_check_verify_block_explicit(
        &ir,
        &VerifyContext::from_ir(&ir),
        &defenv::DefEnv::from_ir(&ir),
        &ir.verifies[0],
        &VerifyConfig::default(),
        None,
    );
    assert!(
        matches!(&result, Some(VerificationResult::Unprovable { hint, .. }) if hint.contains("precondition of 'valid'")),
        "{result:?}"
    );
}

//! Exercise staged induction directly so preflight/BMC/IC3 cannot mask a skipped obligation.
use super::*;

#[test]
fn preservation_requires_all_cases_within_the_shared_deadline() {
    let solver = AbideSolver::new();
    let cases = [smt::bool_const(false), smt::bool_const(true)];
    assert!(matches!(
        check_preservation_cases(&solver, &cases, 2_000, Some(Instant::now())),
        SatResult::Unknown(_)
    ));
    assert!(matches!(
        check_preservation_cases(&solver, &cases, 2_000, None),
        SatResult::Sat
    ));
    assert!(matches!(
        check_preservation_cases(&solver, &[], 2_000, None),
        SatResult::Unsat
    ));
}

#[test]
fn induction_cases_cover_each_scheduled_action_and_optional_stutter() {
    let ir = super::super::tests::lower_source_file(
        "scheduled.ab",
        r"
        system Counting {
          n: int = 0;
          command tick() = { n' = n + 1; }
          command clear() = { n' = 0; }
        }
        system Unscheduled {
          x: int = 0;
          command bump() = { x' = x + 1; }
        }
        theorem obligation for Counting { show always true; }
        ",
    );
    let theorem = &ir.theorems[0];
    let vctx = VerifyContext::from_ir(&ir);
    let pool = create_slot_pool_with_systems(&ir.entities, &HashMap::new(), 1, &ir.systems)
        .unwrap()
        .with_scheduled_systems(&theorem.systems);
    let mut assumptions = theorem.assumption_set.clone();
    for stutter in [false, true] {
        assumptions.stutter = stutter;
        let cases = super::super::harness::try_transition_cases(
            &pool,
            &vctx,
            &ir.entities,
            &ir.systems,
            0,
            &assumptions,
        )
        .unwrap();
        assert_eq!(cases.len(), 2 + usize::from(stutter));
    }
}

fn induction_result(
    property: &str,
    invariant: Option<&str>,
    no_stutter: bool,
) -> Option<VerificationResult> {
    let invariant = match invariant {
        Some(expr) => format!("invariant all c: Counter | {expr}"),
        None => String::new(),
    };
    let assumption = if no_stutter {
        "assume { no stutter; }"
    } else {
        ""
    };
    let guard = if no_stutter { "false" } else { "true" };
    let ir = super::super::tests::lower_source_file(
        "induction_obligations.ab",
        &format!(
            r"
        entity Counter {{
          x: int = 0;
          action inc() = {{ x' = x + 1; }}
        }}
        system Counting(counters: Store<Counter>[1]) {{
          command tick() when {guard} = {{
            choose c: Counter where true {{ c.inc(); }}
          }}
        }}
        theorem obligation for Counting {invariant} {{
          {assumption}
          show always all c: Counter | {property};
        }}
    "
        ),
    );
    let theorem = &ir.theorems[0];
    let vctx = VerifyContext::from_ir(&ir);
    let defs = defenv::DefEnv::from_ir(&ir);
    let (scope, systems, store_ranges) = theorem_scope(&ir, theorem, &defs).unwrap();
    let (entities, systems) = select_verify_relevant(&ir, &scope, &systems);
    let shows = theorem_show_exprs(theorem);
    let config = VerifyConfig {
        no_ic3: true,
        induction_timeout_ms: 2_000,
        bmc_timeout_ms: 2_000,
        ..VerifyConfig::default()
    };
    run_theorem_induction(TheoremInductionCtx {
        ir: &ir,
        theorem,
        vctx: &vctx,
        defs: &defs,
        config: &config,
        deadline: Some(Instant::now() + std::time::Duration::from_secs(3)),
        scope: &scope,
        store_ranges: &store_ranges,
        relevant_entities: &entities,
        relevant_systems: &systems,
        show_exprs: &shows,
        lemma_bools: &[],
    })
}

fn assert_hint(result: Option<VerificationResult>, expected: &str) {
    assert!(
        matches!(&result, Some(VerificationResult::Unprovable { hint, .. }) if hint == expected),
        "expected the specific failed obligation {expected:?}, got {result:?}"
    );
}

#[test]
fn induction_obligations_all_pass() {
    assert!(induction_result("c.x >= 0", Some("c.x >= 0"), false).is_none());
}

#[test]
fn induction_obligations_invariant_base_fails() {
    assert_hint(induction_result("c.x >= 0", Some("c.x > 0"), false),
        "invariant does not hold at initial state — check that invariants are valid for the empty/initial configuration");
}

#[test]
fn induction_obligations_invariant_step_fails() {
    assert_hint(
        induction_result("c.x >= 0", Some("c.x <= 0"), false),
        "invariant is not preserved by transitions — the invariant itself is not inductive",
    );
}

#[test]
fn induction_obligations_property_base_fails() {
    assert_hint(
        induction_result("c.x > 0", None, false),
        crate::messages::THEOREM_BASE_FAILED,
    );
}

#[test]
fn induction_obligations_property_step_fails() {
    assert_hint(
        induction_result("c.x <= 0", None, false),
        "inductive step found a counterexample to induction; reachability is not confirmed",
    );
}

#[test]
fn induction_obligations_no_stutter_vacuity_fails() {
    assert_hint(
        induction_result("c.x >= 0", Some("c.x >= 0"), true),
        crate::messages::THEOREM_VACUOUS_UNDER_NO_STUTTER,
    );
}

#[test]
fn flat_state_is_a_real_scope_but_an_unknown_system_is_not() {
    let ir = super::super::tests::lower_source_file(
        "flat.ab",
        r"
        system Counter { value: int = 0; command up() = { value' = 1; } }
        theorem bound for Counter { show always value <= 1; }
    ",
    );
    let defs = defenv::DefEnv::from_ir(&ir);
    let mut theorem = ir.theorems[0].clone();
    let (slots, names, _) = theorem_scope(&ir, &theorem, &defs).unwrap();
    assert!(slots.is_empty());
    assert_eq!(names, ["Counter"]);
    theorem.systems = vec!["Missing".to_owned()];
    assert!(theorem_scope(&ir, &theorem, &defs).is_err());
    theorem.systems.clear();
    assert!(theorem_scope(&ir, &theorem, &defs).is_err());
}

#[test]
fn theorem_uses_shared_declared_slots_with_their_lower_bound() {
    let ir = super::super::tests::lower_source_file(
        "shared.ab",
        r"
        entity Cell { n: int = 1; }
        system Reader(cells: Store<Cell>) {}
        system Writer(cells: Store<Cell>) {}
        theorem bound for Reader, Writer {
          assume {
            store cells: Cell[1..3];
            let r = Reader {cells: cells};
            let w = Writer {cells: cells};
          }
          show always all c: Cell | c.n == 1;
        }
    ",
    );
    let defs = defenv::DefEnv::from_ir(&ir);
    let vctx = VerifyContext::from_ir(&ir);
    let theorem = &ir.theorems[0];
    let (slots, _, ranges) = theorem_scope(&ir, theorem, &defs).unwrap();
    assert_eq!(slots["Cell"], 3);
    assert_eq!(ranges.len(), 1);
    assert_eq!(ranges["cells"].min_active, 1);
    let spec =
        super::super::transition::TransitionSystemSpec::for_theorem(&ir, &vctx, theorem, &defs)
            .unwrap();
    assert_eq!(spec.slots_per_entity()["Cell"], 3);
    assert_eq!(spec.store_ranges()["cells"].min_active, 1);
    assert_eq!(theorem_store_decls(&ir, theorem, &defs).len(), 1);
}

#[test]
fn transition_support_uses_known_predicates_but_refuses_missing_ones() {
    let ir = super::super::tests::lower_source_file(
        "guard.ab",
        r"
        pred positive(n: int) = n > 0;
        system Count { n: int = 0; command step(x: int) when positive(x) = { n' = n + x; } }
        theorem safe for Count { show always n >= 0; }
        verify checked_count { assume { let c = Count {}; } assert always n >= 0; }
    ",
    );
    let vctx = VerifyContext::from_ir(&ir);
    let theorem = &ir.theorems[0];
    let shows = theorem_show_exprs(theorem);
    let check = |defs: &defenv::DefEnv| {
        validate_theorem_supported_forms(theorem, &shows, defs, &ir.entities, &ir.systems)
    };
    let mut missing = ir.clone();
    missing.functions.clear();
    assert!(
        matches!(check(&defenv::DefEnv::from_ir(&missing)), Some(VerificationResult::Unprovable{hint,..}) if hint.contains("unresolved function call"))
    );
    assert!(check(&vctx.defs).is_none());
    let config = VerifyConfig::default();
    assert!(matches!(
        super::super::try_induction_on_verify(&ir, &vctx, &vctx.defs, &ir.verifies[0], &config),
        Some(VerificationResult::Proved { .. })
    ));
}

#[test]
fn theorem_must_discharge_helper_definedness_before_using_a_guard() {
    let ir = super::super::tests::lower_source_file(
        "guard.ab",
        r"
        pred positive(x: int) = 1 % x == 0;
        system Count { n: int = 0; command step(x: int) when positive(x) = { n' = n + 1; } }
        theorem safe for Count { show always n >= 0; }
    ",
    );
    let vctx = VerifyContext::from_ir(&ir);
    let config = VerifyConfig {
        no_ic3: true,
        unbounded_only: true,
        ..VerifyConfig::default()
    };
    let result = check_theorem_block(&ir, &vctx, &vctx.defs, &ir.theorems[0], &config, None);
    assert!(
        matches!(&result, VerificationResult::Unprovable { hint, .. } if hint.contains("division/modulo by zero")),
        "{result:?}"
    );
}

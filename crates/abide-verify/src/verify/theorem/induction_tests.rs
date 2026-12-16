//! Exercise staged induction directly so preflight/BMC/IC3 cannot mask a skipped obligation.
use super::*;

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

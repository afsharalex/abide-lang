use super::scene_parity::assert_backends;
use super::*;

fn population_scene(bounds: &str, occurrences: &str, assertion: &str) -> String {
    format!(
        r"
module Population;
entity Item {{ identity id; present: bool = true; }}
system Items(items: Store<Item>) {{ command add() = {{ create Item {{}} }} }}
scene population {{
  given {{ store items: Item[{bounds}]; let sys = Items {{ items: items }}; }}
  when {{ sys.add(){{{occurrences}}}; }}
  then {{ assert {assertion}; }}
}}
"
    )
}

#[test]
fn scene_population_admits_existing_members_without_creation() {
    assert_backends(
        &population_scene("1", "no", "exists i: Item | i.present == true"),
        true,
    );
    assert_backends(
        &population_scene("0..1", "no", "exists i: Item | i.present == true"),
        true,
    );
    assert_backends(
        &population_scene("0..1", "no", "not (exists i: Item | i.present == true)"),
        true,
    );
    assert_backends(
        &population_scene("0", "no", "exists i: Item | i.present == true"),
        false,
    );
}

#[test]
fn scene_population_creation_requires_remaining_capacity() {
    assert_backends(&population_scene("1", "one", "true"), false);
    assert_backends(
        &population_scene("0..1", "one", "exists i: Item | i.present == true"),
        true,
    );
}

#[test]
fn scene_population_anonymous_members_obey_initial_defaults() {
    assert_backends(
        &population_scene("1", "no", "exists i: Item | i.present == false"),
        false,
    );
}

fn check_smt(source: &str) -> VerificationResult {
    let ir = lower_source_file("scene_population.ab", source);
    let vctx = VerifyContext::from_ir(&ir);
    let defs = defenv::DefEnv::from_ir(&ir);
    scene::check_scene_block(
        &ir,
        &vctx,
        &defs,
        &ir.scenes[0],
        &short_solver_regression_config(),
        None,
    )
}

#[test]
fn scene_population_witness_uses_declared_capacity_without_padding() {
    let source = population_scene("1", "no", "item.present == true").replace(
        "let sys =",
        "let item = one Item in items where item.present == true; let sys =",
    );
    let result = check_smt(&source);
    assert!(
        matches!(result, VerificationResult::ScenePass { .. }),
        "{result:?}"
    );
    let witness = result.operational_witness().expect("scene witness");
    for state in witness.behavior().states() {
        assert_eq!(
            state.entity_slots().len(),
            1,
            "explicit store must not gain scratch identities"
        );
    }
}

fn stateful_scene(bound: &str, given_value: bool) -> String {
    format!(
        r"
module Population;
entity Item {{ identity id; present: bool = true; action keep() = {{ present' = present; }} }}
system Items(items: Store<Item>) {{ command keep() = {{ choose i: Item where true {{ i.keep(); }} }} }}
scene existing {{
  given {{ store items: Item[{bound}]; let sys = Items {{ items: items }};
    let item = one Item in items where item.present == {given_value}; }}
  when {{ sys.keep(){{no}}; }}
  then {{ assert item.present == {given_value}; }}
}}
"
    )
}

#[test]
fn scene_population_stateful_given_overrides_leave_anonymous_defaults_intact() {
    assert_backends(&stateful_scene("2", false), true);
    // Both initial values default to true: `one` cannot uniquely select one.
    assert_backends(&stateful_scene("2", true), false);
}

#[test]
fn scene_population_initial_predicates_and_unconstrained_fields_use_smt() {
    for (declaration, expected) in [
        ("present: bool where $ == true", false),
        ("present: bool", true),
    ] {
        let source = population_scene("1", "no", "exists i: Item | i.present == false")
            .replace("present: bool = true", declaration);
        let ir = lower_source_file("initial_predicate.ab", &source);
        assert!(relational::try_check_scene_block_relational(&ir, &ir.scenes[0]).is_none());
        let results = verify_all(&ir, &short_solver_regression_config());
        match &results[..] {
            [VerificationResult::ScenePass { .. }] if expected => {}
            [VerificationResult::SceneFail { reason, .. }] if !expected => assert_eq!(
                reason,
                "scenario is unsatisfiable — no execution matches given+when+then"
            ),
            _ => panic!("unexpected initialization verdict: {results:?}"),
        }
    }
}

#[test]
fn scene_population_activated_members_use_defaults_and_allow_explicit_overrides() {
    for (constraint, expected) in [("", false), ("assume item.present == false;", true)] {
        let source = population_scene("1", "no", "item.present == false").replace(
            "let sys =",
            &format!("activate {{item}} in items; {constraint} let sys ="),
        );
        let result = check_smt(&source);
        if expected {
            assert!(
                matches!(result, VerificationResult::ScenePass { .. }),
                "{result:?}"
            );
        } else {
            assert!(
                matches!(&result, VerificationResult::SceneFail { reason, .. }
                if reason == "scenario is unsatisfiable — no execution matches given+when+then"),
                "{result:?}"
            );
        }
    }
}

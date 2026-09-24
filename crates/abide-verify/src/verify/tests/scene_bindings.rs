use super::scene_parity::assert_backends;
use super::*;

fn single_slot_scene() -> &'static str {
    r"
module Bindings
entity Item {
  identity id
  ready: bool = true
  action finish() { ready' = false }
}

system Items(items: Store<Item>) {
  command finish() { choose i: Item where true { i.finish() } }
}
scene aliases {
  given {
    store items: Item[1]
    let sys = Items { items: items }
    let a = one Item in items where a.ready == true
    let b = one Item in items where b.ready == true
  }
  when { sys.finish() }
  then { assert a.ready == false assert b.ready == false }
}
"
}

fn check_smt(source: &str) -> VerificationResult {
    let ir = lower_source_file("scene_bindings.ab", source);
    scene::check_scene_block(
        &ir,
        &VerifyContext::from_ir(&ir),
        &defenv::DefEnv::from_ir(&ir),
        &ir.scenes[0],
        &short_solver_regression_config(),
        None,
    )
}

fn activated_single_slot_scene() -> String {
    single_slot_scene()
        .replace("let sys =", "activate {original} in items let sys =")
        .replace(
            "then {",
            "then { assert a.id == original.id assert original.ready == false",
        )
}

#[test]
fn scene_single_slot_lookup_shares_an_explicitly_activated_member() {
    let result = check_smt(&activated_single_slot_scene());
    assert!(
        matches!(result, VerificationResult::ScenePass { .. }),
        "{result:?}"
    );
}

fn activated_reference_scene() -> String {
    activated_single_slot_scene()
        .replace(
            "store items: Item[1]",
            "store other: Item[1] activate {outsider} in other store items: Item[1]",
        )
        .replace(
            "where a.ready == true",
            "where a.id == original.id and a.id != outsider.id",
        )
}

#[test]
fn scene_single_slot_lookup_predicate_can_reference_the_activation_name() {
    let result = check_smt(&activated_reference_scene());
    assert!(
        matches!(result, VerificationResult::ScenePass { .. }),
        "{result:?}"
    );
}

#[test]
fn scene_activation_lookup_references_survive_renaming_and_store_order() {
    let reordered = activated_reference_scene().replace(
        "store other: Item[1] activate {outsider} in other store items: Item[1]",
        "store items: Item[1] store other: Item[1] activate {outsider} in other",
    );
    for source in [
        reordered,
        activated_reference_scene()
            .replace("original", "selected")
            .replace("outsider", "unrelated"),
        activated_reference_scene().replace(
            "where b.ready == true",
            "where b.id == a.id and b.id != outsider.id",
        ),
    ] {
        let result = check_smt(&source);
        assert!(
            matches!(result, VerificationResult::ScenePass { .. }),
            "{result:?}"
        );
    }
}

#[test]
fn scene_activation_lookups_preserve_joint_constraints_and_distinct_identities() {
    for source in [
        activated_reference_scene().replace("a.id != outsider.id", "a.id == outsider.id"),
        activated_single_slot_scene()
            .replace("let sys =", "assume original.ready == false let sys ="),
        activated_single_slot_scene().replace("sys.finish()", "sys.finish(){no}"),
    ] {
        let result = check_smt(&source);
        assert!(
            matches!(&result, VerificationResult::SceneFail { reason, .. }
            if reason == crate::messages::SCENE_UNSATISFIABLE),
            "{result:?}"
        );
    }
}

#[test]
fn scene_activation_lookup_default_route_preserves_capacity() {
    let source = activated_reference_scene().replace("items: Item[1]", "items: Item[0..1]");
    let ir = lower_source_file("activation_lookup_route.ab", &source);
    let results = verify_all(&ir, &short_solver_regression_config());
    assert!(
        matches!(&results[..], [VerificationResult::ScenePass { .. }]),
        "{results:?}"
    );
    let witness = results[0].operational_witness().expect("SMT scene witness");
    for state in witness.behavior().states() {
        assert_eq!(state.entity_slots().len(), 2, "one slot per declared store");
    }
}

#[test]
fn scene_single_slot_bindings_share_the_unique_member_through_updates() {
    assert_backends(single_slot_scene(), true);
}

#[test]
fn scene_single_slot_bindings_preserve_each_initial_predicate() {
    assert_backends(
        &single_slot_scene().replace("where b.ready == true", "where b.ready == false"),
        false,
    );
    assert_backends(
        &single_slot_scene().replace("where b.ready == true", "where b.ready != false"),
        true,
    );
    let separate_fields = single_slot_scene()
        .replace(
            "ready: bool = true",
            "ready: bool = true checked: bool = false",
        )
        .replace("where b.ready == true", "where b.checked == true")
        .replace(
            "assert b.ready == false",
            "assert b.ready == false assert a.checked == true",
        );
    assert_backends(&separate_fields, true);
    assert_backends(
        &separate_fields.replace("assert a.checked == true", "assert a.checked == false"),
        false,
    );
}

#[test]
fn scene_single_slot_bindings_allow_optional_population_and_unfiltered_lookups() {
    assert_backends(&single_slot_scene().replace("Item[1]", "Item[0..1]"), true);
    let unfiltered = single_slot_scene()
        .replace("where a.ready == true", "")
        .replace("where b.ready == true", "");
    assert_backends(&unfiltered, true);
    assert_backends(
        &single_slot_scene().replace("assert b.ready == false", "assert b.ready == true"),
        false,
    );
}

#[test]
fn scene_single_slot_bindings_are_independent_of_names_and_declaration_order() {
    let reversed = single_slot_scene().replace(
        "let a = one Item in items where a.ready == true\n    let b = one Item in items where b.ready == true",
        "let second = one Item in items where second.ready == true\n    let first = one Item in items where first.ready == true",
    ).replace("assert a.ready", "assert first.ready").replace("assert b.ready", "assert second.ready");
    assert_backends(&reversed, true);
}

#[test]
fn scene_single_slot_bindings_have_equal_intrinsic_identity() {
    for (comparison, expected_pass) in [("==", true), ("!=", false)] {
        let source = single_slot_scene()
            .replace("then {", &format!("then {{ assert a.id {comparison} b.id"));
        let result = check_smt(&source);
        if expected_pass {
            assert!(
                matches!(result, VerificationResult::ScenePass { .. }),
                "{result:?}"
            );
            let witness = result.operational_witness().expect("scene witness");
            for state in witness.behavior().states() {
                assert_eq!(
                    state.entity_slots().len(),
                    1,
                    "names must not grow capacity"
                );
            }
        } else {
            assert!(
                matches!(&result, VerificationResult::SceneFail { reason, .. }
                if reason == crate::messages::SCENE_UNSATISFIABLE),
                "{result:?}"
            );
        }
    }
}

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
        let ir = lower_source_file("binding_identity.ab", &source);
        let result = scene::check_scene_block(
            &ir,
            &VerifyContext::from_ir(&ir),
            &defenv::DefEnv::from_ir(&ir),
            &ir.scenes[0],
            &short_solver_regression_config(),
            None,
        );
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

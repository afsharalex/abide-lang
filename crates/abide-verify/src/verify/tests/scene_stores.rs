use super::scene_parity::assert_backends;

fn two_stores(assertion: &str) -> String {
    format!(
        r"
module Stores
entity Item {{ identity id present: bool = true }}
system Items(left: Store<Item>, right: Store<Item>) {{
  command add() {{ create Item in left {{}} }}
}}
scene isolated {{
  given {{ store left: Item[1] store right: Item[0]
    let sys = Items {{ left: left, right: right }} }}
  when {{ sys.add(){{no}} }}
  then {{ assert {assertion} }}
}}
"
    )
}

#[test]
fn scene_store_quantifiers_do_not_read_members_of_another_store() {
    assert_backends(
        &two_stores("exists i: Item in right | i.present == true"),
        false,
    );
    assert_backends(
        &two_stores("all i: Item in right | i.present == false"),
        true,
    );
    assert_backends(
        &two_stores("exists i: Item in left | i.present == true"),
        true,
    );
}

#[test]
fn scene_store_cardinality_quantifiers_count_only_the_named_store() {
    for (quantifier, store, expected) in [
        ("one", "right", true),
        ("one", "left", false),
        ("lone", "right", true),
        ("lone", "left", false),
    ] {
        let source = two_stores(&format!(
            "{quantifier} i: Item in {store} | i.present == true"
        ))
        .replace("left: Item[1]", "left: Item[2]")
        .replace("right: Item[0]", "right: Item[1]");
        assert_backends(&source, expected);
    }
    assert_backends(
        &two_stores("one i: Item in right | i.present == true"),
        false,
    );
    assert_backends(
        &two_stores("lone i: Item in right | i.present == true"),
        true,
    );
}

#[test]
fn scene_store_membership_survives_renaming_order_and_optional_population() {
    let source = two_stores("not (exists i: Item in right | i.present == true) and (exists i: Item in left | i.present == true)");
    assert_backends(&source, true);
    assert_backends(
        &source.replace("left", "archive").replace("right", "inbox"),
        true,
    );
    assert_backends(
        &source.replace(
            "store left: Item[1] store right: Item[0]",
            "store right: Item[0] store left: Item[1]",
        ),
        true,
    );
    assert_backends(&source.replace("right: Item[0]", "right: Item[0..1]"), true);
}

fn ambiguous_activation_scene() -> String {
    two_stores("true")
        .replace("left: Item[1]", "left: Item[0]")
        .replace("right: Item[0]", "right: Item[0..1]")
        .replace("sys.add(){no}", "sys.add(){one}")
}

fn unsupported_activation_scene() -> String {
    ambiguous_activation_scene().replace(
        "command add() { create Item in left {} }",
        "command make() { create Item in left {} } command add() { Items::make() }",
    )
}

fn check_activation_routing(source: &str, backend: &str) -> super::VerificationResult {
    use super::*;
    let ir = lower_source_file("activation_routing.ab", source);
    match backend {
        "SMT" => scene::check_scene_block(
            &ir,
            &VerifyContext::from_ir(&ir),
            &defenv::DefEnv::from_ir(&ir),
            &ir.scenes[0],
            &short_solver_regression_config(),
            None,
        ),
        "relational" => relational::try_check_scene_block_relational(&ir, &ir.scenes[0])
            .expect("routing guard must run before native support detection"),
        "default" => verify_all(&ir, &short_solver_regression_config()).remove(0),
        _ => panic!("unknown test backend"),
    }
}

fn assert_activation_routing_rejected(source: &str, backend: &str) {
    let result = check_activation_routing(source, backend);
    assert!(matches!(&result, super::VerificationResult::SceneUnknown { reason, .. }
        if reason.contains("unsupported scene activation routing") && reason.contains("Item")),
        "{backend} must report unsupported routing instead of borrowing another store's capacity: {result:?}");
}

#[test]
fn scene_create_routing_default_does_not_borrow_another_store() {
    assert_activation_routing_rejected(&unsupported_activation_scene(), "default");
}

#[test]
fn scene_create_routing_smt_does_not_borrow_another_store() {
    assert_activation_routing_rejected(&unsupported_activation_scene(), "SMT");
}

#[test]
fn scene_create_routing_relational_does_not_borrow_another_store() {
    assert_activation_routing_rejected(&unsupported_activation_scene(), "relational");
}

#[test]
fn scene_create_routing_rejection_survives_names_order_and_wiring_changes() {
    let source = unsupported_activation_scene();
    for source in [
        source.replace("left", "archive").replace("right", "inbox"),
        source.replace(
            "store left: Item[0] store right: Item[0..1]",
            "store right: Item[0..1] store left: Item[0]",
        ),
        source.replace("create Item in left", "create Item in right"),
        source.replace("left: left, right: right", "left: right, right: left"),
        source.replace("sys.add(){one}", "sys.add(){lone}"),
        source.replace(
            "command add() { Items::make() }",
            "command forward() { Items::make() } command add() { Items::forward() }",
        ),
    ] {
        for backend in ["default", "SMT", "relational"] {
            assert_activation_routing_rejected(&source, backend);
        }
    }
}

#[test]
fn scene_create_routing_keeps_single_store_capacity_checks() {
    let source = ambiguous_activation_scene()
        .replace("left: Store<Item>, right: Store<Item>", "left: Store<Item>")
        .replace(
            "store left: Item[0] store right: Item[0..1]",
            "store left: Item[0..1]",
        )
        .replace("left: left, right: right", "left: left");
    assert_backends(&source, true);
    assert_backends(&source.replace("Item[0..1]", "Item[1]"), false);
}

#[test]
fn scene_create_routing_keeps_zero_occurrences_and_unused_commands() {
    for zero in ["no", "0"] {
        assert_backends(
            &ambiguous_activation_scene().replace("{one}", &format!("{{{zero}}}")),
            true,
        );
    }
    let source = ambiguous_activation_scene()
        .replace("command add()", "command idle() {} command add()")
        .replace("sys.add(){one}", "sys.idle()");
    for backend in ["default", "SMT"] {
        let result = check_activation_routing(&source, backend);
        assert!(
            matches!(result, super::VerificationResult::ScenePass { .. }),
            "{backend}: {result:?}"
        );
    }
}

#[test]
fn scene_create_routing_does_not_reject_multiple_stores_of_an_uncreated_entity() {
    let source = ambiguous_activation_scene()
        .replace(
            "entity Item",
            "entity Tag { marked: bool = true } entity Item",
        )
        .replace("left: Store<Item>, right: Store<Item>", "left: Store<Item>")
        .replace(
            "store left: Item[0] store right: Item[0..1]",
            "store left: Item[0..1] store tags_a: Tag[1] store tags_b: Tag[1]",
        )
        .replace("left: left, right: right", "left: left");
    for backend in ["default", "SMT"] {
        let result = check_activation_routing(&source, backend);
        assert!(
            matches!(result, super::VerificationResult::ScenePass { .. }),
            "{backend}: {result:?}"
        );
    }
}

fn direct_create_scene() -> &'static str {
    r"
module Routing
entity Item { identity id present: bool = true }
system Items(target: Store<Item>) { command add() { create Item in target {} } }
scene selected {
  given { store left: Item[0] store right: Item[0..1]
    let empty = Items { target: left }
    let available = Items { target: right } }
  when { available.add() }
  then { assert not (exists i: Item in left | true)
         assert one i: Item in right | i.present == true }
}
"
}

#[test]
fn scene_direct_create_uses_the_selected_instance_store() {
    for backend in ["default", "SMT"] {
        let result = check_activation_routing(direct_create_scene(), backend);
        assert!(
            matches!(result, super::VerificationResult::ScenePass { .. }),
            "{backend}: {result:?}"
        );
    }
}

fn assert_direct_create(source: &str, pass: bool) {
    for backend in ["default", "SMT"] {
        let result = check_activation_routing(source, backend);
        if pass {
            assert!(
                matches!(result, super::VerificationResult::ScenePass { .. }),
                "{backend}: {result:?}"
            );
            let witness = result
                .operational_witness()
                .expect("SMT activation witness");
            let capacity = witness.behavior().states()[0].entity_slots().len();
            for state in witness.behavior().states() {
                assert_eq!(
                    state.entity_slots().len(),
                    capacity,
                    "activation cannot grow the pool"
                );
            }
        } else {
            assert!(
                matches!(&result, super::VerificationResult::SceneFail { reason, .. }
                if reason == crate::messages::SCENE_UNSATISFIABLE),
                "{backend}: {result:?}"
            );
        }
    }
}

#[test]
fn scene_direct_create_cannot_borrow_capacity_from_another_store() {
    for source in [
        direct_create_scene().replace("available.add()", "empty.add()"),
        direct_create_scene()
            .replace("left: Item[0]", "left: Item[0..1]")
            .replace("right: Item[0..1]", "right: Item[1]"),
        direct_create_scene().replace(
            "let available = Items { target: right }",
            "let available = Items { target: left }",
        ),
        direct_create_scene().replace("i.present == true", "i.present == false"),
    ] {
        assert_direct_create(&source, false);
    }
}

#[test]
fn scene_direct_create_preserves_store_offsets_names_and_wiring() {
    let offset = direct_create_scene()
        .replace("left: Item[0]", "left: Item[1]")
        .replace(
            "assert not (exists i: Item in left | true)",
            "assert one i: Item in left | i.present == true",
        );
    for source in [
        direct_create_scene()
            .replace("target", "destination")
            .replace("right", "inbox")
            .replace("left", "archive"),
        direct_create_scene().replace(
            "store left: Item[0] store right: Item[0..1]",
            "store right: Item[0..1] store left: Item[0]",
        ),
        offset,
        direct_create_scene().replace("left: Item[0]", "left: Item[0..1]"),
    ] {
        assert_direct_create(&source, true);
    }
}

#[test]
fn scene_direct_create_routes_two_instances_of_the_same_system() {
    let source = direct_create_scene()
        .replace("left: Item[0]", "left: Item[0..1]")
        .replace(
            "when { available.add() }",
            "when { available.add() empty.add() }",
        )
        .replace(
            "assert not (exists i: Item in left | true)",
            "assert one i: Item in left | i.present == true",
        );
    assert_direct_create(&source, true);
    assert_direct_create(&source.replace("empty.add()", "available.add()"), false);
}

#[test]
fn scene_direct_create_native_backend_declines_to_smt() {
    use super::*;
    let ir = lower_source_file("native_routing.ab", direct_create_scene());
    assert!(relational::try_check_scene_block_relational(&ir, &ir.scenes[0]).is_none());
}

#[test]
fn scene_direct_create_result_binding_stays_explicitly_unsupported() {
    let source = direct_create_scene()
        .replace("available.add()", "let made = available.add()")
        .replace("then {", "then { assert made.present == true");
    for backend in ["default", "SMT", "relational"] {
        assert_activation_routing_rejected(&source, backend);
    }
}

#[test]
fn scene_direct_create_store_dependent_guard_stays_unsupported() {
    let source = direct_create_scene()
        .replace(
            "command add() {",
            "command add() requires (not (exists i: Item in target | true)) {",
        )
        .replace("left: Item[0]", "left: Item[1]")
        .replace(
            "assert not (exists i: Item in left | true)",
            "assert one i: Item in left | i.present == true",
        );
    for backend in ["default", "SMT", "relational"] {
        assert_activation_routing_rejected(&source, backend);
    }
}

#[test]
fn scene_direct_create_supports_parameter_guards_and_initializers() {
    let source = direct_create_scene()
        .replace(
            "command add() { create Item in target {} }",
            "command add(value: int) requires value > 0 { create Item in target { present = (value > 0) } }",
        )
        .replace("available.add()", "available.add(1)");
    assert_direct_create(&source, true);
    assert_direct_create(
        &source.replace("available.add(1)", "available.add(0)"),
        false,
    );
}

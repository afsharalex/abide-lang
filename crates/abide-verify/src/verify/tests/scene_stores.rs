use super::scene_parity::assert_backends;

fn two_stores(assertion: &str) -> String {
    format!(
        r"
module Stores;
entity Item {{ identity id; present: bool = true; }}
system Items(left: Store<Item>, right: Store<Item>) {{
  command add() = {{ create Item in left {{}} }}
}}
scene isolated {{
  given {{ store left: Item[1]; store right: Item[0];
    let sys = Items {{ left: left, right: right }}; }}
  when {{ sys.add(){{no}}; }}
  then {{ assert {assertion}; }}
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
            "store left: Item[1]; store right: Item[0]",
            "store right: Item[0]; store left: Item[1]",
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
        "command add() = { create Item in left {} }",
        "command noop() = {} command make() = { create Item in left {} Items::noop(); } command add() = { Items::make(); }",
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
    assert!(matches!(&result, super::VerificationResult::VerificationError { reason, .. }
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
            "store left: Item[0]; store right: Item[0..1]",
            "store right: Item[0..1]; store left: Item[0]",
        ),
        source.replace("create Item in left", "create Item in right"),
        source.replace("left: left, right: right", "left: right, right: left"),
        source.replace("sys.add(){one}", "sys.add(){lone}"),
        source.replace(
            "command add() = { Items::make(); }",
            "command forward() = { Items::make(); } command add() = { Items::forward(); }",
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
            "store left: Item[0]; store right: Item[0..1]",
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
        .replace("command add()", "command idle() = {} command add()")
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
            "entity Tag { marked: bool = true; } entity Item",
        )
        .replace("left: Store<Item>, right: Store<Item>", "left: Store<Item>")
        .replace(
            "store left: Item[0]; store right: Item[0..1]",
            "store left: Item[0..1]; store tags_a: Tag[1]; store tags_b: Tag[1]",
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
module Routing;
entity Item { identity id; present: bool = true; }
system Items(target: Store<Item>) { command add() = { create Item in target {} } }
scene selected {
  given { store left: Item[0]; store right: Item[0..1];
    let empty = Items { target: left };
    let available = Items { target: right }; }
  when { available.add(); }
  then { assert not (exists i: Item in left | true);
         assert one i: Item in right | i.present == true; }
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
            "store left: Item[0]; store right: Item[0..1]",
            "store right: Item[0..1]; store left: Item[0]",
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
            "when { available.add(); }",
            "when { available.add(); empty.add(); }",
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
fn scene_direct_create_optional_result_binding_stays_explicitly_unsupported() {
    let source = direct_create_scene()
        .replace("available.add()", "let made = available.add() {lone}")
        .replace("then {", "then { assert made.present == true;");
    for backend in ["default", "SMT", "relational"] {
        assert_activation_routing_rejected(&source, backend);
    }
}

#[test]
fn scene_direct_create_helper_guard_stays_unsupported() {
    let source = store_guard_scene()
        .replace(
            "entity Item",
            r"pred allowed(flag: bool) = flag;
entity Item",
        )
        .replace("in target | true", "in target | allowed(i.present)");
    for backend in ["default", "SMT", "relational"] {
        assert_activation_routing_rejected(&source, backend);
    }
}

#[test]
fn scene_direct_create_supports_parameter_guards_and_initializers() {
    let source = direct_create_scene()
        .replace(
            "command add() = { create Item in target {} }",
            "command add(value: int) when value > 0 = { create Item in target { present = (value > 0); } }",
        )
        .replace("available.add()", "available.add(1)");
    assert_direct_create(&source, true);
    assert_direct_create(
        &source.replace("available.add(1)", "available.add(0)"),
        false,
    );
}

fn store_guard_scene() -> String {
    direct_create_scene()
        .replace(
            "command add() = {",
            "command add() when (not (exists i: Item in target | true)) = {",
        )
        .replace("left: Item[0]", "left: Item[1]")
        .replace(
            "assert not (exists i: Item in left | true)",
            "assert one i: Item in left | i.present == true",
        )
}

#[test]
fn scene_direct_create_guard_queries_only_the_called_instances_store() {
    assert_direct_create(&store_guard_scene(), true);
}

#[test]
fn scene_direct_create_initializer_queries_the_called_instances_store() {
    let source = store_guard_scene()
        .replace("when (not (exists i: Item in target | true))", "")
        .replace(
            "create Item in target {}",
            "create Item in target { present = (not (exists i: Item in target | true)); }",
        );
    assert_direct_create(&source, true);
}

#[test]
fn scene_command_store_queries_preserve_names_offsets_and_instance_wiring() {
    for source in [
        store_guard_scene()
            .replace("target", "destination")
            .replace("right", "inbox")
            .replace("left", "archive"),
        store_guard_scene().replace(
            "store left: Item[1]; store right: Item[0..1]",
            "store right: Item[0..1]; store left: Item[1]",
        ),
        store_guard_scene()
            .replace("available.add()", "empty.add()")
            .replace("target: left", "target: right"),
    ] {
        assert_direct_create(&source, true);
    }
    // Target has spare capacity, but its existing active member makes the guard false.
    let source = store_guard_scene()
        .replace("right: Item[0..1]", "right: Item[1..2]")
        .replace(
            "assert one i: Item in right | i.present == true",
            "assert true",
        );
    assert_direct_create(&source, false);
}

#[test]
fn scene_command_queries_observe_each_events_pre_state() {
    let guarded = store_guard_scene()
        .replace("right: Item[0..1]", "right: Item[0..2]")
        .replace("available.add()", "available.add(); available.add()")
        .replace(
            "assert one i: Item in right | i.present == true",
            "assert true",
        );
    assert_direct_create(&guarded, false);
    let initialized = guarded.replace("when (not (exists i: Item in target | true))", "")
        .replace("create Item in target {}", "create Item in target { present = (not (exists i: Item in target | true)); }")
        .replace("assert true", "assert one i: Item in right | i.present == true; assert one j: Item in right | j.present == false");
    assert_direct_create(&initialized, true);
}

#[test]
fn scene_command_queries_resolve_other_store_parameters_and_bound_fields() {
    let source = store_guard_scene()
        .replace(
            "Items(target: Store<Item>)",
            "Items(target: Store<Item>, source: Store<Item>)",
        )
        .replace("target: left", "target: left, source: right")
        .replace("target: right }", "target: right, source: left }");
    for query in [
        "exists i: Item in source | i.present == true",
        "one i: Item in source | i.present == true",
        "lone i: Item in source | i.present == true",
        "all i: Item in target | i.present == false",
        "all i: Item in source | (not (exists j: Item in target | j.present == i.present))",
    ] {
        let variant = source.replace("not (exists i: Item in target | true)", query);
        assert_direct_create(&variant, true);
    }
    assert_direct_create(
        &source.replace(
            "not (exists i: Item in target | true)",
            "exists i: Item in source | i.present == false",
        ),
        false,
    );
}

#[test]
fn scene_command_store_queries_accept_scalar_parameters() {
    let source = store_guard_scene()
        .replace("command add()", "command add(value: int)")
        .replace(
            "not (exists i: Item in target | true)",
            "(all i: Item in target | i.present == false) and value > 0",
        )
        .replace("available.add()", "available.add(1)");
    assert_direct_create(&source, true);
    assert_direct_create(
        &source.replace("available.add(1)", "available.add(0)"),
        false,
    );
    let scoped = source
        .replace("right: Item[0..1]", "right: Item[1..2]")
        .replace(
            "(all i: Item in target | i.present == false) and value > 0",
            "all i: Item in target | i.present == (value > 0)",
        )
        .replace(
            "assert one i: Item in right | i.present == true",
            "assert all i: Item in right | i.present == true",
        );
    assert_direct_create(&scoped, true);
    assert_direct_create(
        &scoped.replace("available.add(1)", "available.add(0)"),
        false,
    );
}

#[test]
fn scene_command_store_queries_work_in_same_step_groups() {
    let source = r"
module Grouped;
entity Item { present: bool = true; }
entity Flag { present: bool = true; }
system Items(target: Store<Item>) {
 command add() when (not (exists i: Item in target | true)) = { create Item in target {} }

}
system Flags(target: Store<Flag>) {
 command add() = { create Flag in target { present = (not (exists f: Flag in target | true)); } }
}
scene grouped {
 given { store left: Item[1]; store right: Item[0..1];
   store old: Flag[1]; store fresh: Flag[0..1];
   let items = Items { target: right }; let flags = Flags { target: fresh }; }
 when { let a = items.add(); let b = flags.add(); assume a & b; }
 then { assert one i: Item in right | i.present == true;
        assert one f: Flag in fresh | f.present == true; }
}
";
    assert_direct_create(source, true);
    assert_direct_create(
        &source.replace("f.present == true", "f.present == false"),
        false,
    );
    let delegated = source
        .replace("create Item in target {} }", "create Item in target {} } command forward() = { Items::add(); }")
        .replace("create Flag in target { present = (not (exists f: Flag in target | true)); } }", "create Flag in target { present = (not (exists f: Flag in target | true)); } } command forward() = { Flags::add(); }")
        .replace("items.add()", "items.forward()").replace("flags.add()", "flags.forward()");
    assert_direct_create(&delegated, true);
    assert_direct_create(
        &delegated.replace("f.present == true", "f.present == false"),
        false,
    );
}

fn nested_create_scene() -> String {
    direct_create_scene().replace(
        "command add() = { create Item in target {} }",
        "command make(value: int) when value > 0 = { create Item in target { present = (value == 7); } } command add() = { Items::make(7); }",
    )
}

#[test]
fn scene_nested_create_uses_called_instances_store_and_arguments() {
    assert_direct_create(&nested_create_scene(), true);
}

#[test]
fn scene_nested_create_cannot_borrow_capacity() {
    assert_direct_create(
        &nested_create_scene().replace("available.add()", "empty.add()"),
        false,
    );
    assert_direct_create(
        &nested_create_scene()
            .replace("left: Item[0]", "left: Item[0..1]")
            .replace("right: Item[0..1]", "right: Item[1]"),
        false,
    );
}

#[test]
fn scene_nested_create_preserves_caller_and_callee_guards() {
    assert_direct_create(
        &nested_create_scene().replace("command add() = {", "command add() when false = {"),
        false,
    );
    assert_direct_create(
        &nested_create_scene().replace("when value > 0", "when value > 8"),
        false,
    );
}

#[test]
fn scene_nested_create_keeps_store_queries_in_the_same_instance_pre_state() {
    let source = nested_create_scene()
        .replace("left: Item[0]", "left: Item[1]")
        .replace(
            "assert not (exists i: Item in left | true)",
            "assert one i: Item in left | i.present == true",
        )
        .replace(
            "when value > 0",
            "when value > 0 when (not (exists i: Item in target | true))",
        )
        .replace(
            "present = (value == 7)",
            "present = ((value == 7) and not (exists i: Item in target | true))",
        );
    assert_direct_create(&source, true);
}

#[test]
fn scene_nested_create_scopes_each_call_frame_and_checks_intermediate_guards() {
    let source = direct_create_scene().replace(
        "command add() = { create Item in target {} }",
        "command make(a: int, b: int) when a < b = { create Item in target { present = (a == 7 and b == 9); } } command middle(a: int, b: int) when a > b = { Items::make(b, a); } command add() = { Items::middle(9, 7); }",
    );
    assert_direct_create(&source, true);
    assert_direct_create(&source.replace("when a > b", "when a < b"), false);
    assert_direct_create(
        &source.replace("Items::make(b, a)", "Items::make(a, b)"),
        false,
    );
}

#[test]
fn scene_nested_create_preserves_instance_wiring_offsets_and_fixed_capacity() {
    for source in [
        nested_create_scene()
            .replace("target", "destination")
            .replace("left", "archive")
            .replace("right", "inbox"),
        nested_create_scene().replace(
            "store left: Item[0]; store right: Item[0..1]",
            "store right: Item[0..1]; store left: Item[0]",
        ),
        nested_create_scene()
            .replace("left: Item[0]", "left: Item[1]")
            .replace(
                "assert not (exists i: Item in left | true)",
                "assert one i: Item in left | i.present == true",
            ),
    ] {
        assert_direct_create(&source, true);
    }
    let two = nested_create_scene()
        .replace("left: Item[0]", "left: Item[0..1]")
        .replace(
            "when { available.add(); }",
            "when { available.add(); empty.add(); }",
        )
        .replace(
            "assert not (exists i: Item in left | true)",
            "assert one i: Item in left | i.present == true",
        );
    assert_direct_create(&two, true);
    assert_direct_create(&two.replace("empty.add()", "available.add()"), false);
    assert_direct_create(
        &nested_create_scene().replace("target: right", "target: left"),
        false,
    );
}

#[test]
fn scene_nested_create_rejects_cross_system_wiring_and_optional_results() {
    let cross_system = direct_create_scene().replace(
        "system Items(target: Store<Item>) { command add() = { create Item in target {} } }",
        "system Other(target: Store<Item>) { command make() = { create Item in target {} } } system Items(target: Store<Item>) { command add() = { Other::make(); } }",
    );
    let referenced = nested_create_scene()
        .replace("available.add()", "let made = available.add() {lone}")
        .replace("then {", "then { assert made.present == true;");
    for source in [&cross_system, &referenced] {
        for backend in ["default", "SMT", "relational"] {
            assert_activation_routing_rejected(source, backend);
        }
    }
}

#[test]
fn scene_nested_create_native_backend_declines_to_smt() {
    use super::*;
    let ir = lower_source_file("nested_native.ab", &nested_create_scene());
    assert!(relational::try_check_scene_block_relational(&ir, &ir.scenes[0]).is_none());
}

fn referenced_create_scene() -> String {
    direct_create_scene()
        .replace("left: Item[0]", "left: Item[1]")
        .replace("available.add()", "let made = available.add()")
        .replace(
            "assert not (exists i: Item in left | true)",
            "assert one i: Item in left | i.present == true",
        )
        .replace(
            "then {",
            "then { assert made.present == true; assert one i: Item in right | i.id == made.id;",
        )
}

#[test]
fn scene_created_result_names_the_member_activated_in_the_target_store() {
    assert_direct_create(&referenced_create_scene(), true);
}

#[test]
fn scene_created_result_selects_an_inactive_member_after_existing_members() {
    let source = referenced_create_scene()
        .replace("right: Item[0..1]", "right: Item[1..2]")
        .replace(
            "let available =",
            "let old = one Item in right where old.present == true; let available =",
        )
        .replace(
            "assert one i: Item in right | i.present == true",
            "assert made.id != old.id",
        );
    assert_direct_create(&source, true);
}

fn result_consumer_scene(ordering: &str) -> String {
    format!(
        r"
module T;
entity Item {{ identity id; present: bool = true; }}
entity Receipt {{ item_id: identity; }}
system Items(target: Store<Item>) {{ command add() = {{ create Item in target {{}} }} }}
system Receipts(target: Store<Receipt>) {{ command record(id: identity) = {{ create Receipt in target {{ item_id = id; }} }} }}
scene selected {{
 given {{ store left: Item[1]; store right: Item[0..1]; store receipts: Receipt[0..1];
   let items = Items {{ target: right }}; let log = Receipts {{ target: receipts }}; }}
 when {{ let made = items.add(); let recorded = log.record(made.id); assume {ordering}; }}
 then {{ assert one r: Receipt in receipts | r.item_id == made.id; }}
}}
"
    )
}

#[test]
fn scene_created_result_cannot_be_consumed_before_its_creation() {
    assert_direct_create(&result_consumer_scene("recorded -> made"), false);
}

#[test]
fn scene_created_result_optional_single_store_stays_explicitly_unsupported() {
    let source = referenced_create_scene()
        .replace("store left: Item[1];", "")
        .replace("let empty = Items { target: left };", "")
        .replace("assert one i: Item in left | i.present == true;", "")
        .replace(
            "let made = available.add()",
            "let made = available.add() {lone}",
        );
    for backend in ["default", "SMT", "relational"] {
        let result = check_activation_routing(&source, backend);
        assert!(
            matches!(result, super::VerificationResult::VerificationError { .. }),
            "{backend}: {result:?}"
        );
    }
}

#[test]
fn scene_created_result_preserves_identity_and_fixed_capacity() {
    let source = referenced_create_scene()
        .replace("right: Item[0..1]", "right: Item[1..2]")
        .replace(
            "let available =",
            "let old = one Item in right where old.present == true; let available =",
        )
        .replace(
            "assert one i: Item in right | i.present == true",
            "assert made.id != old.id",
        );
    assert_direct_create(
        &source.replace("made.id != old.id", "made.id == old.id"),
        false,
    );
    for capacity in ["0", "1"] {
        assert_direct_create(
            &referenced_create_scene()
                .replace("right: Item[0..1]", &format!("right: Item[{capacity}]")),
            false,
        );
    }
    assert_direct_create(
        &referenced_create_scene().replace(
            "assert made.present == true",
            "assert made.present == false",
        ),
        false,
    );
}

#[test]
fn scene_created_results_follow_each_activation_and_instance() {
    let source = referenced_create_scene()
        .replace("right: Item[0..1]", "right: Item[0..2]")
        .replace(
            "let made = available.add()",
            "let made = available.add(); let other = available.add()",
        )
        .replace(
            "assert one i: Item in right | i.present == true",
            "assert made.id != other.id",
        );
    assert_direct_create(&source, true);
    assert_direct_create(
        &source.replace("made.id != other.id", "made.id == other.id"),
        false,
    );
    assert_direct_create(
        &source.replace("right: Item[0..2]", "right: Item[0..1]"),
        false,
    );
    let instances = source
        .replace("left: Item[1]", "left: Item[0..1]")
        .replace("let other = available.add()", "let other = empty.add()")
        .replace(
            "assert made.id != other.id",
            "assert made.id != other.id; assert one i: Item in left | i.id == other.id",
        );
    assert_direct_create(&instances, true);
}

#[test]
fn scene_created_result_supports_delegation_and_renamed_reordered_stores() {
    let nested = referenced_create_scene().replace(
        "command add() = { create Item in target {} }",
        "command make() = { create Item in target {} } command add() = { Items::make(); }",
    );
    for source in [
        nested,
        referenced_create_scene()
            .replace("target", "destination")
            .replace("left", "archive")
            .replace("right", "inbox"),
        referenced_create_scene().replace(
            "store left: Item[1]; store right: Item[0..1]",
            "store right: Item[0..1]; store left: Item[1]",
        ),
        referenced_create_scene().replace(
            "let made = available.add()",
            "let made = available.add() {1}",
        ),
    ] {
        assert_direct_create(&source, true);
    }
}

#[test]
fn scene_created_result_consumers_require_a_later_state() {
    assert_direct_create(&result_consumer_scene("made -> recorded"), true);
    assert_direct_create(&result_consumer_scene("made & recorded"), false);
    assert_direct_create(&result_consumer_scene("made || recorded"), true);
    let optional = result_consumer_scene("recorded -> made")
        .replace("log.record(made.id)", "log.record(made.id) {lone}")
        .replace(
            "assert one r: Receipt in receipts | r.item_id == made.id",
            "assert not (exists r: Receipt in receipts | true)",
        );
    assert_direct_create(&optional, true);
}

#[test]
fn scene_created_result_single_store_uses_smt_binding() {
    let source = referenced_create_scene()
        .replace("store left: Item[1];", "")
        .replace("let empty = Items { target: left };", "")
        .replace("assert one i: Item in left | i.present == true;", "");
    let ir = super::lower_source_file("single_result.ab", &source);
    assert!(super::relational::try_check_scene_block_relational(&ir, &ir.scenes[0]).is_none());
    assert_direct_create(&source, true);
}

#[test]
fn scene_created_result_repeated_and_exclusive_choice_stay_unsupported() {
    for card in ["lone", "some", "2", "no", "0"] {
        let source = referenced_create_scene().replace(
            "let made = available.add()",
            &format!("let made = available.add() {{{card}}}"),
        );
        for backend in ["default", "SMT", "relational"] {
            assert_activation_routing_rejected(&source, backend);
        }
    }
    let source = referenced_create_scene().replace(
        "let made = available.add()",
        "let made = available.add(); let other = available.add(); assume made ^| other",
    );
    for backend in ["default", "SMT", "relational"] {
        assert_activation_routing_rejected(&source, backend);
    }
}

fn compound_create_scene() -> &'static str {
    r"
module T;
entity Item { identity id; present: bool = true; }
entity Audit { recorded: bool = true; }
system Items(items: Store<Item>, audits: Store<Audit>) {
 command add() = { create Item in items {} create Audit in audits {} }
}
scene selected {
 given { store archive: Item[1]; store inbox: Item[0..1];
   store history: Audit[1]; store log: Audit[0..1];
   let sys = Items { items: inbox, audits: log }; }
 when { sys.add(); }
 then { assert one i: Item in archive | i.present;
   assert one i: Item in inbox | i.present;
   assert one a: Audit in history | a.recorded;
   assert one a: Audit in log | a.recorded; }
}
"
}

#[test]
fn scene_compound_create_routes_each_entity_to_its_target_store() {
    assert_direct_create(compound_create_scene(), true);
}

#[test]
fn scene_compound_create_cannot_borrow_capacity_for_either_target() {
    for target in ["inbox: Item[0..1]", "log: Audit[0..1]"] {
        for capacity in ["[0]", "[1]"] {
            let source =
                compound_create_scene().replace(target, &target.replace("[0..1]", capacity));
            assert_direct_create(&source, false);
        }
    }
}

#[test]
fn scene_compound_create_initializers_read_each_store_in_the_event_pre_state() {
    let source = compound_create_scene().replace(
        "create Item in items {} create Audit in audits {}",
        "create Item in items { present = (not (exists a: Audit in audits | true)); } create Audit in audits { recorded = (not (exists i: Item in items | true)); }",
    );
    assert_direct_create(&source, true);
}

#[test]
fn scene_compound_create_rejects_exhausted_target_despite_spare_other_stores() {
    let source = compound_create_scene()
        .replace("archive: Item[1]", "archive: Item[0..2]")
        .replace("history: Audit[1]", "history: Audit[0..2]");
    let source = format!(
        "{} then {{ assert true; }} }}",
        source.split("then {").next().unwrap()
    );
    for target in ["inbox: Item[0..1]", "log: Audit[0..1]"] {
        for capacity in ["[0]", "[1]"] {
            assert_direct_create(
                &source.replace(target, &target.replace("[0..1]", capacity)),
                false,
            );
        }
    }
}

#[test]
fn scene_compound_create_preserves_parameters_guards_and_delegation() {
    let source = compound_create_scene()
        .replace(
            "command add() = {",
            "command make(value: int) when value > 0 = {",
        )
        .replace(
            "create Item in items {}",
            "create Item in items { present = (value == 7); }",
        )
        .replace(
            "create Audit in audits {}",
            "create Audit in audits { recorded = (value == 7); }",
        )
        .replace(
            r"}
scene selected",
            r" command add() when true = { Items::make(7); } }
scene selected",
        );
    assert_direct_create(&source, true);
    assert_direct_create(&source.replace("Items::make(7)", "Items::make(8)"), false);
    assert_direct_create(&source.replace("when value > 0", "when value > 9"), false);
    assert_direct_create(&source.replace("when true", "when false"), false);
}

#[test]
fn scene_compound_create_keeps_two_instances_and_reordered_store_offsets() {
    let source = compound_create_scene()
        .replace("archive: Item[1]", "archive: Item[0..1]")
        .replace("history: Audit[1]", "history: Audit[0..1]")
        .replace(
            "let sys =",
            "let other = Items { items: archive, audits: history }; let sys =",
        )
        .replace("when { sys.add(); }", "when { sys.add(); other.add(); }");
    assert_direct_create(&source, true);
    assert_direct_create(&source.replace("other.add()", "sys.add()"), false);
    assert_direct_create(
        &source
            .replace("items", "destination")
            .replace("audits", "trail")
            .replace(
                "store archive: Item[0..1]; store inbox: Item[0..1]",
                "store inbox: Item[0..1]; store archive: Item[0..1]",
            )
            .replace(
                "store history: Audit[0..1]; store log: Audit[0..1]",
                "store log: Audit[0..1]; store history: Audit[0..1]",
            ),
        true,
    );
}

#[test]
fn scene_compound_create_native_declines_even_with_one_store_per_entity() {
    let source = compound_create_scene()
        .replace("store archive: Item[1];", "")
        .replace("store history: Audit[1];", "")
        .replace("assert one i: Item in archive | i.present;", "")
        .replace("assert one a: Audit in history | a.recorded;", "");
    let ir = super::lower_source_file("compound_native.ab", &source);
    assert!(super::relational::try_check_scene_block_relational(&ir, &ir.scenes[0]).is_none());
    assert_direct_create(&source, true);
}

#[test]
fn scene_compound_create_referenced_result_stays_explicitly_unsupported() {
    let source = compound_create_scene()
        .replace("when { sys.add(); }", "when { let made = sys.add(); }")
        .replace("then {", "then { assert made.present;");
    for backend in ["default", "SMT", "relational"] {
        assert_activation_routing_rejected(&source, backend);
    }
}

#[test]
fn scene_compound_create_delegated_queries_share_the_same_pre_state() {
    let source = compound_create_scene()
        .replace(
            "command add() = {",
            "command make() when (not (exists i: Item in items | true)) = {",
        )
        .replace(
            "create Item in items {}",
            "create Item in items { present = (not (exists a: Audit in audits | true)); }",
        )
        .replace(
            "create Audit in audits {}",
            "create Audit in audits { recorded = (not (exists i: Item in items | true)); }",
        )
        .replace(
            r"}
scene selected",
            r" command add() = { Items::make(); } }
scene selected",
        );
    assert_direct_create(&source, true);
    assert_direct_create(
        &source.replace(
            "not (exists a: Audit in audits | true)",
            "exists a: Audit in audits | true",
        ),
        false,
    );
}

fn repeated_create_scene() -> &'static str {
    r"
module T;
entity Item { identity id; value: int = 0; }
system Items(target: Store<Item>) {
 command add() = { create Item in target { value = 7; } create Item in target { value = 9; } }
}
scene selected {
 given { store archive: Item[1]; store inbox: Item[0..2]; let sys = Items { target: inbox }; }
 when { sys.add(); }
 then { assert one i: Item in archive | i.value == 0;
   assert one i: Item in inbox | i.value == 7;
   assert one i: Item in inbox | i.value == 9; }
}
"
}

#[test]
fn scene_repeated_create_activates_distinct_members_in_the_target() {
    assert_direct_create(repeated_create_scene(), true);
}

#[test]
fn scene_repeated_create_cannot_share_a_slot_or_borrow_other_store_capacity() {
    let source = repeated_create_scene()
        .replace("archive: Item[1]", "archive: Item[0..3]")
        .replace("inbox: Item[0..2]", "inbox: Item[0..1]")
        .replace("value = 9", "value = 7");
    let source = format!(
        "{} then {{ assert true; }} }}",
        source.split("then {").next().unwrap()
    );
    assert_direct_create(&source, false);
}

#[test]
fn scene_repeated_create_preserves_existing_members_defaults_and_identity() {
    let source = repeated_create_scene().replace("inbox: Item[0..2]", "inbox: Item[1..3]")
        .replace("let sys =", "let old = one Item in inbox where old.value == 0; let sys =")
        .replace("then {", "then { assert old.value == 0; assert all i: Item in inbox | (i.value != 0 implies i.id != old.id);");
    assert_direct_create(&source, true);
    assert_direct_create(
        &source.replace("inbox: Item[1..3]", "inbox: Item[1..2]"),
        false,
    );
    assert_direct_create(
        &repeated_create_scene()
            .replace("{ value = 9; }", "{}")
            .replace("i.value == 9", "i.value == 0"),
        true,
    );
    let source = repeated_create_scene()
        .replace("archive: Item[1]", "archive: Item[0..2]")
        .replace(
            "let sys =",
            "let archived = one Item in archive where true; let sys =",
        )
        .replace(
            "one i: Item in archive | i.value == 0",
            "not (one i: Item in archive | true)",
        );
    assert_direct_create(&source, false);
}

#[test]
fn scene_repeated_create_uses_each_actions_store_range() {
    let source = repeated_create_scene()
        .replace(
            "target: Store<Item>",
            "left: Store<Item>, right: Store<Item>",
        )
        .replace(
            "create Item in target { value = 7; }",
            "create Item in left { value = 7; }",
        )
        .replace(
            "create Item in target { value = 9; }",
            "create Item in right { value = 9; }",
        )
        .replace("archive: Item[1]", "archive: Item[0..1]")
        .replace("inbox: Item[0..2]", "inbox: Item[0..1]")
        .replace("target: inbox", "left: archive, right: inbox")
        .replace("assert one i: Item in archive | i.value == 0;", "")
        .replace(
            "one i: Item in inbox | i.value == 7",
            "one i: Item in archive | i.value == 7",
        );
    assert_direct_create(&source, true);
    assert_direct_create(
        &source.replace("left: archive, right: inbox", "left: inbox, right: archive"),
        false,
    );
    assert_direct_create(
        &source
            .replace("archive", "outbox")
            .replace("inbox", "inbound")
            .replace(
                "store outbox: Item[0..1]; store inbound: Item[0..1]",
                "store inbound: Item[0..1]; store outbox: Item[0..1]",
            ),
        true,
    );
}

#[test]
fn scene_repeated_create_preserves_delegation_guards_and_pre_state_queries() {
    let source = repeated_create_scene()
        .replace("command add() = {", "command make(n: int) when n > 0 = {")
        .replace("value = 7", "value = n")
        .replace("value = 9", "value = (n + 2)")
        .replace(
            r"}
scene selected",
            r" command add() when (not (exists i: Item in target | true)) = { Items::make(7); } }
scene selected",
        );
    assert_direct_create(&source, true);
    assert_direct_create(&source.replace("n > 0", "n > 8"), false);
    assert_direct_create(&source.replace("Items::make(7)", "Items::make(8)"), false);
    let query = repeated_create_scene()
        .replace("value: int = 0", "value: int = 0; empty: bool = false")
        .replace(
            "{ value = 7; }",
            "{ value = 7; empty = (not (exists i: Item in target | true)); }",
        )
        .replace(
            "{ value = 9; }",
            "{ value = 9; empty = (not (exists i: Item in target | true)); }",
        )
        .replace("then {", "then { assert all i: Item in inbox | i.empty;");
    assert_direct_create(&query, true);
    assert_direct_create(
        &query.replace(
            "assert all i: Item in inbox | i.empty",
            "assert exists i: Item in inbox | not i.empty",
        ),
        false,
    );
}

#[test]
fn scene_repeated_create_single_store_and_identical_fields_need_two_slots() {
    let source = repeated_create_scene()
        .replace("store archive: Item[1];", "")
        .replace("assert one i: Item in archive | i.value == 0;", "")
        .replace("value = 9", "value = 7")
        .replace(
            "assert one i: Item in inbox | i.value == 7",
            "assert not (one i: Item in inbox | true)",
        )
        .replace(
            "assert one i: Item in inbox | i.value == 9",
            "assert all i: Item in inbox | i.value == 7",
        );
    let ir = super::lower_source_file("repeated_single.ab", &source);
    assert!(super::relational::try_check_scene_block_relational(&ir, &ir.scenes[0]).is_none());
    assert_direct_create(&source, true);
    assert_direct_create(
        &source.replace("inbox: Item[0..2]", "inbox: Item[0..1]"),
        false,
    );
}

#[test]
fn scene_repeated_create_supports_same_step_groups_without_unframed_members() {
    let source = repeated_create_scene().replace("scene selected", "entity Flag { set: bool = true; } system Flags(flags: Store<Flag>) { command mark() = { create Flag in flags {} } } scene selected")
        .replace("given {", "given { store flags: Flag[0..1]; let flagger = Flags { flags: flags };")
        .replace("when { sys.add(); }", "when { let a = sys.add(); let b = flagger.mark(); assume a & b; }")
        .replace("then {", "then { assert one f: Flag in flags | f.set;");
    assert_direct_create(&source, true);
    assert_direct_create(
        &source.replace("flags: Flag[0..1]", "flags: Flag[0]"),
        false,
    );
}

#[test]
fn scene_repeated_create_result_binding_stays_unsupported() {
    let source = repeated_create_scene()
        .replace("when { sys.add(); }", "when { let made = sys.add(); }")
        .replace("then {", "then { assert made.value == 7;");
    for backend in ["default", "SMT", "relational"] {
        assert_activation_routing_rejected(&source, backend);
    }
}

#[test]
fn scene_repeated_create_selects_new_members_on_each_firing() {
    let source = repeated_create_scene().replace("command add()", "command add(n: int)")
        .replace("value = 7", "value = n").replace("value = 9", "value = (n + 1)")
        .replace("inbox: Item[0..2]", "inbox: Item[0..4]")
        .replace("when { sys.add(); }", "when { sys.add(7); sys.add(9); }")
        .replace("then {", "then { assert one i: Item in inbox | i.value == 8; assert one i: Item in inbox | i.value == 10;");
    assert_direct_create(&source, true);
    assert_direct_create(
        &source.replace("inbox: Item[0..4]", "inbox: Item[0..3]"),
        false,
    );
}

#[test]
fn scene_repeated_create_optional_event_can_skip_an_exhausted_target() {
    let source = repeated_create_scene()
        .replace("inbox: Item[0..2]", "inbox: Item[0]")
        .replace("when { sys.add(); }", "when { sys.add() {lone}; }");
    let source = format!(
        "{} then {{ assert not (exists i: Item in inbox | true); }} }}",
        source.split("then {").next().unwrap()
    );
    assert_direct_create(&source, true);
}

fn mixed_create_scene() -> &'static str {
    r"
module T;
entity Item { identity id; value: int = 0; }
entity Marker { done: bool = false; action mark() when not done = { done' = true; } }
system Items(target: Store<Item>) {
 command add(m: Marker) = { m.mark(); create Item in target { value = 7; } }
}
scene selected {
 given { store archive: Item[1]; store inbox: Item[0..1]; store markers: Marker[1];
   let marker = one Marker in markers where true; let sys = Items { target: inbox }; }
 when { sys.add(marker); }
 then { assert marker.done; assert one i: Item in archive | i.value == 0;
   assert one i: Item in inbox | i.value == 7; }
}
"
}

#[test]
fn scene_mixed_create_updates_the_given_member_and_activates_its_target_store() {
    assert_direct_create(mixed_create_scene(), true);
}

#[test]
fn scene_mixed_create_cannot_borrow_capacity_from_another_store() {
    let source = mixed_create_scene()
        .replace("archive: Item[1]", "archive: Item[0..2]")
        .replace("inbox: Item[0..1]", "inbox: Item[0]");
    let source = format!(
        "{} then {{ assert marker.done; }} }}",
        source.split("then {").next().unwrap()
    );
    assert_direct_create(&source, false);
}

#[test]
fn scene_mixed_repeated_create_keeps_the_update_and_distinct_activations() {
    let source = mixed_create_scene()
        .replace(
            "create Item in target { value = 7; }",
            "create Item in target { value = 7; } create Item in target { value = 9; }",
        )
        .replace("inbox: Item[0..1]", "inbox: Item[0..2]")
        .replace(
            "then {",
            "then { assert one i: Item in inbox | i.value == 9;",
        );
    assert_direct_create(&source, true);
    assert_direct_create(
        &source.replace("inbox: Item[0..2]", "inbox: Item[0..1]"),
        false,
    );
}

#[test]
fn scene_mixed_create_preserves_command_and_action_guards() {
    assert_direct_create(
        &mixed_create_scene().replace(
            "command add(m: Marker) = {",
            "command add(m: Marker) when false = {",
        ),
        false,
    );
    assert_direct_create(
        &mixed_create_scene().replace("when not done", "when done"),
        false,
    );
    assert_direct_create(
        &mixed_create_scene().replace("inbox: Item[0..1]", "inbox: Item[1]"),
        false,
    );
}

#[test]
fn scene_mixed_create_updates_only_the_passed_member_with_scalar_arguments() {
    let source = mixed_create_scene()
        .replace(
            "action mark() when not done = { done' = true; }",
            "action mark(n: int) when n > 0 = { done' = (n == 7); }",
        )
        .replace("command add(m: Marker)", "command add(m: Marker, n: int)")
        .replace("m.mark()", "m.mark(n)")
        .replace("sys.add(marker)", "sys.add(marker, 7)")
        .replace(
            "store markers:",
            "store other: Marker[1]; let untouched = one Marker in other where true; store markers:",
        )
        .replace("then {", "then { assert not untouched.done;");
    assert_direct_create(&source, true);
    assert_direct_create(
        &source.replace("sys.add(marker, 7)", "sys.add(marker, 8)"),
        false,
    );
    assert_direct_create(
        &source.replace("sys.add(marker, 7)", "sys.add(marker, 0)"),
        false,
    );
    assert_direct_create(
        &source.replace("assert not untouched.done", "assert untouched.done"),
        false,
    );
}

#[test]
fn scene_mixed_create_queries_read_the_pre_state_in_either_body_order() {
    let source = mixed_create_scene()
        .replace("value: int = 0", "value: int = 0; seen: bool = false")
        .replace(
            "target: Store<Item>",
            "target: Store<Item>, marks: Store<Marker>",
        )
        .replace("target: inbox", "target: inbox, marks: markers")
        .replace(
            "value = 7",
            "value = 7; seen = (exists observed: Marker in marks | observed.done)",
        )
        .replace("then {", "then { assert all i: Item in inbox | not i.seen;");
    for source in [
        source.clone(),
        source
            .replace("m.mark(); create", "create")
            .replace("observed.done); }", "observed.done); } m.mark();"),
    ] {
        assert_direct_create(&source, true);
        assert_direct_create(&source.replace("| not i.seen", "| i.seen"), false);
    }
}

#[test]
fn scene_mixed_create_single_store_uses_smt_and_optional_skip_keeps_the_member() {
    let source = mixed_create_scene()
        .replace("store archive: Item[1];", "")
        .replace("assert one i: Item in archive | i.value == 0;", "");
    let ir = super::lower_source_file("mixed_single.ab", &source);
    assert!(super::relational::try_check_scene_block_relational(&ir, &ir.scenes[0]).is_none());
    assert_direct_create(&source, true);
    let source = source
        .replace("inbox: Item[0..1]", "inbox: Item[0]")
        .replace("sys.add(marker)", "sys.add(marker) {lone}");
    let source = format!(
        "{} then {{ assert not marker.done; }} }}",
        source.split("then {").next().unwrap()
    );
    assert_direct_create(&source, true);
}

#[test]
fn scene_mixed_create_supports_same_step_groups_with_other_entity_types() {
    let source = mixed_create_scene().replace("scene selected", "entity Flag { set: bool = true; } system Flags(flags: Store<Flag>) { command mark() = { create Flag in flags {} } } scene selected")
        .replace("given {", "given { store flags: Flag[0..1]; let flagger = Flags { flags: flags };")
        .replace("when { sys.add(marker); }", "when { let a = sys.add(marker); let b = flagger.mark(); assume a & b; }")
        .replace("then {", "then { assert one f: Flag in flags | f.set;");
    assert_direct_create(&source, true);
    assert_direct_create(
        &source.replace("flags: Flag[0..1]", "flags: Flag[0]"),
        false,
    );
}

#[test]
fn scene_mixed_create_rejects_mixed_calls_and_result_bindings() {
    let sources = [
        mixed_create_scene()
            .replace(
                "command add(m: Marker)",
                "command inner(m: Marker) = { m.mark(); } command add(m: Marker)",
            )
            .replace("m.mark(); create", "Items::inner(m); create"),
        mixed_create_scene()
            .replace(
                "when { sys.add(marker); }",
                "when { let made = sys.add(marker); }",
            )
            .replace("then {", "then { assert made.value == 7;"),
    ];
    for source in sources {
        for backend in ["default", "SMT", "relational"] {
            assert_activation_routing_rejected(&source, backend);
        }
    }
}

#[test]
fn scene_mixed_create_receiver_parameter_can_shadow_an_entity_name() {
    let source = mixed_create_scene()
        .replace("m: Marker", "Item: Marker")
        .replace("m.mark()", "Item.mark()");
    assert_direct_create(&source, true);
}

fn entity_delegation_scene() -> &'static str {
    r"
module T;
entity Item { identity id; value: int = 0; }
entity Marker { done: bool = false; action mark(n: int) when n == 7 = { done' = true; } }
system Items(target: Store<Item>) {
 command make(chosen: Marker, n: int) when n > 0 = {
   chosen.mark(n); create Item in target { value = n; }
 }
 command middle(first: Marker, second: Marker, n: int) = { Items::make(second, n); }
 command add(first: Marker, second: Marker, n: int) = { Items::middle(second, first, n); }
}
scene selected {
 given { store archive: Item[1]; store inbox: Item[0..1];
   store untouched: Marker[1]; store selected: Marker[1];
   let other = one Marker in untouched where true; let marker = one Marker in selected where true;
   let sys = Items { target: inbox }; }
 when { sys.add(marker, other, 7); }
 then { assert marker.done; assert not other.done;
   assert one i: Item in archive | i.value == 0; assert one i: Item in inbox | i.value == 7; }
}
"
}

#[test]
fn scene_entity_delegation_preserves_the_selected_receiver_and_target_store() {
    assert_direct_create(entity_delegation_scene(), true);
    // This one-hop shape used to be an unsupported-routing regression.
    assert_direct_create(
        &mixed_create_scene().replace(
            "command add(m: Marker)",
            "command add(m: Marker) = { Items::inner(m); } command inner(m: Marker)",
        ),
        true,
    );
}

#[test]
fn scene_entity_delegation_cannot_borrow_capacity_from_another_store() {
    let source = entity_delegation_scene()
        .replace("archive: Item[1]", "archive: Item[0..2]")
        .replace("inbox: Item[0..1]", "inbox: Item[0]");
    let source = format!(
        "{} then {{ assert marker.done; }} }}",
        source.split("then {").next().unwrap()
    );
    assert_direct_create(&source, false);
}

#[test]
fn scene_entity_delegation_preserves_every_command_and_action_guard() {
    for (before, after) in [
        (
            "command add(first: Marker, second: Marker, n: int) = {",
            "command add(first: Marker, second: Marker, n: int) when false = {",
        ),
        (
            "command middle(first: Marker, second: Marker, n: int) = {",
            "command middle(first: Marker, second: Marker, n: int) when false = {",
        ),
        ("when n > 0", "when n < 0"),
        ("when n == 7", "when n == 8"),
        ("inbox: Item[0..1]", "inbox: Item[1]"),
    ] {
        assert_direct_create(&entity_delegation_scene().replace(before, after), false);
    }
}

#[test]
fn scene_entity_delegation_preserves_aliases_receiver_names_and_store_offsets() {
    let source = entity_delegation_scene();
    assert_direct_create(
        &source.replace("sys.add(marker, other, 7)", "sys.add(marker, marker, 7)"),
        true,
    );
    assert_direct_create(
        &source.replace("sys.add(marker, other, 7)", "sys.add(other, marker, 7)"),
        false,
    );
    assert_direct_create(
        &source
            .replace("chosen: Marker", "Item: Marker")
            .replace("chosen.mark", "Item.mark"),
        true,
    );
    assert_direct_create(
        &source
            .replace(
                "store archive: Item[1]; store inbox: Item[0..1]",
                "store inbox: Item[0..1]; store archive: Item[1]",
            )
            .replace(
                "store untouched: Marker[1]; store selected: Marker[1]",
                "store selected: Marker[1]; store untouched: Marker[1]",
            ),
        true,
    );
}

#[test]
fn scene_entity_delegation_keeps_repeated_creates_and_pre_state_queries() {
    let source = entity_delegation_scene()
        .replace("value: int = 0", "value: int = 0; seen: bool = false")
        .replace("target: Store<Item>", "target: Store<Item>, marks: Store<Marker>")
        .replace("target: inbox", "target: inbox, marks: selected")
        .replace("{ value = n; }", "{ value = n; seen = (exists observed: Marker in marks | observed.done); } create Item in target { value = (n + 2); seen = (exists observed: Marker in marks | observed.done); }")
        .replace("inbox: Item[0..1]", "inbox: Item[0..2]")
        .replace("then {", "then { assert one i: Item in inbox | i.value == 9; assert all i: Item in inbox | not i.seen;");
    assert_direct_create(&source, true);
    assert_direct_create(
        &source.replace("inbox: Item[0..2]", "inbox: Item[0..1]"),
        false,
    );
    assert_direct_create(&source.replace("| not i.seen", "| i.seen"), false);
}

#[test]
fn scene_entity_delegation_uses_fresh_argument_bindings_for_each_firing() {
    let source = entity_delegation_scene()
        .replace(
            "when { sys.add(marker, other, 7); }",
            "when { sys.add(marker, other, 7); sys.add(other, marker, 7); }",
        )
        .replace("inbox: Item[0..1]", "inbox: Item[0..2]")
        .replace("assert not other.done", "assert other.done")
        .replace(
            "assert one i: Item in inbox | i.value == 7",
            "assert not (lone i: Item in inbox | i.value == 7)",
        );
    assert_direct_create(&source, true);
    assert_direct_create(
        &source.replace("inbox: Item[0..2]", "inbox: Item[0..1]"),
        false,
    );
}

#[test]
fn scene_entity_delegation_single_store_uses_smt_and_optional_skip_preserves_members() {
    let source = entity_delegation_scene()
        .replace("store archive: Item[1];", "")
        .replace("assert one i: Item in archive | i.value == 0;", "");
    let ir = super::lower_source_file("entity_delegation_single.ab", &source);
    assert!(super::relational::try_check_scene_block_relational(&ir, &ir.scenes[0]).is_none());
    assert_direct_create(&source, true);
    let source = source
        .replace("inbox: Item[0..1]", "inbox: Item[0]")
        .replace(
            "sys.add(marker, other, 7)",
            "sys.add(marker, other, 7) {lone}",
        );
    let source = format!(
        "{} then {{ assert not marker.done; assert not other.done; }} }}",
        source.split("then {").next().unwrap()
    );
    assert_direct_create(&source, true);
}

#[test]
fn scene_entity_delegation_supports_same_step_groups() {
    let source = entity_delegation_scene().replace("scene selected", "entity Flag { set: bool = true; } system Flags(flags: Store<Flag>) { command mark() = { create Flag in flags {} } } scene selected")
        .replace("given {", "given { store flags: Flag[0..1]; let flagger = Flags { flags: flags };")
        .replace("when { sys.add(marker, other, 7); }", "when { let a = sys.add(marker, other, 7); let b = flagger.mark(); assume a & b; }")
        .replace("then {", "then { assert one f: Flag in flags | f.set;");
    assert_direct_create(&source, true);
    assert_direct_create(
        &source.replace("flags: Flag[0..1]", "flags: Flag[0]"),
        false,
    );
}

#[test]
fn scene_entity_delegation_mixed_results_remain_unsupported() {
    let source = entity_delegation_scene()
        .replace(
            "when { sys.add(marker, other, 7); }",
            "when { let made = sys.add(marker, other, 7); }",
        )
        .replace("then {", "then { assert made.value == 7;");
    for backend in ["default", "SMT", "relational"] {
        assert_activation_routing_rejected(&source, backend);
    }
}

fn same_type_create_update_scene() -> &'static str {
    r"
module T;
entity Item {
 identity id; value: int = 0;
 action mark(n: int) when value == 0 and n > 0 = { value' = n; }
}
system Items(target: Store<Item>) {
 command add(old: Item, n: int) = { old.mark(n); create Item in target { value = 7; } }
}
scene selected {
 given { store archive: Item[1]; store inbox: Item[0..1];
   let old = one Item in archive where true; let sys = Items { target: inbox }; }
 when { sys.add(old, 1); }
 then { assert old.value == 1; assert one i: Item in archive | i.value == 1;
   assert one i: Item in inbox | i.value == 7;
   assert all i: Item in inbox | i.id != old.id; }
}
"
}

#[test]
fn scene_same_type_create_update_changes_the_existing_member_and_activates_another() {
    assert_direct_create(same_type_create_update_scene(), true);
}

#[test]
fn scene_same_type_create_update_cannot_borrow_spare_capacity_or_reuse_the_receiver() {
    let source = same_type_create_update_scene()
        .replace("archive: Item[1]", "archive: Item[0..2]")
        .replace("inbox: Item[0..1]", "inbox: Item[0]");
    let source = format!(
        "{} then {{ assert old.value == 1; }} }}",
        source.split("then {").next().unwrap()
    );
    assert_direct_create(&source, false);
}

#[test]
fn scene_same_type_create_update_supports_one_store_without_reusing_the_receiver() {
    let source = same_type_create_update_scene()
        .replace(
            "store archive: Item[1]; store inbox: Item[0..1]",
            "store inbox: Item[1..2]",
        )
        .replace(
            "let old = one Item in archive",
            "let old = one Item in inbox",
        )
        .replace("assert one i: Item in archive | i.value == 1;", "")
        .replace(
            "| i.id != old.id",
            "| (i.value == 7 implies i.id != old.id)",
        );
    let ir = super::lower_source_file("same_type_single.ab", &source);
    assert!(super::relational::try_check_scene_block_relational(&ir, &ir.scenes[0]).is_none());
    assert_direct_create(&source, true);
    assert_direct_create(
        &source.replace("inbox: Item[1..2]", "inbox: Item[1]"),
        false,
    );
}

#[test]
fn scene_same_type_create_update_preserves_guards_and_full_target_capacity() {
    for (before, after) in [
        (
            "command add(old: Item, n: int) = {",
            "command add(old: Item, n: int) when false = {",
        ),
        ("when value == 0", "when value == 1"),
        ("n > 0", "n < 0"),
        ("inbox: Item[0..1]", "inbox: Item[1]"),
    ] {
        assert_direct_create(
            &same_type_create_update_scene().replace(before, after),
            false,
        );
    }
}

#[test]
fn scene_same_type_create_update_preserves_unselected_members_and_fields() {
    let source = same_type_create_update_scene()
        .replace("value: int = 0", "value: int = 0; kept: bool = true")
        .replace("inbox: Item[0..1]", "inbox: Item[1..2]")
        .replace(
            "let old =",
            "let untouched = one Item in inbox where true; let old =",
        )
        .replace(
            "then {",
            "then { assert untouched.value == 0; assert old.kept; assert untouched.kept;",
        );
    assert_direct_create(&source, true);
    assert_direct_create(
        &source.replace("assert untouched.value == 0", "assert untouched.value == 1"),
        false,
    );
    assert_direct_create(
        &source.replace("assert old.kept", "assert not old.kept"),
        false,
    );
    // The old unsupported-routing fixture now executes; its unrelated Marker stays unchanged.
    let source = mixed_create_scene()
        .replace(
            "value: int = 0;",
            "value: int = 0; action touch() = { value' = 1; }",
        )
        .replace("command add(m: Marker)", "command add(m: Item)")
        .replace("m.mark()", "m.touch()")
        .replace("sys.add(marker)", "sys.add(old)")
        .replace(
            "let marker =",
            "let old = one Item in archive where true; let marker =",
        )
        .replace("assert marker.done", "assert not marker.done")
        .replace(
            "one i: Item in archive | i.value == 0",
            "one i: Item in archive | i.value == 1",
        );
    assert_direct_create(&source, true);
}

#[test]
fn scene_same_type_create_update_repeated_creates_read_the_pre_state_in_either_order() {
    let source = same_type_create_update_scene().replace("value: int = 0", "value: int = 0; seen: bool = false")
        .replace("target: Store<Item>", "target: Store<Item>, source: Store<Item>")
        .replace("target: inbox", "target: inbox, source: archive")
        .replace("{ value = 7; }", "{ value = 7; seen = (exists observed: Item in source | observed.value == 0); } create Item in target { value = 9; }")
        .replace("inbox: Item[0..1]", "inbox: Item[0..2]")
        .replace("then {", "then { assert one i: Item in inbox | i.value == 9; assert one i: Item in inbox | i.seen;");
    let reversed = source
        .replace("old.mark(n); create", "create")
        .replace("{ value = 9; }", "{ value = 9; } old.mark(n);");
    let delegated = source.replace(
        "command add(old: Item, n: int)",
        "command add(old: Item, n: int) = { Items::make(old, n); } command make(old: Item, n: int)",
    );
    for source in [source, reversed, delegated] {
        assert_direct_create(&source, true);
        assert_direct_create(
            &source.replace("inbox: Item[0..2]", "inbox: Item[0..1]"),
            false,
        );
    }
}

#[test]
fn scene_same_type_create_update_composes_other_updates_and_same_step_events() {
    let source = same_type_create_update_scene().replace("system Items", "entity Flag { done: bool = false; action mark() = { done' = true; } } entity Log { written: bool = true; } system Logs(logs: Store<Log>) { command write() = { create Log in logs {} } } system Items")
        .replace("add(old: Item, n: int)", "add(old: Item, n: int, f: Flag)")
        .replace("old.mark(n); create", "f.mark(); old.mark(n); create")
        .replace("given {", "given { store flags: Flag[1]; let flag = one Flag in flags where true; store logs: Log[0..1]; let logger = Logs { logs: logs };")
        .replace("when { sys.add(old, 1); }", "when { let a = sys.add(old, 1, flag); let b = logger.write(); assume a & b; }")
        .replace("then {", "then { assert flag.done; assert one l: Log in logs | l.written;");
    assert_direct_create(&source, true);
    assert_direct_create(&source.replace("logs: Log[0..1]", "logs: Log[0]"), false);
    assert_direct_create(
        &source.replace("assert flag.done", "assert not flag.done"),
        false,
    );
}

#[test]
fn scene_same_type_create_update_optional_skip_and_later_firing_preserve_state() {
    let source = same_type_create_update_scene()
        .replace("inbox: Item[0..1]", "inbox: Item[0]")
        .replace("sys.add(old, 1)", "sys.add(old, 1) {lone}");
    let source = format!(
        "{} then {{ assert old.value == 0; }} }}",
        source.split("then {").next().unwrap()
    );
    assert_direct_create(&source, true);
    let source = same_type_create_update_scene()
        .replace("when value == 0 and n > 0", "when n > 0")
        .replace(
            "when { sys.add(old, 1); }",
            "when { sys.add(old, 1); sys.add(old, 2); }",
        )
        .replace("inbox: Item[0..1]", "inbox: Item[0..2]")
        .replace("assert old.value == 1", "assert old.value == 2")
        .replace("in archive | i.value == 1", "in archive | i.value == 2")
        .replace(
            "assert one i: Item in inbox | i.value == 7",
            "assert not (lone i: Item in inbox | i.value == 7)",
        );
    assert_direct_create(&source, true);
    assert_direct_create(
        &source.replace("inbox: Item[0..2]", "inbox: Item[0..1]"),
        false,
    );
}

#[test]
fn scene_same_type_create_update_results_stay_unsupported() {
    let source = same_type_create_update_scene()
        .replace(
            "when { sys.add(old, 1); }",
            "when { let made = sys.add(old, 1); }",
        )
        .replace("then {", "then { assert made.value == 7;");
    for backend in ["default", "SMT", "relational"] {
        assert_activation_routing_rejected(&source, backend);
    }
}

#[test]
fn scene_same_type_create_update_checks_division_only_for_the_selected_receiver() {
    let source = same_type_create_update_scene()
        .replace("value: int = 0", "value: int")
        .replace("when value == 0 and n > 0", "when n > 0")
        .replace("value' = n", "value' = (n / value)")
        .replace("inbox: Item[0..1]", "inbox: Item[1..2]")
        .replace("let old = one Item in archive where true", "let untouched = one Item in inbox where untouched.value == 0; let old = one Item in archive where old.value == 1")
        .replace("then {", "then { assert untouched.value == 0;");
    assert_direct_create(&source, true);
}

fn repeated_create_update_scene() -> &'static str {
    r"
module T;
entity Item {
 identity id; value: int = 0; keep: int = 19;
 action add(n: int) when n > 0 = { value' = (value + n); }
 action finish() when value == 3 = { value' = 9; }
}
system Items(target: Store<Item>) {
 command add(a: Item, b: Item) = {
  a.add(1); create Item in target { value = 7; } b.add(2); a.finish();
 }
}
scene selected {
 given { store archive: Item[1]; store inbox: Item[0..1];
  let old = one Item in archive where true; let sys = Items { target: inbox }; }
 when { sys.add(old, old); }
 then { assert old.value == 9; assert old.keep == 19;
  assert one i: Item in inbox | i.value == 7; }
}
"
}

#[test]
fn scene_repeated_create_updates_sequence_aliased_receivers_atomically() {
    assert_direct_create(repeated_create_update_scene(), true);
    assert_direct_create(
        &repeated_create_update_scene().replace("value == 3", "value == 4"),
        false,
    );
}

#[test]
fn scene_repeated_create_updates_keep_distinct_receivers_separate() {
    let source = repeated_create_update_scene()
        .replace("store archive:", "store spare: Item[1]; store archive:")
        .replace(
            "let old =",
            "let other = one Item in spare where true; let old =",
        )
        .replace("sys.add(old, old)", "sys.add(old, other)")
        .replace("value == 3", "value == 1")
        .replace(
            "then {",
            "then { assert other.value == 2; assert other.keep == 19;",
        );
    assert_direct_create(&source, true);
    assert_direct_create(
        &source.replace("assert other.value == 2", "assert other.value == 3"),
        false,
    );
    assert_direct_create(&source.replace("value == 1", "value == 3"), false);
}

#[test]
fn scene_repeated_create_updates_obey_order_and_each_action_guard() {
    let source = repeated_create_update_scene();
    assert_direct_create(
        &source.replace("a.add(1); create", "a.finish(); a.add(1); create"),
        false,
    );
    assert_direct_create(
        &same_type_create_update_scene().replace("old.mark(n)", "old.mark(n); old.mark(n)"),
        false,
    );
    assert_direct_create(
        &mixed_create_scene().replace("m.mark()", "m.mark(); m.mark()"),
        false,
    );
}

#[test]
fn scene_repeated_create_updates_preserve_capacity_and_untouched_members() {
    let source = repeated_create_update_scene()
        .replace("inbox: Item[0..1]", "inbox: Item[1..2]")
        .replace(
            "let old =",
            "let untouched = one Item in inbox where true; let old =",
        )
        .replace(
            "then {",
            "then { assert untouched.value == 0; assert untouched.keep == 19;",
        );
    assert_direct_create(&source, true);
    assert_direct_create(
        &source.replace("inbox: Item[1..2]", "inbox: Item[1]"),
        false,
    );
    assert_direct_create(
        &source.replace("assert untouched.value == 0", "assert untouched.value == 9"),
        false,
    );
    assert_direct_create(
        &repeated_create_update_scene()
            .replace("inbox: Item[0..1]", "inbox: Item[0]")
            .replace("archive: Item[1]", "archive: Item[1..3]"),
        false,
    );
}

#[test]
fn scene_repeated_create_updates_keep_initializers_in_the_pre_state() {
    let source = repeated_create_update_scene()
        .replace("keep: int = 19", "keep: int = 19; seen: bool = false")
        .replace("target: Store<Item>", "target: Store<Item>, source: Store<Item>")
        .replace("target: inbox", "target: inbox, source: archive")
        .replace("{ value = 7; }", "{ value = 7; seen = (exists observed: Item in source | observed.value == 0); } create Item in target { value = 8; }")
        .replace("inbox: Item[0..1]", "inbox: Item[0..2]")
        .replace("then {", "then { assert one i: Item in inbox | i.seen; assert one i: Item in inbox | i.value == 8;");
    assert_direct_create(&source, true);
    assert_direct_create(
        &source.replace("observed.value == 0", "observed.value == 1"),
        false,
    );
    assert_direct_create(
        &source.replace("inbox: Item[0..2]", "inbox: Item[0..1]"),
        false,
    );
}

#[test]
fn scene_repeated_create_updates_forward_receivers_through_helpers() {
    let source = repeated_create_update_scene().replace("command add(a: Item, b: Item)",
        "command add(a: Item, b: Item) = { Items::helper(b, a); } command helper(a: Item, b: Item) = { Items::leaf(b, a); } command leaf(a: Item, b: Item)");
    assert_direct_create(&source, true);
    assert_direct_create(&source.replace("value == 3", "value == 4"), false);
}

#[test]
fn scene_repeated_create_updates_can_skip_or_fire_again_on_the_same_member() {
    let source = repeated_create_update_scene()
        .replace("inbox: Item[0..1]", "inbox: Item[0]")
        .replace("sys.add(old, old)", "sys.add(old, old) {lone}");
    let skipped = format!(
        "{} then {{ assert old.value == 0; }} }}",
        source.split("then {").next().unwrap()
    );
    assert_direct_create(&skipped, true);
    let repeated = repeated_create_update_scene()
        .replace("b.add(2); a.finish()", "b.add(2)")
        .replace(
            "when { sys.add(old, old); }",
            "when { sys.add(old, old); sys.add(old, old); }",
        )
        .replace("inbox: Item[0..1]", "inbox: Item[0..2]")
        .replace("assert old.value == 9", "assert old.value == 6")
        .replace(
            "assert one i: Item in inbox | i.value == 7",
            "assert not (lone i: Item in inbox | i.value == 7)",
        );
    assert_direct_create(&repeated, true);
    assert_direct_create(
        &repeated.replace("inbox: Item[0..2]", "inbox: Item[0..1]"),
        false,
    );
}

#[test]
fn scene_repeated_create_updates_guard_division_by_the_selected_receiver() {
    let source = repeated_create_update_scene()
        .replace("inbox: Item[0..1]", "inbox: Item[1..2]")
        .replace(
            "let old =",
            "let untouched = one Item in inbox where true; let old =",
        )
        .replace(
            "action finish() when value == 3 = { value' = 9; }",
            "action finish() when value > 0 = { value' = (27 / value); }",
        )
        .replace("then {", "then { assert untouched.value == 0;");
    assert_direct_create(&source, true);
}

#[test]
fn scene_repeated_create_updates_work_in_same_step_groups() {
    let source = repeated_create_update_scene()
        .replace("system Items", "entity Log { written: bool = true; } system Logs(logs: Store<Log>) { command write() = { create Log in logs {} } } system Items")
        .replace("given {", "given { store logs: Log[0..1]; let logger = Logs { logs: logs };")
        .replace("when { sys.add(old, old); }", "when { let change = sys.add(old, old); let record = logger.write(); assume change & record; }")
        .replace("then {", "then { assert one l: Log in logs | l.written;");
    assert_direct_create(&source, true);
    assert_direct_create(&source.replace("logs: Log[0..1]", "logs: Log[0]"), false);
}

#[test]
fn scene_repeated_create_updates_preserve_simultaneous_assignments_and_typed_fields() {
    let source = r"
module T;
entity Item {
 identity id; x: int = 1; y: int = 2; enabled: bool = false;
 amount: real = 0.5; sample: float = 0.5f;
 action move() = { x' = y; y' = x; enabled' = not enabled; amount' = (amount + 0.5); sample' = (sample + 0.5f); }
}
system Items(target: Store<Item>) {
 command run(old: Item) = { old.move(); create Item in target {} old.move(); }
}
scene selected {
 given { store archive: Item[1]; store inbox: Item[0..1];
  let old = one Item in archive where true; let sys = Items { target: inbox }; }
 when { sys.run(old); }
 then { assert old.x == 1; assert old.y == 2; assert not old.enabled;
  assert old.amount == 1.5; assert old.sample == 1.5f;
  assert one i: Item in inbox | i.x == 1 and i.y == 2 and not i.enabled; }
}
";
    assert_direct_create(source, true);
    assert_direct_create(
        &source.replace("assert old.x == 1", "assert old.x == 2"),
        false,
    );
}

#[test]
fn scene_repeated_create_updates_single_store_routes_to_smt() {
    let source = repeated_create_update_scene()
        .replace(
            "store archive: Item[1]; store inbox: Item[0..1]",
            "store inbox: Item[1..2]",
        )
        .replace("one Item in archive", "one Item in inbox");
    let ir = super::lower_source_file("repeated_updates_single_store.ab", &source);
    assert!(super::relational::try_check_scene_block_relational(&ir, &ir.scenes[0]).is_none());
    assert_direct_create(&source, true);
    assert_direct_create(
        &source.replace("inbox: Item[1..2]", "inbox: Item[1]"),
        false,
    );
}

fn macro_receiver_scene() -> &'static str {
    r"
module T;
entity Item { done: bool = false; action mark(allowed: bool) when allowed = { done' = true; } }
entity Marker { done: bool = false; action mark(allowed: bool) when allowed = { done' = true; } }
system Items(items: Store<Item>, markers: Store<Marker>) {
 command allow() -> bool = { return true; }
 command mark(Item: Marker) = { let allowed = Items::allow(); Item.mark(allowed); }
}
scene selected {
 given { store items: Item[1]; store markers: Marker[1];
  let item = one Item in items where true; let marker = one Marker in markers where true;
  let sys = Items { items: items, markers: markers }; }
 when { sys.mark(marker); }
 then { assert marker.done; assert not item.done; }
}
"
}

#[test]
fn scene_macro_receiver_parameter_shadows_same_named_entity() {
    assert_direct_create(macro_receiver_scene(), true);
}

#[test]
fn scene_macro_receiver_cannot_mutate_the_same_named_entity_instead() {
    assert_direct_create(
        &macro_receiver_scene().replace(
            "assert marker.done; assert not item.done",
            "assert not marker.done; assert item.done",
        ),
        false,
    );
}

fn macro_receiver_with_another_member_scene() -> String {
    macro_receiver_scene()
        .replace("entity Marker {", "entity Marker { tag: int;")
        .replace("store markers: Marker[1]", "store markers: Marker[2]")
        .replace("let marker = one Marker in markers where true", "let marker = one Marker in markers where marker.tag == 1; let other = one Marker in markers where other.tag == 2")
}

#[test]
fn scene_macro_receiver_cannot_change_an_unselected_member() {
    let source = macro_receiver_with_another_member_scene();
    assert_direct_create(
        &source.replace("then {", "then { assert other.done;"),
        false,
    );
}

#[test]
fn scene_macro_receiver_preserves_other_members_and_parameter_spelling_is_irrelevant() {
    let source = macro_receiver_with_another_member_scene().replace(
        "then {",
        "then { assert not other.done; assert other.tag == 2;",
    );
    assert_direct_create(&source, true);
    assert_direct_create(
        &source
            .replace("Item: Marker", "chosen: Marker")
            .replace("Item.mark(allowed)", "chosen.mark(allowed)"),
        true,
    );
    assert_direct_create(
        &source.replace("assert other.tag == 2", "assert other.tag == 3"),
        false,
    );
}

#[test]
fn scene_macro_receiver_binding_selects_the_member_in_a_later_store_range() {
    let source = macro_receiver_scene()
        .replace(
            "given {",
            "given { store earlier: Marker[1]; let other = one Marker in earlier where true;",
        )
        .replace("then {", "then { assert not other.done;");
    assert_direct_create(&source, true);
    assert_direct_create(
        &source.replace("assert not other.done", "assert other.done"),
        false,
    );
}

#[test]
fn scene_macro_receiver_checks_action_guard_and_optional_skips() {
    let source = macro_receiver_scene().replace("return true", "return false");
    assert_direct_create(&source, false);
    let skipped = source
        .replace("sys.mark(marker)", "sys.mark(marker) {lone}")
        .replace("assert marker.done", "assert not marker.done");
    assert_direct_create(&skipped, true);
    assert_direct_create(
        &skipped.replace("assert not marker.done", "assert marker.done"),
        false,
    );
}

#[test]
fn scene_macro_receiver_remains_bound_when_the_shadowed_type_lacks_the_action() {
    let source = macro_receiver_scene().replace(
        "entity Item { done: bool = false; action mark(allowed: bool) when allowed = { done' = true; } }",
        "entity Item { done: bool = false; }");
    assert_direct_create(&source, true);
}

fn macro_match_receiver_scene() -> String {
    macro_receiver_with_another_member_scene()
        .replace("module T;", "module T; enum Decision = allow | deny;")
        .replace(
            "command allow() -> bool = { return true; }",
            "command decide() -> Decision = { return @allow; }",
        )
        .replace(
            "let allowed = Items::allow(); Item.mark(allowed);",
            "match Items::decide() { allow => { Item.mark(true); } deny => {} }",
        )
        .replace(
            "then {",
            "then { assert not other.done; assert other.tag == 2;",
        )
}

#[test]
fn scene_macro_receiver_match_arms_keep_receiver_types_and_unselected_frames() {
    let source = macro_match_receiver_scene();
    assert_direct_create(&source, true);
    assert_direct_create(
        &source.replace("assert not other.done", "assert other.done"),
        false,
    );
    let no_update = source
        .replace("return @allow", "return @deny")
        .replace("assert marker.done", "assert not marker.done");
    assert_direct_create(&no_update, true);
    assert_direct_create(
        &no_update.replace("assert not marker.done", "assert marker.done"),
        false,
    );
    let through_local = source.replace(
        "match Items::decide()",
        "let decision = Items::decide(); match decision",
    );
    assert_direct_create(&through_local, true);
}

#[test]
fn scene_macro_receiver_distinct_updates_share_the_atomic_frame() {
    let source = macro_receiver_with_another_member_scene()
        .replace(
            "command mark(Item: Marker)",
            "command mark(Item: Marker, second: Marker)",
        )
        .replace(
            "Item.mark(allowed)",
            "Item.mark(allowed); second.mark(allowed)",
        )
        .replace("sys.mark(marker)", "sys.mark(marker, other)")
        .replace("then {", "then { assert other.done; assert other.tag == 2;");
    assert_direct_create(&source, true);
    assert_direct_create(
        &source.replace("assert other.done", "assert not other.done"),
        false,
    );
}

fn choose_create_scene() -> &'static str {
    r"
module T;
entity Item { identity id; value: int = 0; }
system Items(source: Store<Item>, target: Store<Item>) {
 command add(n: int) = {
  choose selected: Item where selected in source and selected.value == 0 {
   create Item in target { value = n; }
  }
 }
}
scene selected {
 given { store archive: Item[1]; store inbox: Item[0..1];
  let old = one Item in archive where true; let sys = Items { source: archive, target: inbox }; }
 when { sys.add(7); }
 then { assert old.value == 0; assert one i: Item in inbox | i.value == 7; }
}
"
}

#[test]
fn scene_choose_create_uses_the_wired_target_and_preserves_the_selected_member() {
    assert_direct_create(choose_create_scene(), true);
}

#[test]
fn scene_choose_create_requires_a_pre_state_match_and_target_capacity() {
    assert_direct_create(
        &choose_create_scene().replace("selected.value == 0", "selected.value == 1"),
        false,
    );
    assert_direct_create(
        &choose_create_scene()
            .replace("archive: Item[1]", "archive: Item[1..3]")
            .replace("inbox: Item[0..1]", "inbox: Item[0]"),
        false,
    );
}

#[test]
fn scene_choose_create_multiple_matches_execute_the_body_once() {
    let source = choose_create_scene()
        .replace("archive: Item[1]", "archive: Item[2]")
        .replace("let old = one Item in archive where true;", "")
        .replace(
            "assert old.value == 0",
            "assert all i: Item in archive | i.value == 0",
        );
    assert_direct_create(&source, true);
    assert_direct_create(
        &source.replace("inbox: Item[0..1]", "inbox: Item[0]"),
        false,
    );
}

#[test]
fn scene_choose_create_cannot_select_from_another_store_or_activate_its_own_source() {
    let source = choose_create_scene()
        .replace("archive: Item[1]", "archive: Item[0]")
        .replace("inbox: Item[0..1]", "inbox: Item[1..2]")
        .replace("let old = one Item in archive where true;", "")
        .replace(
            "assert old.value == 0",
            "assert not (exists i: Item in archive | true)",
        );
    assert_direct_create(&source, false);
    // The create cannot supply the active source member needed by its own choose.
    assert_direct_create(
        &source
            .replace("source: archive", "source: inbox")
            .replace("inbox: Item[1..2]", "inbox: Item[0..1]")
            .replace("selected.value == 0", "selected.value == 7"),
        false,
    );
}

#[test]
fn scene_choose_create_repeated_creates_need_distinct_capacity_and_keep_pre_state_queries() {
    let source = choose_create_scene().replace("value: int = 0", "value: int = 0; seen: bool = false")
        .replace("{ value = n; }", "{ value = n; seen = (not (exists observed: Item in target | true)); } create Item in target { value = (n + 1); seen = (not (exists observed: Item in target | true)); }")
        .replace("inbox: Item[0..1]", "inbox: Item[0..2]")
        .replace("then {", "then { assert all i: Item in inbox | i.seen; assert one i: Item in inbox | i.value == 8;");
    assert_direct_create(&source, true);
    assert_direct_create(
        &source.replace("inbox: Item[0..2]", "inbox: Item[0..1]"),
        false,
    );
}

#[test]
fn scene_choose_create_delegation_preserves_scalar_scopes_and_every_guard() {
    let source = choose_create_scene().replace("command add(n: int) = {",
        "command add(n: int) when n > 0 = { Items::helper(n, 2); } command helper(n: int, delta: int) when n > delta = { Items::leaf(delta, n); } command leaf(delta: int, n: int) when n == 7 = {")
        .replace("selected.value == 0", "selected.value < delta");
    assert_direct_create(&source, true);
    for (from, to) in [
        ("when n > 0", "when n < 0"),
        ("when n > delta", "when n < delta"),
        ("when n == 7", "when n == 8"),
        ("selected.value < delta", "selected.value > delta"),
    ] {
        assert_direct_create(&source.replace(from, to), false);
    }
}

#[test]
fn scene_choose_create_filter_queries_and_initializers_use_the_current_event_pre_state() {
    let source = choose_create_scene().replace(
        "selected.value == 0",
        "selected.value == 0 and not (exists observed: Item in target | true)",
    );
    assert_direct_create(&source, true);
    assert_direct_create(
        &source
            .replace("inbox: Item[0..1]", "inbox: Item[0..2]")
            .replace("when { sys.add(7); }", "when { sys.add(7); sys.add(8); }"),
        false,
    );
    let source = choose_create_scene()
        .replace("inbox: Item[0..1]", "inbox: Item[0..2]")
        .replace("when { sys.add(7); }", "when { sys.add(7); sys.add(8); }")
        .replace(
            "then {",
            "then { assert one i: Item in inbox | i.value == 8;",
        );
    assert_direct_create(&source, true);
}

#[test]
fn scene_choose_create_preserves_existing_target_members() {
    let source = choose_create_scene()
        .replace("inbox: Item[0..1]", "inbox: Item[1..2]")
        .replace(
            "let old =",
            "let untouched = one Item in inbox where true; let old =",
        )
        .replace("then {", "then { assert untouched.value == 0;");
    assert_direct_create(&source, true);
    assert_direct_create(
        &source.replace("assert untouched.value == 0", "assert untouched.value == 7"),
        false,
    );
    assert_direct_create(
        &source.replace("inbox: Item[1..2]", "inbox: Item[1]"),
        false,
    );
}

#[test]
fn scene_choose_create_single_store_uses_smt_and_preserves_capacity() {
    let source = choose_create_scene()
        .replace(
            "store archive: Item[1]; store inbox: Item[0..1]",
            "store inbox: Item[1..2]",
        )
        .replace("one Item in archive", "one Item in inbox")
        .replace("source: archive", "source: inbox");
    let ir = super::lower_source_file("choose_single_store.ab", &source);
    assert!(super::relational::try_check_scene_block_relational(&ir, &ir.scenes[0]).is_none());
    assert_direct_create(&source, true);
    assert_direct_create(
        &source.replace("inbox: Item[1..2]", "inbox: Item[1]"),
        false,
    );
}

#[test]
fn scene_choose_create_can_select_a_different_entity_type() {
    let source = choose_create_scene()
        .replace(
            "entity Item",
            "entity Permit { value: int = 0; } entity Item",
        )
        .replace("source: Store<Item>", "source: Store<Permit>")
        .replace("selected: Item", "selected: Permit")
        .replace("archive: Item[1]", "archive: Permit[1]")
        .replace("one Item in archive", "one Permit in archive");
    assert_direct_create(&source, true);
}

#[test]
fn scene_choose_create_optional_empty_selection_can_skip() {
    let source = choose_create_scene()
        .replace("selected.value == 0", "selected.value == 1")
        .replace("sys.add(7)", "sys.add(7) {lone}")
        .replace(
            "assert one i: Item in inbox | i.value == 7",
            "assert not (exists i: Item in inbox | true)",
        );
    assert_direct_create(&source, true);
}

#[test]
fn scene_choose_create_other_nested_bodies_remain_unsupported() {
    for source in [
        choose_create_scene()
            .replace(
                "value: int = 0;",
                "value: int = 0; action mark() = { value' = 1; }",
            )
            .replace(
                "create Item in target",
                "selected.mark(); create Item in target",
            ),
        choose_create_scene().replace(
            "create Item in target { value = n; }",
            "choose inner: Item where true { create Item in target { value = n; } }",
        ),
        choose_create_scene().replace(
            "choose selected: Item where selected in source and selected.value == 0",
            "for selected: Item",
        ),
        choose_create_scene().replace(
            "command add(n: int) = {",
            "command add(n: int) = { create Item in target { value = n; }",
        ),
        choose_create_scene()
            .replace("when { sys.add(7); }", "when { let made = sys.add(7); }")
            .replace("then {", "then { assert made.value == 7;"),
    ] {
        for backend in ["default", "SMT", "relational"] {
            assert_activation_routing_rejected(&source, backend);
        }
    }
}

fn chosen_initializer_scene() -> &'static str {
    r"
module T;
entity Item { identity id; value: int; tag: int; }
system Items(source: Store<Item>, target: Store<Item>) {
 command copy() = {
  choose selected: Item where selected in source {
   create Item in target { value = selected.value; tag = selected.tag; }
  }
 }
}
scene copied {
 given { store archive: Item[2]; store inbox: Item[0..1];
  let left = one Item in archive where left.value == 3 and left.tag == 30;
  let right = one Item in archive where right.value == 7 and right.tag == 70;
  let sys = Items { source: archive, target: inbox }; }
 when { sys.copy(); }
 then { assert left.value == 3; assert left.tag == 30;
  assert right.value == 7; assert right.tag == 70;
  assert one i: Item in inbox | i.value == 3 and i.tag == 30; }
}
"
}

#[test]
fn scene_chosen_initializers_copy_one_coherent_member() {
    let source = chosen_initializer_scene();
    assert_direct_create(source, true);
    assert_direct_create(
        &source.replace(
            "i.value == 3 and i.tag == 30",
            "i.value == 7 and i.tag == 70",
        ),
        true,
    );
    assert_direct_create(
        &source.replace(
            "i.value == 3 and i.tag == 30",
            "i.value == 3 and i.tag == 70",
        ),
        false,
    );
}

#[test]
fn scene_chosen_initializers_respect_filter_store_offset_and_capacity() {
    let source = chosen_initializer_scene()
        .replace("given {", "given { store earlier: Item[1];")
        .replace(
            "where selected in source",
            "where selected in source and selected.value == 3",
        );
    assert_direct_create(&source, true);
    for (from, to) in [
        (
            "i.value == 3 and i.tag == 30",
            "i.value == 7 and i.tag == 70",
        ),
        ("selected.value == 3", "selected.value == 9"),
        ("inbox: Item[0..1]", "inbox: Item[0]"),
    ] {
        assert_direct_create(&source.replace(from, to), false);
    }
}

#[test]
fn scene_chosen_initializers_share_a_witness_across_repeated_creates() {
    let source = chosen_initializer_scene()
        .replace("inbox: Item[0..1]", "inbox: Item[0..2]")
        .replace("create Item in target { value = selected.value; tag = selected.tag; }",
            "create Item in target { value = selected.value; tag = selected.tag; } create Item in target { value = selected.value; tag = selected.tag; }")
        .replace("assert one i: Item in inbox | i.value == 3 and i.tag == 30",
            "assert all i: Item in inbox | i.value == 3 and i.tag == 30");
    assert_direct_create(&source, true);
    assert_direct_create(
        &source.replace(
            "assert all i: Item in inbox | i.value == 3 and i.tag == 30",
            "assert one i: Item in inbox | i.value == 3; assert one i: Item in inbox | i.value == 7",
        ),
        false,
    );
    assert_direct_create(
        &source.replace("inbox: Item[0..2]", "inbox: Item[0..1]"),
        false,
    );
}

#[test]
fn scene_chosen_initializers_queries_keep_outer_bindings_and_inner_shadowing() {
    let source = chosen_initializer_scene()
        .replace("tag: int; }", "tag: int; seen: bool; }")
        .replace("tag = selected.tag", "tag = selected.tag; seen = (exists other: Item in source | other.tag == selected.tag and selected.value == 3)")
        .replace("i.tag == 30", "i.tag == 30 and i.seen");
    assert_direct_create(&source, true);
    assert_direct_create(
        &source.replace("i.tag == 30 and i.seen", "i.tag == 30 and not i.seen"),
        false,
    );
    assert_direct_create(
        &source.replace(
            "i.value == 3 and i.tag == 30 and i.seen",
            "i.value == 7 and i.tag == 70 and not i.seen",
        ),
        true,
    );
    let shadowed = source.replace(
        "other: Item in source | other.tag == selected.tag and selected.value == 3",
        "selected: Item in source | selected.value == 7",
    );
    assert_direct_create(&shadowed, true);
    assert_direct_create(
        &shadowed.replace(
            "i.value == 3 and i.tag == 30",
            "i.value == 7 and i.tag == 70",
        ),
        true,
    );
}

#[test]
fn scene_chosen_initializers_preserve_identity_boolean_and_enum_values() {
    let source = chosen_initializer_scene()
        .replace("module T;", "module T; enum Kind = first | second;")
        .replace("tag: int; }", "tag: int; origin: identity; flag: bool; kind: Kind; }")
        .replace("left.tag == 30", "left.tag == 30 and left.flag and left.kind == @first")
        .replace("right.tag == 70", "right.tag == 70 and not right.flag and right.kind == @second")
        .replace("tag = selected.tag", "tag = selected.tag; origin = selected.id; flag = selected.flag; kind = selected.kind")
        .replace("i.tag == 30", "i.tag == 30 and i.origin == left.id and i.id != left.id and i.flag and i.kind == @first");
    assert_direct_create(&source, true);
    assert_direct_create(
        &source.replace("i.origin == left.id", "i.origin == right.id"),
        false,
    );
    assert_direct_create(
        &source.replace("i.kind == @first", "i.kind == @second"),
        false,
    );
}

#[test]
fn scene_chosen_initializers_delegation_keeps_scalar_scope_and_guards() {
    let source = chosen_initializer_scene()
        .replace("command copy() = {", "command copy() when true = { Items::helper(2, 5); } command helper(a: int, b: int) when a < b = { Items::leaf(b, a); } command leaf(a: int, b: int) when a == 5 = {")
        .replace("value = selected.value", "value = (selected.value + a - b)")
        .replace("i.value == 3", "i.value == 6");
    assert_direct_create(&source, true);
    for (from, to) in [
        ("when true", "when false"),
        ("when a < b", "when a > b"),
        ("when a == 5", "when a == 2"),
    ] {
        assert_direct_create(&source.replace(from, to), false);
    }
}

#[test]
fn scene_chosen_initializers_single_store_reads_each_event_pre_state() {
    let source = choose_create_scene()
        .replace(
            "store archive: Item[1]; store inbox: Item[0..1]",
            "store inbox: Item[1..3]",
        )
        .replace("one Item in archive", "one Item in inbox")
        .replace("source: archive", "source: inbox")
        .replace("selected.value == 0", "selected.value == n")
        .replace("value = n", "value = (selected.value + 1)")
        .replace("sys.add(7)", "sys.add(0); sys.add(1)")
        .replace("i.value == 7", "i.value == 2");
    let ir = super::lower_source_file("chosen_single_store.ab", &source);
    assert!(super::relational::try_check_scene_block_relational(&ir, &ir.scenes[0]).is_none());
    assert_direct_create(&source, true);
    assert_direct_create(
        &source.replace("sys.add(0); sys.add(1)", "sys.add(1); sys.add(0)"),
        false,
    );
    assert_direct_create(
        &source.replace("inbox: Item[1..3]", "inbox: Item[1..2]"),
        false,
    );
}

#[test]
fn scene_chosen_initializers_empty_other_type_can_skip_but_cannot_fire() {
    let source = choose_create_scene()
        .replace(
            "entity Item",
            "entity Permit { value: int = 0; } entity Item",
        )
        .replace("source: Store<Item>", "source: Store<Permit>")
        .replace("selected: Item", "selected: Permit")
        .replace("archive: Item[1]", "archive: Permit[0]")
        .replace("let old = one Item in archive where true;", "")
        .replace("assert old.value == 0;", "")
        .replace("value = n", "value = (selected.value + n)");
    assert_direct_create(&source, false);
    let skipped = source.replace("sys.add(7)", "sys.add(7) {lone}").replace(
        "assert one i: Item in inbox | i.value == 7",
        "assert not (exists i: Item in inbox | true)",
    );
    assert_direct_create(&skipped, true);
    assert_direct_create(
        &source.replace("archive: Permit[0]", "archive: Permit[1]"),
        true,
    );
}

#[test]
fn scene_chosen_initializers_division_uses_only_the_selected_member() {
    let source = chosen_initializer_scene()
        .replace("right.value == 7", "right.value == 0")
        .replace(
            "where selected in source",
            "where selected in source and selected.value > 0",
        )
        .replace(
            "value = selected.value",
            "value = (selected.tag / selected.value)",
        )
        .replace("i.value == 3", "i.value == 10");
    assert_direct_create(&source, true);
}

#[test]
fn scene_chosen_initializers_same_step_groups_preserve_selection_and_frames() {
    let source = chosen_initializer_scene()
        .replace("scene copied", "entity Flag { set: bool = true; } system Flags(flags: Store<Flag>) { command mark() = { create Flag in flags {} } } scene copied")
        .replace("given {", "given { store flags: Flag[0..1]; let flagger = Flags { flags: flags };")
        .replace("when { sys.copy(); }", "when { let a = sys.copy(); let b = flagger.mark(); assume a & b; }")
        .replace("then {", "then { assert one f: Flag in flags | f.set;");
    assert_direct_create(&source, true);
    assert_direct_create(&source.replace("i.tag == 30", "i.tag == 70"), false);
    assert_direct_create(
        &source.replace("flags: Flag[0..1]", "flags: Flag[0]"),
        false,
    );
}

#[test]
fn scene_chosen_initializers_preserve_existing_target_members() {
    let source = chosen_initializer_scene()
        .replace("inbox: Item[0..1]", "inbox: Item[1..2]")
        .replace("let sys =", "let untouched = one Item in inbox where untouched.value == 9 and untouched.tag == 90; let sys =")
        .replace("then {", "then { assert untouched.value == 9; assert untouched.tag == 90;");
    assert_direct_create(&source, true);
    assert_direct_create(
        &source.replace("assert untouched.value == 9", "assert untouched.value == 3"),
        false,
    );
    assert_direct_create(
        &source.replace("inbox: Item[1..2]", "inbox: Item[1]"),
        false,
    );
}

#[test]
fn scene_chosen_initializers_empty_selection_keeps_payload_enum_types() {
    let source = r"
module T;
enum Kind = number { value: int } | absent;
entity Permit { kind: Kind; }
entity Item { kind: Kind; }
system Items(source: Store<Permit>, target: Store<Item>) {
 command copy() = { choose selected: Permit where selected in source {
  create Item in target { kind = selected.kind; }
 } }
}
scene empty {
 given { store archive: Permit[0]; store inbox: Item[0..1];
  let sys = Items { source: archive, target: inbox }; }
 when { sys.copy() {lone}; }
 then { assert not (exists i: Item in inbox | true); }
}
";
    assert_direct_create(source, true);
    assert_direct_create(&source.replace("sys.copy() {lone}", "sys.copy()"), false);
}

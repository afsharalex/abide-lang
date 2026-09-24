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

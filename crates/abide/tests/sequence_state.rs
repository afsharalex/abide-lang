use serde_json::Value;
use std::process::Command;

fn verify_source(source: &str) -> Value {
    verify_source_using(source, "z3")
}

fn verify_source_using(source: &str, solver: &str) -> Value {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("sequences.ab");
    std::fs::write(&path, source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("verify")
        .arg(path)
        .args(["--solver", solver])
        .args(["--bounded-only", "--timeout", "5", "--report", "json"])
        .arg(dir.path())
        .output()
        .unwrap();
    let json: Value = serde_json::from_str(
        &std::fs::read_to_string(dir.path().join("sequences.report.json"))
            .unwrap_or_else(|err| panic!("{err}: {output:?}")),
    )
    .unwrap();
    assert_eq!(json["diagnostics"], serde_json::json!([]), "{json}");
    json
}

#[test]
fn cli_cvc5_sequence_literals_keep_extensional_equality() {
    let report = verify_source_using(
        r"
fn same(xs: Seq<int>): bool
  requires #xs == 0
  ensures result
{ xs == Seq() }
",
        "cvc5",
    );
    assert_eq!(
        report["results"][0]["kind"], "fn_contract_proved",
        "{report}"
    );
}

#[test]
fn cli_sequence_equality_ignores_storage_outside_its_length() {
    let source = r"
module SequenceEquality;
fn singleton_tail(xs: Seq<int>): Seq<int>
  requires #xs == 1
  ensures result == Seq()
{ Seq::tail(xs) }

fn reconstruct(xs: Seq<int>): Seq<int>
  requires #xs > 0
  ensures result == xs
{ Seq::concat(Seq(xs[0]), Seq::tail(xs)) }
";
    let report = verify_source(source);
    assert_eq!(report["results"].as_array().unwrap().len(), 2, "{report}");
    for result in report["results"].as_array().unwrap() {
        assert_eq!(result["kind"], "fn_contract_proved", "{report}");
    }
    let wrong = source
        .replace("result == Seq()", "result == Seq(19)")
        .replace("Seq(xs[0])", "Seq(xs[0] + 1)");
    let report = verify_source(&wrong);
    for result in report["results"].as_array().unwrap() {
        assert_eq!(result["kind"], "fn_contract_failed", "{report}");
    }
}

#[test]
fn cli_symbolic_sequences_have_nonnegative_lengths() {
    let report = verify_source(
        r"
fn length(xs: Seq<int>): int
  ensures result >= 0
{ #xs }
",
    );
    assert_eq!(
        report["results"][0]["kind"], "fn_contract_proved",
        "{report}"
    );
}

#[test]
fn cli_vm_stack_contracts_prove_and_reject_wrong_arithmetic_and_suffixes() {
    let source = include_str!("fixtures/vm/vm.ab");
    let report = verify_source(source);
    assert_eq!(report["results"].as_array().unwrap().len(), 6, "{report}");
    for result in report["results"].as_array().unwrap() {
        assert_eq!(result["kind"], "fn_contract_proved", "{report}");
    }
    for (correct, wrong) in [
        (
            "Add => Seq::concat(Seq(xs[1] + xs[0])",
            "Add => Seq::concat(Seq(xs[1] - xs[0])",
        ),
        ("Pop => Seq::tail(xs)", "Pop => xs"),
        (
            "Sub => Seq::concat(Seq(xs[1] - xs[0]), Seq::tail(Seq::tail(xs)))",
            "Sub => Seq(xs[1] - xs[0])",
        ),
    ] {
        assert!(source.contains(correct));
        let report = verify_source(&source.replace(correct, wrong));
        let result = report["results"]
            .as_array()
            .unwrap()
            .iter()
            .find(|result| result["name"] == "next_stack" || result["name"] == "fn_next_stack")
            .unwrap_or_else(|| panic!("missing next_stack result: {report}"));
        assert_eq!(result["kind"], "fn_contract_failed", "{report}");
    }
}

#[test]
fn cli_sequence_fields_preserve_types_in_action_guards_and_updates() {
    let source = r"
module SequenceState;
entity Machine {
  code: Seq<int> = Seq(5, 9);
  pc: int = 0;
  consumed: int = 0;
  action tick() when pc < #code = {
    consumed' = code[pc];
    pc' = pc + 1;
  }
}


system Runner(machines: Store<Machine>) {
  command tick() = { choose m: Machine where true { m.tick(); } }
}
scene reads_code {
  given {
    store machines: Machine[1];
    let runner = Runner { machines: machines };
    let m = one Machine in machines;
  }
  when { runner.tick(); }
  then { assert m.pc == 1 and m.consumed == 5 and #m.code == 2; }
}
";
    let report = verify_source(source);
    assert_eq!(report["results"][0]["kind"], "scene_pass", "{report}");
    for wrong in ["m.consumed == 9", "m.consumed == 5 and #m.code == 3"] {
        let report = verify_source(&source.replace("m.consumed == 5", wrong));
        assert_eq!(report["results"][0]["kind"], "scene_fail", "{report}");
        assert!(
            report["results"][0]["reason"]
                .as_str()
                .unwrap()
                .contains("unsatisfiable"),
            "{report}"
        );
    }
}

#[test]
fn cli_empty_enum_sequences_keep_their_declared_element_sort() {
    let source = r"
module EmptySequenceState;
enum Opcode = Push | Halt;
entity Machine {
  code: Seq<Opcode> = Seq();
  action clear() = { code' = Seq(); }
}
system Runner(machines: Store<Machine>) {
  command clear() = { choose m: Machine where true { m.clear(); } }
}
scene cleared {
  given {
    store machines: Machine[1];
    let runner = Runner { machines: machines };
    let m = one Machine in machines;
  }
  when { runner.clear(); }
  then { assert m.code == Seq() and Seq() == m.code and #m.code == 0; }
}
";
    for (ty, initial, clear, nonempty) in [
        ("Seq<Opcode>", "Seq()", "Seq()", "Seq(@Push)"),
        (
            "Seq<Opcode>",
            "Seq(@Push)",
            "if true { Seq() } else { code }",
            "Seq(@Halt)",
        ),
        ("Seq<bool>", "Seq(true, false)", "Seq()", "Seq(true)"),
        ("Seq<Seq<Opcode>>", "Seq(Seq(@Push))", "Seq()", "Seq(Seq())"),
    ] {
        let source = source
            .replace(
                "code: Seq<Opcode> = Seq()",
                &format!("code: {ty} = {initial}"),
            )
            .replace("code' = Seq()", &format!("code' = {clear}"));
        let report = verify_source(&source);
        assert_eq!(report["results"][0]["kind"], "scene_pass", "{report}");
        let impossible = source.replace("m.code == Seq()", &format!("m.code == {nonempty}"));
        let report = verify_source(&impossible);
        assert_eq!(report["results"][0]["kind"], "scene_fail", "{report}");
        assert!(
            report["results"][0]["reason"]
                .as_str()
                .unwrap()
                .contains("unsatisfiable"),
            "{report}"
        );
    }
}

#[test]
fn cli_nested_conditional_helpers_compose_in_entity_transitions() {
    let source = r"
fn magnitude(x: int): int { if x < 0 { 0 - x } else { x } }
fn advance(x: int): int { magnitude(x) + 1 }
entity Counter {
  value: int = -3;
  action tick() = { value' = advance(value); }
}
system Runner(counters: Store<Counter>) {
  command tick() = { choose c: Counter where true { c.tick(); } }
}
scene advances {
  given {
    store counters: Counter[1];
    let runner = Runner { counters: counters };
    let c = one Counter in counters;
  }
  when { runner.tick(); }
  then { assert c.value == 4; }
}
";
    for (initial, expected) in [("-3", "4"), ("5", "6")] {
        let source = source
            .replace("value: int = -3", &format!("value: int = {initial}"))
            .replace("c.value == 4", &format!("c.value == {expected}"));
        let report = verify_source(&source);
        assert_eq!(report["results"][0]["kind"], "scene_pass", "{report}");
        let report =
            verify_source(&source.replace(&format!("c.value == {expected}"), "c.value == 99"));
        assert_eq!(report["results"][0]["kind"], "scene_fail", "{report}");
        assert!(
            report["results"][0]["reason"]
                .as_str()
                .unwrap()
                .contains("unsatisfiable"),
            "{report}"
        );
    }
}

#[test]
fn cli_bounded_checks_accept_resolved_conditional_helper_calls() {
    let source = include_str!("fixtures/conditional_helpers.ab");
    let report = verify_source(source);
    assert_eq!(report["results"][0]["kind"], "checked", "{report}");
    let report = verify_source(&source.replace("c.value >= -3", "c.value <= 4"));
    assert_eq!(report["results"][0]["kind"], "counterexample", "{report}");
}

#[test]
fn cli_cvc5_single_member_scene_preserves_cardinality_constraints() {
    let source = r"entity Counter {
  value: int = 0;
  action tick() = { value' = value + 1; }
}
system Runner(counters: Store<Counter>) {
  command tick() = { choose c: Counter where true { c.tick(); } }
}
scene advances {
  given {
    store counters: Counter[1];
    let runner = Runner { counters: counters };
    let c = one Counter in counters;
  }
  when { runner.tick(); }
  then { assert c.value == 1; }
}
";
    for solver in ["z3", "cvc5"] {
        let report = verify_source_using(source, solver);
        assert_eq!(report["results"][0]["kind"], "scene_pass", "{report}");
        let report = verify_source_using(&source.replace("c.value == 1", "c.value == 99"), solver);
        assert_eq!(report["results"][0]["kind"], "scene_fail", "{report}");
        assert!(
            report["results"][0]["reason"]
                .as_str()
                .unwrap()
                .contains("unsatisfiable"),
            "{report}"
        );
    }
}

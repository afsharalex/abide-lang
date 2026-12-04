use serde_json::Value;
use std::process::Command;

const SEQUENCE: &str = r"
fn replace_at(xs: Seq<int>, i: int, value: int): Seq<int>
  requires i >= 0 and i < #xs
  ensures #result == #xs
  ensures result[i] == value
  ensures all j: int | j >= 0 and j < #xs and j != i implies result[j] == xs[j]
{ xs[i := value] }
";

const RECORD: &str = r"
struct Cell { value: int, reserved: int }
fn replace_value(c: Cell, value: int): Cell
  ensures result.value == value
  ensures result.reserved == c.reserved
{ c[value := value] }
";

fn verify(source: &str, solver: &str) -> Value {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("updates.ab");
    std::fs::write(&path, source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("verify")
        .arg(&path)
        .args(["--solver", solver, "--timeout", "10", "--report", "json"])
        .arg(dir.path())
        .output()
        .unwrap();
    serde_json::from_str(
        &std::fs::read_to_string(dir.path().join("updates.report.json"))
            .unwrap_or_else(|e| panic!("{e}: {output:?}")),
    )
    .unwrap()
}

fn result_kind(report: &Value) -> &str {
    assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
    report["results"][0]["kind"].as_str().unwrap()
}

#[test]
fn sequence_update_proves_exact_replacement_and_frame() {
    for solver in ["z3", "cvc5"] {
        let good = verify(SEQUENCE, solver);
        assert_eq!(result_kind(&good), "fn_contract_proved", "{good}");
        let mutant = verify(
            &SEQUENCE.replace("xs[i := value]", "xs[i := value + 1]"),
            solver,
        );
        assert_eq!(result_kind(&mutant), "fn_contract_failed", "{mutant}");
    }
}

#[test]
fn record_update_preserves_other_fields_and_uses_a_field_label() {
    for solver in ["z3", "cvc5"] {
        let good = verify(RECORD, solver);
        assert_eq!(result_kind(&good), "fn_contract_proved", "{good}");
        let mutant = verify(
            &RECORD.replace("c[value := value]", "c[reserved := value]"),
            solver,
        );
        assert_eq!(result_kind(&mutant), "fn_contract_failed", "{mutant}");
    }
}

#[test]
fn sequence_update_never_proves_an_out_of_bounds_operation() {
    for solver in ["z3", "cvc5"] {
        for expr in [
            "Seq(1)[1 := 7]",
            "Seq(1)[-1 := 7]",
            "Seq(1)[9999999999999999999999999999 := 7]",
        ] {
            let report = verify(
                &format!("fn bad(): Seq<int> ensures #result >= 0 {{ {expr} }}"),
                solver,
            );
            assert_eq!(result_kind(&report), "unprovable", "{report}");
        }
        let post = verify(
            "fn bad_post(xs: Seq<int>): Seq<int> ensures result == xs[0 := 7] { Seq(7) }",
            solver,
        );
        assert_eq!(result_kind(&post), "unprovable", "{post}");
    }
}

#[test]
fn update_types_and_record_labels_are_checked_before_solver_encoding() {
    for source in [
        "fn bad(xs: Seq<int>): Seq<int> { xs[true := 7] }",
        "fn bad(xs: Seq<int>): Seq<int> { xs[0 := true] }",
        "fn bad(m: Map<int, int>): Map<int, int> { m[false := 7] }",
        "struct Cell { value: int } fn bad(c: Cell): Cell { c[missing := 7] }",
        "struct Cell { value: int } fn bad(c: Cell): Cell { c[0 := 7] }",
    ] {
        let report = verify(source, "z3");
        assert!(
            !report["diagnostics"].as_array().unwrap().is_empty(),
            "{report}"
        );
    }
}

#[test]
fn nested_chained_updates_retain_unmodified_values() {
    let source = r"
struct Inner { value: int, reserved: int }
struct Outer { inner: Inner, xs: Seq<int> }
type Snapshot = Outer;
fn edit(s: Snapshot): Snapshot
  requires #s.xs == 2
  ensures result.inner.value == 9
  ensures result.inner.reserved == s.inner.reserved
  ensures result.xs == Seq(3, 8)
{ s[inner := s.inner[value := 9]][xs := s.xs[0 := 3][1 := 8]] }
fn map_update(m: Map<int, int>): Map<int, int>
  ensures result[1] == 9
  ensures 1 in result
  ensures all k: int | k != 1 implies ((k in result) == (k in m))
  ensures all k: int | k != 1 and k in m implies result[k] == m[k]
{ m[1 := 7][1 := 9] }
";
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver);
        assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
        assert_eq!(report["results"].as_array().unwrap().len(), 2, "{report}");
        assert!(
            report["results"]
                .as_array()
                .unwrap()
                .iter()
                .all(|r| r["kind"] == "fn_contract_proved"),
            "{report}"
        );
    }
}

#[test]
fn uniform_updates_work_in_system_checks_and_scenes() {
    let source = include_str!("../../../examples/updates.ab");
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver);
        assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
        for (name, kind) in [
            ("replace_at", "fn_contract_proved"),
            ("replace_value", "fn_contract_proved"),
            ("put", "fn_contract_proved"),
            ("updates_preserve_frames", "checked"),
            ("updates_are_reachable", "scene_pass"),
        ] {
            assert!(
                report["results"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|r| r["name"] == name && r["kind"] == kind),
                "{solver}: {name}: {report}"
            );
        }
        let mutant = verify(&source.replace("cells[1 := 9]", "cells[0 := 9]"), solver);
        assert!(
            mutant["results"]
                .as_array()
                .unwrap()
                .iter()
                .any(|r| r["name"] == "updates_preserve_frames" && r["kind"] == "counterexample"),
            "{mutant}"
        );
        let mutant = verify(
            &source.replace("entry[value := 9]", "entry[reserved := 9]"),
            solver,
        );
        assert!(
            mutant["results"]
                .as_array()
                .unwrap()
                .iter()
                .any(|r| r["name"] == "updates_preserve_frames" && r["kind"] == "counterexample"),
            "{mutant}"
        );
    }
}

#[test]
fn uniform_updates_execute_with_exact_frames() {
    use abide::simulate::SimulationResult;
    use abide::witness::WitnessValue;
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("updates.ab");
    std::fs::write(&path, include_str!("../../../examples/updates.ab")).unwrap();
    let artifact = dir.path().join("trace.json");
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("run")
        .arg(&path)
        .args([
            "--system",
            "Registers",
            "--slots",
            "1",
            "--steps",
            "2",
            "--seed",
            "1",
            "--trace-artifact",
        ])
        .arg(&artifact)
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    let report: Value = serde_json::from_str(&std::fs::read_to_string(&artifact).unwrap()).unwrap();
    let result: SimulationResult =
        serde_json::from_value(report["artifacts"][0]["payload"]["payload"].clone()).unwrap();
    assert_eq!(result.steps_executed, 2);
    let slot = result
        .behavior
        .states()
        .last()
        .unwrap()
        .entity_slots()
        .values()
        .find(|s| s.active())
        .unwrap();
    assert_eq!(
        slot.fields()["cells"],
        WitnessValue::Seq(vec![WitnessValue::Int(3), WitnessValue::Int(9)])
    );
    assert_eq!(slot.fields()["written"], WitnessValue::Bool(true));
    assert_eq!(
        slot.fields()["entry"],
        WitnessValue::Record(std::collections::BTreeMap::from([
            ("value".to_owned(), WitnessValue::Int(9)),
            ("reserved".to_owned(), WitnessValue::Int(7)),
        ]))
    );
    let initial = result.behavior.states()[1]
        .entity_slots()
        .values()
        .find(|s| s.active())
        .unwrap();
    assert_eq!(
        initial.fields()["cells"],
        WitnessValue::Seq(vec![WitnessValue::Int(3), WitnessValue::Int(5)])
    );
}

#[test]
fn record_enum_state_respects_the_declared_domain() {
    for nested in [false, true] {
        let extra = if nested {
            "struct Wrapper { cell: Cell }"
        } else {
            ""
        };
        let ty = if nested { "Wrapper" } else { "Cell" };
        let field = if nested {
            "e.data.cell.status"
        } else {
            "e.data.status"
        };
        let source = format!(
            r"
enum Status = Open | Closed;
struct Cell {{ status: Status, value: int }}
{extra}
entity E {{ data: {ty}; }}
system S(es: Store<E>) {{ command noop() = {{ }} }}
verify valid_cells {{
  assume {{ store es: E[1]; let s = S {{ es: es }}; }}
  assert always all e: E | {field} == @Open or {field} == @Closed;
}}"
        );
        for solver in ["z3", "cvc5"] {
            let report = verify(&source, solver);
            assert_eq!(result_kind(&report), "checked", "{report}");
            // A valid Closed value remains possible: do not overconstrain to Open.
            let false_claim = source.replace(&format!(" or {field} == @Closed"), "");
            let report = verify(&false_claim, solver);
            assert_eq!(result_kind(&report), "counterexample", "{report}");
        }
    }
}

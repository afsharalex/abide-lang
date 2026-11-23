use abide::simulate::SimulationResult;
use abide::witness::WitnessValue;
use serde_json::Value;
use std::process::Command;

#[test]
fn cli_simulation_initializes_and_serializes_ordered_sequence_defaults() {
    let dir = tempfile::tempdir().unwrap();
    let source = dir.path().join("sequences.ab");
    std::fs::write(
        &source,
        r"
enum Op = Push | Halt
entity Buffer {
  items: Seq<int> = Seq(8, -2)
  action replace() { items' = Seq(4, 5) }
}
system Demo(buffers: Store<Buffer>) {
  ready: bool = false
  code: Seq<Op> = Seq(@Push, @Halt)
  empty: Seq<bool> = Seq()
  nested: Seq<Seq<int>> = Seq(Seq(1), Seq())
  command initialize() requires not ready {
    create Buffer {}
    ready' = true
  }
  command step() requires ready {
    choose b: Buffer where true { b.replace() }
  }
}
",
    )
    .unwrap();
    let mut runs = Vec::new();
    for index in 0..2 {
        let trace = dir.path().join(format!("trace{index}.json"));
        let output = Command::new(env!("CARGO_BIN_EXE_abide"))
            .arg("run")
            .arg(&source)
            .args([
                "--system",
                "Demo",
                "--steps",
                "2",
                "--seed",
                "17",
                "--slots",
                "1",
                "--trace-artifact",
            ])
            .arg(&trace)
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
        let json: Value = serde_json::from_str(&std::fs::read_to_string(trace).unwrap()).unwrap();
        let result: SimulationResult =
            serde_json::from_value(json["artifacts"][0]["payload"]["payload"].clone()).unwrap();
        assert_eq!(result.steps_executed, 2);
        let states = result.behavior.states();
        let fields = &states[0].system_fields()["Demo"];
        assert_eq!(fields["empty"], WitnessValue::Seq(vec![]));
        assert_eq!(
            fields["nested"],
            WitnessValue::Seq(vec![
                WitnessValue::Seq(vec![WitnessValue::Int(1)]),
                WitnessValue::Seq(vec![])
            ])
        );
        let WitnessValue::Seq(code) = &fields["code"] else {
            panic!("ordered opcodes")
        };
        assert!(matches!(&code[0], WitnessValue::EnumVariant { variant, .. } if variant == "Push"));
        assert!(matches!(&code[1], WitnessValue::EnumVariant { variant, .. } if variant == "Halt"));
        for (step, expected) in [(1, vec![8, -2]), (2, vec![4, 5])] {
            let active = states[step]
                .entity_slots()
                .values()
                .find(|entity| entity.active())
                .unwrap();
            assert_eq!(
                active.fields()["items"],
                WitnessValue::Seq(expected.into_iter().map(WitnessValue::Int).collect())
            );
        }
        runs.push(result);
    }
    assert_eq!(
        runs[0], runs[1],
        "same seed must reproduce the serialized behavior"
    );
}

#[test]
fn cli_simulation_executes_sequence_helpers_and_empty_tail() {
    let dir = tempfile::tempdir().unwrap();
    let source = dir.path().join("sequence_ops.ab");
    std::fs::write(
        &source,
        r"
fn bump(xs: Seq<int>): Seq<int> {
  Seq::concat(Seq(Seq::head(xs) + 1), Seq::tail(xs))
}
system SequenceRun {
  items: Seq<int> = Seq(4, 8)
  empty_tail: Seq<int> = Seq()
  size: int = 0
  first: int = 0
  empty: bool = true
  command step() {
    items' = bump(items)
    empty_tail' = Seq::tail(empty_tail)
    size' = Seq::length(items)
    first' = Seq::head(items)
    empty' = Seq::empty(items)
  }
}
",
    )
    .unwrap();
    let trace = dir.path().join("trace.json");
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("run")
        .arg(&source)
        .args(["--steps", "2", "--seed", "7", "--trace-artifact"])
        .arg(&trace)
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    let json: Value = serde_json::from_str(&std::fs::read_to_string(trace).unwrap()).unwrap();
    let result: SimulationResult =
        serde_json::from_value(json["artifacts"][0]["payload"]["payload"].clone()).unwrap();
    assert_eq!(result.steps_executed, 2, "{result:?}");
    let fields = &result.behavior.states()[2].system_fields()["SequenceRun"];
    assert_eq!(
        fields["items"],
        WitnessValue::Seq(vec![WitnessValue::Int(6), WitnessValue::Int(8)])
    );
    assert_eq!(fields["empty_tail"], WitnessValue::Seq(vec![]));
    assert_eq!(fields["size"], WitnessValue::Int(2));
    assert_eq!(fields["first"], WitnessValue::Int(5));
    assert_eq!(fields["empty"], WitnessValue::Bool(false));
}

#[test]
fn cli_simulation_matches_shared_vm_cases_with_machine_integer_inputs() {
    let cases: Value = serde_json::from_str(include_str!("fixtures/vm/cases.json")).unwrap();
    let seq = |values: Vec<String>| format!("Seq({})", values.join(", "));
    let ints = |values: &Value, reverse: bool| {
        let mut values = values
            .as_array()
            .unwrap()
            .iter()
            .map(|v| v.as_i64().unwrap().to_string())
            .collect::<Vec<_>>();
        if reverse {
            values.reverse();
        }
        seq(values)
    };
    let mut checked = 0;
    for (reset, collection) in [(false, "cases"), (true, "resetCases")] {
        for case in cases[collection].as_array().unwrap() {
            // Exact arbitrary integers have their own pending acceptance gate.
            if case["name"] == "big_integer" {
                continue;
            }
            let program = case["program"].as_array().unwrap();
            let code = seq(program
                .iter()
                .map(|op| format!("@{}", op["op"].as_str().unwrap()))
                .collect());
            let operands = seq(program
                .iter()
                .map(|op| {
                    op.get("value")
                        .map_or(0, |v| v.as_i64().unwrap())
                        .to_string()
                })
                .collect());
            let initial = &case["initial"];
            let template = include_str!("fixtures/vm/vm.ab")
                .replace(
                    "code: Seq<Instruction> = Seq()",
                    &format!("code: Seq<Instruction> = {code}"),
                )
                .replace(
                    "operands: Seq<int> = Seq()",
                    &format!("operands: Seq<int> = {operands}"),
                )
                .replace("pc: int = 0", &format!("pc: int = {}", initial["pc"]))
                .replace(
                    "stack: Seq<int> = Seq()",
                    &format!("stack: Seq<int> = {}", ints(&initial["stack"], true)),
                );
            let mut scenarios = vec![(&case["expected"], reset)];
            if let Some(replay) = case.get("runExpected") {
                scenarios.push((replay, false));
            }
            for (expected, reset_only) in scenarios {
                let result = run_vm_scenario(&template, case, expected, reset, reset_only);
                assert_vm_result(&result, case, expected, reset_only);
                checked += 1;
            }
        }
    }
    assert_eq!(checked, 21);
}

fn run_vm_scenario(
    template: &str,
    case: &Value,
    expected: &Value,
    reset: bool,
    reset_only: bool,
) -> SimulationResult {
    let dir = tempfile::tempdir().unwrap();
    let source = dir.path().join("vm.ab");
    let reset_command = if reset {
        "command reset() requires phase == 1 { choose m: Machine where true { m.reset() } phase' = 2 }"
    } else {
        ""
    };
    let run_phase = if reset { 2 } else { 1 };
    std::fs::write(
        &source,
        format!(
            "{template}
 system Harness(machines: Store<Machine>) {{
   phase: int = 0
   command initialize() requires phase == 0 {{ create Machine {{}} phase' = 1 }}
   {reset_command}
   command step() requires phase == {run_phase} {{
     choose m: Machine where not m.stopped {{ m.tick() }}
   }}
 }}"
        ),
    )
    .unwrap();
    let ticks = if reset_only {
        0
    } else {
        expected["pc"].as_u64().unwrap()
            - if reset {
                0
            } else {
                case["initial"]["pc"].as_u64().unwrap()
            }
            + 1
    };
    let steps = 1 + u64::from(reset) + ticks;
    let trace = dir.path().join("trace.json");
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("run")
        .arg(&source)
        .args([
            "--system",
            "Harness",
            "--slots",
            "1",
            "--seed",
            "19",
            "--steps",
            &steps.to_string(),
            "--trace-artifact",
        ])
        .arg(&trace)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "case {} reset_only={reset_only}: {output:?}",
        case["name"]
    );
    let json: Value = serde_json::from_str(&std::fs::read_to_string(trace).unwrap()).unwrap();
    let result: SimulationResult =
        serde_json::from_value(json["artifacts"][0]["payload"]["payload"].clone()).unwrap();
    assert_eq!(result.steps_executed as u64, steps, "{}", case["name"]);
    result
}

fn assert_vm_result(result: &SimulationResult, case: &Value, expected: &Value, reset_only: bool) {
    let witness_seq = |values: &Value, reverse: bool| {
        let mut values = values
            .as_array()
            .unwrap()
            .iter()
            .map(|v| WitnessValue::Int(v.as_i64().unwrap()))
            .collect::<Vec<_>>();
        if reverse {
            values.reverse();
        }
        WitnessValue::Seq(values)
    };
    let state = result.behavior.states().last().unwrap();
    let fields = state
        .entity_slots()
        .values()
        .find(|slot| slot.active())
        .unwrap()
        .fields();
    assert_eq!(
        fields["pc"],
        WitnessValue::Int(expected["pc"].as_i64().unwrap()),
        "{}",
        case["name"]
    );
    assert_eq!(
        fields["stack"],
        witness_seq(&expected["stack"], true),
        "{}",
        case["name"]
    );
    assert_eq!(
        fields["output"],
        if reset_only {
            WitnessValue::Seq(vec![])
        } else {
            witness_seq(&expected["output"], false)
        },
        "{}",
        case["name"]
    );
    assert_eq!(fields["stopped"], WitnessValue::Bool(!reset_only));
    assert_eq!(
        fields["ok"],
        WitnessValue::Bool(reset_only || expected["ok"].as_bool().unwrap())
    );
    let created = result.behavior.states()[1]
        .entity_slots()
        .values()
        .find(|slot| slot.active())
        .unwrap();
    for field in ["code", "operands"] {
        assert_eq!(fields[field], created.fields()[field]);
    }
}

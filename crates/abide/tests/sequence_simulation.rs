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

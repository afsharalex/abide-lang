use abide::simulate::SimulationResult;
use abide::witness::WitnessValue;
use serde_json::Value;
use std::process::Command;

#[test]
fn cli_system_record_helpers_read_and_update_one_consistent_state() {
    let source = r"struct Cell { value: int, retained: int }
fn changed(c: Cell): Cell ensures result.value == c.value + 1 and result.retained == c.retained { c[value := c.value + 1] }
system Editing {
 cell: Cell = Cell { value: 0, retained: 7 };
 phase: int = 0;
 observed: int = -1;
 command change() when phase == 0 = { cell' = changed(cell); phase' = 1; }
 command change_leaf() when phase == 1 = { observed' = cell.value; cell.value' = 5; phase' = 2; }
 command change_again() when phase == 2 = { cell' = changed(cell); phase' = 3; }
}
";
    for constructor in [false, true] {
        let source = if constructor {
            source.replace(
                "c[value := c.value + 1]",
                "Cell { value: c.value + 1, retained: c.retained }",
            )
        } else {
            source.to_owned()
        };
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("record_runtime.ab");
        let artifact = dir.path().join("trace.json");
        std::fs::write(&path, source).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_abide"))
            .arg("run")
            .arg(&path)
            .args(["--system", "Editing", "--steps", "3", "--trace-artifact"])
            .arg(&artifact)
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
        let json: Value = serde_json::from_slice(&std::fs::read(&artifact).unwrap()).unwrap();
        let result: SimulationResult =
            serde_json::from_value(json["artifacts"][0]["payload"]["payload"].clone()).unwrap();
        assert_eq!(result.steps_executed, 3);
        assert!(result.violations.is_empty(), "{result:?}");
        for (state, value) in result.behavior.states().iter().zip([0, 1, 5, 6]) {
            let fields = &state.system_fields()["Editing"];
            assert_eq!(fields["cell.value"], WitnessValue::Int(value));
            assert_eq!(fields["cell.retained"], WitnessValue::Int(7));
            assert!(
                !fields.contains_key("cell"),
                "duplicate stale representation: {fields:?}"
            );
        }
        let last = result.behavior.states().last().unwrap();
        assert_eq!(
            last.system_fields()["Editing"]["observed"],
            WitnessValue::Int(1)
        );
    }
}

use abide::simulate::SimulationResult;
use abide::witness::WitnessValue;
use serde_json::Value;
use std::process::Command;

#[test]
fn cli_simulation_promotes_integer_arithmetic_and_serializes_exact_values() {
    let dir = tempfile::tempdir().unwrap();
    let source = dir.path().join("grow.ab");
    std::fs::write(
        &source,
        r"
system Grow {
  value: int = 9223372036854775807;
  command increment() = { value' = value + 1; }
}",
    )
    .unwrap();
    let trace = dir.path().join("trace.json");
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("run")
        .arg(&source)
        .args(["--steps", "2", "--trace-artifact"])
        .arg(&trace)
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    let json: Value = serde_json::from_str(&std::fs::read_to_string(trace).unwrap()).unwrap();
    let result: SimulationResult =
        serde_json::from_value(json["artifacts"][0]["payload"]["payload"].clone()).unwrap();
    assert_eq!(result.steps_executed, 2);
    assert_eq!(
        result.behavior.states()[2].system_fields()["Grow"]["value"],
        WitnessValue::BigInt("9223372036854775809".parse().unwrap())
    );
}

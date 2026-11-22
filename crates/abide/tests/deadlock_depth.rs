use serde_json::Value;
use std::process::Command;

const SOURCE: &str = r"
module BranchingDeadlock
enum Phase = Start | Live | Dead
system Branching {
  phase: Phase = @Start
  command live() requires phase == @Start { phase' = @Live }
  command stop() requires phase == @Start { phase' = @Dead }
  command loop() requires phase == @Live { phase' = @Live }
}
verify safety [depth: 3] {
  assume { let sys = Branching {} no stutter }
  assert always true
}
";

#[test]
fn cli_deadlock_depth_matches_the_actual_witness_length() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("branching.ab");
    std::fs::write(&path, SOURCE).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("verify")
        .arg(path)
        .args(["--bounded-only", "--timeout", "5", "--report", "json"])
        .arg(dir.path())
        .output()
        .unwrap();
    assert!(!output.status.success(), "{output:?}");
    let json: Value = serde_json::from_str(
        &std::fs::read_to_string(dir.path().join("branching.report.json")).unwrap(),
    )
    .unwrap();
    assert_eq!(json["diagnostics"], serde_json::json!([]), "{json}");
    assert_eq!(json["results"].as_array().unwrap().len(), 1, "{json}");
    let result = &json["results"][0];
    assert_eq!(result["kind"], "deadlock", "{result}");
    let behavior =
        &result["evidence"]["payload"]["payload"]["payload"]["payload"]["witness"]["behavior"];
    assert_eq!(behavior["transitions"].as_array().unwrap().len(), 1);
    assert_eq!(behavior["states"].as_array().unwrap().len(), 2);
    assert_eq!(result["step"], 1, "{result}");
}

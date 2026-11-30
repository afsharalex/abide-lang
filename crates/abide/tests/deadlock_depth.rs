use serde_json::Value;
use std::process::Command;

const SOURCE: &str = r"
module BranchingDeadlock;
enum Phase = Start | Live | Dead;
system Branching {
  phase: Phase = @Start;
  command live() when phase == @Start = { phase' = @Live; }
  command stop() when phase == @Start = { phase' = @Dead; }
  command loop() when phase == @Live = { phase' = @Live; }
}
verify safety [depth: 3] {
  assume { let sys = Branching {}; no stutter; }
  assert always true;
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

#[test]
fn cli_symbolic_deadlock_is_not_hidden_by_a_surviving_branch() {
    symbolic_deadlock(&["--bounded-only"]);
}

#[test]
fn cli_symbolic_deadlock_is_not_hidden_by_a_safety_proof() {
    symbolic_deadlock(&["--unbounded-only"]);
}

fn symbolic_deadlock(mode: &[&str]) {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("branching.ab");
    // An unconstrained integer initial field requires symbolic initial states.
    std::fs::write(
        &path,
        SOURCE.replace(
            "phase: Phase = @Start",
            "phase: Phase = @Start;\n  marker: int",
        ),
    )
    .unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("verify")
        .arg(path)
        .args(mode)
        .args(["--timeout", "5", "--report", "json"])
        .arg(dir.path())
        .output()
        .unwrap();
    let json: Value = serde_json::from_str(
        &std::fs::read_to_string(dir.path().join("branching.report.json")).unwrap(),
    )
    .unwrap();
    assert_eq!(json["diagnostics"], serde_json::json!([]), "{json}");
    let result = &json["results"][0];
    assert_eq!(result["kind"], "deadlock", "{result}");
    assert!(!output.status.success(), "{output:?}");
    assert_eq!(result["step"], 1, "{result}");
    let behavior =
        &result["evidence"]["payload"]["payload"]["payload"]["payload"]["witness"]["behavior"];
    assert_eq!(behavior["transitions"].as_array().unwrap().len(), 1);
    assert_eq!(behavior["states"].as_array().unwrap().len(), 2);
    assert_eq!(
        behavior["states"][1]["system_fields"]["Branching"]["phase"]["value"]["variant"],
        "Dead"
    );
    assert_eq!(
        behavior["transitions"][0]["atomic_steps"][0]["command"],
        "stop"
    );
}

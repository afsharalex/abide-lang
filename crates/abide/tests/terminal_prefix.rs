use serde_json::Value;
use std::process::Command;

#[test]
fn cli_checks_terminal_safety_prefixes_without_iterative_deepening() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("terminal.ab");
    std::fs::write(
        &path,
        r"
module TerminalPrefix;
enum Phase = Start | Live | Dead;
system Branching {
  phase: Phase = @Start;
  marker: int;
  command live() when phase == @Start = { phase' = @Live; }
  command stop() when phase == @Start = { phase' = @Dead; }
  command loop() when phase == @Live = { phase' = @Live; }
}
verify safety [depth: 3] {
  assume { let sys = Branching {}; no stutter; }
  assert always phase != @Dead;
}
",
    )
    .unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("verify")
        .arg(path)
        .args([
            "--bounded-only",
            "--no-bmc-iterative-deepening",
            "--timeout",
            "5",
            "--report",
            "json",
        ])
        .arg(dir.path())
        .output()
        .unwrap();
    let json: Value = serde_json::from_str(
        &std::fs::read_to_string(dir.path().join("terminal.report.json")).unwrap(),
    )
    .unwrap();
    assert_eq!(json["diagnostics"], serde_json::json!([]), "{json}");
    assert_eq!(json["results"].as_array().unwrap().len(), 1, "{json}");
    let result = &json["results"][0];
    assert_eq!(result["kind"], "counterexample", "{result}");
    assert!(!output.status.success(), "{output:?}");
    let behavior = &result["evidence"]["payload"]["payload"]["payload"]["payload"]["behavior"];
    assert_eq!(behavior["transitions"].as_array().unwrap().len(), 1);
    assert_eq!(behavior["states"].as_array().unwrap().len(), 2);
}

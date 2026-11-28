use serde_json::Value;
use std::process::Command;

#[test]
fn record_vm_ordered_scenes_retain_exact_outcomes_and_negative_controls() {
    for fixture in [
        include_str!("fixtures/record_vm/demo.ab"),
        include_str!("fixtures/record_vm/reset_and_replay.ab"),
        include_str!("fixtures/record_vm/signed_addition.ab"),
        include_str!("fixtures/record_vm/subtraction.ab"),
    ] {
        for solver in ["z3", "cvc5"] {
            for correct in [true, false] {
                let fixture = if correct {
                    fixture.to_owned()
                } else {
                    fixture
                        .replace("m.state.ok == true", "m.state.ok == false")
                        .replace("assert m.state.pc == 0", "assert m.state.pc == 1")
                };
                let source = format!(
                    "{}{}",
                    include_str!("fixtures/record_vm/functions.ab"),
                    fixture
                );
                let dir = tempfile::tempdir().unwrap();
                let path = dir.path().join("record_vm.ab");
                std::fs::write(&path, source).unwrap();
                let output = Command::new(env!("CARGO_BIN_EXE_abide"))
                    .arg("verify")
                    .arg(&path)
                    .args(["--solver", solver, "--timeout", "15", "--report", "json"])
                    .arg(dir.path())
                    .output()
                    .unwrap();
                let report: Value = serde_json::from_slice(
                    &std::fs::read(dir.path().join("record_vm.report.json"))
                        .unwrap_or_else(|e| panic!("{e}: {output:?}")),
                )
                .unwrap();
                assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
                let results = report["results"].as_array().unwrap();
                assert_eq!(
                    results
                        .iter()
                        .filter(|r| r["kind"] == "fn_contract_proved")
                        .count(),
                    6,
                    "{report}"
                );
                for result in results.iter().filter(|r| r["kind"] != "fn_contract_proved") {
                    assert_eq!(
                        result["kind"],
                        if correct { "scene_pass" } else { "scene_fail" },
                        "{solver}: {report}"
                    );
                }
                assert!(results.len() > 6, "{report}");
            }
        }
    }
}

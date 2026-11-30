use serde_json::Value;
use std::process::Command;

const SOURCE: &str = include_str!("fixtures/record_values.ab");

#[test]
fn cli_keeps_disjoint_branch_records_local() {
    let source = r"struct A { x: int }
struct B { y: int }
fn branch(flag: bool): int ensures result == 1 { if flag { var r = A { x: 1 }; r.x } else { var r = B { y: 1 }; r.y } }";
    for solver in ["z3", "cvc5"] {
        for mutant in [false, true] {
            let dir = tempfile::tempdir().unwrap();
            let path = dir.path().join("branch.ab");
            std::fs::write(
                &path,
                if mutant {
                    source.replace("y: 1", "y: 2")
                } else {
                    source.to_owned()
                },
            )
            .unwrap();
            let output = Command::new(env!("CARGO_BIN_EXE_abide"))
                .arg("verify")
                .arg(&path)
                .args(["--solver", solver, "--timeout", "5", "--report", "json"])
                .arg(dir.path())
                .output()
                .unwrap();
            let report: Value = serde_json::from_str(
                &std::fs::read_to_string(dir.path().join("branch.report.json"))
                    .unwrap_or_else(|e| panic!("{e}: {output:?}")),
            )
            .unwrap();
            assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
            assert_eq!(
                report["results"][0]["kind"],
                if mutant {
                    "fn_contract_failed"
                } else {
                    "fn_contract_proved"
                },
                "{solver}: {report}"
            );
        }
    }
}

#[test]
fn cli_proves_lexical_let_records_and_rejects_changed_projection() {
    let source = r"struct Cell { qty: int }
fn projection(c: Cell): int
 ensures result == c.qty
{ let d = c in d.qty }
";
    for solver in ["z3", "cvc5"] {
        for mutant in [false, true] {
            let dir = tempfile::tempdir().unwrap();
            let path = dir.path().join("locals.ab");
            let source = if mutant {
                source.replace("in d.qty", "in d.qty + 1")
            } else {
                source.to_owned()
            };
            std::fs::write(&path, source).unwrap();
            let output = Command::new(env!("CARGO_BIN_EXE_abide"))
                .arg("verify")
                .arg(&path)
                .args(["--solver", solver, "--timeout", "5", "--report", "json"])
                .arg(dir.path())
                .output()
                .unwrap();
            let report: Value = serde_json::from_str(
                &std::fs::read_to_string(dir.path().join("locals.report.json"))
                    .unwrap_or_else(|e| panic!("{e}: {output:?}")),
            )
            .unwrap();
            assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
            assert_eq!(
                report["results"][0]["kind"],
                if mutant {
                    "fn_contract_failed"
                } else {
                    "fn_contract_proved"
                },
                "{solver}: {report}"
            );
        }
    }
}

#[test]
fn cli_proves_immutable_record_updates_and_rejects_lost_fields() {
    for solver in ["z3", "cvc5"] {
        for lose_code in [false, true] {
            let dir = tempfile::tempdir().unwrap();
            let path = dir.path().join("records.ab");
            let text = if lose_code {
                SOURCE.replace("pc: s.pc + 1, code: s.code", "pc: s.pc + 1, code: Seq()")
            } else {
                SOURCE.to_owned()
            };
            std::fs::write(&path, text).unwrap();
            let output = Command::new(env!("CARGO_BIN_EXE_abide"))
                .arg("verify")
                .arg(&path)
                .args(["--solver", solver, "--timeout", "5", "--report", "json"])
                .arg(dir.path())
                .output()
                .unwrap();
            let report: Value = serde_json::from_str(
                &std::fs::read_to_string(dir.path().join("records.report.json"))
                    .unwrap_or_else(|err| panic!("{err}: {output:?}")),
            )
            .unwrap();
            assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
            let results = report["results"].as_array().unwrap();
            assert_eq!(results.len(), 3, "{report}");
            for result in results {
                let expected = if lose_code && result["name"] == "advance" {
                    "fn_contract_failed"
                } else {
                    "fn_contract_proved"
                };
                assert_eq!(result["kind"], expected, "{report}");
            }
        }
    }
}

#[test]
fn cli_executes_nested_record_construction_and_projection() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("records.ab");
    let trace = dir.path().join("trace.json");
    std::fs::write(&path, SOURCE).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("run")
        .arg(&path)
        .args(["--steps", "2", "--trace-artifact"])
        .arg(&trace)
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    let json: Value = serde_json::from_str(&std::fs::read_to_string(trace).unwrap()).unwrap();
    let result: abide::simulate::SimulationResult =
        serde_json::from_value(json["artifacts"][0]["payload"]["payload"].clone()).unwrap();
    assert_eq!(result.steps_executed, 2);
    assert_eq!(
        result.behavior.states()[2].system_fields()["Counter"]["value"],
        abide::witness::WitnessValue::Int(2)
    );
}

#[test]
fn cli_checks_record_helpers_in_state_updates() {
    for solver in ["z3", "cvc5"] {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("records.ab");
        let source = SOURCE.replace("command step() = {", "command step() when value < 2 = {")
            + r"
verify record_steps [depth: 3] {
  assume { let c = Counter {}; stutter; }
  assert always value <= 2;
}
";
        std::fs::write(&path, source).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_abide"))
            .arg("verify")
            .arg(&path)
            .args([
                "--solver",
                solver,
                "--bounded-only",
                "--timeout",
                "5",
                "--report",
                "json",
            ])
            .arg(dir.path())
            .output()
            .unwrap();
        let report: Value = serde_json::from_str(
            &std::fs::read_to_string(dir.path().join("records.report.json"))
                .unwrap_or_else(|err| panic!("{err}: {output:?}")),
        )
        .unwrap();
        let result = report["results"]
            .as_array()
            .unwrap()
            .iter()
            .find(|r| r["name"] == "record_steps")
            .unwrap();
        assert_eq!(result["kind"], "checked", "{report}");
    }
}

#[test]
fn cli_rejects_malformed_record_values_before_lowering() {
    for (value, reason) in [
        ("Point { x: true }", "expects int"),
        ("Point { y: 1 }", "missing field"),
        ("Point { x: 1, x: 2 }", "duplicate field"),
        ("Point { x: 1, y: 2 }", "unknown field"),
        ("Box { p: Other { x: 1 } }", "expects Point"),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("invalid.ab");
        let source = format!(
            r"struct Point {{ x: int }}
struct Other {{ x: int }}
struct Box {{ p: Point }}
pred bad() = {value} == {value};
"
        );
        std::fs::write(&path, source).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_abide"))
            .arg("elaborate")
            .arg(&path)
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success(), "{output:?}");
        assert!(stderr.contains(reason), "{output:?}");
        assert!(!stderr.contains("panicked"), "{output:?}");
    }
}

#[test]
fn cli_proves_records_with_enum_payload_fields() {
    let source = r"
enum Value = Empty | Data { value: int };
struct Packet { payload: Value }
fn wrap(v: Value): Packet
  ensures result.payload == v
{ Packet { payload: v } }
";
    for solver in ["z3", "cvc5"] {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("payload.ab");
        std::fs::write(&path, source).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_abide"))
            .arg("verify")
            .arg(&path)
            .args(["--solver", solver, "--timeout", "5", "--report", "json"])
            .arg(dir.path())
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
        let report: Value = serde_json::from_str(
            &std::fs::read_to_string(dir.path().join("payload.report.json")).unwrap(),
        )
        .unwrap();
        assert_eq!(
            report["results"][0]["kind"], "fn_contract_proved",
            "{report}"
        );
    }
}

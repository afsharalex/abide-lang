use serde_json::Value;
use std::process::Command;

const SOURCE: &str =
    include_str!("../../abide-verify/tests/fixtures/adversarial/exact_real_literals.ab");

#[test]
fn cli_real_simulation_reads_back_the_exact_minimum_numerator() {
    let dir = tempfile::tempdir().unwrap();
    let source = dir.path().join("real_boundary.ab");
    std::fs::write(
        &source,
        r"
system Numbers {
  x: real = -85070591730234615865843651857942052864.0
  command advance() {
    x' = if x == -85070591730234615865843651857942052864.0 { x + x } else { 0.0 }
  }
}
",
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
    let result: abide::simulate::SimulationResult =
        serde_json::from_value(json["artifacts"][0]["payload"]["payload"].clone()).unwrap();
    assert_eq!(result.steps_executed, 2);
    assert_eq!(result.behavior.states().len(), 3);
    for (state, expected) in result.behavior.states().iter().zip([
        "-85070591730234615865843651857942052864",
        "-170141183460469231731687303715884105728",
        "0",
    ]) {
        assert_eq!(
            state.system_fields()["Numbers"]["x"],
            abide::witness::WitnessValue::Real(expected.to_owned())
        );
    }
}

#[test]
fn cli_real_literals_preserve_small_and_large_decimal_values() {
    for solver in ["z3", "cvc5"] {
        let (report, exit_status) = verify_report(SOURCE, solver);
        assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
        assert_eq!(report["results"].as_array().unwrap().len(), 1, "{report}");
        assert_eq!(
            report["results"][0]["kind"], "fn_contract_proved",
            "{report}"
        );
        assert!(exit_status.success(), "{report}");
        let (report, exit_status) = verify_report(
            &SOURCE.replace("ensures result == true", "ensures result == false"),
            solver,
        );
        assert_eq!(
            report["results"][0]["kind"], "fn_contract_failed",
            "{report}"
        );
        assert!(!exit_status.success(), "{report}");
    }
}

fn verify_report(source: &str, solver: &str) -> (Value, std::process::ExitStatus) {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("exact_reals.ab");
    std::fs::write(&path, source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("verify")
        .arg(&path)
        .args([
            "--bounded-only",
            "--solver",
            solver,
            "--timeout",
            "5",
            "--report",
            "json",
        ])
        .arg(dir.path())
        .output()
        .unwrap();
    let report: Value = serde_json::from_str(
        &std::fs::read_to_string(dir.path().join("exact_reals.report.json")).unwrap(),
    )
    .unwrap();
    (report, output.status)
}

#[test]
fn cli_real_counterexample_preserves_values_and_replays() {
    let source = r"
module ExactRealState
system Numbers {
  correct: bool = true
  command set() { correct' = 0.0000009 == 0.0 or 9007199254740993.25 >= 9007199254740993.5 }
}
verify precision [depth: 1] {
  assume { let numbers = Numbers {} stutter fair Numbers::set }
  assert always correct
}
";
    for solver in ["z3", "cvc5"] {
        let (report, exit_status) = verify_report(source, solver);
        assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
        let result = &report["results"][0];
        assert_eq!(result["kind"], "counterexample", "{report}");
        assert!(!result["evidence"].is_null(), "{report}");
        assert_eq!(result["replay"]["checked"], true, "{report}");
        assert_eq!(result["replay"]["property_violated"], true, "{report}");
        assert!(!exit_status.success(), "{report}");
    }
}

#[test]
fn cli_real_literals_outside_exact_range_are_diagnosed() {
    for literal in [
        format!("{}.0", "9".repeat(400)),
        format!("0.{}1", "0".repeat(40)),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("out_of_range.ab");
        std::fs::write(
            &path,
            format!("module Range fn value(): real {{ {literal} }}"),
        )
        .unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_abide"))
            .arg("emit-ir")
            .arg(path)
            .output()
            .unwrap();
        assert!(!output.status.success());
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            stderr.contains("real literal exceeds the supported exact precision range"),
            "{stderr}"
        );
    }
}

#[test]
fn cli_ir_serializes_real_literals_without_numeric_rounding() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("exact_reals.ab");
    std::fs::write(&path, SOURCE).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("emit-ir")
        .arg(path)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let ir: Value = serde_json::from_slice(&output.stdout).unwrap();
    let mut reals = Vec::new();
    collect_real_literals(&ir, &mut reals);
    for expected in ["0.0000009", "0.1234567", "9007199254740993.25"] {
        assert!(reals.iter().any(|value| value == expected), "{ir}");
    }
}

#[test]
fn cli_real_state_witness_keeps_exact_solver_rationals() {
    let source = r"
module ExactRealWitness
system Numbers {
  x: real = 0.0000009
  command set() { x' = 9007199254740993.25 }
}
verify precision [depth: 1] {
  assume { let numbers = Numbers {} stutter fair Numbers::set }
  assert always (x == 0.0000009)
}
";
    for solver in ["z3", "cvc5"] {
        let (report, exit_status) = verify_report(source, solver);
        assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
        let result = &report["results"][0];
        assert_eq!(result["kind"], "counterexample", "{report}");
        let states = result
            .pointer("/evidence/payload/payload/payload/payload/behavior/states")
            .and_then(Value::as_array)
            .expect("state witness");
        assert_eq!(states.len(), 2, "{report}");
        for (state, rational) in states
            .iter()
            .zip(["(/ 9 10000000)", "(/ 36028797018963973 4)"])
        {
            let value = &state["system_fields"]["Numbers"]["x"];
            assert_eq!(value["kind"], "real", "{report}");
            // Z3 prints integer rational components with .0; cvc5 omits it.
            assert_eq!(
                value["value"].as_str().unwrap().replace(".0", ""),
                rational,
                "{report}"
            );
        }
        assert!(!exit_status.success(), "{report}");
        // Real state fields remain outside the explicit replay domain.
        assert_eq!(result["replay"]["checked"], false, "{report}");
        assert!(
            result["replay"]["error"]
                .as_str()
                .unwrap()
                .contains("unsupported explicit-state field `x`"),
            "{report}"
        );
    }
}

fn collect_real_literals(value: &Value, reals: &mut Vec<String>) {
    match value {
        Value::Object(fields) => {
            if fields.get("tag").and_then(Value::as_str) == Some("Real")
                && fields.contains_key("value")
            {
                reals.push(
                    fields["value"]
                        .as_str()
                        .expect("exact reals are JSON strings")
                        .to_owned(),
                );
            }
            for value in fields.values() {
                collect_real_literals(value, reals);
            }
        }
        Value::Array(values) => {
            for value in values {
                collect_real_literals(value, reals);
            }
        }
        _ => {}
    }
}

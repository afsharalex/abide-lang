use abide::simulate::SimulationResult;
use abide::witness::WitnessValue;
use serde_json::Value;
use std::process::Command;

// Expected values were computed from exact rational binary64 operands, followed
// by one round-to-nearest/ties-to-even conversion; neither production evaluator
// supplies the oracle. The fixture retains the exact rational remainder too.
fn cases() -> Vec<Value> {
    serde_json::from_str(include_str!("fixtures/float_remainder.json")).unwrap()
}

fn verify(source: &str, bounded: bool, expected: &str) {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("remainder.ab");
    std::fs::write(&path, source).unwrap();
    let mut command = Command::new(env!("CARGO_BIN_EXE_abide"));
    command.arg("verify").arg(&path);
    if bounded {
        command.arg("--bounded-only");
    }
    let output = command
        .args(["--solver", "z3", "--timeout", "10", "--report", "json"])
        .arg(dir.path())
        .output()
        .unwrap();
    let report: Value = serde_json::from_str(
        &std::fs::read_to_string(dir.path().join("remainder.report.json"))
            .unwrap_or_else(|error| panic!("{error}: {output:?}")),
    )
    .unwrap();
    assert_eq!(
        report["diagnostics"],
        serde_json::json!([]),
        "{source}\n{report}"
    );
    assert_eq!(report["results"].as_array().unwrap().len(), 1, "{report}");
    assert_eq!(report["results"][0]["kind"], expected, "{source}\n{report}");
    if expected == "unprovable" {
        assert!(
            report["results"][0]["hint"]
                .as_str()
                .unwrap()
                .contains("division/modulo by zero"),
            "{report}"
        );
    }
    assert_eq!(
        output.status.success(),
        matches!(expected, "checked" | "fn_contract_proved"),
        "{report}"
    );
}

#[test]
fn cli_float_remainder_execution_rounds_exact_result_once() {
    let cases = cases();
    let fields = (0..cases.len())
        .map(|i| format!("r{i}: float = 0.0f;"))
        .collect::<Vec<_>>()
        .join("\n");
    let assignments = cases
        .iter()
        .enumerate()
        .map(|(i, case)| {
            format!(
                "r{i}' = ({}) % ({});",
                case["a"].as_str().unwrap(),
                case["b"].as_str().unwrap()
            )
        })
        .collect::<Vec<_>>()
        .join("\n");
    let source = format!("system Numbers {{ {fields}\ncommand set() = {{ {assignments} }} }}");
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("remainder.ab");
    std::fs::write(&path, source).unwrap();
    let trace = dir.path().join("trace.json");
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("run")
        .arg(&path)
        .args(["--steps", "1", "--trace-artifact"])
        .arg(&trace)
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    let json: Value = serde_json::from_str(&std::fs::read_to_string(trace).unwrap()).unwrap();
    let result: SimulationResult =
        serde_json::from_value(json["artifacts"][0]["payload"]["payload"].clone()).unwrap();
    assert_eq!(result.steps_executed, 1);
    for (i, case) in cases.iter().enumerate() {
        let WitnessValue::Float(value) =
            &result.behavior.states()[1].system_fields()["Numbers"][&format!("r{i}")]
        else {
            panic!("not a float")
        };
        assert_eq!(
            value.parse::<f64>().unwrap().to_bits(),
            case["expected_bits"]
                .as_str()
                .unwrap()
                .parse::<u64>()
                .unwrap(),
            "case {i}: {case}, actual {value}"
        );
    }
}

#[test]
fn cli_float_remainder_contracts_use_the_same_operation() {
    for case in cases() {
        let a = case["a"].as_str().unwrap();
        let b = case["b"].as_str().unwrap();
        let expected = case["expected"].as_str().unwrap();
        for body in [
            format!("({a}) % ({b})"),
            format!("var value = {a}; value = value % ({b}); value"),
        ] {
            for (comparison, kind) in [("==", "fn_contract_proved"), ("!=", "fn_contract_failed")] {
                verify(&format!("fn calculate(): float ensures result {comparison} ({expected}) {{ {body} }}"), false, kind);
            }
        }
    }
}

#[test]
fn cli_float_remainder_system_checks_retain_rounded_endpoint() {
    for case in cases() {
        let a = case["a"].as_str().unwrap();
        let b = case["b"].as_str().unwrap();
        let expected = case["expected"].as_str().unwrap();
        for (comparison, kind) in [("==", "checked"), ("!=", "counterexample")] {
            let source = format!("system Numbers {{ x: float = {a};\nready: bool = false;\ncommand set() = {{ x' = x % ({b}); ready' = true; }} }}\nverify remainder [depth: 1] {{ assume {{ let numbers = Numbers {{}}; stutter; }} assert always (ready implies x {comparison} ({expected})); }}");
            verify(&source, true, kind);
        }
    }
}

#[test]
fn cli_float_remainder_special_values_and_zero_domain_are_explicit() {
    let infinity = format!("{}.0f", "9".repeat(400));
    for (a, b) in [
        (infinity.as_str(), "1.0f"),
        ("1.0f", infinity.as_str()),
        ("0.0f / 0.0f", "1.0f"),
        ("1.0f", "0.0f / 0.0f"),
    ] {
        for (comparison, kind) in [("!=", "fn_contract_proved"), ("==", "fn_contract_failed")] {
            verify(
                &format!(
                    "fn calculate(): float ensures result {comparison} result {{ ({a}) % ({b}) }}"
                ),
                false,
                kind,
            );
        }
    }
    for zero in ["0.0f", "-0.0f"] {
        verify(
            &format!("fn calculate(): float ensures result == result {{ 1.0f % ({zero}) }}"),
            false,
            "unprovable",
        );
    }
}

use serde_json::Value;
use std::process::{Command, ExitStatus};

const SOURCE: &str = include_str!("../../abide-verify/tests/fixtures/adversarial/float_state.ab");

fn collect_float_literal_values(json: &Value, out: &mut Vec<Value>) {
    match json {
        Value::Object(fields) => {
            if fields.get("tag").and_then(Value::as_str) == Some("Float") {
                if let Some(value) = fields.get("value") {
                    out.push(value.clone());
                }
            }
            for value in fields.values() {
                collect_float_literal_values(value, out);
            }
        }
        Value::Array(items) => {
            for value in items {
                collect_float_literal_values(value, out);
            }
        }
        _ => {}
    }
}

#[test]
fn cli_float_ir_export_preserves_infinity_without_losing_finite_numbers() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("float_export.ab");
    std::fs::write(
        &path,
        format!(
            r"fn huge(): float {{ {}.0f }}
fn half(): float {{ 0.5f }}",
            "9".repeat(400)
        ),
    )
    .unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("emit-ir")
        .arg(&path)
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    let json: Value = serde_json::from_slice(&output.stdout).unwrap();
    let mut literals = Vec::new();
    collect_float_literal_values(&json, &mut literals);
    assert_eq!(literals.len(), 2, "{json}");
    assert!(
        literals.contains(&serde_json::json!({
            "binary64_bits": f64::INFINITY.to_bits().to_string()
        })),
        "{json}"
    );
    assert!(literals.contains(&serde_json::json!(0.5)), "{json}");
    let _: abide::ir::types::IRProgram =
        serde_json::from_value(json).expect("export must be readable");
}

fn verify_report(source: &str, solver: &str) -> (Value, ExitStatus) {
    verify_report_mode(source, solver, true)
}

fn verify_report_mode(source: &str, solver: &str, bounded: bool) -> (Value, ExitStatus) {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("float_state.ab");
    std::fs::write(&path, source).unwrap();
    let mut command = Command::new(env!("CARGO_BIN_EXE_abide"));
    command.arg("verify").arg(&path);
    if bounded {
        command.arg("--bounded-only");
    }
    let output = command
        .args(["--solver", solver, "--timeout", "5", "--report", "json"])
        .arg(dir.path())
        .output()
        .unwrap();
    let report = std::fs::read_to_string(dir.path().join("float_state.report.json"))
        .unwrap_or_else(|error| {
            panic!(
                "missing report: {error}; {}",
                String::from_utf8_lossy(&output.stderr)
            )
        });
    let report: Value = serde_json::from_str(&report).unwrap();
    assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
    assert_eq!(report["results"].as_array().unwrap().len(), 1, "{report}");
    (report, output.status)
}

#[test]
fn cli_float_state_uses_binary64_and_requires_exact_verdicts() {
    let (report, status) = verify_report(SOURCE, "z3");
    assert_eq!(report["results"][0]["kind"], "checked", "{report}");
    assert_eq!(report["results"][0]["depth"], 1, "{report}");
    assert!(status.success(), "{report}");
    let (report, status) = verify_report(&SOURCE.replace("x != 0.3f", "x == 0.3f"), "z3");
    assert_eq!(report["results"][0]["kind"], "counterexample", "{report}");
    assert!(!report["results"][0]["evidence"].is_null(), "{report}");
    assert!(!status.success(), "{report}");
}

#[test]
fn cli_tiny_float_comparison_cannot_false_pass_through_explicit_rounding() {
    let source = r"
module FloatComparison;
system Numbers {
  correct: bool = true;
  command set() = { correct' = 0.0000009f == 0.0f; }
}
verify tiny_float [depth: 1] {
  assume { let numbers = Numbers {}; stutter; }
  assert always correct;
}
";
    let (report, status) = verify_report(source, "z3");
    assert_eq!(report["results"][0]["kind"], "counterexample", "{report}");
    assert!(!status.success(), "{report}");
}

fn assert_checked_and_false_twin(source: &str) {
    let (report, status) = verify_report(source, "z3");
    assert_eq!(report["results"][0]["kind"], "checked", "{report}");
    assert!(status.success(), "{report}");
    let (report, status) = verify_report(&source.replace("!= 0.3f", "== 0.3f"), "z3");
    assert_eq!(report["results"][0]["kind"], "counterexample", "{report}");
    assert!(!status.success(), "{report}");
}

#[test]
fn cli_float_step_parameters_preserve_binary64_values() {
    let source = SOURCE
        .replace(
            "command set()",
            "command set(amount: float) when amount == 0.1f",
        )
        .replace("x' = 0.1f + 0.2f", "x' = amount + 0.2f");
    assert_checked_and_false_twin(&source);
}

#[test]
fn cli_float_entity_fields_and_action_parameters_preserve_binary64_values() {
    let source = r"
module FloatEntity;
entity Cell {
  x: float = 0.0f;
  action set(amount: float) = { x' = amount; }
}
system Numbers(cells: Store<Cell>[1]) {
  command set(amount: float) when amount == 0.1f = {
    choose c: Cell where true { c.set(amount + 0.2f); }
  }
}
verify binary64_sum [depth: 1] {
  assume { store cells: Cell[1]; let numbers = Numbers { cells: cells }; stutter; }
  assert always all c: Cell | c.x == 0.0f or c.x != 0.3f;
}
";
    assert_checked_and_false_twin(source);
}

#[test]
fn cli_float_extern_arguments_retain_tiny_values() {
    let source = r"
module FloatExtern;
extern Gateway { command send(amount: float); may send {} }
system Client {
  dep Gateway;
  sent: bool = false;
  command work() = { Gateway::send(0.0000009f); sent' = true; }
}
verify arguments [depth: 1] {
  assume { let client = Client {}; stutter; }
  assert always (sent implies ((saw Gateway::send(0.0000009f)) and not (saw Gateway::send(0.0f))));
}
";
    let (report, status) = verify_report(source, "z3");
    assert_eq!(report["results"][0]["kind"], "checked", "{report}");
    assert!(status.success(), "{report}");
    let source = source.replace(
        "(sent implies ((saw Gateway::send(0.0000009f)) and not (saw Gateway::send(0.0f))))",
        "not sent",
    );
    let (report, status) = verify_report(&source, "z3");
    assert_eq!(report["results"][0]["kind"], "counterexample", "{report}");
    assert!(
        report["results"][0]["evidence"]
            .to_string()
            .contains("0.0000009"),
        "{report}"
    );
    assert!(!status.success(), "{report}");
}

#[test]
fn cli_float_nan_can_be_stored_and_signed_zero_is_preserved() {
    let source = SOURCE
        .replace("0.1f + 0.2f", "0.0f / 0.0f")
        .replace("(x == 0.0f or x != 0.3f)", "(x == x)");
    let (report, status) = verify_report(&source, "z3");
    assert_eq!(report["results"][0]["kind"], "counterexample", "{report}");
    assert!(
        report["results"][0]["evidence"].to_string().contains("NaN"),
        "{report}"
    );
    assert!(!status.success(), "{report}");
    let source = SOURCE
        .replace("x: float = 0.0f", "x: float = 0.0f / (0.0f - 1.0f)")
        .replace("x' = 0.1f + 0.2f", "x' = x")
        .replace("(x == 0.0f or x != 0.3f)", "(x != 0.0f)");
    let (report, status) = verify_report(&source, "z3");
    assert_eq!(report["results"][0]["kind"], "counterexample", "{report}");
    assert!(!status.success(), "{report}");
    assert!(
        report["results"][0]["evidence"]
            .to_string()
            .contains("\"value\":\"-0\""),
        "{report}"
    );
}

#[test]
fn cli_default_float_verification_does_not_prove_real_arithmetic() {
    let (report, status) =
        verify_report_mode(&SOURCE.replace("x != 0.3f", "x == 0.3f"), "z3", false);
    assert_eq!(report["results"][0]["kind"], "counterexample", "{report}");
    assert!(!status.success(), "{report}");
}

#[test]
fn cli_forced_cvc5_float_is_explicitly_unsupported() {
    let (report, status) = verify_report(SOURCE, "cvc5");
    assert_eq!(report["results"][0]["kind"], "unprovable", "{report}");
    let hint = report["results"][0]["hint"].as_str().unwrap();
    assert!(hint.contains("float") && hint.contains("cvc5"), "{report}");
    assert!(!status.success(), "{report}");
}

#[test]
fn cli_float_aggregates_report_unsupported_without_panicking() {
    for kind in ["sum", "product", "min", "max"] {
        for body in ["0.1f + 0.2f", "0.0f / 0.0f", "0.0f / (0.0f - 1.0f)"] {
            // Store special values first so this exercises aggregate encoding,
            // independently of division well-definedness in assertions.
            let source = SOURCE
                .replace("x: float = 0.0f", &format!("x: float = {body}"))
                .replace("x' = 0.1f + 0.2f", "x' = x")
                .replace(
                    "(x == 0.0f or x != 0.3f)",
                    &format!("(({kind} b: bool | x) == 0.3f)"),
                );
            let (report, status) = verify_report(&source, "z3");
            assert_eq!(report["results"][0]["kind"], "unprovable", "{report}");
            assert!(
                report["results"][0]["hint"]
                    .as_str()
                    .unwrap()
                    .contains("float aggregates are not supported"),
                "{report}"
            );
            assert!(!status.success(), "{report}");
        }
    }
}

#[test]
fn cli_float_entity_aggregate_reports_unsupported() {
    let source = r"
module FloatAggregate;
entity Cell { x: float = 0.1f + 0.2f; }
system Numbers(cells: Store<Cell>[1]) {}
verify aggregate [depth: 1] {
  assume { store cells: Cell[1]; let numbers = Numbers { cells: cells }; stutter; }
  assert always ((sum c: Cell | c.x) == 0.3f);
}
";
    let (report, status) = verify_report(source, "z3");
    assert_eq!(report["results"][0]["kind"], "unprovable", "{report}");
    assert!(
        report["results"][0]["hint"]
            .as_str()
            .unwrap()
            .contains("float aggregates are not supported"),
        "{report}"
    );
    assert!(!status.success(), "{report}");
}

#[test]
fn public_chc_float_state_reports_unsupported() {
    use abide::ir::types::{IRExpr, IRType, LitVal};
    use abide::verify::{context::VerifyContext, ic3};
    use std::collections::HashMap;

    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("float_chc.ab");
    std::fs::write(
        &path,
        r"module FloatChc;
entity Cell { x: float = 0.1f + 0.2f; }",
    )
    .unwrap();
    let lowered = abide::driver::lower_files(&[path]).unwrap();
    assert!(lowered.diagnostics.is_empty(), "{:?}", lowered.diagnostics);
    let ir = lowered.ir_program;
    let vctx = VerifyContext::try_from_ir(&ir).expect("valid test context");
    let property = IRExpr::BinOp {
        op: "OpEq".to_owned(),
        left: Box::new(IRExpr::Var {
            name: "x".to_owned(),
            ty: IRType::Float,
            span: None,
        }),
        right: Box::new(IRExpr::Lit {
            ty: IRType::Float,
            value: LitVal::Float { value: 0.3 },
            span: None,
        }),
        ty: IRType::Bool,
        span: None,
    };
    let slots = HashMap::from([(ir.entities[0].name.clone(), 2)]);
    for result in [
        ic3::try_ic3_single_entity(&ir.entities[0], &vctx, &property, 1000),
        ic3::try_ic3_multi_slot(&ir.entities[0], &vctx, &property, 2, 1000),
        ic3::try_ic3_system(&ir, &vctx, &[], &property, &slots, 1000),
        ic3::try_ic3_liveness(ic3::Ic3LivenessInput {
            ir: &ir,
            vctx: &vctx,
            system_names: &[],
            slots_per_entity: &slots,
            timeout_ms: 1000,
            monitor: ic3::LivenessMonitorInput {
                trigger: &property,
                response: &property,
                entity_var: None,
                entity_name_for_binding: None,
                fair_events: &[],
                is_oneshot: true,
                target_slot: None,
            },
        }),
    ] {
        assert!(
            matches!(&result, ic3::Ic3Result::Unknown(reason) if reason.contains("float is not supported by the CHC encoder")),
            "{result:?}"
        );
    }
}

#[test]
fn cli_ieee_division_is_defined_in_assertions_and_contracts() {
    let source = r"
system Numbers { command idle() = {} }
verify ieee_division [depth: 1] {
  assume { let numbers = Numbers {}; stutter; }
  assert always ((0.0f / 0.0f) != (0.0f / 0.0f));
}
";
    let (report, status) = verify_report(source, "z3");
    assert_eq!(report["results"][0]["kind"], "checked", "{report}");
    assert!(status.success());
    let (report, status) = verify_report(
        "fn nan(): float ensures result != result { 0.0f / 0.0f }",
        "z3",
    );
    assert_eq!(
        report["results"][0]["kind"], "fn_contract_proved",
        "{report}"
    );
    assert!(status.success());
    for (ty, zero) in [("int", "0"), ("real", "0.0")] {
        let source = format!(
            r"
system Numbers {{ divisor: {ty} = {zero}; command idle() = {{}} }}
verify undefined_division [depth: 1] {{
  assume {{ let numbers = Numbers {{}}; stutter; }}
  assert always (1 / divisor == 0);
}}
"
        );
        let (report, status) = verify_report(&source, "z3");
        assert_eq!(report["results"][0]["kind"], "unprovable", "{report}");
        assert!(!status.success());
        assert!(
            report["results"][0]["hint"]
                .as_str()
                .unwrap()
                .contains("division"),
            "{report}"
        );
    }
    let source = source.replace(
        "((0.0f / 0.0f) != (0.0f / 0.0f))",
        "((sum b: bool | 0.0f / 0.0f) == 0.0f)",
    );
    let (report, status) = verify_report(&source, "z3");
    assert_eq!(report["results"][0]["kind"], "unprovable", "{report}");
    assert!(!status.success());
    let hint = report["results"][0]["hint"].as_str().unwrap();
    assert!(
        hint.contains("float") && !hint.contains("non-zero divisor"),
        "{hint}"
    );
}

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

fn replay_violation(source: &str) {
    let (report, status) = verify_report(source, "z3");
    let result = &report["results"][0];
    assert_eq!(result["kind"], "counterexample", "{source}: {report}");
    assert!(!status.success());
    assert_eq!(
        result["replay"]["checked"], true,
        "{source}: {}",
        result["replay"]
    );
    assert_eq!(
        result["replay"]["property_violated"], true,
        "{source}: {}",
        result["replay"]
    );
}

#[test]
fn cli_float_replay_preserves_rounding_and_exceptional_values() {
    for (body, claim) in [
        ("0.1f + 0.2f", "x == 0.0f or x == 0.3f"),
        ("0.0f / 0.0f", "x == x"),
        ("-0.0f", "1.0f / x > 0.0f"),
        ("1.0f / 0.0f", "x - x == 0.0f"),
        ("-0.00000000000000001f % 1.0f", "x < 1.0f"),
    ] {
        replay_violation(
            &SOURCE
                .replace("0.1f + 0.2f", body)
                .replace("x == 0.0f or x != 0.3f", claim),
        );
    }
}

#[test]
fn cli_float_replay_checks_parameters_entity_state_and_extern_calls() {
    replay_violation(
        r"entity Cell { x: float = 0.0f; action set(value: float) = { x' = value; } }
system Numbers(cells: Store<Cell>) { command set(c: Cell, value: float) when value == 0.0000009f = { c.set(value); } }
verify tiny [depth: 1] { assume { store cells: Cell[1]; let n = Numbers { cells: cells }; stutter; } assert always (all c: Cell | c.x == 0.0f); }",
    );
    replay_violation(
        r"extern Quote { command quote(value: float) -> float; may quote { return value; return -value; } }
system Client { dep Quote; x: float = 0.0f; command step(value: float) when value == 0.5f = { let answer = Quote::quote(value); x' = answer; } }
verify exact [depth: 1] { assume { let client = Client {}; stutter; } assert always (x >= 0.0f); }",
    );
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

fn fold_claim(source: &str, true_claim: &str, false_claim: &str) {
    let positive = source.replace("CLAIM", true_claim);
    let negative = source.replace("CLAIM", false_claim);
    let (report, status) = verify_report(&positive, "z3");
    assert_eq!(
        report["results"][0]["kind"], "checked",
        "{positive}: {report}"
    );
    assert!(status.success());
    replay_violation(&negative);
}

#[test]
fn cli_float_aggregates_preserve_ieee_values_and_replay() {
    for kind in ["sum", "product", "min", "max"] {
        for body in ["0.1f + 0.2f", "0.0f / 0.0f", "0.0f / (0.0f - 1.0f)"] {
            let source = SOURCE
                .replace("x: float = 0.0f", &format!("x: float = {body}"))
                .replace("x' = 0.1f + 0.2f", "x' = x")
                .replace("(x == 0.0f or x != 0.3f)", "CLAIM");
            let fold = format!("({kind} b: bool | x)");
            let expected = match (body, kind) {
                ("0.0f / 0.0f", _) => format!("({fold} != {fold})"),
                ("0.1f + 0.2f", "sum") => format!("({fold} == 0.6000000000000001f)"),
                ("0.1f + 0.2f", "product") => format!("({fold} == 0.09000000000000002f)"),
                ("0.1f + 0.2f", _) => format!("({fold} == 0.30000000000000004f)"),
                (_, _) => format!("({fold} == 0.0f)"),
            };
            fold_claim(&source, &expected, &format!("({fold} == 0.3f)"));
        }
    }
}

#[test]
fn cli_float_entity_aggregate_uses_only_active_slots() {
    let source = r"
module FloatAggregate;
entity Cell { x: float = 0.1f + 0.2f; }
system Numbers(cells: Store<Cell>[1]) {}
verify aggregate [depth: 1] {
  assume { store cells: Cell[1]; let numbers = Numbers { cells: cells }; stutter; }
  assert always ((sum c: Cell | c.x) CLAIM);
}
";
    fold_claim(source, "== 0.30000000000000004f", "== 0.3f");
}

#[test]
fn cli_float_conditional_comparisons_use_ieee_equality() {
    for (left, right, equal) in [
        ("0.0f / 0.0f", "0.0f / 0.0f", false),
        ("0.0f", "-0.0f", true),
        ("1.0f", "1.0f", true),
    ] {
        for op in ["==", "!="] {
            let source = format!("fn test(b: bool): bool requires b ensures result {{ (if b {{ {left} }} else {{ 1.0f }}) {op} (if b {{ {right} }} else {{ 1.0f }}) }}");
            let (report, status) = verify_report(&source, "z3");
            let passes = equal == (op == "==");
            assert_eq!(
                report["results"][0]["kind"],
                if passes {
                    "fn_contract_proved"
                } else {
                    "fn_contract_failed"
                },
                "{source}: {report}"
            );
            assert_eq!(status.success(), passes);
        }
    }
}

#[test]
fn cli_float_symbolic_fold_replays_supplied_initial_state() {
    // A constrained, non-default field excludes automatic graph enumeration.
    let source = SOURCE
        .replace("x: float = 0.0f", "x: float where $ == 0.0f")
        .replace(
            "(x == 0.0f or x != 0.3f)",
            "(x == 0.0f or (sum b: bool | x) CLAIM)",
        );
    fold_claim(&source, "== 0.6000000000000001f", "== 0.6f");
    let (report, status) = verify_report(
        "fn fold(): float ensures result == 0.0f { sum b: bool | 1.0f % 0.0f }",
        "z3",
    );
    assert!(!status.success());
    assert_eq!(report["results"][0]["kind"], "unprovable", "{report}");
    assert!(
        report["results"][0]["hint"]
            .as_str()
            .unwrap()
            .contains("non-zero"),
        "{report}"
    );
}

#[test]
fn cli_float_aggregate_contracts_fix_order_identities_zero_and_nan() {
    for claim in [
        "(sum b: bool in Set() | 1.0f) == 0.0f",
        "(product b: bool in Set() | 0.0f) == 1.0f",
        "(sum b: bool in Set(false) | if b { 0.0f / 0.0f } else { 0.25f }) == 0.25f",
        "1.0f / (min b: bool | if b { -0.0f } else { 0.0f }) < 0.0f",
        "1.0f / (max b: bool | if b { 0.0f } else { -0.0f }) > 0.0f",
        "(max b: bool | if b { 0.0f / 0.0f } else { 2.0f }) != 2.0f",
        "(min b: bool | if b { 2.0f } else { 0.0f / 0.0f }) != 2.0f",
        "(sum k: Key | if k == @A { 1.0f } else { if k == @Z { 10000000000000000.0f } else { -10000000000000000.0f } }) == 1.0f",
    ] {
        for (post, kind) in [("result", "fn_contract_proved"), ("not result", "fn_contract_failed")] {
            let src = format!("enum Key = Z | B | A;\nfn fold(): bool ensures {post} {{ {claim} }}");
            let (report, status) = verify_report(&src, "z3");
            assert_eq!(report["results"][0]["kind"], kind, "{src}: {report}");
            assert_eq!(status.success(), post == "result");
        }
    }
}

#[test]
fn cli_float_extrema_require_a_nonempty_domain() {
    for kind in ["min", "max"] {
        let src = format!(
            "fn fold(): bool ensures result {{ ({kind} b: bool in Set() | 1.0f) == 1.0f }}"
        );
        let (report, status) = verify_report(&src, "z3");
        assert_eq!(report["results"][0]["kind"], "unprovable", "{report}");
        assert!(
            report["results"][0]["hint"]
                .as_str()
                .unwrap()
                .contains("nonempty"),
            "{report}"
        );
        assert!(!status.success());
    }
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
    replay_violation(&source);
}

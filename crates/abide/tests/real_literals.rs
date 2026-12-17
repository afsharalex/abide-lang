use serde_json::Value;
use std::process::Command;

const SOURCE: &str =
    include_str!("../../abide-verify/tests/fixtures/adversarial/exact_real_literals.ab");

#[test]
fn cli_real_initial_assumption_argument_and_update_replay_together() {
    let source = r"system Account {
        balance: real;
        delta: real = 0.0;
        command apply(x: real) when x == 1.0 / 3.0 = {
            balance' = balance - x;
            delta' = x;
        }
    }
    verify exact [depth: 1] {
        assume { let a = Account {}; assume balance == 1.0 / 2.0; stutter; }
        assert always (balance >= 0.5);
    }";
    for solver in ["z3", "cvc5"] {
        let (report, status) = verify_report(source, solver);
        assert!(!status.success(), "{report}");
        assert_eq!(report["diagnostics"], serde_json::json!([]));
        let result = &report["results"][0];
        assert_eq!(result["kind"], "counterexample", "{report}");
        assert_eq!(result["replay"]["steps"], 1);
        assert_eq!(result["replay"]["checked"], true, "{report}");
        assert_eq!(result["replay"]["property_violated"], true);
        let safe = source.replace("balance >= 0.5", "balance + delta == 0.5");
        let (report, status) = verify_report(&safe, solver);
        assert!(status.success(), "{report}");
        assert_eq!(report["results"][0]["kind"], "checked", "{report}");
    }
}

#[test]
fn cli_exact_real_external_arguments_and_both_outcomes_replay() {
    for relation in [">=", "<="] {
        let source = format!(
            r"extern Quote {{ command quote(value: real) -> real; may quote {{ return value; return -value; }} }}
system Client {{ dep Quote; x: real = 0.0; command step(value: real) when value == 1.0 / 3.0 = {{ let answer = Quote::quote(value); x' = answer; }} }}
verify exact [depth: 1] {{ assume {{ let client = Client {{}}; stutter; }} assert always (x {relation} 0.0); }}"
        );
        for solver in ["z3", "cvc5"] {
            let (report, status) = verify_report(&source, solver);
            assert!(!status.success(), "{report}");
            assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
            let result = &report["results"][0];
            assert_eq!(result["kind"], "counterexample", "{report}");
            assert_eq!(result["replay"]["checked"], true, "{report}");
            assert_eq!(result["replay"]["property_violated"], true, "{report}");
        }
    }
}

#[test]
fn cli_exact_real_initial_witnesses_replay_without_enumeration() {
    for source in [
        r"system Numbers { x: real where $ == 1.0 / 3.0; command stay() = {} }
verify exact [depth: 1] { assume { let n = Numbers {}; stutter; } assert always (x == 0.0); }",
        r"entity Cell { x: real; }
system Numbers(cells: Store<Cell>) { command stay() = {} }
verify exact [depth: 1] { assume { store cells: Cell[1]; let n = Numbers { cells: cells }; assume all c: Cell | c.x == 1.0 / 3.0; stutter; } assert always (all c: Cell | c.x == 0.0); }",
    ] {
        for solver in ["z3", "cvc5"] {
            let (report, status) = verify_report(source, solver);
            assert!(!status.success(), "{report}");
            assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
            let result = &report["results"][0];
            assert_eq!(result["kind"], "counterexample", "{report}");
            assert_eq!(result["replay"]["checked"], true, "{report}");
            assert_eq!(result["replay"]["property_violated"], true, "{report}");
            assert_eq!(result["replay"]["steps"], 1, "{report}");
        }
    }
}

#[test]
fn cli_exact_real_command_parameters_replay_without_enumeration() {
    for source in [
        r"system Numbers { x: real = 0.0; command set(value: real) when value == 1.0 / 3.0 = { x' = value; } }
verify exact [depth: 1] { assume { let n = Numbers {}; stutter; } assert always (x == 0.0); }",
        r"entity Cell { x: real = 0.0; action set(value: real) = { x' = value; } }
system Numbers(cells: Store<Cell>) { command set(c: Cell, value: real) when value == 1.0 / 3.0 = { c.set(value); } }
verify exact [depth: 1] { assume { store cells: Cell[1]; let n = Numbers { cells: cells }; stutter; } assert always (all c: Cell | c.x == 0.0); }",
    ] {
        for solver in ["z3", "cvc5"] {
            let (report, status) = verify_report(source, solver);
            assert!(!status.success(), "{report}");
            assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
            let result = &report["results"][0];
            assert_eq!(result["kind"], "counterexample", "{report}");
            assert_eq!(result["replay"]["checked"], true, "{report}");
            assert_eq!(result["replay"]["property_violated"], true, "{report}");
            assert_eq!(result["replay"]["steps"], 1, "{report}");
        }
    }
}

#[test]
fn cli_exact_real_arithmetic_and_initialized_state_replay() {
    for source in [
        r"system Numbers { x: real = 1.0; command step() = { x' = x - 1.0 / 3.0; } }
verify exact [depth: 1] { assume { let n = Numbers {}; stutter; } assert always (x == 1.0); }",
        r"system Numbers { ok: bool = true; command step() = { ok' = (0.3 - 0.2 != 0.1); } }
verify exact [depth: 1] { assume { let n = Numbers {}; stutter; } assert always ok; }",
        r"entity Cell { amount: real = 0.5; action step() = { amount' = -amount; } }
system Numbers(cells: Store<Cell>) { command step(c: Cell) = { c.step(); } }
verify exact [depth: 1] { assume { store cells: Cell[1]; let n = Numbers { cells: cells }; stutter; } assert always (all c: Cell | c.amount >= 0.0); }",
    ] {
        for solver in ["z3", "cvc5"] {
            let (report, status) = verify_report(source, solver);
            assert!(!status.success(), "{report}");
            assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
            let result = &report["results"][0];
            assert_eq!(result["kind"], "counterexample", "{report}");
            assert_eq!(result["replay"]["checked"], true, "{report}");
            assert_eq!(result["replay"]["property_violated"], true, "{report}");
            assert_eq!(result["replay"]["steps"], 1, "{report}");
        }
    }
}

#[test]
fn cli_real_replay_resource_failure_is_not_checked() {
    let (report, status) = verify_report(
        r"system Numbers { x: real = 100000000000000000000.0; command stay() = {} }
verify large [depth: 1] { assume { let n = Numbers {}; stutter; } assert always (x * x == 0.0); }",
        "z3",
    );
    assert!(!status.success(), "{report}");
    assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
    let result = &report["results"][0];
    assert_eq!(result["kind"], "counterexample", "{report}");
    assert_eq!(result["replay"]["checked"], false, "{report}");
    assert!(
        result["replay"]["error"]
            .as_str()
            .unwrap()
            .contains("resource limit"),
        "{report}"
    );
}

#[test]
fn cli_mathematical_reals_report_algebraic_counterexamples_and_execution_limits() {
    let source = r"
fn root_probe(x: real): bool
  requires x > 0.0 and x * x == 2.0
  ensures result == true
{ false }
";
    // An irrational input is in the declared domain. Do not replace it with
    // rational sampling or turn an inability to replay it into a proof.
    let (report, status) = verify_report(source, "z3");
    assert!(!status.success(), "{report}");
    assert_eq!(report["diagnostics"], serde_json::json!([]));
    let result = &report["results"][0];
    assert_eq!(result["kind"], "fn_contract_failed", "{report}");
    let bindings = result["counterexample"].as_array().unwrap();
    let x = bindings.iter().find(|pair| pair[0] == "x").unwrap();
    assert!(x[1].as_str().unwrap().contains("root-obj"), "{report}");
    assert!(
        result.get("replay").is_none(),
        "no fabricated replay: {report}"
    );
    let real = &report["numeric_semantics"]["real"];
    assert_eq!(real["domain"], "mathematical_reals", "{report}");
    assert_eq!(real["execution"], "partial_exact_rational", "{report}");
    assert_eq!(real["resource_limits_are_domain_bounds"], false, "{report}");
    assert_eq!(real["witnesses"], "exact_symbolic_values", "{report}");
    assert_eq!(
        real["replay"], "reported_separately_when_attempted",
        "{report}"
    );

    let (positive, status) = verify_report(&source.replace("{ false }", "{ true }"), "z3");
    assert!(status.success(), "{positive}");
    assert_eq!(positive["results"][0]["kind"], "fn_contract_proved");
    assert_eq!(positive["numeric_semantics"], report["numeric_semantics"]);
}

#[test]
fn cli_algebraic_real_transition_preserves_exact_evidence_without_claiming_replay() {
    let (report, exit_status) = verify_report(
        r"
system Roots {
  x: real = 0.0;
  command set(value: real) when value > 0.0 and value * value == 2.0 = { x' = value; }
}
verify irrational [depth: 1] {
  assume { let roots = Roots {}; stutter; }
  assert always (x * x != 2.0);
}
",
        "z3",
    );
    assert!(!exit_status.success(), "{report}");
    assert_eq!(report["diagnostics"], serde_json::json!([]));
    let result = &report["results"][0];
    assert_eq!(result["kind"], "counterexample", "{report}");
    let states = result
        .pointer("/evidence/payload/payload/payload/payload/behavior/states")
        .and_then(Value::as_array)
        .unwrap();
    assert_eq!(states.len(), 2, "{report}");
    assert_eq!(states[0]["system_fields"]["Roots"]["x"]["value"], "0.0");
    let value = &states[1]["system_fields"]["Roots"]["x"];
    assert_eq!(value["kind"], "real");
    assert!(
        value["value"].as_str().unwrap().contains("root-obj"),
        "{report}"
    );
    assert_eq!(result["replay"]["checked"], false);
    assert_eq!(result["replay"]["property_violated"], false);
    assert!(result["replay"]["error"]
        .as_str()
        .unwrap()
        .contains("cannot replay real value"));
    assert_eq!(
        report["numeric_semantics"]["real"]["domain"], "mathematical_reals",
        "{report}"
    );
}

#[test]
fn cli_incomplete_numeric_sampling_does_not_claim_deadlock() {
    for (ty, guard) in [
        ("real", "value > 0.0 and value * value == 2.0"),
        ("real", "value == 2.5"),
        ("int", "value == 42"),
        ("float", "value == 2.5f"),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let source = dir.path().join("sample.ab");
        std::fs::write(
            &source,
            format!("system Samples {{ command step(value: {ty}) when {guard} = {{}} }}"),
        )
        .unwrap();
        let artifact = dir.path().join("trace.json");
        let output = Command::new(env!("CARGO_BIN_EXE_abide"))
            .arg("run")
            .arg(&source)
            .args(["--steps", "1", "--trace-artifact"])
            .arg(&artifact)
            .output()
            .unwrap();
        let text = format!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(!output.status.success(), "{ty}: {text}");
        assert!(text.contains("incomplete parameter search"), "{ty}: {text}");
        assert!(!text.contains("termination: deadlock"), "{ty}: {text}");
        assert!(
            !artifact.exists(),
            "no deadlock artifact for incomplete search"
        );
    }
}

#[test]
fn cli_real_execution_resource_limit_is_not_a_mathematical_overflow() {
    let dir = tempfile::tempdir().unwrap();
    let source = dir.path().join("resource.ab");
    std::fs::write(
        &source,
        r"
system Numbers {
  x: real = 100000000000000000000.0;
  command square() = { x' = x * x; }
}
",
    )
    .unwrap();
    let artifact = dir.path().join("trace.json");
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("run")
        .arg(&source)
        .args(["--steps", "1", "--trace-artifact"])
        .arg(&artifact)
        .output()
        .unwrap();
    assert!(!output.status.success(), "{output:?}");
    assert!(
        !artifact.exists(),
        "no successful trace for unavailable execution"
    );
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("exact real execution resource limit"),
        "{stderr}"
    );
    assert!(
        stderr.contains("mathematical real values are not bounded by this limit"),
        "{stderr}"
    );
    // The same product is meaningful and verifiable in the mathematical domain.
    let (report, status) = verify_report(
        r"
fn square(): real ensures result > 100000000000000000000.0 {
  100000000000000000000.0 * 100000000000000000000.0
}
",
        "z3",
    );
    assert!(status.success(), "{report}");
    assert_eq!(report["results"][0]["kind"], "fn_contract_proved");
}

#[test]
fn cli_real_simulation_reads_back_the_exact_minimum_numerator() {
    let dir = tempfile::tempdir().unwrap();
    let source = dir.path().join("real_boundary.ab");
    std::fs::write(
        &source,
        r"
system Numbers {
  x: real = -85070591730234615865843651857942052864.0;
  command advance() = {
    x' = if x == -85070591730234615865843651857942052864.0 { x + x } else { 0.0 };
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
module ExactRealState;
system Numbers {
  correct: bool = true;
  command set() = { correct' = 0.0000009 == 0.0 or 9007199254740993.25 >= 9007199254740993.5; }
}
verify precision [depth: 1] {
  assume { let numbers = Numbers {}; stutter; fair Numbers::set; }
  assert always correct;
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
            format!("module Range; fn value(): real {{ {literal} }}"),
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
module ExactRealWitness;
system Numbers {
  x: real = 0.0000009;
  command set() = { x' = 9007199254740993.25; }
}
verify precision [depth: 1] {
  assume { let numbers = Numbers {}; stutter; fair Numbers::set; }
  assert always (x == 0.0000009);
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
        assert_eq!(result["replay"]["checked"], true, "{report}");
        assert_eq!(result["replay"]["property_violated"], true, "{report}");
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

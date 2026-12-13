use serde_json::{json, Value};
use std::process::Command;

fn verify(source: &str, solver: &str) -> Value {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("words.ab");
    std::fs::write(&path, source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("verify")
        .arg(&path)
        .args([
            "--solver",
            solver,
            "--bounded-only",
            "--timeout",
            "10",
            "--report",
            "json",
        ])
        .arg(dir.path())
        .output()
        .unwrap();
    let report: Value = serde_json::from_slice(
        &std::fs::read(dir.path().join("words.report.json"))
            .unwrap_or_else(|err| panic!("{err}: {output:?}")),
    )
    .unwrap();
    assert_eq!(report["diagnostics"], json!([]), "{report}");
    report["results"].clone()
}

#[test]
fn word_rollover_proof_scene_and_replayed_violation() {
    for solver in ["z3", "cvc5"] {
        let rows = verify(include_str!("fixtures/words/rollover.ab"), solver);
        assert_eq!(rows.as_array().unwrap().len(), 3, "{rows}");
        assert_eq!(rows[0]["kind"], "fn_contract_proved", "{rows}");
        let ce = &rows[1];
        assert_eq!(ce["kind"], "counterexample", "{rows}");
        assert_eq!(ce["name"], "never_wraps");
        assert_eq!(
            ce["replay"],
            json!({"checked":true,"engine":"explicit-state","property_violated":true,"steps":1}),
            "{ce}"
        );
        let states =
            &ce["evidence"]["payload"]["payload"]["payload"]["payload"]["behavior"]["states"];
        assert_eq!(
            states[0]["system_fields"]["Counter"]["serial"]["value"], 15,
            "{ce}"
        );
        assert_eq!(
            states[1]["system_fields"]["Counter"]["serial"]["value"], 0,
            "{ce}"
        );
        assert_eq!(rows[2]["kind"], "scene_pass", "{rows}");
    }
}

#[test]
fn word_proof_distinguishes_mathematical_refinements_and_wrong_results() {
    let source = r"
type Nibble = int { 0 <= $ and $ < 16 };
fn a_math(n: Nibble): int requires n == 15 ensures result == 16 { n + 1 }
fn boundary(n: bv<4>): bv<4> requires n == 15 ensures result == 1 { n + 1 }";
    for solver in ["z3", "cvc5"] {
        let rows = verify(source, solver);
        assert_eq!(rows[0]["kind"], "fn_contract_proved", "{rows}");
        assert_eq!(rows[1]["kind"], "fn_contract_failed", "{rows}");
        assert_eq!(rows[1]["counterexample"], json!([["n", "15"]]), "{rows}");
    }
}

#[test]
fn word_boundaries_and_intermediate_results() {
    let source = r"
fn check(x: bv<4>): bool
  requires x == 15
  ensures result
{ (x + 1) / 2 == 0 and 1 + x == 0 and x * 2 == 14 and 0 - x == 1 and -x == 1 and x % 4 == 3 }
fn wide(x: bv<128>): bv<128>
  requires x == 340282366920938463463374607431768211455
  ensures result == 0
{ x + 1 }
fn single_bit(x: bv<1>): bool ensures result { x + x == 0 }
fn domain(x: bv<4>): bool ensures result { x <= 15 }

fn quantified(): bool ensures result { all x: bv<4> | x <= 15 and x + 1 != x }
fn floor_value(x: bv<4>): bool ensures result { x >= 0 }";
    for solver in ["z3", "cvc5"] {
        let rows = verify(source, solver);
        assert_eq!(rows.as_array().unwrap().len(), 6, "{rows}");
        for row in rows.as_array().unwrap() {
            assert_eq!(row["kind"], "fn_contract_proved", "{row}");
        }
    }
}

#[test]
fn word_widths_and_out_of_range_literals_are_rejected() {
    for source in [
        "fn f(x: bv<8>, y: bv<4>): bool { x == y }",
        "fn f(x: bv<4>, y: bv<8>): bool { Seq(x,y)[1] == x }",
        "fn f(x: bv<4>, y: int): bool { x < y }",
        "fn f(x: bv<4>, y: bv<8>): bv<4> { x + y }",
        "fn f(x: bv<4>): bool { x == 16 }",
        "fn f(): bv<4> { 16 }",
        "system S { x: bv<4> = 16; }",
        "system S { x: bv<4> = 0; command set_value(y: bv<8>) = { x' = y; } }",
    ] {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("width.ab");
        std::fs::write(&path, source).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_abide"))
            .arg("emit-ir")
            .arg(&path)
            .output()
            .unwrap();
        let diagnostic = String::from_utf8_lossy(&output.stderr);
        assert!(
            !output.status.success() && diagnostic.contains("bitvector"),
            "{source} {output:?}"
        );
    }
}

#[test]
fn word_projections_masks_shifts_and_rotates() {
    let source = include_str!("fixtures/words/operations.ab");
    for solver in ["z3", "cvc5"] {
        for (text, kind) in [
            (source.to_owned(), "fn_contract_proved"),
            (
                source
                    .replace("result == -1", "result == 15")
                    .replace("result < 16", "result < 15")
                    .replace("== 8 and", "== 9 and")
                    .replace("== 13 and", "== 5 and"),
                "fn_contract_failed",
            ),
        ] {
            let rows = verify(&text, solver);
            assert_eq!(rows.as_array().unwrap().len(), 4, "{rows}");
            for row in rows.as_array().unwrap() {
                assert_eq!(row["kind"], kind, "{row}");
            }
        }
    }
}

#[test]
fn word_simulation_all_four_bit_pairs_match_host_arithmetic() {
    use abide::simulate::SimulationResult;
    use abide::witness::WitnessValue;
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("trace.json");
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .args([
            "run",
            "tests/fixtures/words/exhaustive.ab",
            "--system",
            "Words",
            "--steps",
            "256",
            "--seed",
            "1",
            "--trace-artifact",
        ])
        .arg(&path)
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    let trace: Value = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
    let result: SimulationResult =
        serde_json::from_value(trace["artifacts"][0]["payload"]["payload"].clone()).unwrap();
    assert_eq!(result.steps_executed, 256);
    let states = result.behavior.states();
    assert_eq!(states.len(), 257);
    for (i, state) in states[1..].iter().enumerate() {
        let i = i64::try_from(i).unwrap();
        let (x, y) = (i % 16, i / 16);
        let fields = &state.system_fields()["Words"];
        for (key, expected) in [
            ("sum_value", (x + y) & 15),
            ("diff", (x - y) & 15),
            ("product_value", (x * y) & 15),
            ("mask", x & y),
            ("merged", x | y),
            ("flipped", x ^ y),
            ("high", if x < 8 { x } else { x - 16 }),
            ("rotated", ((x << 1) | (x >> 3)) & 15),
            ("x", (x + 1) & 15),
            ("y", ((i + 1) / 16) & 15),
        ] {
            assert_eq!(fields[key], WitnessValue::Int(expected), "{x} {y} {key}");
        }
    }
}

#[test]
fn word_domains_survive_aggregate_and_contract_boundaries() {
    for source in include_str!("fixtures/words/invalid.txt").lines() {
        let ast = abide_syntax::parse::parse_string(source).unwrap();
        let (_, errors) = abide_sema::elab::elaborate(&ast);
        assert!(
            errors.iter().any(|e| e.message.contains("bitvector")),
            "{source} {errors:?}"
        );
    }
}

#[test]
fn word_zero_divisors_remain_undefined() {
    for solver in ["z3", "cvc5"] {
        for op in ["/", "%"] {
            let rows = verify(&format!("fn bad(x: bv<4>): bv<4> {{ x {op} 0 }}"), solver);
            assert_eq!(rows[0]["kind"], "unprovable", "{rows}");
            assert!(
                rows[0]["hint"]
                    .as_str()
                    .unwrap()
                    .contains("division/modulo by zero"),
                "{rows}"
            );
        }
    }
}

#[test]
fn word_command_inputs_cover_exactly_the_admitted_residues() {
    for solver in ["z3", "cvc5"] {
        let rows = verify(include_str!("fixtures/words/input.ab"), solver);
        assert_eq!(rows[0]["kind"], "checked", "{rows}");
        assert_eq!(rows[1]["kind"], "counterexample", "{rows}");
        let ce = &rows[1];
        assert_eq!(ce["replay"]["checked"], true);
        assert_eq!(ce["replay"]["steps"], 1);
        let states =
            &ce["evidence"]["payload"]["payload"]["payload"]["payload"]["behavior"]["states"];
        assert_eq!(
            states[1]["system_fields"]["Counter"]["value"]["value"], 15,
            "{ce}"
        );
    }
}

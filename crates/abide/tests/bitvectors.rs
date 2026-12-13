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

#[test]
fn word_conversions_preserve_meaning_and_guard_checked_inputs() {
    for solver in ["z3", "cvc5"] {
        let rows = verify(include_str!("fixtures/words/conversions.ab"), solver);
        assert_eq!(rows.as_array().unwrap().len(), 6, "{rows}");
        for row in rows.as_array().unwrap() {
            assert_eq!(row["kind"], "fn_contract_proved", "{row}");
        }
        for input in [-1, 256] {
            // Losing the domain in an enclosing expression would make this tautology pass.
            let rows = verify(&format!("fn bad(n: int): bool requires n == {input} ensures result {{ unsigned(bv<8>(n)) == n }}"), solver);
            assert_eq!(rows[0]["kind"], "unprovable", "{rows}");
            let hint = rows[0]["hint"].as_str().unwrap();
            assert!(
                hint.contains("bv<8>") && hint.contains(&format!("value {input} ")),
                "{rows}"
            );
        }
    }
}

#[test]
fn word_conversions_replay_a_concrete_failure_and_refuse_bad_inputs() {
    let source = include_str!("fixtures/words/convert-state.ab");
    for solver in ["z3", "cvc5"] {
        let rows = verify(source, solver);
        assert_eq!(rows[0]["kind"], "counterexample", "{rows}");
        assert_eq!(
            rows[0]["replay"],
            json!({"checked":true,"engine":"explicit-state","property_violated":true,"steps":1}),
            "{rows}"
        );
        let fields = &rows[0]["evidence"]["payload"]["payload"]["payload"]["payload"]["behavior"]
            ["states"][1]["system_fields"]["Decoder"];
        for (name, value) in [("high", 65535), ("low", 0), ("wide", 255)] {
            assert_eq!(fields[name]["value"], value, "{rows}");
        }
        assert_eq!(rows[1]["kind"], "scene_pass", "{rows}");
        let bad = verify(&source.replace("int = 255", "int = 256"), solver);
        assert_eq!(bad[0]["kind"], "unprovable", "{bad}");
        assert!(bad[0]["hint"].as_str().unwrap().contains("bv<8>"), "{bad}");
        assert_eq!(bad[1]["kind"], "verification_error", "{bad}");
        assert!(
            bad[1]["reason"].as_str().unwrap().contains("value 256 "),
            "{bad}"
        );
        assert!(
            bad[1]["reason"].as_str().unwrap().contains("bv<8>"),
            "{bad}"
        );
    }
}

#[test]
fn word_conversions_execute_or_stop_at_the_checked_boundary() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("decode.ab");
    let source = include_str!("fixtures/words/convert-state.ab");
    for input in [255, 256, -1] {
        std::fs::write(
            &path,
            source.replace("int = 255", &format!("int = {input}")),
        )
        .unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_abide"))
            .arg("run")
            .arg(&path)
            .args(["--system", "Decoder", "--steps", "1"])
            .output()
            .unwrap();
        let text = format!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        if input == 255 {
            assert!(
                output.status.success()
                    && text.contains("high = 65535")
                    && text.contains("wide = 255"),
                "{text}"
            );
        } else {
            assert!(
                !output.status.success()
                    && text.contains("bv<8>")
                    && text.contains(&format!("value {input} ")),
                "{text}"
            );
        }
    }
}

#[test]
fn word_conversions_prove_wire_round_trips_and_detect_swapped_bytes() {
    let source = include_str!("../../../examples/bitvectors/wire.ab");
    for solver in ["z3", "cvc5"] {
        let rows = verify(source, solver);
        assert_eq!(rows.as_array().unwrap().len(), 8, "{rows}");
        for row in rows.as_array().unwrap() {
            assert_eq!(row["kind"], "fn_contract_proved", "{row}");
        }
        let swapped = source
            .replace(
                "decode_le(first_le(x), first_be(x))",
                "decode_le(first_be(x), first_le(x))",
            )
            .replace(
                "fn round_trip(x: Instruction): bool",
                "fn round_trip(x: Instruction): bool requires x == 43981",
            );
        let rows = verify(&swapped, solver);
        let row = rows
            .as_array()
            .unwrap()
            .iter()
            .find(|r| r["name"] == "round_trip")
            .unwrap();
        assert_eq!(row["kind"], "fn_contract_failed", "{row}");
        assert_eq!(row["counterexample"], json!([["x", "43981"]]), "{row}");
    }
}

#[test]
fn word_conversions_are_strict_even_if_a_property_ignores_the_result() {
    for solver in ["z3", "cvc5"] {
        for arg in ["unsigned(bv<8>(256))", "convert(256)"] {
            for temporal in ["always", "eventually"] {
                let src = format!("fn ignore(x: int): bool = true;
                    fn convert(n: int): int = unsigned(bv<8>(n));
                    system S {{ command noop() = {{}} }}
                    verify test [depth: 2] {{ assume {{ let s = S {{}}; }} assert {temporal} ignore({arg}); }}");
                let bad = verify(&src, solver);
                let row = bad
                    .as_array()
                    .unwrap()
                    .iter()
                    .find(|row| row["name"] == "test")
                    .unwrap();
                assert_eq!(row["kind"], "unprovable", "{arg} {temporal} {bad}");
                let hint = row["hint"].as_str().unwrap();
                assert!(hint.contains("bv<8>") && !hint.contains('$'), "{row}");
                if temporal == "always" {
                    let good = verify(&src.replace("256", "255"), solver);
                    assert!(
                        good.as_array()
                            .unwrap()
                            .iter()
                            .any(|row| row["name"] == "test" && row["kind"] == "checked"),
                        "{good}"
                    );
                }
            }
        }
    }
}

#[test]
fn word_conversions_check_reachable_command_inputs_only() {
    let source = "system Read {
        byte: bv<8> = 0;
        command load(n: int) when n >= 0 and n < 256 = { byte' = bv<8>(n); }
    }
    verify safe [depth: 1] { assume { let r = Read {}; } assert always byte <= 255; }
    verify limit [depth: 1] { assume { let r = Read {}; } assert always byte < 255; }";
    for solver in ["z3", "cvc5"] {
        let rows = verify(source, solver);
        assert_eq!(rows[0]["kind"], "checked", "{rows}");
        assert_eq!(rows[1]["kind"], "counterexample", "{rows}");
        assert_eq!(rows[1]["replay"]["checked"], true, "{rows}");
        let bad = verify(&source.replace("n < 256", "n <= 256"), solver);
        assert_eq!(bad[0]["kind"], "unprovable", "{bad}");
        assert!(
            bad[0]["hint"].as_str().unwrap().contains("value 256 "),
            "{bad}"
        );
    }
}

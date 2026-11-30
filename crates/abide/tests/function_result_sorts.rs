use serde_json::Value;
use std::process::Command;

fn verify(source: &str, solver: &str) -> (Value, bool) {
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("sorts.ab");
    std::fs::write(&file, source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("verify")
        .arg(&file)
        .args(["--solver", solver, "--timeout", "5", "--report", "json"])
        .arg(dir.path())
        .output()
        .unwrap();
    let report = std::fs::read_to_string(dir.path().join("sorts.report.json"))
        .unwrap_or_else(|_| panic!("{output:?}"));
    (
        serde_json::from_str(&report).unwrap(),
        output.status.success(),
    )
}

#[test]
fn cli_never_proves_an_integer_strictly_between_one_and_two() {
    for solver in ["z3", "cvc5"] {
        for source in [
            "fn impossible(): int ensures result > 1 and result < 2 { 1.5 }",
            r"const value = 1.5;
fn impossible(): int ensures result > 1 and result < 2 { value }",
        ] {
            let (report, success) = verify(source, solver);
            assert!(!success, "{source}\n{report}");
            assert!(
                report["diagnostics"].to_string().contains("result type"),
                "{report}"
            );
            assert!(report["results"].as_array().unwrap().is_empty(), "{report}");
        }
    }
}

#[test]
fn cli_rejects_function_result_sort_mismatches_before_proving_contracts() {
    for solver in ["z3", "cvc5"] {
        for (prefix, body) in [
            ("", "1.5"),
            ("const value = 1.5;", "value"),
            ("", "true"),
            ("const value = true;", "value"),
            ("", "1.5f"),
            ("const value = 1.5f;", "value"),
            ("fn value(): real = 1.5;", "value()"),
            ("", "if flag { 1 } else { 1.5 }"),
            ("", "let value = 1.5 in value"),
            ("", "let value: int = 1.5 in value"),
            ("", "var value: int = 1.5; value"),
            ("", "var value = 1; value = 1.5; value"),
            ("fn identity(value: int): int = value;", "identity(1.5)"),
        ] {
            let source = format!(
                r"{prefix}
fn bad(flag: bool): int ensures true {{ {body} }}"
            );
            let (report, success) = verify(&source, solver);
            assert!(!success, "{source}\n{report}");
            let diagnostics = report["diagnostics"].to_string();
            assert!(diagnostics.contains("result type"), "{source}\n{report}");
            assert!(report["results"].as_array().unwrap().is_empty(), "{report}");
        }
    }
}

#[test]
fn cli_int_to_real_embedding_and_typed_constants_keep_exact_verdicts() {
    for solver in ["z3", "cvc5"] {
        for expected in ["x", "x + 1"] {
            let source = format!(
                r"const unit_value = 1;
const half = 0.5;
const yes = true;
const machine = 0.5f;
fn embedded(x: int): real ensures result == {expected} {{ x }}
fn integer(): int ensures result == 1 {{ unit_value }}
fn rational(): real ensures result == 0.5 {{ half }}
fn boolean(): bool ensures result {{ yes }}
fn floating(): float ensures result == 0.5f {{ machine }}"
            );
            let source = if solver == "cvc5" {
                source
                    .replace(
                        r"const machine = 0.5f;
",
                        "",
                    )
                    .replace(
                        r"
fn floating(): float ensures result == 0.5f { machine }",
                        "",
                    )
            } else {
                source
            };
            let (report, success) = verify(&source, solver);
            assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
            assert_eq!(success, expected == "x", "{report}");
            let results = report["results"].as_array().unwrap();
            assert_eq!(
                results.len(),
                if solver == "cvc5" { 4 } else { 5 },
                "{report}"
            );
            for result in results {
                let fails = result["name"] == "embedded" && expected != "x";
                assert_eq!(
                    result["kind"],
                    if fails {
                        "fn_contract_failed"
                    } else {
                        "fn_contract_proved"
                    },
                    "{report}"
                );
            }
        }
    }
}

#[test]
fn cli_real_function_boundaries_preserve_real_division_and_scene_execution() {
    let helpers = r"fn embed(n: int): real ensures result == n { n }
fn halve(n: real): real ensures result == n / 2.0 { n / 2 }";
    for solver in ["z3", "cvc5"] {
        for expected in ["1.5", "1.0"] {
            for (source, name, valid, invalid) in [
                (
                    format!(
                        r"{helpers}
fn quotient(): real ensures result == {expected} {{ embed(3) / 2 }}"
                    ),
                    "quotient",
                    "fn_contract_proved",
                    "fn_contract_failed",
                ),
                (
                    format!(
                        r"{helpers}
entity Cell {{ value: real = 0.0; action step() = {{ value' = halve(3); }} }}
system Numbers(cells: Store<Cell>) {{ command step() = {{ choose c: Cell where true {{ c.step(); }} }} }}
scene exact {{ given {{ store cells: Cell[1]; let numbers = Numbers {{ cells: cells }}; let c = one Cell in cells; }} when {{ numbers.step(); }} then {{ assert c.value == {expected}; }} }}"
                    ),
                    "exact",
                    "scene_pass",
                    "scene_fail",
                ),
            ] {
                let (report, success) = verify(&source, solver);
                assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
                assert_eq!(success, expected == "1.5", "{report}");
                let result = report["results"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .find(|r| r["name"] == name)
                    .unwrap();
                assert_eq!(
                    result["kind"],
                    if expected == "1.5" { valid } else { invalid },
                    "{report}"
                );
            }
        }
    }
}

#[test]
fn cli_match_result_type_comes_from_values_not_scrutinee() {
    for solver in ["z3", "cvc5"] {
        for expected in ["n == 0", "n != 0"] {
            let source = format!(
                r"fn flag(n: int): bool ensures result == ({expected}) {{ let answer = match n {{ k if k == 0 => true
 _ => false }} in answer }}"
            );
            let (report, success) = verify(&source, solver);
            assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
            assert_eq!(success, expected == "n == 0", "{report}");
            assert_eq!(
                report["results"][0]["kind"],
                if success {
                    "fn_contract_proved"
                } else {
                    "fn_contract_failed"
                },
                "{report}"
            );
        }
    }
}

#[test]
fn cli_match_payloads_cannot_hide_a_function_result_sort_mismatch() {
    for solver in ["z3", "cvc5"] {
        let (report, success) = verify(
            r"enum Choice = Value { amount: real } | Empty;
fn payload(v: Choice): int ensures true { match v { Value { amount: n } => n
 _ => 0 } }",
            solver,
        );
        assert!(!success, "{report}");
        assert!(
            report["diagnostics"].to_string().contains("result type"),
            "{report}"
        );
        assert!(report["results"].as_array().unwrap().is_empty(), "{report}");
    }
}

#[test]
fn cli_real_embedding_does_not_erase_nominal_newtypes() {
    let (report, success) = verify(
        r"type Token(int);
fn bad(token: Token): real ensures true { token }",
        "z3",
    );
    assert!(!success, "{report}");
    assert!(
        report["diagnostics"].to_string().contains("result type"),
        "{report}"
    );
}

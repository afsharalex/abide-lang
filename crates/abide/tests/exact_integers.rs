use serde_json::Value;
use std::process::Command;

#[test]
fn cli_proves_exact_integer_literals_beyond_machine_range() {
    let source = r"
fn large_sum(): int
  ensures result == 36893488147419103232
{ 18446744073709551616 + 18446744073709551616 }
fn large_negative(): int
  ensures result < -9223372036854775808
{ -18446744073709551616 }
";
    for solver in ["z3", "cvc5"] {
        for (text, kind) in [
            (source.to_owned(), "fn_contract_proved"),
            (
                source
                    .replace("36893488147419103232", "36893488147419103233")
                    .replace("result <", "result >"),
                "fn_contract_failed",
            ),
        ] {
            let dir = tempfile::tempdir().unwrap();
            let path = dir.path().join("exact.ab");
            std::fs::write(&path, text).unwrap();
            let output = Command::new(env!("CARGO_BIN_EXE_abide"))
                .arg("verify")
                .arg(&path)
                .args(["--solver", solver, "--timeout", "5", "--report", "json"])
                .arg(dir.path())
                .output()
                .unwrap();
            let report = dir.path().join("exact.report.json");
            let report: Value = serde_json::from_str(
                &std::fs::read_to_string(report).unwrap_or_else(|err| panic!("{err}: {output:?}")),
            )
            .unwrap();
            assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
            let results = report["results"].as_array().unwrap();
            assert_eq!(results.len(), 2, "{report}");
            for result in results {
                assert_eq!(result["kind"], kind, "{report}");
            }
        }
    }
}

#[test]
fn cli_counterexample_preserves_exact_integer_witness() {
    let source = r"entity Counter {
  items: Seq<int> = Seq(1);
  value: int = 18446744073709551616;
  action tick() = { value' = value + 1; }
}
system Runner(counters: Store<Counter>) {
  command tick() = { choose c: Counter where true { c.tick(); } }
}
verify wrong {
  assume {
    store counters: Counter[1];
    let runner = Runner { counters: counters };
    stutter;
  }
  assert always all c: Counter | c.value == 0;
}
";
    for solver in ["z3", "cvc5"] {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("witness.ab");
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
            &std::fs::read_to_string(dir.path().join("witness.report.json"))
                .unwrap_or_else(|err| panic!("{err}: {output:?}")),
        )
        .unwrap();
        let result = &report["results"][0];
        assert_eq!(result["kind"], "counterexample", "{report}");
        assert!(result["evidence_extraction_error"].is_null(), "{report}");
        let evidence = result["evidence"].to_string();
        assert!(
            evidence.contains("big_int") && evidence.contains("18446744073709551616"),
            "{report}"
        );
    }
}

#[test]
fn cli_exhaustive_integer_states_cross_machine_boundary() {
    let source = r"
system Counting {
  value: int = 9223372036854775807;
  command tick() when value < 9223372036854775809 = { value' = value + 1; }
}
verify bounded_values {
  assume { let counting = Counting {}; stutter; }
  assert always value <= 9223372036854775809;
}
";
    for (source, kind) in [
        (source.to_owned(), "proved"),
        (
            source.replace(
                "assert always value <= 9223372036854775809",
                "assert always value <= 9223372036854775808",
            ),
            "counterexample",
        ),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("finite.ab");
        std::fs::write(&path, source).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_abide"))
            .arg("verify")
            .arg(&path)
            .args(["--unbounded-only", "--timeout", "5", "--report", "json"])
            .arg(dir.path())
            .output()
            .unwrap();
        let report: Value = serde_json::from_str(
            &std::fs::read_to_string(dir.path().join("finite.report.json"))
                .unwrap_or_else(|err| panic!("{err}: {output:?}")),
        )
        .unwrap();
        let result = &report["results"][0];
        assert_eq!(result["kind"], kind, "{report}");
        if kind == "proved" {
            assert_eq!(
                result["method"], "explicit-state exhaustive search",
                "{report}"
            );
        } else {
            let evidence = result["evidence"].to_string();
            assert!(
                evidence.contains("9223372036854775809") && evidence.contains("big_int"),
                "{report}"
            );
        }
    }
}

#[test]
fn cli_scene_accepts_exact_signed_integer_arguments() {
    for number in ["18446744073709551616", "-18446744073709551616"] {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("argument.ab");
        std::fs::write(
            &path,
            format!(
                r"
entity Cell {{
  value: int = 0;
  action set_value(n: int) = {{ value' = n; }}
}}
system S(cells: Store<Cell>) {{
  command set_value(n: int) = {{ choose c: Cell where true {{ c.set_value(n); }} }}
}}
scene exact_argument {{
  given {{ store cells: Cell[1]; let s = S {{ cells: cells }}; let c = one Cell in cells; }}
  when {{ s.set_value({number}); }}
  then {{ assert c.value == {number}; }}
}}
"
            ),
        )
        .unwrap();
        for solver in ["z3", "cvc5"] {
            let output = Command::new(env!("CARGO_BIN_EXE_abide"))
                .arg("verify")
                .arg(&path)
                .args(["--solver", solver, "--timeout", "5", "--report", "json"])
                .arg(dir.path())
                .output()
                .unwrap();
            assert!(output.status.success(), "{output:?}");
            let report: Value = serde_json::from_str(
                &std::fs::read_to_string(dir.path().join("argument.report.json")).unwrap(),
            )
            .unwrap();
            assert_eq!(report["results"][0]["kind"], "scene_pass", "{report}");
        }
    }
}

use serde_json::Value;
use std::process::Command;

fn verify(source: &str, solver: &str) -> Value {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("countermodels.ab");
    std::fs::write(&path, source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("verify")
        .arg(&path)
        .args(["--solver", solver, "--timeout", "10", "--report", "json"])
        .arg(dir.path())
        .output()
        .unwrap();
    let report: Value = serde_json::from_slice(
        &std::fs::read(dir.path().join("countermodels.report.json"))
            .unwrap_or_else(|e| panic!("{e}: {output:?}")),
    )
    .unwrap();
    assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
    report
}

#[test]
fn cli_distinguishes_modular_countermodels_from_contract_counterexamples() {
    let source = r"
fn countup(n: int): int requires n >= 0 ensures result >= 0 decreases n
{ if n == 0 { 0 } else { countup(n - 1) + 1 } }
fn two(): int ensures result == 2 { countup(2) }
fn four(): int ensures result == 4 { countup(4) }
fn bad(): int ensures result < 0 { countup(2) }
fn spins(): int ensures result == 0
{ var n = 0; while n == 0 invariant n >= 0 { n = n; } n }
fn skipped(): int ensures result == 0
{ var n = 0; while n < 0 invariant n == 0 { n = n; } 1 }
fn literal_bad(): int ensures result == 3 { 2 }
";
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver);
        let results = report["results"].as_array().unwrap();
        assert_eq!(results.len(), 7, "{report}");
        {
            let name = "spins";
            let result = results
                .iter()
                .find(|r| r["name"] == name || r["name"] == format!("fn_{name}"))
                .unwrap();
            assert_eq!(result["kind"], "unprovable", "{solver}: {report}");
            assert!(
                result["hint"].as_str().unwrap().contains("abstract"),
                "{result}"
            );
            assert!(result.get("counterexample").is_none(), "{result}");
        }
        for name in ["two", "four"] {
            let result = results.iter().find(|r| r["name"] == name).unwrap();
            assert_eq!(result["kind"], "fn_contract_proved", "{solver}: {report}");
        }
        for name in ["bad", "literal_bad", "skipped"] {
            let result = results.iter().find(|r| r["name"] == name).unwrap();
            assert_eq!(result["kind"], "fn_contract_failed", "{solver}: {report}");
        }
        let strong = verify(
            &source.replace("ensures result >= 0", "ensures result == n"),
            solver,
        );
        for name in ["two", "four"] {
            let result = strong["results"]
                .as_array()
                .unwrap()
                .iter()
                .find(|r| r["name"] == name)
                .unwrap();
            assert_eq!(result["kind"], "fn_contract_proved", "{solver}: {strong}");
        }
    }
}

#[test]
fn recursive_induction_counterexample_must_violate_the_actual_function() {
    let source = "fn f(n: int): int requires n >= 0 ensures result == 0 decreases n { if n == 0 { 1 } else { f(n - 1) - 1 } }";
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver);
        let result = &report["results"][0];
        assert_eq!(result["kind"], "fn_contract_failed", "{solver}: {report}");
        let n: i64 = result["counterexample"][0][1]
            .as_str()
            .unwrap()
            .parse()
            .unwrap();
        assert!(n >= 0);
        assert_ne!(
            1 - n,
            0,
            "the actual function satisfies its contract at the reported input: {report}"
        );
    }
}

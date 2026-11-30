use serde_json::Value;
use std::process::Command;

fn verify(source: &str, solver: &str) -> Value {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("arguments.ab");
    std::fs::write(&path, source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("verify")
        .arg(&path)
        .args(["--solver", solver, "--timeout", "10", "--report", "json"])
        .arg(dir.path())
        .output()
        .unwrap();
    let report: Value = serde_json::from_slice(
        &std::fs::read(dir.path().join("arguments.report.json"))
            .unwrap_or_else(|e| panic!("{e}: {output:?}")),
    )
    .unwrap();
    assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
    report
}

#[test]
fn discarded_arguments_still_check_call_domains_and_definedness() {
    let source = r"
fn put(xs: Seq<int>, i: int, v: int): Seq<int>
 requires i >= 0 and i < #xs ensures #result == #xs { xs[i := v] }
fn ignore(xs: Seq<int>): int { 0 }
fn ignore_num(n: int): int { 0 }
fn select_value(n: int, flag: bool): int { if flag { n } else { 0 } }
fn ignore_exact(n: int): int ensures result == 0 { var x = n; x = 0; x }
fn bad(xs: Seq<int>): int ensures result == 0 { ignore(put(xs, #xs, 1)) }
fn bad_div(d: int): int requires d == 0 ensures result == 0 { ignore_num(1 / d) }
fn bad_branch(d: int): int requires d == 0 ensures result == 0 { select_value(1 / d, false) }
fn bad_exact(d: int): int requires d == 0 ensures result == 0 { ignore_exact(1 / d) }
fn good(xs: Seq<int>): int requires #xs > 0 ensures result == 0 { ignore(put(xs, 0, 1)) }
fn wrong(xs: Seq<int>): int requires #xs > 0 ensures result == 1 { ignore(put(xs, 0, 1)) }
";
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver);
        let results = report["results"].as_array().unwrap();
        assert_eq!(results.len(), 8, "{report}");
        for (name, expected) in [
            ("put", "fn_contract_proved"),
            ("good", "fn_contract_proved"),
            ("bad", "unprovable"),
            ("bad_div", "unprovable"),
            ("bad_branch", "unprovable"),
            ("bad_exact", "unprovable"),
            ("ignore_exact", "fn_contract_proved"),
            ("wrong", "fn_contract_failed"),
        ] {
            let r = results
                .iter()
                .find(|r| r["name"] == name || r["name"] == format!("fn_{name}"))
                .unwrap();
            assert_eq!(r["kind"], expected, "{solver}: {report}");
        }
    }
}

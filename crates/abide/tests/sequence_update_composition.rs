use serde_json::Value;
use std::process::Command;

fn verify(source: &str, solver: &str) -> Value {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("composition.ab");
    std::fs::write(&path, source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("verify")
        .arg(&path)
        .args(["--solver", solver, "--timeout", "10", "--report", "json"])
        .arg(dir.path())
        .output()
        .unwrap();
    let report: Value = serde_json::from_slice(
        &std::fs::read(dir.path().join("composition.report.json"))
            .unwrap_or_else(|e| panic!("{e}: {output:?}")),
    )
    .unwrap();
    assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
    report
}

#[test]
fn cli_nested_sequence_updates_preserve_bounds_and_reject_bad_indices() {
    let source = r"
fn put(xs: Seq<int>, i: int, v: int): Seq<int>
 requires i >= 0 and i < #xs
 ensures #result == #xs
 ensures result[i] == v
 { xs[i := v] }
fn retry(xs: Seq<int>, i: int, v: int): Seq<int>
 requires i >= 0 and i < #xs
 ensures #result == #xs and result[i] == v
 { put(put(xs, i, v), i, v) }
fn nested(xs: Seq<int>, i: int, v: int): Seq<int>
 requires i >= 0 and i < #xs
 ensures #result == #xs and result[i] == v
 { put(put(put(xs, i, v), i, v), i, v) }
fn bad(xs: Seq<int>, v: int): Seq<int> ensures #result == #xs
 { put(put(xs, #xs, v), 0, v) }
";
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver);
        let results = report["results"].as_array().unwrap();
        assert_eq!(results.len(), 4, "{report}");
        for name in ["put", "retry", "nested"] {
            let r = results
                .iter()
                .find(|r| r["name"] == name || r["name"] == format!("fn_{name}"))
                .unwrap();
            assert_eq!(r["kind"], "fn_contract_proved", "{solver}: {report}");
        }
        let bad = results.iter().find(|r| r["name"] == "fn_bad").unwrap();
        assert_eq!(bad["kind"], "unprovable", "{solver}: {report}");
    }
}

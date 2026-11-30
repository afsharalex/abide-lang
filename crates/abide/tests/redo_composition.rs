use serde_json::Value;
use std::process::Command;

fn verify(source: &str, solver: &str, target: Option<&str>) -> Value {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("redo.ab");
    std::fs::write(&path, source).unwrap();
    let mut command = Command::new(env!("CARGO_BIN_EXE_abide"));
    command
        .arg("verify")
        .arg(&path)
        .args(["--solver", solver, "--timeout", "15", "--report", "json"])
        .arg(dir.path());
    if let Some(target) = target {
        command.args(["--target", target]);
    }
    let output = command.output().unwrap();
    let report: Value = serde_json::from_slice(
        &std::fs::read(dir.path().join("redo.report.json"))
            .unwrap_or_else(|e| panic!("{e}: {output:?}")),
    )
    .unwrap();
    assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
    report
}

const INDUCTION: &str = r"
fn stable(log: Seq<Write>, page: Page, value: int): int
 ensures result == last_value(value, log, page)
 ensures result == last_value(last_value(value, log, page), log, page)
 decreases #log
{
 if #log == 0 { value } else {
   stable(Seq::tail(log), page, if log[0].page == page { log[0].value } else { value })
 }
}
";

#[test]
fn redo_concrete_calls_and_arbitrary_log_induction_compose() {
    let source = include_str!("fixtures/redo-pages.ab");
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver, None);
        let results = report["results"].as_array().unwrap();
        assert_eq!(results.len(), 7, "{report}");
        for result in results {
            assert_eq!(result["kind"], "fn_contract_proved", "{solver}: {report}");
        }
        let targeted = verify(source, solver, Some("fn:retry_batch"));
        let targeted_results = targeted["results"].as_array().unwrap();
        assert!(targeted_results.iter().any(|r| r["name"] == "retry_batch"));
        assert!(
            targeted_results
                .iter()
                .all(|r| r["kind"] == "fn_contract_proved"),
            "{solver}: {targeted}"
        );
        // This supplies induction evidence without changing the retry requirement,
        // bounding the log, or adding an unreachable enum wildcard.
        let composed = format!("{INDUCTION}{}", source.replace("module PageLog;", "").replace("{ replay(replay(p, log), log) }", "{ var a_proof = stable(log, @A, p.a); var b_proof = stable(log, @B, p.b); var c_proof = stable(log, @C, p.c); replay(replay(p, log), log) }"));
        for target in [None, Some("fn:retry_batch"), Some("fn:overwrite_example")] {
            let report = verify(&composed, solver, target);
            let results = report["results"].as_array().unwrap();
            assert!(!results.is_empty(), "{report}");
            assert!(
                results.iter().all(|r| r["kind"] == "fn_contract_proved"),
                "{solver}: {report}"
            );
        }
        let wrong = source.replace("a: 7, b: 20, c: 30", "a: 8, b: 20, c: 30");
        let report = verify(&wrong, solver, Some("fn:overwrite_example"));
        assert!(
            report["results"]
                .as_array()
                .unwrap()
                .iter()
                .any(|r| r["name"] == "overwrite_example" && r["kind"] == "fn_contract_failed"),
            "{solver}: {report}"
        );
    }
}

#[test]
fn recursive_unfolding_does_not_bound_inputs_or_assume_cutoff_results() {
    let source = r"
fn countup(n: int): int requires n >= 0 ensures result >= 0 decreases n
{ if n == 0 { 0 } else { countup(n - 1) + 1 } }
fn shifted(x: int): int ensures result == x + 4 { x + countup(4) }
fn wrong(x: int): int ensures result == x + 5 { x + countup(4) }
fn long(): int ensures result == 100 { countup(100) }
fn long_wrong(): int ensures result == 100 { countup(101) }
";
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver, None);
        let results = report["results"].as_array().unwrap();
        assert_eq!(results.len(), 5, "{report}");
        for (name, kind) in [
            ("countup", "fn_contract_proved"),
            ("shifted", "fn_contract_proved"),
            ("wrong", "fn_contract_failed"),
            ("fn_long", "unprovable"),
            ("fn_long_wrong", "unprovable"),
        ] {
            assert!(
                results
                    .iter()
                    .any(|r| r["name"] == name && r["kind"] == kind),
                "{solver}: {name}: {report}"
            );
        }
    }
}

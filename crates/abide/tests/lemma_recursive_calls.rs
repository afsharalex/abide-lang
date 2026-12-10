//! Lemma bodies may call recursive functions whose contracts are proved,
//! with the verdicts the same claim gets as a function contract.

use serde_json::Value;
use std::process::Command;

const SOURCE: &str = "module LemmaCalls;

fn sumto(n: int): int
  requires n >= 0
  ensures result >= 0
  decreases n
{ if n == 0 { 0 } else { n + sumto(n - 1) } }
fn double(n: int): int ensures result == 2 * n { n + n }

lemma plain_call { double(3) == 6; }
lemma from_the_contract { sumto(3) >= 0; }
lemma by_unfolding { sumto(2) == 3; }
lemma mixed { sumto(2) == 3; double(sumto(1)) == 2; }
lemma wrong_value { sumto(2) == 4; }
lemma second_claim_wrong { sumto(2) == 3; sumto(1) == 2; }
lemma outside_the_domain { sumto(0 - 1) >= 0; }
";

fn verify(solver: &str) -> Value {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("lemmas.ab");
    std::fs::write(&path, SOURCE).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("verify")
        .arg(&path)
        .args(["--solver", solver, "--timeout", "20", "--report", "json"])
        .arg(dir.path())
        .output()
        .unwrap();
    let report: Value = serde_json::from_str(
        &std::fs::read_to_string(dir.path().join("lemmas.report.json"))
            .unwrap_or_else(|e| panic!("{e}: {output:?}")),
    )
    .unwrap();
    assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
    report
}

fn result<'a>(report: &'a Value, name: &str) -> &'a Value {
    report["results"]
        .as_array()
        .unwrap()
        .iter()
        .find(|r| r["name"] == name)
        .unwrap_or_else(|| panic!("no result for {name}: {report}"))
}

#[test]
fn lemmas_call_proved_recursive_functions() {
    for solver in ["z3", "cvc5"] {
        let report = verify(solver);
        for proved in ["plain_call", "from_the_contract", "by_unfolding", "mixed"] {
            assert_eq!(
                result(&report, proved)["kind"],
                "proved",
                "{solver} {proved}: {report}"
            );
        }
        for refuted in ["wrong_value", "second_claim_wrong"] {
            assert_eq!(
                result(&report, refuted)["kind"],
                "counterexample",
                "{solver} {refuted}: {report}"
            );
        }
        // A call outside the function's precondition proves nothing.
        let outside = result(&report, "outside_the_domain");
        assert_eq!(outside["kind"], "unprovable", "{solver}: {report}");
        assert!(
            outside["hint"]
                .as_str()
                .unwrap()
                .contains("precondition of called function"),
            "{solver}: {report}"
        );
    }
}

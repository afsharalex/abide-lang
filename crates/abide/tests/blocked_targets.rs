//! A function contract that is not proved blocks only what depends on it,
//! and every selected target still gets a result saying what happened.

use serde_json::Value;
use std::process::Command;

const SOURCE: &str = r"module Blocked;
fn good(n: int): int
  ensures result == n + 1
{ n + 1 }
fn bad(n: int): int
  ensures result == n + 2
{ n + 1 }
fn through_bad(n: int): int = bad(n);
lemma independent { all x: int | x + 0 == x; }
lemma uses_good { good(1) == 2; }
lemma uses_bad { bad(1) == 2; }
lemma uses_bad_indirectly { through_bad(1) == 2; }
entity Lamp { id: identity; on: bool = false; action switch() = { on' = true; } }
system Room(lamps: Store<Lamp>) {
  command switch() = { choose l: Lamp where true { l.switch(); } }
}
verify stays_valid [depth: 1] {
  assume { store lamps: Lamp[1]; let room = Room { lamps: lamps }; }
  assert always all l: Lamp | l.on or not l.on;
}
scene switched {
  given { store lamps: Lamp[1]; let room = Room { lamps: lamps }; let l = one Lamp in lamps; }
  when { room.switch(); }
  then { assert l.on; }
}
";

fn results(extra: &[&str]) -> Vec<(String, String, String)> {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("blocked.ab");
    std::fs::write(&path, SOURCE).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("verify")
        .arg(&path)
        .args(["--timeout", "20", "--report", "json"])
        .arg(dir.path())
        .args(extra)
        .output()
        .unwrap();
    let report: Value = serde_json::from_str(
        &std::fs::read_to_string(dir.path().join("blocked.report.json"))
            .unwrap_or_else(|error| panic!("{error}: {output:?}")),
    )
    .unwrap();
    assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
    assert!(!output.status.success(), "{report}");
    report["results"]
        .as_array()
        .unwrap()
        .iter()
        .map(|result| {
            (
                result["name"].as_str().unwrap().to_owned(),
                result["kind"].as_str().unwrap().to_owned(),
                result["hint"].as_str().unwrap_or("").to_owned(),
            )
        })
        .collect()
}

fn find<'a>(results: &'a [(String, String, String)], name: &str) -> &'a (String, String, String) {
    results
        .iter()
        .find(|(candidate, _, _)| candidate == name)
        .unwrap_or_else(|| panic!("no result for `{name}` in {results:?}"))
}

fn assert_blocked(results: &[(String, String, String)], name: &str) {
    let (_, kind, hint) = find(results, name);
    assert_eq!(kind, "unprovable", "{name}: {results:?}");
    assert!(
        hint.contains("not checked") && hint.contains("`bad`"),
        "{name}: {hint}"
    );
}

#[test]
fn every_target_is_reported_when_a_function_contract_fails() {
    for solver in ["z3", "cvc5"] {
        let results = results(&["--solver", solver]);
        assert_eq!(find(&results, "good").1, "fn_contract_proved");
        assert_eq!(find(&results, "bad").1, "fn_contract_failed");
        // Lemmas that do not depend on the failed function still run.
        assert_eq!(find(&results, "independent").1, "proved", "{results:?}");
        assert_eq!(find(&results, "uses_good").1, "proved", "{results:?}");
        // Dependents are reported as blocked, directly or through a helper.
        assert_blocked(&results, "uses_bad");
        assert_blocked(&results, "uses_bad_indirectly");
        // System-level targets are reported too, not silently dropped.
        assert_blocked(&results, "stays_valid");
        assert_blocked(&results, "switched");
        assert_eq!(results.len(), 8, "{results:?}");
    }
}

#[test]
fn an_explicitly_requested_target_always_gets_a_result() {
    let independent = results(&["--target", "lemma:independent"]);
    assert_eq!(find(&independent, "independent").1, "proved");

    let dependent = results(&["--target", "lemma:uses_bad"]);
    assert_blocked(&dependent, "uses_bad");
    assert!(!dependent.iter().any(|(name, _, _)| name == "independent"));

    let block = results(&["--target", "verify:stays_valid"]);
    assert_blocked(&block, "stays_valid");
    assert!(!block.iter().any(|(name, _, _)| name == "switched"));

    let scene = results(&["--target", "scene:switched"]);
    assert_blocked(&scene, "switched");
}

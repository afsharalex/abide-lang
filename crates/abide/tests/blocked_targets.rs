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
    results_for(SOURCE, extra)
}

fn results_for(source: &str, extra: &[&str]) -> Vec<(String, String, String)> {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("blocked.ab");
    std::fs::write(&path, source).unwrap();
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
    if extra.contains(&"verify:stays_valid") {
        assert!(output.status.success(), "{report}");
    } else {
        assert!(!output.status.success(), "{report}");
    }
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
    assert_eq!(find(&block, "stays_valid").1, "checked", "{block:?}");
    assert!(!block.iter().any(|(name, _, _)| name == "bad"));
    assert!(!block.iter().any(|(name, _, _)| name == "switched"));

    let scene = results(&["--target", "scene:switched"]);
    assert_blocked(&scene, "switched");
}

#[test]
fn a_selected_system_checks_only_reachable_function_contracts() {
    let source = include_str!("fixtures/selected_functions.ab");
    for solver in ["z3", "cvc5"] {
        for (target, body, expected) in [
            ("positive", source.to_owned(), "checked"),
            ("needs_fact", source.to_owned(), "unprovable"),
            (
                "positive",
                source.replace("m.ticks >= 0", "all i:int {wrong($) > 0} | i >= 0"),
                "unprovable",
            ),
            ("never_ticks", source.to_owned(), "counterexample"),
            (
                "positive",
                source.replace("= next(n);", "= wrong(n);"),
                "unprovable",
            ),
        ] {
            let dir = tempfile::tempdir().unwrap();
            let path = dir.path().join("selected.ab");
            std::fs::write(&path, body).unwrap();
            let output = Command::new(env!("CARGO_BIN_EXE_abide"))
                .arg("verify")
                .arg(&path)
                .args([
                    "--solver",
                    solver,
                    "--timeout",
                    "15",
                    "--target",
                    &format!("verify:{target}"),
                    "--report",
                    "json",
                ])
                .arg(dir.path())
                .output()
                .unwrap();
            let report: Value = serde_json::from_slice(
                &std::fs::read(dir.path().join("selected.report.json"))
                    .unwrap_or_else(|e| panic!("{e}: {output:?}")),
            )
            .unwrap();
            assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
            let rows = report["results"].as_array().unwrap();
            let row = rows.iter().find(|r| r["name"] == target).unwrap();
            assert_eq!(row["kind"], expected, "{solver}: {report}");
            if expected == "unprovable" {
                assert!(row["hint"].as_str().unwrap().contains("wrong"), "{row}");
                assert!(rows
                    .iter()
                    .any(|r| r["name"] == "wrong" && r["kind"] == "fn_contract_failed"));
            } else {
                assert!(
                    rows.iter()
                        .any(|r| r["name"] == "next" && r["kind"] == "fn_contract_proved"),
                    "{report}"
                );
                assert!(rows.iter().all(|r| r["name"] != "wrong"), "{report}");
            }
        }
    }
}

#[test]
fn primed_query_capability_reports_all_selected_targets() {
    let source = r"module Q;
system S() {
  x: int = 0;
  query twice() = x * 2;
  command inc() ensures twice'() == twice() + 2 = { x' = x + 1; }
}
verify v [depth: 3] { assume { let s = S {}; } assert always x >= 0; }
verify w [depth: 3] { assume { let s = S {}; } assert always x < 100; }";
    for solver in ["z3", "cvc5"] {
        let all = results_for(source, &["--solver", solver]);
        for name in ["v", "w"] {
            let (_, kind, hint) = find(&all, name);
            assert_eq!(kind, "unprovable");
            assert!(
                hint.contains("not checked")
                    && hint.contains("unsupported primed form")
                    && hint.contains("S::inc"),
                "{hint}"
            );
        }
        let selected = results_for(source, &["--solver", solver, "--target", "verify:w"]);
        assert_eq!(find(&selected, "w"), find(&all, "w"));
        assert!(!selected.iter().any(|(n, _, _)| n == "v"));
    }
}

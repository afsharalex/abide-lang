use serde_json::Value;
use std::process::Command;

fn report(source: &str, solver: &str, bounded: bool) -> (Value, bool) {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("scope.ab");
    std::fs::write(&path, source).unwrap();
    let mut command = Command::new(env!("CARGO_BIN_EXE_abide"));
    command.arg("verify").arg(&path);
    if bounded {
        command.arg("--bounded-only");
    }
    let output = command
        .args(["--solver", solver, "--timeout", "10", "--report", "json"])
        .arg(dir.path())
        .output()
        .unwrap();
    let report: Value = serde_json::from_str(
        &std::fs::read_to_string(dir.path().join("scope.report.json"))
            .unwrap_or_else(|error| panic!("{error}: {output:?}")),
    )
    .unwrap();
    (report, output.status.success())
}

fn verdict(source: &str, solver: &str, bounded: bool, expected: &str) -> Value {
    let (report, success) = report(source, solver, bounded);
    assert_eq!(
        report["diagnostics"],
        serde_json::json!([]),
        "{source}\n{report}"
    );
    assert_eq!(report["results"].as_array().unwrap().len(), 1, "{report}");
    assert_eq!(report["results"][0]["kind"], expected, "{source}\n{report}");
    assert_eq!(
        success,
        matches!(expected, "checked" | "scene_pass"),
        "{report}"
    );
    report
}

#[test]
fn invalid_map_updates_are_rejected_before_backend_execution() {
    for solver in ["z3", "cvc5"] {
        let source = "verify update { assert Map((1, 10), (2, 20))[1 := 15][1] == 15; }";
        let (report, success) = report(source, solver, false);
        assert!(!success, "{report}");
        assert!(
            report["diagnostics"].as_array().unwrap().iter().any(|d| {
                d["severity"] == "Error"
                    && d["message"]
                        .as_str()
                        .is_some_and(|s| s.contains("update") && s.contains("expects"))
            }),
            "{report}"
        );
        assert!(report["results"].as_array().unwrap().is_empty(), "{report}");
        for (expected, kind) in [(15, "checked"), (16, "counterexample")] {
            verdict(
                &format!("verify update {{ assert Map(1, 10, 2, 20)[1 := 15][1] == {expected}; }}"),
                solver,
                false,
                kind,
            );
        }
    }
}

#[test]
fn set_membership_updates_preserve_insertion_deletion_and_other_members() {
    for solver in ["z3", "cvc5"] {
        for (claim, expected) in [
            ("3 in Set(1, 2)[3 := true]", "checked"),
            ("not (3 in Set(1, 2)[3 := true])", "counterexample"),
            ("not (3 in Set(1, 2, 3)[3 := false])", "checked"),
            ("3 in Set(1, 2, 3)[3 := false]", "counterexample"),
            ("1 in Set(1, 2, 3)[3 := false]", "checked"),
        ] {
            verdict(
                &format!("verify membership {{ assert {claim}; }}"),
                solver,
                false,
                expected,
            );
        }
    }
}

#[test]
fn unknown_collection_operations_name_the_operation_and_the_alternatives() {
    // `Seq::slice` previously surfaced as "named type `Seq` reached IR lowering".
    for (call, operation, alternative) in [
        ("Seq::slice(xs, 0, 2)", "Seq::slice", "`tail`"),
        ("Seq::reverse(xs)", "Seq::reverse", "`concat`"),
        ("Set::size(Set(1, 2))", "Set::size", "`union`"),
        ("Map::keys(Map(1, 2))", "Map::keys", "`domain`"),
    ] {
        let source = format!(
            "module Ops;\nfn f(xs: Seq<int>): bool\n  ensures true\n{{ {call} == {call} }}\n"
        );
        let (report, success) = report(&source, "z3", false);
        assert!(!success, "{source}\n{report}");
        let messages: Vec<&str> = report["diagnostics"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|d| d["severity"] == "Error")
            .map(|d| d["message"].as_str().unwrap())
            .collect();
        assert!(
            messages
                .iter()
                .any(|message| message.contains(&format!("`{operation}`"))
                    && message.contains(alternative)),
            "{source}\n{messages:?}"
        );
        assert!(
            !messages
                .iter()
                .any(|message| message.contains("reached IR lowering")),
            "{messages:?}"
        );
        assert!(report["results"].as_array().unwrap().is_empty(), "{report}");
    }
    // A known operation with the wrong number of arguments says so.
    let source =
        "module Ops;\nfn f(xs: Seq<int>): Seq<int>\n  ensures true\n{ Seq::tail(xs, 1) }\n";
    let (report, success) = report(source, "z3", false);
    assert!(!success, "{report}");
    assert!(
        report["diagnostics"]
            .as_array()
            .unwrap()
            .iter()
            .any(|d| d["message"]
                .as_str()
                .is_some_and(|m| m.contains("`Seq::tail`") && m.contains("1 argument"))),
        "{report}"
    );
}

#[test]
fn supported_collection_operations_still_verify() {
    let source = "module Ops;
fn parts(xs: Seq<int>, ys: Seq<int>): int
  requires #xs > 0
  ensures result == #xs + #ys
{ if Seq::empty(ys) { 1 + Seq::length(Seq::tail(xs)) } else { #Seq::concat(xs, ys) } }
fn first(xs: Seq<int>): int
  requires #xs > 0
  ensures result == xs[0]
{ Seq::head(xs) }
fn keys(m: Map<int, int>, k: int): bool
  ensures result == (k in m)
{ Map::has(m, k) }
";
    for solver in ["z3", "cvc5"] {
        let (report, _) = report(source, solver, false);
        assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
        let results = report["results"].as_array().unwrap();
        assert_eq!(results.len(), 3, "{report}");
        assert!(
            results.iter().all(|r| r["kind"] == "fn_contract_proved"),
            "{report}"
        );
    }
}

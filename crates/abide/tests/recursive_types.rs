//! Recursive enums: matching, constructing and inspecting recursive values
//! must produce ordinary verdicts or diagnostics, never a crash.

use serde_json::Value;
use std::process::{Command, Output};

const LIST: &str = "module Recursive;\nenum L = Nil | Cons { head: int, tail: L };\n";

fn run(command: &str, source: &str, extra: &[&str]) -> (Output, Option<Value>) {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("recursive.ab");
    std::fs::write(&path, source).unwrap();
    let mut invocation = Command::new(env!("CARGO_BIN_EXE_abide"));
    invocation.arg(command).arg(&path).args(extra);
    if command == "verify" {
        invocation
            .args(["--timeout", "20", "--report", "json"])
            .arg(dir.path());
    }
    let output = invocation.output().unwrap();
    let report = std::fs::read_to_string(dir.path().join("recursive.report.json"))
        .ok()
        .map(|text| serde_json::from_str(&text).unwrap());
    (output, report)
}

fn text(output: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

/// The process ended by returning an exit status, not by a signal or abort.
fn assert_no_crash(output: &Output) {
    let text = text(output);
    assert!(
        output.status.code().is_some(),
        "terminated by signal: {text}"
    );
    assert!(
        !text.contains("overflowed its stack") && !text.contains("panicked"),
        "{text}"
    );
}

fn error_messages(report: &Value) -> Vec<String> {
    report["diagnostics"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|d| d["severity"] == "Error")
        .map(|d| d["message"].as_str().unwrap().to_owned())
        .collect()
}

#[test]
fn exhaustive_matches_over_a_recursive_enum_elaborate_without_a_wildcard() {
    for body in [
        // The original crash: every constructor listed, no recursion needed.
        "fn tag(l: L): int = match l { Nil => 0  Cons { .. } => 1 };",
        "fn head_or(l: L, d: int): int = match l { Nil => d  Cons { head: h, tail: t } => h };",
        // Nested constructor patterns that together cover the tail.
        "fn shape(l: L): int = match l {
  Nil => 0
  Cons { tail: Nil, .. } => 1
  Cons { tail: Cons { .. }, .. } => 2
};",
        "fn third(l: L): int = match l {
  Cons { tail: Cons { tail: Cons { head: h, .. }, .. }, .. } => h
  Cons { tail: Cons { tail: Nil, .. }, .. } => 0
  Cons { tail: Nil, .. } => 0
  Nil => 0
};",
    ] {
        let source = format!("{LIST}{body}\n");
        for command in ["elaborate", "verify"] {
            let (output, report) = run(command, &source, &[]);
            assert_no_crash(&output);
            if let Some(report) = report {
                assert_eq!(error_messages(&report), Vec::<String>::new(), "{source}");
            } else {
                assert!(output.status.success(), "{source}\n{}", text(&output));
            }
        }
    }
}

#[test]
fn missing_cases_over_a_recursive_enum_are_reported_not_crashed() {
    for body in [
        "fn tag(l: L): int = match l { Nil => 0 };",
        "fn tag(l: L): int = match l { Cons { .. } => 1 };",
        // `Cons` with a `Nil` tail is not covered.
        "fn shape(l: L): int = match l { Nil => 0  Cons { tail: Cons { .. }, .. } => 2 };",
        // A list of exactly two elements is not covered.
        "fn deep(l: L): int = match l {
  Nil => 0
  Cons { tail: Nil, .. } => 1
  Cons { tail: Cons { tail: Cons { .. }, .. }, .. } => 3
};",
    ] {
        let source = format!("{LIST}{body}\n");
        let (output, report) = run("verify", &source, &[]);
        assert_no_crash(&output);
        assert!(!output.status.success(), "{source}");
        let messages = error_messages(&report.expect("a report with diagnostics"));
        assert!(
            messages.iter().any(|m| m.contains("exhaustive")),
            "{source}\n{messages:?}"
        );
    }
}

#[test]
fn mutually_recursive_enums_are_checked_too() {
    let source = "module Recursive;
enum Tree = Leaf | Node { children: Forest };
enum Forest = Empty | More { first: Tree, rest: Forest };
fn leafy(t: Tree): bool = match t { Leaf => true  Node { children: Empty } => true  Node { children: More { .. } } => false };
fn first_is_leaf(f: Forest): bool = match f { Empty => false  More { first: Leaf, .. } => true  More { first: Node { .. }, .. } => false };
";
    for command in ["elaborate", "verify"] {
        let (output, report) = run(command, source, &[]);
        assert_no_crash(&output);
        if let Some(report) = report {
            assert_eq!(error_messages(&report), Vec::<String>::new());
        }
    }
}

#[test]
fn termination_only_functions_bind_match_variables() {
    // No `ensures`: only termination is checked. Recursive calls on variables
    // bound by a match arm previously reported "unbound variable".
    let source = "module Recursive;
enum Tree = Leaf | Node { left: Tree, right: Tree };
fn size(t: Tree, fuel: int): int
  requires fuel >= 0
  decreases fuel
{ if fuel == 0 { 0 } else { match t { Node { left: l, right: r } => 1 + size(l, fuel - 1) + size(r, fuel - 1)  _ => 1 } } }
fn guarded(t: Tree, fuel: int): int
  requires fuel >= 0
  decreases fuel
{ match t { Node { left: l, right: r } if fuel > 0 => guarded(r, fuel - 1)  _ => 0 } }
fn stuck(t: Tree, fuel: int): int
  requires fuel >= 0
  decreases fuel
{ if fuel == 0 { 0 } else { match t { Node { left: l, right: r } => 1 + stuck(l, fuel)  _ => 1 } } }
";
    for solver in ["z3", "cvc5"] {
        let (output, report) = run("verify", source, &["--solver", solver]);
        assert_no_crash(&output);
        let report = report.unwrap();
        assert_eq!(error_messages(&report), Vec::<String>::new());
        let results = report["results"].as_array().unwrap();
        let unproved: Vec<(&str, &str)> = results
            .iter()
            .filter(|r| r["kind"] == "unprovable")
            .map(|r| {
                (
                    r["name"].as_str().unwrap(),
                    r["hint"].as_str().unwrap_or(""),
                )
            })
            .collect();
        assert!(
            unproved
                .iter()
                .all(|(_, hint)| !hint.contains("unbound variable")),
            "{solver}: {unproved:?}"
        );
        // Only the function whose measure does not decrease is rejected.
        assert_eq!(unproved.len(), 1, "{solver}: {report}");
        assert_eq!(unproved[0].0, "fn_stuck", "{solver}: {unproved:?}");
    }
}

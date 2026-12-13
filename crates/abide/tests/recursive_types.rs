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
        if !extra.contains(&"--timeout") {
            invocation.args(["--timeout", "20"]);
        }
        invocation.args(["--report", "json"]).arg(dir.path());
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

const EXPR: &str = "module Recursive;
enum Expr = Lit { value: int } | Add { left: Expr, right: Expr } | Neg { inner: Expr };
";

/// Verify `source` on one solver and return `(name, kind)` for every result.
fn verdicts(source: &str, solver: &str) -> (Value, Vec<(String, String)>) {
    let (output, report) = run("verify", source, &["--solver", solver]);
    assert_no_crash(&output);
    let report = report.unwrap_or_else(|| panic!("no report: {}", text(&output)));
    let verdicts = report["results"]
        .as_array()
        .unwrap()
        .iter()
        .map(|r| {
            (
                r["name"].as_str().unwrap().to_owned(),
                r["kind"].as_str().unwrap().to_owned(),
            )
        })
        .collect();
    (report, verdicts)
}

fn kind_of(verdicts: &[(String, String)], name: &str) -> String {
    verdicts
        .iter()
        .find(|(found, _)| found == name)
        .map_or_else(
            || panic!("no result for {name}: {verdicts:?}"),
            |(_, kind)| kind.clone(),
        )
}

#[test]
fn contracts_construct_and_inspect_recursive_values_on_both_solvers() {
    let source = format!(
        "{EXPR}
fn wrap(e: Expr): Expr ensures true {{ @Neg {{ inner: e }} }}
fn wrap_is_neg(e: Expr): bool ensures result
{{ match @Neg {{ inner: e }} {{ Neg {{ .. }} => true  _ => false }} }}
fn unwrap_wrapped(e: Expr): Expr ensures result == e
{{ match @Neg {{ inner: e }} {{ Neg {{ inner: i }} => i  _ => e }} }}
fn two(): Expr ensures result != @Lit {{ value: 2 }}
{{ @Add {{ left: @Lit {{ value: 1 }}, right: @Lit {{ value: 1 }} }} }}
fn nested(e: Expr): int ensures result == 1
{{ match @Neg {{ inner: @Neg {{ inner: e }} }} {{ Neg {{ inner: Neg {{ .. }} }} => 1  _ => 0 }} }}
fn wrap_changes(e: Expr): Expr ensures result == e {{ @Neg {{ inner: e }} }}
fn shallow(e: Expr): int ensures result == 0
{{ match e {{ Neg {{ inner: Neg {{ .. }} }} => 1  _ => 0 }} }}"
    );
    for solver in ["z3", "cvc5"] {
        let (report, verdicts) = verdicts(&source, solver);
        for proved in ["wrap", "wrap_is_neg", "unwrap_wrapped", "two", "nested"] {
            assert_eq!(
                kind_of(&verdicts, proved),
                "fn_contract_proved",
                "{solver}: {report}"
            );
        }
        // A wrapped value is never the value it wraps, and a value can be a
        // doubly nested negation: both false claims are refuted.
        for failed in ["wrap_changes", "shallow"] {
            assert_eq!(
                kind_of(&verdicts, failed),
                "fn_contract_failed",
                "{solver}: {report}"
            );
        }
        assert_eq!(verdicts.len(), 7, "{solver}: {report}");
    }
}

#[test]
fn recursive_functions_over_recursive_values_keep_their_verdicts() {
    let source = format!(
        "{EXPR}
fn eval(e: Expr, fuel: int): int
  requires fuel >= 0
  decreases fuel
{{ if fuel == 0 {{ 0 }} else {{ match e {{
  Lit {{ value: v }} => v
  Add {{ left: l, right: r }} => eval(l, fuel - 1) + eval(r, fuel - 1)
  Neg {{ inner: i }} => 0 - eval(i, fuel - 1)
}} }} }}
fn lit_evaluates(n: int): int ensures result == n {{ eval(@Lit {{ value: n }}, 1) }}
fn neg_evaluates(n: int): int ensures result == 0 - n
{{ eval(@Neg {{ inner: @Lit {{ value: n }} }}, 2) }}
fn neg_is_not_identity(n: int): int ensures result == n
{{ eval(@Neg {{ inner: @Lit {{ value: n }} }}, 2) }}"
    );
    for solver in ["z3", "cvc5"] {
        let (report, verdicts) = verdicts(&source, solver);
        for proved in ["eval", "lit_evaluates", "neg_evaluates"] {
            assert_eq!(
                kind_of(&verdicts, proved),
                "fn_contract_proved",
                "{solver}: {report}"
            );
        }
        assert_eq!(
            kind_of(&verdicts, "neg_is_not_identity"),
            "fn_contract_failed",
            "{solver}: {report}"
        );
    }
}

#[test]
fn mutually_recursive_enums_hold_values_of_each_other() {
    let source = "module Recursive;
enum Stmt = Skip | Block { first: Stmt, rest: Stmt } | Eval { e: Term };
enum Term = Num { n: int } | Do { body: Stmt };
fn lift(t: Term): Stmt ensures true { @Eval { e: t } }
fn nest(s: Stmt): Term ensures result != @Num { n: 0 } { @Do { body: s } }
fn roundtrip(s: Stmt): Stmt ensures result == s
{ match @Do { body: s } { Do { body: b } => b  _ => @Skip } }
fn wrong(s: Stmt): Stmt ensures result == s { @Eval { e: @Do { body: s } } }";
    for solver in ["z3", "cvc5"] {
        let (report, verdicts) = verdicts(source, solver);
        for proved in ["lift", "nest", "roundtrip"] {
            assert_eq!(
                kind_of(&verdicts, proved),
                "fn_contract_proved",
                "{solver}: {report}"
            );
        }
        assert_eq!(
            kind_of(&verdicts, "wrong"),
            "fn_contract_failed",
            "{solver}: {report}"
        );
    }
}

#[test]
fn recursive_values_nest_inside_sequences() {
    let source = "module Recursive;
enum Json = Null | Num { n: int } | Arr { items: Seq<Json> };
enum Rose = Tip | Branch { sub: Seq<Bush> };
enum Bush = Bud { r: Rose };
fn single(j: Json): Json ensures result != @Null { @Arr { items: Seq(j) } }
fn first_back(j: Json): Json ensures result == j
{ match @Arr { items: Seq(j) } {
    Arr { items: xs } => if #xs > 0 { xs[0] } else { @Null }
    _ => @Null
} }
fn width(j: Json): int ensures result >= 0 { match j { Arr { items: xs } => #xs  _ => 0 } }
fn bush(r: Rose): Rose ensures result != @Tip { @Branch { sub: Seq(@Bud { r: r }) } }
fn contains_itself(j: Json): Json ensures result != j { @Arr { items: Seq(j, j) } }
fn wrong(j: Json): Json ensures result == j { @Arr { items: Seq(j) } }
fn empty_array_is_null(): bool ensures result
{ @Arr { items: Seq::tail(Seq(@Null)) } == @Null }";
    let expected = [
        ("single", "fn_contract_proved"),
        ("first_back", "fn_contract_proved"),
        ("width", "fn_contract_proved"),
        ("bush", "fn_contract_proved"),
        ("contains_itself", "fn_contract_proved"),
        ("wrong", "fn_contract_failed"),
        ("empty_array_is_null", "fn_contract_failed"),
    ];
    for solver in ["z3", "cvc5"] {
        let (report, results) = verdicts(source, solver);
        for (name, kind) in expected {
            assert_eq!(kind_of(&results, name), kind, "{solver} {name}: {report}");
        }
    }
}

#[test]
fn recursion_through_other_containers_is_reported_not_approximated() {
    for (source, name) in [
        (
            "module Recursive;
enum Json = Null | Obj { members: Map<Json, int> };
fn null(): Json ensures true { @Null }",
            "Json",
        ),
        (
            "module Recursive;
enum T = Leaf | Node { kids: Set<T> };
fn leaf(): T ensures true { @Leaf }",
            "T",
        ),
    ] {
        for solver in ["z3", "cvc5"] {
            let (report, verdicts) = verdicts(source, solver);
            assert!(
                verdicts
                    .iter()
                    .all(|(_, kind)| kind == "verification_error"),
                "{solver}: {report}"
            );
            let reason = report["results"][0]["reason"].as_str().unwrap();
            assert!(
                reason.contains(&format!(
                    "enum `{name}` refers to itself inside an unsupported container"
                )),
                "{solver}: {report}"
            );
        }
    }
}

#[test]
fn non_recursive_payload_enums_are_unchanged() {
    let source = "module Recursive;
enum Colour = Red | Green | Blue;
enum Shape = Dot | Box { side: int, fill: Colour };
fn paint(c: Colour): Shape ensures result != @Dot { @Box { side: 1, fill: c } }
fn bad(c: Colour): Colour ensures result == @Red { c }";
    for solver in ["z3", "cvc5"] {
        let (report, verdicts) = verdicts(source, solver);
        assert_eq!(
            kind_of(&verdicts, "paint"),
            "fn_contract_proved",
            "{solver}: {report}"
        );
        assert_eq!(
            kind_of(&verdicts, "bad"),
            "fn_contract_failed",
            "{solver}: {report}"
        );
    }
}

#[test]
fn structural_decreases_distinguishes_children_from_unchanged_or_larger_calls() {
    let source = "module Structural;
enum Tree = Leaf | Node { child: Tree };
fn identity_tree(t: Tree): Tree ensures result == t { t }
fn depth(t: Tree): int ensures result >= 0 decreases t
{ match t { Node { child: c } => 1 + depth(identity_tree(c))  _ => 0 } }
fn rebuild(t: Tree): Tree ensures result == t decreases t
{ match t { Node { child: c } => @Node { child: rebuild(c) } _ => @Leaf } }
fn twice(t: Tree): int decreases t
{ match t { Node { child: Node { child: c } } => twice(c)  _ => 0 } }
fn phased(t: Tree, n: int): int requires n >= 0 ensures result >= 0 decreases t, n
{ if n > 0 { phased(t, n - 1) } else { match t { Node { child: c } => phased(c, 2)  _ => 0 } } }
fn stuck(t: Tree): int ensures result >= 0 decreases t
{ match t { Node { .. } => stuck(t)  _ => 0 } }
fn larger(t: Tree): int decreases t { larger(@Node { child: t }) }";
    for solver in ["z3", "cvc5"] {
        let (report, results) = verdicts(source, solver);
        for name in ["depth", "rebuild", "twice", "phased"] {
            assert_eq!(
                kind_of(&results, name),
                "fn_contract_proved",
                "{solver}: {report}"
            );
        }
        for name in ["fn_stuck", "fn_larger"] {
            assert_eq!(kind_of(&results, name), "unprovable", "{solver}: {report}");
        }
    }
}

#[test]
fn compiler_preservation_covers_every_stack_and_detects_a_missing_negation() {
    let source = include_str!("../../../examples/tiny_compiler.ab");
    let negation = "Seq::concat(compile(i), Seq(@NegI))";
    assert_eq!(source.matches(negation).count(), 1);
    let faulty = source.replace(negation, "compile(i)");
    for solver in ["z3", "cvc5"] {
        let (out, report) = run("verify", source, &["--solver", solver, "--timeout", "15"]);
        assert_no_crash(&out);
        let report = report.unwrap_or_else(|| panic!("missing report: {}", text(&out)));
        // Even if the first induction attempt is inconclusive, all six
        // contracts must finish inside the original command deadline.
        assert!(out.status.success(), "{solver}: {report}");
        for name in [
            "compile_correct",
            "exec_concat",
            "negative_literal",
            "compile",
            "eval",
            "exec",
        ] {
            assert!(
                report["results"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|r| r["name"] == name && r["kind"] == "fn_contract_proved"),
                "{solver}: {report}"
            );
        }
        let (out, report) = run(
            "verify",
            &faulty,
            &[
                "--solver",
                solver,
                "--timeout",
                "15",
                "--target",
                "negative_literal",
            ],
        );
        assert_no_crash(&out);
        let report = report.unwrap_or_else(|| panic!("missing report: {}", text(&out)));
        assert!(
            report["results"]
                .as_array()
                .unwrap()
                .iter()
                .any(|r| r["name"] == "negative_literal" && r["kind"] == "fn_contract_failed"),
            "{solver}: {report}"
        );
    }
}

#[test]
fn structural_induction_preserves_domains_and_refutes_false_bases() {
    let source = "module Trust;
enum Tree = Leaf | Node { child: Tree };
fn nonempty(t: Tree): bool requires t != @Leaf ensures result { true }
fn false_base(t: Tree): bool ensures result decreases t
{ match t { Leaf => false Node { child: c } => false_base(c) } }
fn outside(t: Tree): bool ensures result decreases t
{ match t { Leaf => nonempty(t) Node { child: c } => outside(c) } }
fn seven(t: Tree): int ensures result >= 0 decreases t
{ match t { Leaf => 7 Node { child: c } => seven(c) } }
fn seven_is_eight(t: Tree): bool ensures result decreases t
{ match t { Leaf => seven(t) == 8 Node { child: c } => seven_is_eight(c) } }";
    for solver in ["z3", "cvc5"] {
        let (report, results) = verdicts(source, solver);
        for (name, kind) in [
            ("false_base", "fn_contract_failed"),
            ("nonempty", "fn_contract_proved"),
            ("fn_outside", "unprovable"),
            ("seven", "fn_contract_proved"),
            ("seven_is_eight", "fn_contract_failed"),
        ] {
            assert_eq!(kind_of(&results, name), kind, "{solver}: {report}");
        }
        let outside = report["results"]
            .as_array()
            .unwrap()
            .iter()
            .find(|r| r["name"] == "fn_outside")
            .unwrap();
        assert!(
            outside["hint"].as_str().unwrap().contains("precondition"),
            "{report}"
        );
    }
}

#[test]
fn mutually_recursive_parser_checks_nested_and_truncated_inputs() {
    let source = include_str!("../../../examples/nested_token_parser.ab");
    for solver in ["z3", "cvc5"] {
        let (report, results) = verdicts(source, solver);
        for name in [
            "parse_item",
            "parse_group",
            "nested_group",
            "truncated_group",
        ] {
            assert_eq!(kind_of(&results, name), "fn_contract_proved", "{report}");
        }
    }
}

#[test]
fn failed_peer_obligations_do_not_publish_contracts_to_selected_callers() {
    let source = "fn evaluate(n: int): int requires n >= 0 ensures result == 0 decreases n, 1 { dispatch(n) }
fn dispatch(n: int): int requires n >= 0 ensures result == 0 decreases n, 0
{ if n == 0 { 0 } else { evaluate(n - 1) } }
fn client(n: int): int requires n >= 0 ensures result == 0 { evaluate(n) }";
    for solver in ["z3", "cvc5"] {
        for (from, to, hint) in [
            ("{ dispatch(n) }", "{ dispatch(n + 1) }", "decrease"),
            ("else { evaluate(n - 1)", "else { evaluate(n)", "decrease"),
            (
                "requires n >= 0 ensures result == 0 decreases n, 0",
                "requires n > 0 ensures result == 0 decreases n, 0",
                "precondition",
            ),
            ("decreases n, 0", "decreases n", "incompatible"),
            ("if n == 0 { 0 }", "if n == 0 { 1 }", ""),
            ("if n == 0 { 0 }", "if n == 0 { sorry }", ""),
        ] {
            let candidate = source.replace(from, to);
            let (output, report) = run(
                "verify",
                &candidate,
                &["--target", "client", "--solver", solver],
            );
            assert_no_crash(&output);
            let report = report.unwrap();
            let results = report["results"].as_array().unwrap();
            assert!(
                results.iter().all(|r| r["kind"] != "fn_contract_proved"),
                "{from} -> {to}: {report}"
            );
            assert!(
                results
                    .iter()
                    .any(|r| r["name"] == "fn_client" && r["kind"] == "unprovable"),
                "{report}"
            );
            if to == "if n == 0 { 1 }" {
                let fault = results
                    .iter()
                    .find(|r| r["name"] == "dispatch")
                    .expect("false base must be confirmed");
                assert_eq!(fault["kind"], "fn_contract_failed", "{report}");
            }
            if to.contains("sorry") {
                assert!(
                    results
                        .iter()
                        .any(|r| r["name"] == "dispatch" && r["kind"] == "fn_contract_admitted"),
                    "{report}"
                );
            }
            if !hint.is_empty() {
                assert!(
                    results
                        .iter()
                        .any(|r| r["hint"].as_str().is_some_and(|text| text.contains(hint))),
                    "{report}"
                );
            }
        }
        let (report, results) = verdicts(source, solver);
        assert_eq!(
            kind_of(&results, "client"),
            "fn_contract_proved",
            "{report}"
        );
    }
}

#[test]
fn mutual_tree_phases_and_termination_only_groups_check_each_call() {
    let tree = "enum Term = Lit { n: int } | Ret { child: Term };
fn eval(t: Term): int ensures result >= 0 decreases t, 1 { dispatch(t) }
fn dispatch(t: Term): int ensures result >= 0 decreases t, 0
{ match t { Lit { n: v } => if v < 0 { 0 } else { v }
            Ret { child: c } => eval(c) } }
fn concrete(): int ensures result == 3 { eval(@Ret { child: @Lit { n: 3 } }) }";
    let numbers = "fn even(n: int): bool requires n >= 0 decreases n { if n == 0 { true } else { odd(n - 1) } }
fn odd(n: int): bool requires n >= 0 decreases n { if n == 0 { false } else { even(n - 1) } }";
    let nullary = "fn empty(): int ensures result == 4 decreases 1 { read(0) }
fn read(n: int): int requires n >= 0 ensures result == 4 decreases n
{ if n <= 1 { 4 } else { empty() } }
fn exact(): int ensures result == 4 { empty() }";
    for solver in ["z3", "cvc5"] {
        let (report, results) = verdicts(nullary, solver);
        assert_eq!(kind_of(&results, "exact"), "fn_contract_proved", "{report}");
        let bad = nullary.replace(
            "fn empty(): int ensures",
            "fn empty(): int requires false ensures",
        );
        let (report, results) = verdicts(&bad, solver);
        assert_eq!(kind_of(&results, "fn_read"), "unprovable", "{report}");
        assert_eq!(kind_of(&results, "fn_exact"), "unprovable", "{report}");
        let (report, results) = verdicts(tree, solver);
        assert_eq!(
            kind_of(&results, "concrete"),
            "fn_contract_proved",
            "{report}"
        );
        let (report, results) = verdicts(&tree.replace("=> eval(c)", "=> eval(t)"), solver);
        assert_eq!(kind_of(&results, "fn_dispatch"), "unprovable", "{report}");
        assert_eq!(kind_of(&results, "fn_concrete"), "unprovable", "{report}");
        let (report, results) = verdicts(numbers, solver);
        for member in ["even", "odd"] {
            assert_eq!(kind_of(&results, member), "fn_contract_proved", "{report}");
        }
        let (report, results) = verdicts(&numbers.replace("even(n - 1)", "even(n)"), solver);
        for member in ["fn_even", "fn_odd"] {
            assert_eq!(kind_of(&results, member), "unprovable", "{report}");
        }
    }
}

#[test]
fn mutual_proof_requires_checked_transitive_prerequisites() {
    let source = "fn value(x: int): int ensures result == 0 { 0 }
fn forward(x: int): int { value(x) }
fn enter(n: int): int requires n >= 0 ensures result == 0 decreases n, 1 { scan(n) }
fn scan(n: int): int requires n >= 0 ensures result == 0 decreases n, 0
{ if n == 0 { forward(n) } else { enter(n - 1) } }
fn client(n: int): int requires n >= 0 ensures result == 0 { enter(n) }";
    for solver in ["z3", "cvc5"] {
        let (report, ok) = verdicts(source, solver);
        assert_eq!(kind_of(&ok, "client"), "fn_contract_proved", "{report}");
        let faulty = source.replacen("ensures result == 0", "ensures result == 1", 1);
        let (report, bad) = verdicts(&faulty, solver);
        assert_eq!(kind_of(&bad, "value"), "fn_contract_failed", "{report}");
        for name in ["fn_enter", "fn_scan", "fn_client"] {
            assert_eq!(kind_of(&bad, name), "unprovable", "{report}");
        }
    }
}

#[test]
fn recursive_record_and_tuple_fields_preserve_their_values() {
    let source = "module RecursiveProducts;
struct Pair { left: Tree, right: Tree }
enum Tree = Leaf | Fork { kids: Pair } | Tag { child: (int, Tree) };
fn project(t: Tree): Tree ensures result == t
{ match @Fork { kids: Pair { left: @Leaf, right: t } } {
    Fork { kids: p } => p.right  _ => @Leaf } }
fn acyclic(t: Tree): bool ensures result
{ t != @Tag { child: (1, @Fork { kids: Pair { left: t, right: @Leaf } }) } }
fn wrong(): bool ensures result
{ @Leaf == @Tag { child: (1, @Leaf) } }";
    for solver in ["z3", "cvc5"] {
        let (report, results) = verdicts(source, solver);
        for (name, expected) in [
            ("project", "fn_contract_proved"),
            ("acyclic", "fn_contract_proved"),
            ("wrong", "fn_contract_failed"),
        ] {
            assert_eq!(kind_of(&results, name), expected, "{solver}: {report}");
        }
        assert_eq!(results.len(), 3, "{solver}: {report}");
    }
}

#[test]
fn mutual_recursion_through_nested_products_keeps_the_tuple_label() {
    let source = "module Mutual;
struct Link { edge: (int, Branch) }
enum Tree = Leaf | Node { link: Link };
enum Branch = Empty | Back { tree: Tree };
fn roundtrip(t: Tree): (int, Branch) ensures result == (7, @Back { tree: t })
{ match @Node { link: Link { edge: (7, @Back { tree: t }) } } {
  Node { link: l } => l.edge
  _ => (1, @Empty)
} }
fn loop_free(t: Tree): bool ensures result {
  t != @Node { link: Link { edge: (7, @Back { tree: t }) } }
}
fn wrong(): bool ensures result {
  @Node { link: Link { edge: (7, @Empty) } } == @Node { link: Link { edge: (8, @Empty) } }
}";
    for solver in ["z3", "cvc5"] {
        let (report, results) = verdicts(source, solver);
        for name in ["roundtrip", "loop_free"] {
            assert_eq!(
                kind_of(&results, name),
                "fn_contract_proved",
                "{solver}: {report}"
            );
        }
        assert_eq!(
            kind_of(&results, "wrong"),
            "fn_contract_failed",
            "{solver}: {report}"
        );
    }
}

#[test]
fn recursive_product_domains_check_each_descendant_and_constructor() {
    let source = "type Byte = int { $ >= 0 and $ < 256 };
struct Link { value: Byte, child: Tree }
enum Tree = End | More { item: Link } | Tagged { pair: (Byte,Tree) };
fn second(t: Tree): int ensures result < 256 {
 match t { End => 0 More { item: l } => match l.child { More { item: n } => n.value _ => 0 } _ => 0 }
}
fn valid(): Tree ensures result != @End { @More { item: Link { value: 255, child: @End } } }
fn invalid(): Tree ensures result != @End { @More { item: Link { value: 256, child: @End } } }
fn valid_tuple(): Tree ensures result != @End { @Tagged { pair: (255,@End) } }
fn invalid_tuple(): Tree ensures result != @End { @Tagged { pair: (256,@End) } }
fn wrong_record(): Tree ensures result == @End { @More { item: Link { value: 255, child: @End } } }
fn wrong_tuple(): Tree ensures result == @End { @Tagged { pair: (255,@End) } }";
    for solver in ["z3", "cvc5"] {
        let (report, results) = verdicts(source, solver);
        assert_eq!(results.len(), 8, "{report}");
        for name in ["$domain_Tree", "second", "valid", "valid_tuple"] {
            assert_eq!(
                kind_of(&results, name),
                "fn_contract_proved",
                "{solver}: {report}"
            );
        }
        // Ill-typed fields fail at construction, before checking the postcondition.
        for (name, field) in [
            ("fn_invalid", "field `value` of `Link`"),
            ("fn_invalid_tuple", "field `pair` of `Tree`"),
        ] {
            assert_eq!(kind_of(&results, name), "unprovable", "{report}");
            let row = report["results"]
                .as_array()
                .unwrap()
                .iter()
                .find(|r| r["name"] == name)
                .unwrap();
            assert!(
                row["hint"].as_str().unwrap().starts_with(&format!(
                    "{field} may be given a value outside its declared type"
                )),
                "{report}"
            );
        }
        // Valid fields with false postconditions must yield real refutations.
        for name in ["wrong_record", "wrong_tuple"] {
            assert_eq!(
                kind_of(&results, name),
                "fn_contract_failed",
                "{solver}: {report}"
            );
        }
    }
}

#[test]
fn structural_descent_through_another_enum_requires_a_proper_child() {
    let source = "enum A = Stop | Next { b:B };
enum B = Empty | Link { a:A };
fn height(a:A): int ensures result >= 0 decreases a {
    match a { Next { b:Link { a:tail } } => 1 + height(tail) _ => 0 }
}
fn stuck(a:A): int ensures result >= 0 decreases a {
    match a { Next { b:child } => stuck(@Next { b:child }) _ => 0 }
}";
    for solver in ["z3", "cvc5"] {
        let (report, results) = verdicts(source, solver);
        assert_eq!(
            kind_of(&results, "height"),
            "fn_contract_proved",
            "{solver}: {report}"
        );
        require_unprovable(&report, "fn_stuck", NO_DESCENT);
    }
}

#[test]
fn structural_descent_through_a_record_requires_a_proper_child() {
    let source = "struct Link { child: Tree }
enum Tree = End | More { item: Link };
fn depth(t: Tree): int ensures result >= 0 decreases t {
  match t { End => 0 More { item: l } => 1 + depth(l.child) }
}
fn stuck(t: Tree): int ensures result >= 0 decreases t {
  match t { End => 0 More { item: l } => 1 + stuck(@More { item: l }) }
}";
    for solver in ["z3", "cvc5"] {
        let (report, results) = verdicts(source, solver);
        assert_eq!(
            kind_of(&results, "depth"),
            "fn_contract_proved",
            "{solver}: {report}"
        );
        assert_eq!(
            kind_of(&results, "fn_stuck"),
            "unprovable",
            "{solver}: {report}"
        );
    }
}

#[test]
fn recursive_sequence_of_records_preserves_backend_limits() {
    let source = "struct Entry { first: int, child: Tree }
enum Tree = End | More { items: Seq<Entry> };
fn wrap(t: Tree): Tree ensures result != t { @More { items: Seq(Entry { first: 7, child: t }) } }
fn wrong(t: Tree): Tree ensures result == t { @More { items: Seq(Entry { first: 7, child: t }) } }";
    let (report, results) = verdicts(source, "z3");
    assert_eq!(kind_of(&results, "wrap"), "fn_contract_proved", "{report}");
    assert_eq!(kind_of(&results, "wrong"), "fn_contract_failed", "{report}");
    let (report, results) = verdicts(source, "cvc5");
    assert_eq!(kind_of(&results, "wrap"), "fn_contract_proved", "{report}");
    assert_eq!(kind_of(&results, "wrong"), "fn_contract_failed", "{report}");
}

#[test]
fn recursive_map_values_preserve_lookup_update_and_partiality() {
    let source = r#"enum Json = Null | Num { n: int } | Obj { fields: Map<string, Json> };
fn child(j: Json): Json ensures result == j {
 match @Obj { fields: Map("payload", j) } {
   Obj { fields: fs } => fs["payload"]
   _ => @Null
 }
}
fn no_cycle(j: Json): bool ensures result {
 @Obj { fields: Map("payload", j) } != j
}
fn wrong(): bool ensures result {
 @Obj { fields: Map("payload", @Num { n: 17 }) } == @Null
}
fn put(fs: Map<string, Json>, k: string, j: Json): Map<string, Json>
 ensures k in result and result[k] == j { fs[k := j] }
fn missing(fs: Map<string, Json>, k: string): Json
 requires not (k in fs)
 ensures result == @Null { fs[k] }
fn null_present(): bool ensures result {
 let fs = Map("payload", @Null) in
 "payload" in fs and fs["payload"] == @Null and not ("other" in fs)
}"#;
    for solver in ["z3", "cvc5"] {
        let (report, results) = verdicts(source, solver);
        assert_eq!(results.len(), 6, "{report}");
        for name in ["child", "no_cycle", "put", "null_present"] {
            assert_eq!(kind_of(&results, name), "fn_contract_proved", "{report}");
        }
        assert_eq!(kind_of(&results, "wrong"), "fn_contract_failed", "{report}");
        require_unprovable(&report, "fn_missing", MISSING_KEY);
    }
}

#[test]
fn recursive_json_object_and_array_share_the_same_carrier() {
    let source = r#"module JsonObject;
enum Json = Null | Num { n: int } | Arr { items: Seq<Json> } | Obj { fields: Map<string, Json> };
fn child(j: Json): Json
 ensures result == j
{ match @Obj { fields: Map("payload", j) } { Obj { fields: fs } => fs["payload"]  _ => @Null } }
fn no_cycle(j: Json): bool ensures result
{ @Obj { fields: Map("payload", j) } != j }
fn wrong(): bool ensures result
{ @Obj { fields: Map("payload", @Num { n: 17 }) } == @Null }"#;
    for solver in ["z3", "cvc5"] {
        let (report, results) = verdicts(source, solver);
        for name in ["child", "no_cycle"] {
            assert_eq!(kind_of(&results, name), "fn_contract_proved", "{report}");
        }
        assert_eq!(kind_of(&results, "wrong"), "fn_contract_failed", "{report}");
    }
}

const NO_DESCENT: &str = "recursive call does not provably decrease the termination measure";
const MISSING_KEY: &str = "map key presence could not be established";

fn require_unprovable(report: &Value, name: &str, reason: &str) {
    let row = report["results"]
        .as_array()
        .unwrap()
        .iter()
        .find(|r| r["name"] == name)
        .unwrap_or_else(|| panic!("missing {name}: {report}"));
    assert_eq!(row["kind"], "unprovable", "{report}");
    assert_eq!(row["hint"], reason, "{report}");
}

fn require_checked_descent(source: &str, positive: &str, unguarded: &str) {
    for solver in ["z3", "cvc5"] {
        let (report, results) = verdicts(source, solver);
        assert_eq!(
            kind_of(&results, positive),
            "fn_contract_proved",
            "{report}"
        );
        require_unprovable(&report, "fn_stuck", NO_DESCENT);
        require_unprovable(&report, "fn_unguarded", unguarded);
    }
}

#[test]
fn collection_descent_checks_sequence_bounds() {
    let source = "enum Tree = Leaf | Next { tail: Tree } | Children { items: Seq<Tree> };
fn depth(t: Tree, i: int): int
 ensures result >= 0 decreases t {
 match t {
   Children { items: xs } => if i >= 0 and i < #xs { 1 + depth(xs[i], i) } else { 0 }
   _ => 0
 }
}
fn stuck(t: Tree): int ensures result >= 0 decreases t {
 match t {
  Children { items: xs } => if #xs > 0 { stuck(@Children { items: xs }) } else { 0 }
  _ => 0
 }
}
fn unguarded(t: Tree): int ensures result >= 0 decreases t {
 match t { Children { items: xs } => unguarded(xs[0])  _ => 0 }
}";
    require_checked_descent(source, "depth", NO_DESCENT);
}

#[test]
fn collection_descent_checks_map_membership() {
    let source = "enum Json = Null | Obj { fields: Map<string, Json> };
fn hops(j: Json, k: string): int ensures result >= 0 decreases j {
 match j { Obj { fields: fs } => if k in fs { 1 + hops(fs[k], k) } else { 0 } _ => 0 }
}
fn stuck(j: Json, k: string): int ensures result >= 0 decreases j {
 match j { Obj { fields: fs } => if k in fs { stuck(@Obj { fields: fs }, k) } else { 0 } _ => 0 }
}
fn unguarded(j: Json, k: string): int ensures result >= 0 decreases j {
 match j { Obj { fields: fs } => unguarded(fs[k], k) _ => 0 }
}";
    require_checked_descent(source, "hops", MISSING_KEY);
}

#[test]
fn collection_descent_preserves_refined_children() {
    let source = "type Byte = int { $ >= 0 and $ <= 255 };
enum Doc = Num { n: Byte } | Obj { entries: Map<int, Doc> } | Row { items: Seq<Doc> };
fn obj(d: Doc): int ensures result <= 255 {
 match d {
    Obj { entries: fs } => if 0 in fs { match fs[0] { Num { n: v } => v  _ => 0 } } else { 0 }
    _ => 0
 }
}
fn row(d: Doc): int ensures result >= 0 {
 match d {
    Row { items: xs } => if #xs > 0 { match xs[0] { Num { n: v } => v  _ => 0 } } else { 0 }
    _ => 0
 }
}";
    for solver in ["z3", "cvc5"] {
        let (report, results) = verdicts(source, solver);
        for name in ["$domain_Doc", "obj", "row"] {
            assert_eq!(kind_of(&results, name), "fn_contract_proved", "{report}");
        }
    }
}

#[test]
fn recursive_map_witness_retains_the_actual_finite_input() {
    let source = "enum Doc = Null | Obj { entries: Map<int, Doc> };
fn witness(j: Doc): bool
  requires j == @Obj { entries: Map(7, @Null) }
  ensures result { false }";
    for solver in ["z3", "cvc5"] {
        let (report, results) = verdicts(source, solver);
        assert_eq!(
            kind_of(&results, "witness"),
            "fn_contract_failed",
            "{report}"
        );
        assert_eq!(
            report["results"][0]["counterexample"],
            serde_json::json!([["j", "@Doc::Obj { entries: {7 -> @Doc::Null} }"]]),
            "{report}"
        );
    }
}

#[test]
fn collection_descent_composes_both_guards() {
    let source = "enum Doc = Null | Obj { entries: Map<int, Seq<Doc>> };
fn leaf(d: Doc): int ensures result >= 0 decreases d {
  match d {
   Obj { entries: fs } => if 0 in fs and #fs[0] > 0 { 1 + leaf(fs[0][0]) } else { 0 }
   _ => 0
  }
}
fn noindex(d: Doc): int ensures result >= 0 decreases d {
  match d {
   Obj { entries: fs } => if 0 in fs { 1 + noindex(fs[0][0]) } else { 0 }
   _ => 0
  }
}
fn nokey(d: Doc): int ensures result >= 0 decreases d {
  match d {
   Obj { entries: fs } => if #fs[0] > 0 { 1 + nokey(fs[0][0]) } else { 0 }
   _ => 0
  }
}
fn cycle(d: Doc): bool ensures result { @Obj { entries: Map(0, Seq(d)) } != d }";
    for solver in ["z3", "cvc5"] {
        let (report, results) = verdicts(source, solver);
        for name in ["leaf", "cycle"] {
            assert_eq!(kind_of(&results, name), "fn_contract_proved", "{report}");
        }
        require_unprovable(&report, "fn_noindex", NO_DESCENT);
        require_unprovable(&report, "fn_nokey", MISSING_KEY);
    }
}

#[test]
fn collection_descent_rejects_non_decrease_beyond_singleton() {
    // The negated decrease query must still run without a singleton restriction.
    let source = "enum Tree = Leaf | Children { items: Seq<Tree> };
fn loop_two(t: Tree): int ensures result >= 0 decreases t {
 match t {
  Children { items: xs } => if t == @Children { items: Seq(@Leaf, @Leaf) } {
     loop_two(@Children { items: xs })
  } else { 0 }
  _ => 0
 }
}
fn lower_bound(t: Tree): int ensures result >= 0 decreases t {
 match t {
  Children { items: xs } => if t == @Children { items: Seq(@Leaf) } { lower_bound(xs[0 - 1]) } else { 0 }
  _ => 0
 }
}
fn upper_bound(t: Tree): int ensures result >= 0 decreases t {
 match t {
  Children { items: xs } => if t == @Children { items: Seq(@Leaf) } { upper_bound(xs[#xs]) } else { 0 }
  _ => 0
 }
}
enum J = End | Obj { entries: Map<int, J> };
fn via_other(d: J, e: J): int ensures result >= 0 decreases d {
  match e { Obj { entries: fs } => if 7 in fs { via_other(fs[7], e) } else { 0 } _ => 0 }
}
";
    for solver in ["z3", "cvc5"] {
        let (report, results) = verdicts(source, solver);
        assert_eq!(results.len(), 4, "{report}");
        for name in [
            "fn_loop_two",
            "fn_lower_bound",
            "fn_upper_bound",
            "fn_via_other",
        ] {
            require_unprovable(&report, name, NO_DESCENT);
        }
    }
}

#[test]
fn recursive_backend_finite_support_excludes_total_integer_maps() {
    let source = "enum Doc = Null | Obj { entries: Map<int, Doc> };
fn finite(j: Doc): bool
  requires match j { Obj { entries: fs } => (all i: int | i in fs) _ => false }
  ensures result { false }
fn witness(j: Doc): bool
  requires j == @Obj { entries: Map(7, @Null) }
  ensures result { false }
";
    for solver in ["z3", "cvc5"] {
        let (report, results) = verdicts(source, solver);
        assert_eq!(
            kind_of(&results, "finite"),
            "fn_contract_proved",
            "{report}"
        );
        assert_eq!(
            kind_of(&results, "witness"),
            "fn_contract_failed",
            "{report}"
        );
        let witness = report["results"]
            .as_array()
            .unwrap()
            .iter()
            .find(|r| r["name"] == "witness")
            .unwrap();
        assert_eq!(
            witness["counterexample"],
            serde_json::json!([["j", "@Doc::Obj { entries: {7 -> @Doc::Null} }"]])
        );
    }
}

#[test]
fn recursive_backend_nonempty_sequence_has_a_real_witness() {
    let source = "enum Tree = Leaf | Next { tail: Tree } | Children { items: Seq<Tree> };
fn witness(t:Tree): bool
  requires match t { Children { items: xs } => #xs > 0 _ => false }
  ensures result { false }
";
    for solver in ["z3", "cvc5"] {
        let (report, results) = verdicts(source, solver);
        assert_eq!(
            kind_of(&results, "witness"),
            "fn_contract_failed",
            "{report}"
        );
        assert_eq!(
            report["results"][0]["counterexample"],
            serde_json::json!([["t", "@Tree::Children { items: [@Tree::Leaf] }"]]),
            "{report}"
        );
    }
}

#[test]
fn recursive_backend_checked_constructor_retains_refinements() {
    let source = "type Byte = int { $ >= 0 and $ <= 255 };
enum Doc = Num { n: Byte } | Obj { entries: Map<int, Doc> } | Row { items: Seq<Doc> };
fn right(): Doc ensures result != @Num { n: 0 } { @Obj { entries: Map(7,@Num { n: 255 }) } }
fn wrong(): Doc ensures result == @Num { n: 0 } { @Obj { entries: Map(7,@Num { n: 255 }) } }
fn invalid(): Doc ensures result != @Num { n: 0 } { @Row { items: Seq(@Num { n: 256 }) } }
";
    for solver in ["z3", "cvc5"] {
        let (report, results) = verdicts(source, solver);
        assert_eq!(
            kind_of(&results, "$domain_Doc"),
            "fn_contract_proved",
            "{report}"
        );
        assert_eq!(kind_of(&results, "right"), "fn_contract_proved", "{report}");
        assert_eq!(kind_of(&results, "wrong"), "fn_contract_failed", "{report}");
        require_unprovable(&report, "fn_invalid", "field `n` of `Doc` may be given a value outside its declared type here — establish the field's refinement before constructing the value");
    }
}

#[test]
fn recursive_backend_projected_child_is_proper() {
    let source = "enum Doc = Null | Obj { entries: Map<int, Doc> };
fn impossible(j: Doc): bool requires match j { Obj { entries: fs } => 7 in fs and fs[7] == j  _ => false }
 ensures result { false }
fn select(j: Doc): bool ensures result {
 match j { Obj { entries: fs } => if 7 in fs { fs[7] != j } else { true } _ => true }
}
fn missing(j: Doc): bool ensures result {
 match j { Obj { entries: fs } => not (7 in fs) _ => true }
}
";
    for solver in ["z3", "cvc5"] {
        let (report, results) = verdicts(source, solver);
        assert_eq!(
            kind_of(&results, "select"),
            "fn_contract_proved",
            "{report}"
        );
        assert_eq!(
            kind_of(&results, "impossible"),
            "fn_contract_proved",
            "{report}"
        );
        assert_eq!(
            kind_of(&results, "missing"),
            "fn_contract_failed",
            "{report}"
        );
        let row = report["results"]
            .as_array()
            .unwrap()
            .iter()
            .find(|r| r["name"] == "missing")
            .unwrap();
        assert_eq!(
            row["counterexample"],
            serde_json::json!([["j", "@Doc::Obj { entries: {7 -> @Doc::Null} }"]])
        );
    }
}

#[test]
fn recursive_backend_fixed_input_checks_byte_and_counterexample() {
    let source = "type Byte = int { $ >= 0 and $ <= 255 };
enum Doc = Num { n: Byte } | Obj { entries: Map<int, Doc> } | Row { items: Seq<Doc> };
fn invalid(): Doc ensures result != @Num { n: 0 } { @Obj { entries: Map(7,@Num { n: 256 }) } }
fn failure(d: Doc): int requires d == @Obj {entries: Map(0, @Num {n: 255})} ensures result < 255 {
 match d { Obj { entries: fs } => if 0 in fs { match fs[0] { Num { n: v } => v  _ => 0 } } else { 0 } _ => 0 }
}
";
    for solver in ["z3", "cvc5"] {
        let (report, results) = verdicts(source, solver);
        assert_eq!(
            kind_of(&results, "failure"),
            "fn_contract_failed",
            "{report}"
        );
        let row = report["results"]
            .as_array()
            .unwrap()
            .iter()
            .find(|r| r["name"] == "failure")
            .unwrap();
        assert_eq!(
            row["counterexample"],
            serde_json::json!([["d", "@Doc::Obj { entries: {0 -> @Doc::Num { n: 255 }} }"]])
        );
        require_unprovable(&report, "fn_invalid", "field `n` of `Doc` may be given a value outside its declared type here — establish the field's refinement before constructing the value");
    }
}

#[test]
fn recursive_backend_overwrite_and_two_child_witness() {
    let source = "enum Doc = Null | Obj { entries: Map<int, Doc> };
fn erased(j: Doc): bool
  requires j == @Obj { entries: Map(7, @Null) }
  ensures result {
    @Obj { entries: Map(7, j)[7 := @Null] } != j
}
fn last(j: Doc): bool ensures result {
    @Obj { entries: Map(7, @Null)[7 := j] } != j
}
enum Tree = Leaf | Children { items: Seq<Tree> };
fn two(t:Tree): bool
  requires t == @Children { items: Seq(@Leaf, @Leaf) }
  ensures result { false }
fn impossible(t:Tree): bool
  requires t == @Leaf
  ensures result { t == @Leaf }
";
    for solver in ["z3", "cvc5"] {
        let (report, results) = verdicts(source, solver);
        assert_eq!(
            kind_of(&results, "erased"),
            "fn_contract_failed",
            "{report}"
        );
        assert_eq!(kind_of(&results, "last"), "fn_contract_proved", "{report}");
        assert_eq!(kind_of(&results, "two"), "fn_contract_failed", "{report}");
        let row = report["results"]
            .as_array()
            .unwrap()
            .iter()
            .find(|r| r["name"] == "two")
            .unwrap();
        assert_eq!(
            row["counterexample"],
            serde_json::json!([["t", "@Tree::Children { items: [@Tree::Leaf, @Tree::Leaf] }"]])
        );
        assert_eq!(
            kind_of(&results, "impossible"),
            "fn_contract_proved",
            "{report}"
        );
    }
}

#[test]
fn recursive_backend_key_quantification_respects_the_domain() {
    let source = "fn varying(): bool ensures result { all i: int | i in Map(i, 1) }
fn small(): bool ensures result { let m = Map(0,1) in all i: int { $ == 0 } | i in m }
fn real_bool(): bool ensures result { let m = Map(false, 0)[true := 1] in all i: bool | i in m }
fn not_total(m: Map<int,int>): bool ensures result { not (all i: int | i in m) }
fn false_total(m: Map<int,int>): bool requires m == Map(7, 1) ensures result { all i: int | i in m }
";
    for solver in ["z3", "cvc5"] {
        let (report, results) = verdicts(source, solver);
        for name in ["small", "real_bool", "varying", "not_total"] {
            assert_eq!(kind_of(&results, name), "fn_contract_proved", "{report}");
        }
        assert_eq!(
            kind_of(&results, "false_total"),
            "fn_contract_failed",
            "{report}"
        );
    }
}

#[test]
fn enum_payloads_keep_distinct_generic_instances_and_recursive_children() {
    let source = r"
enum Opt<T> = None | Some { value:T };
enum Holder = H { item:Opt<int>, tag:Opt<bool> };
enum Chain = End | Link { next: Opt<Chain> };
fn get(h:Holder):int ensures result >= 0 {
 match h { H { item: Some {value:v}, .. } => v _ => 0 }
}
fn get_bool(h:Holder):bool ensures result {
 match h { H { tag: Some {value:v}, .. } => v or not v _ => true }
}
fn chain(c:Chain):bool ensures result {
 match c { Link { next:Some {value:t} } => t != c _ => true }
}
fn child(c:Chain):bool ensures result {
 match c { Link { next:Some {value:t} } => t == c _ => true }
}
";
    for solver in ["z3", "cvc5"] {
        let (report, results) = verdicts(source, solver);
        for name in ["get_bool", "chain"] {
            assert_eq!(kind_of(&results, name), "fn_contract_proved", "{report}");
        }
        for name in ["get", "child"] {
            assert_eq!(kind_of(&results, name), "fn_contract_failed", "{report}");
        }
    }
}

#[test]
fn refined_generic_payloads_never_share_an_unrestricted_domain() {
    for fields in [
        "tag:Opt<Byte>, item:Opt<int>",
        "item:Opt<int>, tag:Opt<Byte>",
    ] {
        let source = r"
type Byte = int { $ >= 0 and $ < 256 };
enum Opt<T> = None | Some { value:T };
enum Holder = H { FIELDS };
fn get(h:Holder):int ensures result >= 0 {
 match h { H { item: Some {value:v}, .. } => v _ => 0 }
}
fn get_byte(h:Holder):int ensures result >= 0 {
 match h { H { tag: Some {value:v}, .. } => v _ => 0 }
}
fn byte_limit(h:Holder):int ensures result < 255 {
 match h { H { tag: Some {value:v}, .. } => v _ => 0 }
}
"
        .replace("FIELDS", fields);
        for solver in ["z3", "cvc5"] {
            let (report, results) = verdicts(&source, solver);
            assert_eq!(kind_of(&results, "get"), "fn_contract_failed", "{report}");
            assert_eq!(
                kind_of(&results, "get_byte"),
                "fn_contract_proved",
                "{report}"
            );
            assert_eq!(
                kind_of(&results, "byte_limit"),
                "fn_contract_failed",
                "{report}"
            );
            assert!(report.to_string().contains("value: 255"), "{report}");
        }
    }
}

#[test]
fn anonymous_boolean_argument_keeps_a_boolean_placeholder() {
    let source = r"enum Opt<T> = None | Some { value:T };
fn positive(x:Opt<bool { $ }>):bool ensures result {
 match x { Some {value:v} => v _ => true }
}
fn negative(x:Opt<bool { not $ }>):bool ensures result {
 match x { Some {value:v} => v _ => true }
}";
    let (output, _) = run("emit-ir", source, &[]);
    assert!(output.status.success(), "{}", text(&output));
    let ir: Value = serde_json::from_slice(&output.stdout).unwrap();
    let positive = ir["types"]
        .as_array()
        .unwrap()
        .iter()
        .find(|t| t["name"] == "Opt<bool { $ }>")
        .unwrap();
    assert_eq!(
        positive["type"]["variants"][1]["fields"][0]["type"]["predicate"]["type"]["tag"], "Bool",
        "{positive}"
    );
    for solver in ["z3", "cvc5"] {
        let (report, results) = verdicts(source, solver);
        assert_eq!(
            kind_of(&results, "positive"),
            "fn_contract_proved",
            "{report}"
        );
        assert_eq!(
            kind_of(&results, "negative"),
            "fn_contract_failed",
            "{report}"
        );
    }
}

#[test]
fn anonymous_generic_domains_preserve_boundaries_and_field_order() {
    let fields = [
        "low:Opt<int { $ >= 0 and $ <= 255 }>",
        "high:Opt<int { $ >= 256 }>",
        "copy:Opt<int { $>=0 and $<=255 }>",
        "plain:Opt<int>",
    ];
    for layout in [
        fields.join(", "),
        fields.into_iter().rev().collect::<Vec<_>>().join(", "),
    ] {
        let source = r"
enum Opt<T> = None | Some { value:T };
enum Holder = H { FIELDS };
fn low_value(h:Holder):int ensures result >= 0 and result <= 255 {
 match h { H { low:Some {value:v}, .. } => v _ => 0 }
}
fn high_value(h:Holder):int ensures result >= 256 {
 match h { H { high:Some {value:v}, .. } => v _ => 256 }
}
fn high_edge(h:Holder):int ensures result > 256 {
 match h { H { high:Some {value:v}, .. } => v _ => 257 }
}
fn low_edge(h:Holder):int ensures result < 255 {
 match h { H { copy:Some {value:v}, .. } => v _ => 0 }
}
fn unrestricted(h:Holder):int ensures result >= 0 {
 match h { H { plain:Some {value:v}, .. } => v _ => 0 }
}
"
        .replace("FIELDS", &layout);
        for solver in ["z3", "cvc5"] {
            let (report, results) = verdicts(&source, solver);
            assert_eq!(results.len(), 5, "{solver}: {report}");
            for name in ["low_value", "high_value"] {
                assert_eq!(kind_of(&results, name), "fn_contract_proved", "{report}");
            }
            for name in ["low_edge", "high_edge", "unrestricted"] {
                assert_eq!(kind_of(&results, name), "fn_contract_failed", "{report}");
            }
            for value in [255, 256] {
                assert!(
                    report.to_string().contains(&format!("value: {value}")),
                    "{report}"
                );
            }
        }
    }
}

#[test]
fn expanding_generic_payload_is_a_declaration_error() {
    let source =
        "enum Grow<T> = End | Up { tail: Grow<Seq<T>> }; enum Root = R { node: Grow<int> };";
    let (output, _) = run("elaborate", source, &[]);
    assert_no_crash(&output);
    assert!(
        !output.status.success()
            && text(&output).contains("non-regular")
            && text(&output).contains("Grow"),
        "{}",
        text(&output)
    );
}

#[test]
fn generic_payload_arity_and_unnamed_refinements_are_diagnosed() {
    for (arg, message) in [
        ("int,bool", "expects 1 type argument"),
        ("int { $ / 2 >= 0 }", "named refinement"),
    ] {
        let source = format!(
            "enum Opt<T> = None | Some {{ value:T }}; enum Root = R {{ node: Opt<{arg}> }};"
        );
        let (output, _) = run("elaborate", &source, &[]);
        assert_no_crash(&output);
        assert!(
            !output.status.success() && text(&output).contains(message),
            "{}",
            text(&output)
        );
    }
}

#[test]
fn unproductive_enums_fail_at_the_declaration_before_verification() {
    for definition in [
        "enum U = Loop { next: U };",
        "enum U = Loop { next: V }; enum V = Again { next: U };",
        "enum U = Loop { next: Link }; struct Link { child: (int, U) }",
        "enum U = Loop { next: Box<U> }; enum Box<T> = Wrap { value: T };",
    ] {
        let source = format!(
            "module Probe;\n{definition}\nfn absurd(u: U): int ensures result == 1 {{ 0 }}"
        );
        let (output, _) = run("elaborate", &source, &[]);
        assert_no_crash(&output);
        assert!(
            !output.status.success() && text(&output).contains("no finite value"),
            "{source}\n{}",
            text(&output)
        );
        for solver in ["z3", "cvc5"] {
            let (output, report) = run("verify", &source, &["--solver", solver]);
            assert_no_crash(&output);
            assert!(!output.status.success());
            let report = report.expect("declaration diagnostic");
            assert!(report["results"].as_array().unwrap().is_empty(), "{report}");
            assert!(
                report["diagnostics"].as_array().unwrap().iter().any(|d| {
                    d["code"] == "abide::E005"
                        && d["message"]
                            .as_str()
                            .is_some_and(|m| m.contains("`U`") && m.contains("no finite value"))
                        && d["span"]["start"] == source.find("enum U").unwrap()
                }),
                "{source}\n{report}"
            );
        }
    }
}

#[test]
fn constructor_bases_propagate_across_mutual_types_and_empty_containers() {
    for source in [
        "enum U = Loop { next: V }; enum V = Stop | Again { next: U };",
        "enum U = Loop { next: Link }; struct Link { child: (int, V) } enum V = Stop | Again { next: U };",
        "enum U = Children { next: Seq<U> };",
        "enum U = Table { next: Map<int,U> };",
        "enum U = Loop { next: Opt<U> }; enum Opt<T> = None | Some { value:T };",
    ] {
        let (output,_) = run("elaborate",source,&[]);
        assert_no_crash(&output);
        assert!(output.status.success(),"{source}\n{}",text(&output));
    }
}

fn composition_results(source: &str, solver: &str, target: &str, expected: &str) {
    let (out, report) = run(
        "verify",
        source,
        &["--solver", solver, "--timeout", "30", "--target", target],
    );
    assert_no_crash(&out);
    let report = report.unwrap_or_else(|| panic!("missing report: {}", text(&out)));
    let results = report["results"].as_array().expect("verification results");
    assert!(
        results
            .iter()
            .any(|r| r["name"] == target && r["kind"] == expected),
        "{solver}: {report}"
    );
}

#[test]
fn fuelled_compiler_preserves_arbitrary_stacks() {
    let source = include_str!("fixtures/proof-composition/compiler.ab");
    let base = "if fuel == 0 { Seq(@Push { n: 0 }) }";
    assert_eq!(source.matches(base).count(), 1);
    let faulty = source.replace(base, "if fuel == 0 { Seq(@Push { n: 1 }) }");
    let check = "\nfn empty_fuel(): bool ensures result { exec(compile(@Lit { value: 7 }, 0), Seq(9)) == Seq(0, 9) }";
    for solver in ["z3", "cvc5"] {
        composition_results(source, solver, "compile_correct", "fn_contract_proved");
        composition_results(
            &format!("{source}{check}"),
            solver,
            "empty_fuel",
            "fn_contract_proved",
        );
        composition_results(
            &format!("{faulty}{check}"),
            solver,
            "empty_fuel",
            "fn_contract_failed",
        );
    }
}

#[test]
fn decimal_codec_composes_over_arbitrary_prefixes_and_refutes_a_wrong_digit() {
    let source = include_str!("fixtures/proof-composition/codec.ab");
    for solver in ["cvc5", "z3"] {
        let (out, report) = run("verify", source, &["--solver", solver, "--timeout", "30"]);
        assert_no_crash(&out);
        let report = report.unwrap_or_else(|| panic!("missing report: {}", text(&out)));
        let results = report["results"].as_array().expect("codec verdicts");
        assert_eq!(results.len(), 5, "{solver}: {report}");
        for name in ["digits", "parse_acc", "parse_concat", "roundtrip"] {
            assert!(
                results
                    .iter()
                    .any(|r| r["name"] == name && r["kind"] == "fn_contract_proved"),
                "{solver}: {report}"
            );
        }
        // An abstract induction model alone cannot refute this universal claim.
        assert!(
            results.iter().any(|r| r["name"] == "fn_roundtrip_wrong"
                && r["kind"] == "unprovable"
                && r["hint"]
                    .as_str()
                    .is_some_and(|s| s.contains("no confirmed body execution"))),
            "{solver}: {report}"
        );
        let wrong = format!(
            "{source}\nfn bad_zero(): bool ensures result {{ parse_acc(digits(0), 0) == 1 }}"
        );
        composition_results(&wrong, solver, "bad_zero", "fn_contract_failed");
    }
}

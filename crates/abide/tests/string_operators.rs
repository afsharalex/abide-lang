//! `string` values support equality only. Arithmetic, ordering, concatenation,
//! length and indexing have no specified string semantics, so each is rejected
//! at the source boundary instead of reaching a solver encoding.

use serde_json::Value;
use std::process::Command;

fn report(source: &str, solver: &str) -> (Value, bool) {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("strings.ab");
    std::fs::write(&path, source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("verify")
        .arg(&path)
        .args(["--solver", solver, "--timeout", "10", "--report", "json"])
        .arg(dir.path())
        .output()
        .unwrap();
    let report: Value = serde_json::from_str(
        &std::fs::read_to_string(dir.path().join("strings.report.json"))
            .unwrap_or_else(|error| panic!("{error}: {output:?}")),
    )
    .unwrap();
    (report, output.status.success())
}

/// The source is rejected with a diagnostic naming the operator and `string`,
/// and no verification verdict is produced for any target.
fn assert_rejected(source: &str, operator: &str) {
    assert_rejected_for(source, operator, "string");
}

fn assert_rejected_for(source: &str, operator: &str, type_name: &str) {
    for solver in ["z3", "cvc5"] {
        let (report, success) = report(source, solver);
        assert!(!success, "{source}\n{report}");
        assert!(
            report["diagnostics"].as_array().unwrap().iter().any(|d| {
                d["severity"] == "Error"
                    && d["message"].as_str().is_some_and(|message| {
                        message.contains(&format!("`{type_name}`"))
                            && message.contains(&format!("`{operator}`"))
                    })
            }),
            "expected a `{operator}` diagnostic for `{type_name}`\n{source}\n{report}"
        );
        assert!(
            report["results"].as_array().unwrap().is_empty(),
            "{source}\n{report}"
        );
    }
}

fn kinds(source: &str, solver: &str) -> Vec<(String, String)> {
    let (report, _) = report(source, solver);
    assert_eq!(
        report["diagnostics"],
        serde_json::json!([]),
        "{source}\n{report}"
    );
    report["results"]
        .as_array()
        .unwrap()
        .iter()
        .map(|result| {
            (
                result["name"].as_str().unwrap().to_owned(),
                result["kind"].as_str().unwrap().to_owned(),
            )
        })
        .collect()
}

const BINARY_OPERATORS: [&str; 10] = ["+", "-", "*", "/", "%", "<", "<=", ">", ">=", "<>"];

fn is_ordering(operator: &str) -> bool {
    matches!(operator, "<" | "<=" | ">" | ">=")
}

#[test]
fn concatenation_through_a_function_cannot_prove_a_wrong_literal() {
    // The original wrong verdict: `wrong` was proved and `right` refuted.
    let source = r#"module Strings;
fn cat(a: string, b: string): string = a + b;
lemma wrong { cat("ab", "c") == "abd"; }
lemma right { cat("ab", "c") == "abc"; }
"#;
    assert_rejected(source, "+");
}

#[test]
fn string_operators_are_rejected_in_function_bodies_and_contracts() {
    for operator in BINARY_OPERATORS {
        let result = if is_ordering(operator) {
            "bool"
        } else {
            "string"
        };
        assert_rejected(
            &format!("module Strings;\nfn f(a: string, b: string): {result} = a {operator} b;\n"),
            operator,
        );
        let claim = if is_ordering(operator) {
            format!("result == (a {operator} b)")
        } else {
            format!("(a {operator} b) == (a {operator} b)")
        };
        assert_rejected(
            &format!(
                "module Strings;\nfn f(a: string, b: string): bool\n  ensures {claim}\n{{ true }}\n"
            ),
            operator,
        );
    }
}

#[test]
fn string_operators_are_rejected_in_lemmas_on_literals() {
    for operator in BINARY_OPERATORS {
        let body = if is_ordering(operator) {
            format!(r#""b" {operator} "a""#)
        } else {
            format!(r#"("ab" {operator} "c") == "abc""#)
        };
        assert_rejected(
            &format!("module Strings;\nlemma claim {{ {body}; }}\n"),
            operator,
        );
    }
}

#[test]
fn string_operators_are_rejected_through_aliases_refinements_and_one_string_operand() {
    assert_rejected(
        "module Strings;\ntype Name = string;\nfn f(a: Name, b: Name): bool = a < b;\n",
        "<",
    );
    assert_rejected(
        "module Strings;\ntype Tag = string { $ != \"\" };\nfn f(a: Tag, b: Tag): Tag = a + b;\n",
        "+",
    );
    assert_rejected(
        "module Strings;\nfn f(a: string, n: int): int = a + n;\n",
        "+",
    );
    assert_rejected(
        "module Strings;\nfn f(a: string, n: int): bool = n < a;\n",
        "<",
    );
    assert_rejected("module Strings;\nfn f(a: string): string = -a;\n", "-");
}

#[test]
fn string_operators_are_rejected_in_system_expressions_and_scenes() {
    let model = |guard: &str, update: &str, assertion: &str, then: &str| {
        format!(
            r#"module Strings;
entity Label {{
  id: identity;
  name: string = "a";
  action rename()
    when {guard} = {{
    name' = {update};
  }}
}}
system Labels(labels: Store<Label>) {{
  command rename() = {{ choose l: Label where true {{ l.rename(); }} }}
}}
verify stable [depth: 1] {{
  assume {{ store labels: Label[1]; let s = Labels {{ labels: labels }}; }}
  assert always all l: Label | {assertion};
}}
scene renamed {{
  given {{ store labels: Label[1]; let s = Labels {{ labels: labels }}; let l = one Label in labels; }}
  when {{ s.rename(); }}
  then {{ assert {then}; }}
}}
"#
        )
    };
    assert_rejected(
        &model(
            r#"name < "m""#,
            r#""b""#,
            r#"l.name != """#,
            r#"l.name == "b""#,
        ),
        "<",
    );
    assert_rejected(
        &model(
            "true",
            r#"name + "x""#,
            r#"l.name != """#,
            r#"l.name == "b""#,
        ),
        "+",
    );
    assert_rejected(
        &model(
            "true",
            r#""b""#,
            r#"l.name + "a" != "c""#,
            r#"l.name == "b""#,
        ),
        "+",
    );
    assert_rejected(
        &model("true", r#""b""#, r#"l.name != """#, r#"l.name >= "b""#),
        ">=",
    );
}

#[test]
fn string_length_and_indexing_are_rejected() {
    assert_rejected("module Strings;\nfn len(s: string): int = #s;\n", "#");
    assert_rejected(
        "module Strings;\nlemma literal_length { #\"abc\" == 3; }\n",
        "#",
    );
    assert_rejected(
        "module Strings;\nfn first(s: string): string = s[0];\n",
        "[]",
    );
}

#[test]
fn unsupported_string_operators_stop_execution_commands_too() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("strings.ab");
    std::fs::write(
        &path,
        r#"module Strings;
system Labels {
  name: string = "a";
  command rename() = { name' = name + "x"; }
}
"#,
    )
    .unwrap();
    for command in ["run", "simulate"] {
        let output = Command::new(env!("CARGO_BIN_EXE_abide"))
            .arg(command)
            .arg(&path)
            .output()
            .unwrap();
        let text = format!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(!output.status.success(), "{command}: {text}");
        assert!(
            text.contains("string") && text.contains("`+`"),
            "{command}: {text}"
        );
    }
}

#[test]
fn string_equality_and_distinct_literals_keep_their_verdicts() {
    let source = r#"module Strings;
fn same(s: string): string
  ensures result == s
{ s }
fn pick(flag: bool): string
  ensures flag implies result == "yes"
  ensures not flag implies result != "yes"
{ if flag { "yes" } else { "no" } }
lemma literal_equal { "abc" == "abc"; }
lemma literals_distinct { "abc" != "abd"; }
lemma empty_is_distinct { "" != "a"; }
lemma wrong_equal { "abc" == "abd"; }
"#;
    for solver in ["z3", "cvc5"] {
        let kinds = kinds(source, solver);
        let kind = |name: &str| {
            kinds
                .iter()
                .find(|(candidate, _)| candidate == name)
                .unwrap_or_else(|| panic!("missing {name}: {kinds:?}"))
                .1
                .as_str()
        };
        assert_eq!(kind("same"), "fn_contract_proved", "{kinds:?}");
        assert_eq!(kind("pick"), "fn_contract_proved", "{kinds:?}");
        assert_eq!(kind("literal_equal"), "proved", "{kinds:?}");
        assert_eq!(kind("literals_distinct"), "proved", "{kinds:?}");
        assert_eq!(kind("empty_is_distinct"), "proved", "{kinds:?}");
        assert_eq!(kind("wrong_equal"), "counterexample", "{kinds:?}");
    }
}

#[test]
fn numeric_operators_and_collection_forms_are_unaffected() {
    // Element types do not make a collection operation a string operation:
    // set union/difference, sequence length and sequence indexing keep working.
    let source = r#"module Strings;
fn total(a: int, b: int): int
  ensures result == a + b
{ a + b }
fn scaled(a: real, n: int): bool
  ensures result == (a * n <= a * n)
{ true }
fn names(xs: Seq<string>): int
  ensures result == #xs
{ #xs }
fn first(xs: Seq<string>): string
  requires #xs > 0
  ensures result == xs[0]
{ xs[0] }
verify set_union { assert Set("a") + Set("b") == Set("a", "b"); }
verify set_difference { assert Set("a", "b") - Set("b") == Set("a"); }
verify set_union_wrong { assert Set("a") + Set("b") == Set("a"); }
"#;
    for solver in ["z3", "cvc5"] {
        let kinds = kinds(source, solver);
        assert_eq!(kinds.len(), 7, "{kinds:?}");
        for (name, kind) in &kinds {
            let expected = match name.as_str() {
                "set_union" | "set_difference" => "checked",
                "set_union_wrong" => "counterexample",
                _ => "fn_contract_proved",
            };
            assert_eq!(kind, expected, "{name} in {kinds:?}");
        }
    }
}

#[test]
fn other_unordered_value_types_are_rejected_by_the_same_rule() {
    // Constructor order, identity order and wrapped strings previously reached
    // an integer encoding too: `@Red < @Green` was proved.
    assert_rejected_for(
        "module Strings;\nenum Color = Red | Green | Blue;\nlemma ordered { @Red < @Green; }\n",
        "<",
        "Color",
    );
    assert_rejected_for(
        "module Strings;\nenum Color = Red | Green | Blue;\nfn mix(a: Color, b: Color): Color = a + b;\n",
        "+",
        "Color",
    );
    assert_rejected_for(
        "module Strings;\ntype UserId(string);\nfn before(a: UserId, b: UserId): bool = a < b;\n",
        "<",
        "UserId",
    );
    assert_rejected_for(
        "module Strings;\nlemma truth { false < true; }\n",
        "<",
        "bool",
    );
    assert_rejected_for(
        r"module Strings;
entity Item { id: identity; }
system Items(items: Store<Item>) { command noop() = { } }
verify ordered [depth: 1] {
  assume { store items: Item[2]; let s = Items { items: items }; }
  assert always all a: Item | all b: Item | a.id < b.id or b.id < a.id or a.id == b.id;
}
",
        "<",
        "identity",
    );
}

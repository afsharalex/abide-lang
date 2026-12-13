use serde_json::Value;
use std::process::Command;

const SYSTEM: &str = r"
entity Counter {
  value: int = 0;
  unchanged: int = 41;
  action tick() when value < 2 = { value' = increment(value); }
}
system Runner(counters: Store<Counter>) {
  command tick() = { choose c: Counter where true { c.tick(); } }
}
verify bounded [depth: 3] {
  assume { store counters: Counter[1]; let runner = Runner { counters: counters }; stutter; }
  assert always all c: Counter in counters | c.value <= 2;
}
scene one_tick {
  given { store counters: Counter[1]; let runner = Runner { counters: counters }; let c = one Counter in counters; }
  when { runner.tick(); }
  then { assert c.value == 1; }
}
";

fn source(body: &str) -> String {
    format!(
        r"fn increment(n: int): int requires n >= 0 ensures result == n + 1 {{ {body} }}
{SYSTEM}"
    )
}

fn verify(source: &str, solver: &str) -> Value {
    verify_with_options(source, solver, &[])
}

fn verify_with_options(source: &str, solver: &str, options: &[&str]) -> Value {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("helpers.ab");
    std::fs::write(&path, source).unwrap();
    let mut command = Command::new(env!("CARGO_BIN_EXE_abide"));
    command.arg("verify").arg(&path);
    if !options.contains(&"--unbounded-only") {
        command.arg("--bounded-only");
    }
    let output = command
        .args(["--solver", solver, "--timeout", "5", "--report", "json"])
        .arg(dir.path())
        .args(options)
        .output()
        .unwrap();
    let report: Value = serde_json::from_str(
        &std::fs::read_to_string(dir.path().join("helpers.report.json"))
            .unwrap_or_else(|e| panic!("{e}: {output:?}")),
    )
    .unwrap();
    assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
    report
}

fn behavior(value: &Value) -> Option<&Value> {
    if value.get("states").is_some() && value.get("transitions").is_some() {
        return Some(value);
    }
    match value {
        Value::Object(fields) => fields.values().find_map(behavior),
        Value::Array(values) => values.iter().find_map(behavior),
        _ => None,
    }
}

fn assert_concrete_trace(report: &Value, name: &str, final_value: i64, steps: usize) {
    let result = report["results"]
        .as_array()
        .unwrap()
        .iter()
        .find(|r| r["name"] == name)
        .unwrap();
    let trace = behavior(result).unwrap_or_else(|| panic!("missing behavior: {result}"));
    let states = trace["states"].as_array().unwrap();
    let values: Vec<_> = states
        .iter()
        .map(|s| {
            s["entity_slots"][0]["state"]["fields"]["value"]["value"]
                .as_i64()
                .unwrap()
        })
        .collect();
    for state in states {
        assert_eq!(
            state["entity_slots"][0]["state"]["fields"]["unchanged"]["value"],
            41
        );
    }
    assert_eq!(values[0], 0);
    assert_eq!(*values.last().unwrap(), final_value);
    assert_eq!(trace["transitions"].as_array().unwrap().len(), steps);
    for pair in values.windows(2) {
        assert!(
            pair[1] == pair[0] || (pair[0] < 2 && pair[1] == pair[0] + 1),
            "{trace}"
        );
    }
}

fn assert_kind(report: &Value, name: &str, kind: &str) {
    let result = report["results"]
        .as_array()
        .unwrap()
        .iter()
        .find(|r| r["name"] == name)
        .unwrap_or_else(|| panic!("missing {name}: {report}"));
    assert_eq!(result["kind"], kind, "{report}");
}

#[test]
fn cli_transition_and_scene_reject_out_of_domain_helper_calls() {
    for solver in ["z3", "cvc5"] {
        let text = source("n + 1")
            .replace("value: int = 0", "value: int = -1")
            .replace("c.value == 1", "c.value == 0");
        let report = verify(&text, solver);
        assert_kind(&report, "increment", "fn_contract_proved");
        assert_kind(&report, "bounded", "unprovable");
        assert_kind(&report, "one_tick", "verification_error");
        for name in ["bounded", "one_tick"] {
            let result = report["results"]
                .as_array()
                .unwrap()
                .iter()
                .find(|r| r["name"] == name)
                .unwrap();
            assert!(result.to_string().contains("precondition"), "{result}");
        }
    }
}

#[test]
fn cli_scene_assertions_check_helper_domains_before_the_desired_outcome() {
    for solver in ["z3", "cvc5"] {
        for assertion in ["increment(-1) == 0", "increment(-1) == 99"] {
            let text = source("n + 1").replace("c.value == 1", assertion);
            let report = verify(&text, solver);
            assert_kind(&report, "bounded", "checked");
            assert_kind(&report, "one_tick", "verification_error");
        }
    }
}

#[test]
fn cli_helper_call_domains_respect_guards_and_reachable_prefixes() {
    for solver in ["z3", "cvc5"] {
        let guarded = source("n + 1")
            .replace("value: int = 0", "value: int = -1")
            .replace(
                "value' = increment(value)",
                "value' = if value >= 0 { increment(value) } else { value + 1 }",
            )
            .replace("c.value == 1", "c.value == 0");
        let report = verify(&guarded, solver);
        assert_kind(&report, "bounded", "checked");
        assert_kind(&report, "one_tick", "scene_pass");

        let matched = guarded.replace(
            "if value >= 0 { increment(value) } else { value + 1 }",
            "match value { n if n >= 0 => increment(n)\n _ => value + 1 }",
        );
        let report = verify(&matched, solver);
        assert_kind(&report, "bounded", "checked");
        assert_kind(&report, "one_tick", "scene_pass");

        // This fixture has one store; named-store parity is checked separately.
        let proof_source = source("n + 1").replace("all c: Counter in counters", "all c: Counter");
        let unbounded = verify_with_options(&proof_source, solver, &["--unbounded-only", "--ic3"]);
        // The state-only helper domain is now discovered as an invariant and
        // checked at initialization and across every transition before reuse.
        assert_kind(&unbounded, "bounded", "proved");
        for bad in [
            proof_source.replace("value: int = 0", "value: int = -1"),
            proof_source.replace("value' = increment(value)", "value' = increment(value) - 2"),
        ] {
            let report = verify_with_options(&bad, solver, &["--unbounded-only", "--ic3"]);
            assert_kind(&report, "bounded", "unprovable");
        }
        let guarded_unbounded =
            proof_source.replace("when value < 2", "when value >= 0 and value < 2");
        let report =
            verify_with_options(&guarded_unbounded, solver, &["--unbounded-only", "--ic3"]);
        assert_kind(&report, "bounded", "proved");

        let invariant_source = proof_source.replace(
            "action tick()",
            "invariant nonnegative { value >= 0 }\n  action tick()",
        );
        let report = verify_with_options(&invariant_source, solver, &["--unbounded-only", "--ic3"]);
        assert_kind(&report, "bounded", "proved");
        for bad in [
            invariant_source.replace("value: int = 0", "value: int = -1"),
            invariant_source.replace("value' = increment(value)", "value' = increment(value) - 2"),
        ] {
            let report = verify_with_options(&bad, solver, &["--unbounded-only", "--ic3"]);
            assert_kind(&report, "bounded", "unprovable");
        }

        let disabled = source("n + 1")
            .replace("value: int = 0", "value: int = -1")
            .replace("when value < 2", "when value >= 0 and value < 2");
        let report = verify(&disabled, solver);
        assert_kind(&report, "bounded", "checked");
        assert_kind(&report, "one_tick", "scene_fail");

        let terminal = source("n + 1")
            .replace("value: int = 0", "value: int = -1")
            .replace("when value < 2", "when value < 0")
            .replace(" stutter; }", " no stutter; }");
        let report = verify(&terminal, solver);
        assert_kind(&report, "bounded", "unprovable");
        assert_kind(&report, "one_tick", "verification_error");

        let late = source("n - 1")
            .replace("ensures result == n + 1", "ensures result == n - 1")
            .replace("c.value == 1", "c.value == -1");
        let shallow = verify(&late.replace("depth: 3", "depth: 1"), solver);
        assert_kind(&shallow, "bounded", "checked");
        assert_kind(&shallow, "one_tick", "scene_pass");
        let deeper = verify(&late.replace("depth: 3", "depth: 2"), solver);
        assert_kind(&deeper, "bounded", "unprovable");

        let unused = source("n + 1")
            .replace(
                "fn increment",
                r"fn ignore(n: int): int { 0 }
fn increment",
            )
            .replace(
                "value' = increment(value)",
                "value' = ignore(increment(-1))",
            );
        let report = verify(&unused, solver);
        assert_kind(&report, "bounded", "unprovable");
        assert_kind(&report, "one_tick", "verification_error");
    }
}

#[test]
fn cli_system_verification_uses_exact_imperative_helpers() {
    let bodies = [
        "n + 1",
        "var answer = n;\n answer = answer + 1;\n answer",
        "var answer = n;\n var i = 0;\n while i < 1 invariant i >= 0 and i <= 1 invariant answer == n + i decreases 1 - i { answer = answer + 1;\n i = i + 1; }\n answer",
    ];
    for solver in ["z3", "cvc5"] {
        for body in bodies {
            let text = source(body);
            let report = verify(&text, solver);
            assert_kind(&report, "increment", "fn_contract_proved");
            assert_kind(&report, "bounded", "checked");
            assert_kind(&report, "one_tick", "scene_pass");
            assert_concrete_trace(&report, "one_tick", 1, 1);
            let bad = verify(
                &text
                    .replace("c.value <= 2", "c.value < 2")
                    .replace("c.value == 1", "c.value == 99"),
                solver,
            );
            assert_kind(&bad, "bounded", "counterexample");
            assert_kind(&bad, "one_tick", "scene_fail");
            assert_concrete_trace(&bad, "bounded", 2, 2);
            let wrong = verify(
                &text.replace("ensures result == n + 1", "ensures result == n + 2"),
                solver,
            );
            assert_kind(&wrong, "increment", "fn_contract_failed");
            // The system targets are not checked against an unproved helper,
            // and each is reported as blocked rather than dropped.
            let results = wrong["results"].as_array().unwrap();
            assert_eq!(results.len(), 3, "{wrong}");
            for blocked in ["bounded", "one_tick"] {
                assert_kind(&wrong, blocked, "unprovable");
                let hint = results
                    .iter()
                    .find(|result| result["name"] == blocked)
                    .and_then(|result| result["hint"].as_str())
                    .unwrap_or_else(|| panic!("{blocked}: {wrong}"));
                assert!(
                    hint.contains("not checked") && hint.contains("`increment`"),
                    "{wrong}"
                );
            }
        }
    }
}

#[test]
fn cli_skipping_helper_proofs_does_not_enable_imperative_transitions() {
    for solver in ["z3", "cvc5"] {
        let report = verify_with_options(
            &source("var answer = n + 1;\n answer"),
            solver,
            &["--no-fn-verify"],
        );
        assert_kind(&report, "bounded", "unprovable");
        assert_kind(&report, "one_tick", "verification_error");
    }
}

#[test]
fn cli_exact_body_execution_does_not_need_a_complete_postcondition() {
    let cases = [
        source("var answer = n + 1;\n answer").replace("result == n + 1", "result > n"),
        source("var answer = if n >= 0 { n + 1 } else { 99 };\n answer"),
    ];
    for solver in ["z3", "cvc5"] {
        for text in &cases {
            let report = verify(text, solver);
            assert_kind(&report, "bounded", "checked");
            assert_kind(&report, "one_tick", "scene_pass");
            assert_concrete_trace(&report, "one_tick", 1, 1);
            // These are the original formerly-unsupported bodies and contracts.
            // Execution uses their actual bodies, not the weaker postcondition:
            // result > n would permit 99, but that is not a concrete successor.
            let wrong = verify(&text.replace("c.value == 1", "c.value == 99"), solver);
            assert_kind(&wrong, "one_tick", "scene_fail");
            let invalid = verify(&text.replace("value: int = 0", "value: int = -1"), solver);
            assert_kind(&invalid, "bounded", "unprovable");
            assert_kind(&invalid, "one_tick", "verification_error");
        }
    }
}

#[test]
fn cli_nonterminating_or_admitted_bodies_do_not_define_transitions() {
    let looping =
        source("var answer = n;\n while true invariant answer == n { answer = answer; }\n answer");
    let admitted = source("assume false;\n var answer = 99;\n answer");
    for solver in ["z3", "cvc5"] {
        // The loop now blocks both targets before either encoder runs.
        let report = verify(&looping, solver);
        let rows = report["results"].as_array().unwrap();
        assert_eq!(rows.len(), 3, "{report}");
        for name in ["fn_increment", "bounded", "one_tick"] {
            assert_kind(&report, name, "unprovable");
            let row = rows.iter().find(|r| r["name"] == name).unwrap();
            let hint = row["hint"].as_str().unwrap();
            if name == "fn_increment" {
                assert!(
                    hint.contains("partial correctness") && hint.contains("termination"),
                    "{report}"
                );
            } else {
                assert!(
                    hint.contains("not checked") && hint.contains("`increment`"),
                    "{report}"
                );
            }
            assert!(behavior(row).is_none(), "{row}");
        }

        let report = verify(&admitted, solver);
        assert_kind(&report, "increment", "fn_contract_admitted");
        assert_kind(&report, "bounded", "unprovable");
        assert_kind(&report, "one_tick", "verification_error");
    }
}

#[test]
fn cli_unbounded_store_qualified_invariants_match_entity_scope() {
    let original = source("n + 1").replace("when value < 2", "when value >= 0 and value < 2");
    for solver in ["z3", "cvc5"] {
        for text in [original.clone(), original.replace(" in counters |", " |")] {
            let report = verify_with_options(&text, solver, &["--unbounded-only", "--ic3"]);
            assert_kind(&report, "bounded", "proved");
            let mutant = text.replace("c.value <= 2", "c.value < 2");
            let report = verify_with_options(&mutant, solver, &["--unbounded-only", "--ic3"]);
            assert_kind(&report, "bounded", "counterexample");
            assert_concrete_trace(&report, "bounded", 2, 2);
        }
    }
}

#[test]
fn cli_unbounded_quantifiers_preserve_named_store_ranges() {
    let template = r"
entity Item {
  value: int = 0;
  action keep() = { value' = value; }
}
system Items(left: Store<Item>, right: Store<Item>, empty: Store<Item>) {
  command keep() = { choose i: Item where true { i.keep(); } }
}
verify isolated {
  assume {
    store left: Item[2]; store right: Item[1]; store empty: Item[0];
    let sys = Items { left: left, right: right, empty: empty };
    stutter;
  }
  assert always (CLAIM);
}
";
    for solver in ["z3", "cvc5"] {
        for (claim, kind) in [
            ("one i: Item in right | i.value == 0", "proved"),
            ("lone i: Item in right | true", "proved"),
            ("one i: Item in left | true", "counterexample"),
            ("lone i: Item in left | true", "counterexample"),
            ("exists i: Item in empty | true", "counterexample"),
            ("all i: Item in empty | false", "proved"),
            ("(all l: Item in left | exists r: Item in right | r.value == l.value) and not (exists e: Item in empty | true)", "proved"),
            ("all l: Item in left | exists e: Item in empty | e.value == l.value", "counterexample"),
        ] {
            for text in [
                template.to_owned(),
                template.replace("store left: Item[2]; store right: Item[1]", "store right: Item[1]; store left: Item[2]"),
            ] {
                let report = verify_with_options(&text.replace("CLAIM", claim), solver, &["--unbounded-only", "--ic3"]);
                assert_eq!(report["results"][0]["kind"], kind, "{solver}: {claim}\n{text}\n{report}");
                if kind == "counterexample" {
                    let result = &report["results"][0];
                    assert_eq!(result["replay"]["checked"], true, "{result}");
                    assert_eq!(result["replay"]["property_violated"], true, "{result}");
                    assert_eq!(result["replay"]["steps"], 0, "{result}");
                }
            }
        }
    }
}

#[test]
fn cli_mixed_global_safety_conjunctions_have_identical_verdicts() {
    let template = r"
entity Item {
  value: int = 0;
  action keep() = { value' = value; }
}

system Items(left: Store<Item>, right: Store<Item>, empty: Store<Item>) {
  command keep() = { choose i: Item where true { i.keep(); } }
}
verify isolated {
  assume {
    store left: Item[2]; store right: Item[1]; store empty: Item[0];
    let sys = Items { left: left, right: right, empty: empty };
    stutter;
  }
  assert CLAIM;
}
";
    let p = "(all l: Item in left | exists r: Item in right | r.value == l.value)";
    for solver in ["cvc5", "z3"] {
        for (q, kind) in [
            ("not (exists e: Item in empty | true)", "proved"),
            ("exists e: Item in empty | true", "counterexample"),
        ] {
            for claim in [
                format!("always {p} and ({q})"),
                format!("always ({p} and ({q}))"),
                format!("({q}) and always always {p}"),
            ] {
                let report = verify_with_options(
                    &template.replace("CLAIM", &claim),
                    solver,
                    &["--unbounded-only", "--ic3"],
                );
                assert_kind(&report, "isolated", kind);
                if kind == "counterexample" {
                    assert_eq!(report["results"][0]["replay"]["checked"], true, "{report}");
                    assert_eq!(
                        report["results"][0]["replay"]["property_violated"], true,
                        "{report}"
                    );
                }
            }
        }

        // A plain second conjunct is an invariant, not just an initial fact.
        for claim in [
            "always (all c: Counter | c.value <= 2) and (all c: Counter | c.value < 2)",
            "always ((all c: Counter | c.value <= 2) and (all c: Counter | c.value < 2))",
        ] {
            let text = source("n + 1")
                // A separately proved invariant supplies the helper's domain;
                // it adds no guard and removes no transition from the model.
                .replace(
                    "unchanged: int = 41;",
                    "unchanged: int = 41;\n  invariant nonnegative { value >= 0 }",
                )
                .replace("always all c: Counter in counters | c.value <= 2", claim);
            let report = verify_with_options(&text, solver, &["--unbounded-only", "--ic3"]);
            assert_kind(&report, "bounded", "counterexample");
            assert_concrete_trace(&report, "bounded", 2, 2);
        }
    }
}

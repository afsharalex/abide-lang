use serde_json::Value;
use std::process::Command;

const SYSTEM: &str = r"
entity Counter {
  value: int = 0
  unchanged: int = 41
  action tick() requires value < 2 { value' = increment(value) }
}
system Runner(counters: Store<Counter>) {
  command tick() { choose c: Counter where true { c.tick() } }
}
verify bounded [depth: 3] {
  assume { store counters: Counter[1] let runner = Runner { counters: counters } stutter }
  assert always all c: Counter in counters | c.value <= 2
}
scene one_tick {
  given { store counters: Counter[1] let runner = Runner { counters: counters } let c = one Counter in counters }
  when { runner.tick() }
  then { assert c.value == 1 }
}
";

fn source(body: &str) -> String {
    format!(
        "fn increment(n: int): int requires n >= 0 ensures result == n + 1 {{ {body} }}\n{SYSTEM}"
    )
}

fn verify(source: &str, solver: &str) -> Value {
    verify_with_options(source, solver, &[])
}

fn verify_with_options(source: &str, solver: &str, options: &[&str]) -> Value {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("helpers.ab");
    std::fs::write(&path, source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("verify")
        .arg(&path)
        .args([
            "--solver",
            solver,
            "--bounded-only",
            "--timeout",
            "5",
            "--report",
            "json",
        ])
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
fn cli_system_verification_uses_exact_imperative_helpers() {
    let bodies = [
        "n + 1",
        "var answer = n\n answer = answer + 1\n answer",
        "var answer = n\n var i = 0\n while i < 1 invariant i >= 0 and i <= 1 invariant answer == n + i decreases 1 - i { answer = answer + 1\n i = i + 1 }\n answer",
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
            assert_eq!(wrong["results"].as_array().unwrap().len(), 1, "{wrong}");
        }
    }
}

#[test]
fn cli_skipping_helper_proofs_does_not_enable_imperative_transitions() {
    for solver in ["z3", "cvc5"] {
        let report = verify_with_options(
            &source("var answer = n + 1\n answer"),
            solver,
            &["--no-fn-verify"],
        );
        assert_kind(&report, "bounded", "unprovable");
        assert_kind(&report, "one_tick", "verification_error");
    }
}

#[test]
fn cli_partial_or_admitted_contracts_do_not_define_transitions() {
    let cases = [
        source("var answer = n + 1\n answer").replace("result == n + 1", "result > n"),
        source("var answer = if n >= 0 { n + 1 } else { 99 }\n answer"),
        source("var answer = n\n while true invariant answer == n { answer = answer }\n answer"),
        source("assume false\n var answer = 99\n answer"),
    ];
    for solver in ["z3", "cvc5"] {
        for text in &cases {
            let report = verify(text, solver);
            assert_kind(&report, "bounded", "unprovable");
            assert_kind(&report, "one_tick", "verification_error");
        }
    }
}

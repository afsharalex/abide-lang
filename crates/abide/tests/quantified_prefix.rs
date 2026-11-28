use serde_json::Value;
use std::process::Command;

fn verify(source: &str, solver: &str) -> Value {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("prefix.ab");
    std::fs::write(&path, source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("verify")
        .arg(&path)
        .args(["--solver", solver, "--timeout", "15", "--report", "json"])
        .arg(dir.path())
        .output()
        .unwrap();
    let report: Value = serde_json::from_slice(
        &std::fs::read(dir.path().join("prefix.report.json"))
            .unwrap_or_else(|e| panic!("{e}: {output:?}")),
    )
    .unwrap();
    assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
    report
}

#[test]
fn quantified_prefix_preserves_every_element_for_arbitrary_sequences() {
    let source = include_str!("fixtures/quantified-prefix.ab");
    for solver in ["z3", "cvc5"] {
        for (source, expected) in [
            (source.to_owned(), "fn_contract_proved"),
            (
                source.replace("Seq(xs[0])", "Seq(xs[0] + 1)"),
                "fn_contract_failed",
            ),
        ] {
            let report = verify(&source, solver);
            let results = report["results"].as_array().unwrap();
            assert_eq!(results.len(), 1, "{report}");
            assert_eq!(results[0]["kind"], expected, "{solver}: {report}");
        }
    }
}

#[test]
fn rich_record_vm_temporal_termination_requires_fairness() {
    let source = include_str!("fixtures/record-vm-temporal.ab");
    for solver in ["z3", "cvc5"] {
        for (source, fair) in [
            (source.to_owned(), true),
            (source.replace("fair Runner::tick", "stutter"), false),
            (
                source.replace(
                    "where not m.state.stopped",
                    "where not m.state.stopped and m.state.pc < 9",
                ),
                false,
            ),
        ] {
            let report = verify(&source, solver);
            let results = report["results"].as_array().unwrap();
            assert_eq!(
                results
                    .iter()
                    .filter(|r| r["kind"] == "fn_contract_proved")
                    .count(),
                6,
                "{report}"
            );
            let result = results.iter().find(|r| r["name"] == "termination").unwrap();
            if fair {
                assert_eq!(result["kind"], "proved", "{solver}: {report}");
                assert!(
                    result["method"]
                        .as_str()
                        .unwrap()
                        .contains("explicit-state"),
                    "{report}"
                );
            } else {
                assert_eq!(result["kind"], "liveness_violation", "{solver}: {report}");
                let witness =
                    &result["evidence"]["payload"]["payload"]["payload"]["payload"]["witness"];
                assert!(reference_replays(witness), "{report}");
                let mut corrupt = witness.clone();
                corrupt["behavior"]["states"][0]["entity_slots"][0]["state"]["fields"]["state"]
                    ["value"]["pc"]["value"] = serde_json::json!(99);
                assert!(
                    !reference_replays(&corrupt),
                    "corrupt record witness must fail"
                );
            }
        }
    }
}

// Independent VM interpreter for the emitted lasso. The fixed input is the
// original ten-instruction review program, with top-of-stack at index zero.
fn reference_replays(witness: &Value) -> bool {
    let Some(states) = witness["behavior"]["states"].as_array() else {
        return false;
    };
    let Some(transitions) = witness["behavior"]["transitions"].as_array() else {
        return false;
    };
    let Some(loop_start) = witness["loop_start"]
        .as_u64()
        .and_then(|n| usize::try_from(n).ok())
    else {
        return false;
    };
    if states.len() != transitions.len() + 1
        || loop_start >= transitions.len()
        || states.last() != states.get(loop_start)
    {
        return false;
    }
    let mut pc = 0usize;
    let mut stack: Vec<i64> = vec![];
    let mut output: Vec<i64> = vec![];
    for (index, state) in states.iter().enumerate() {
        let record = &state["entity_slots"][0]["state"]["fields"]["state"]["value"];
        let integers = |value: &Value| {
            value.as_array().and_then(|values| {
                values
                    .iter()
                    .map(|v| v["value"].as_i64())
                    .collect::<Option<Vec<_>>>()
            })
        };
        if record["pc"]["value"] != pc
            || record["stopped"]["value"] != false
            || record["ok"]["value"] != true
            || integers(&record["stack"]["value"]) != Some(stack.clone())
            || integers(&record["output"]["value"]) != Some(output.clone())
        {
            return false;
        }
        if index == transitions.len() {
            break;
        }
        if transitions[index]["atomic_steps"]
            .as_array()
            .is_none_or(Vec::is_empty)
        {
            if transitions[index]["observations"][0]["name"] != "stutter" {
                return false;
            }
            continue;
        }
        match pc {
            0 => stack.insert(0, 10),
            1 | 3 => stack.insert(0, 2),
            2 => stack.insert(0, 3),
            4 => {
                if stack.len() < 2 {
                    return false;
                }
                let top = stack.remove(0);
                stack[0] -= top;
            }
            5 | 8 => {
                let Some(top) = stack.first() else {
                    return false;
                };
                output.push(*top);
            }
            6 => {
                if stack.is_empty() {
                    return false;
                }
                stack.remove(0);
            }
            7 => {
                if stack.len() < 2 {
                    return false;
                }
                let top = stack.remove(0);
                stack[0] += top;
            }
            _ => return false, // Executing Halt contradicts this claimed liveness violation.
        }
        pc += 1;
    }
    true
}

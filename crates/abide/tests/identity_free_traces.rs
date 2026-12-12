use serde_json::{json, Value};
use std::process::Command;

fn verify(identity: &str, property: &str, solver: &str) -> Value {
    let source = format!(
        r"
entity Switch {{ {identity} flag: bool = false; action turn_on() = {{ flag' = true; }} }}
system Switches(switches: Store<Switch>) {{
  command turn_on() = {{ choose s: Switch where true {{ s.turn_on(); }} }}
}}
verify trace {{
  assume {{ store switches: Switch[1]; let sys = Switches {{ switches: switches }}; }}
  assert {property};
  assert true until true;
}}"
    );
    verify_source(&source, solver)
}

fn verify_source(source: &str, solver: &str) -> Value {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("trace.ab");
    std::fs::write(&path, source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("verify")
        .arg(&path)
        .args([
            "--bounded-only",
            "--solver",
            solver,
            "--timeout",
            "10",
            "--report",
            "json",
        ])
        .arg(dir.path())
        .output()
        .unwrap();
    let report: Value = serde_json::from_str(
        &std::fs::read_to_string(dir.path().join("trace.report.json"))
            .unwrap_or_else(|e| panic!("{e}: {output:?}")),
    )
    .unwrap();
    assert_eq!(report["diagnostics"], json!([]), "{report}");
    report["results"][0].clone()
}

#[test]
fn command_parameter_evidence_replays_the_value_used_in_the_transition() {
    let source = r"system Switch { flag: bool = false;
        command set(value: bool) = { flag' = value; }
    }
    verify trace [depth: 1] {
        assume { let sys = Switch {}; }
        assert always not flag;
        assert true until true;
    }";
    for solver in ["z3", "cvc5"] {
        let result = verify_source(source, solver);
        assert_eq!(result["kind"], "counterexample", "{result}");
        assert_eq!(result["replay"]["checked"], true, "{result}");
        assert_eq!(result["replay"]["property_violated"], true, "{result}");
        let behavior = &result["evidence"]["payload"]["payload"]["payload"]["payload"]["behavior"];
        assert_eq!(
            behavior["states"][1]["system_fields"]["Switch"]["flag"]["value"],
            true
        );
        assert_eq!(
            behavior["transitions"][0]["atomic_steps"][0]["params"][0]["value"]["value"],
            true
        );
    }
}

#[test]
fn identity_free_counterexamples_retain_initial_and_reachable_state_evidence() {
    for solver in ["z3", "cvc5"] {
        for identity in ["", "identity key;", "id: identity;"] {
            let good = verify(
                identity,
                "always all s: Switch | s.flag implies once (not s.flag)",
                solver,
            );
            assert_eq!(good["kind"], "checked", "{good}");
            for property in [
                "always all s: Switch | s.flag",
                "always all s: Switch | not s.flag",
            ] {
                let bad = verify(identity, property, solver);
                assert_eq!(bad["kind"], "counterexample", "{bad}");
                assert!(
                    bad["evidence"].is_object(),
                    "missing concrete state evidence: {bad}"
                );
                assert!(bad["evidence"].to_string().contains("flag"), "{bad}");
                assert!(bad.get("evidence_extraction_error").is_none(), "{bad}");
                assert_eq!(bad["replay"]["checked"], true, "{bad}");
                assert_eq!(bad["replay"]["property_violated"], true, "{bad}");
                assert!(bad["replay"].get("error").is_none(), "{bad}");
                let states = bad["evidence"]["payload"]["payload"]["payload"]["payload"]
                    ["behavior"]["states"]
                    .as_array()
                    .unwrap();
                assert_eq!(
                    states[0]["entity_slots"][0]["state"]["fields"]["flag"]["value"],
                    false
                );
                // An ordinary identity reference is supplied by the model.
                // The only command writes flag, so it must preserve that reference.
                if identity == "id: identity;" {
                    let reference = &states[0]["entity_slots"][0]["state"]["fields"]["id"];
                    assert_eq!(reference["kind"], "identity");
                    assert!(reference["value"].is_string());
                    for state in states {
                        assert_eq!(
                            &state["entity_slots"][0]["state"]["fields"]["id"],
                            reference
                        );
                    }
                }
                if property.contains("not s.flag") {
                    assert!(
                        states
                            .iter()
                            .any(|state| state["entity_slots"][0]["state"]["fields"]["flag"]
                                ["value"]
                                == true),
                        "{bad}"
                    );
                }
            }
        }
    }
}

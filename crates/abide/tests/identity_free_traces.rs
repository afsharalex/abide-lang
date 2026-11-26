use serde_json::{json, Value};
use std::process::Command;

fn verify(identity: &str, property: &str, solver: &str) -> Value {
    let source = format!(
        r"
entity Switch {{ {identity} flag: bool = false action turn_on() {{ flag' = true }} }}
system Switches(switches: Store<Switch>) {{
  command turn_on() {{ choose s: Switch where true {{ s.turn_on() }} }}
}}
verify trace {{
  assume {{ store switches: Switch[1] let sys = Switches {{ switches: switches }} }}
  assert {property}
  assert true until true
}}"
    );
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
fn identity_free_counterexamples_retain_initial_and_reachable_state_evidence() {
    for solver in ["z3", "cvc5"] {
        for identity in ["", "identity key", "id: identity"] {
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
                // This regression adds replay coverage for the identity-free
                // fragment. Identity-bearing controls require the same concrete
                // evidence, but replay currently has separately tracked limits.
                if identity.is_empty() {
                    assert_eq!(bad["replay"]["checked"], true, "{bad}");
                    assert_eq!(bad["replay"]["property_violated"], true, "{bad}");
                } else {
                    assert_eq!(bad["replay"]["checked"], false, "{bad}");
                    assert!(bad["replay"]["error"].is_string(), "{bad}");
                }
                let states = bad["evidence"]["payload"]["payload"]["payload"]["payload"]
                    ["behavior"]["states"]
                    .as_array()
                    .unwrap();
                assert_eq!(
                    states[0]["entity_slots"][0]["state"]["fields"]["flag"]["value"],
                    false
                );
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

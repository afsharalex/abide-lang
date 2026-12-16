use serde_json::Value;
use std::process::Command;

fn verify(source: &str, finite: bool) -> Value {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("finite.ab");
    std::fs::write(&path, source).unwrap();
    let mut command = Command::new(env!("CARGO_BIN_EXE_abide"));
    command
        .arg("verify")
        .arg(&path)
        .args(["--timeout", "5", "--report", "json"])
        .arg(dir.path());
    if finite {
        command.arg("--finite-bmc");
    }
    let output = command.output().unwrap();
    let report: Value = serde_json::from_str(
        &std::fs::read_to_string(dir.path().join("finite.report.json"))
            .unwrap_or_else(|e| panic!("{e}: {output:?}")),
    )
    .unwrap();
    assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
    assert_eq!(report["config"]["finite_bmc"], finite);
    assert_eq!(report["results"].as_array().unwrap().len(), 1, "{report}");
    report["results"][0].clone()
}

#[test]
fn finite_route_checks_the_initial_state_before_any_transition() {
    let source = r"
system S { bad: bool = true; command idle() = { bad' = bad; } }
verify initial_bug [depth: 0] {
  assume { let s = S {}; stutter; }
  assert not bad;
}";
    assert_eq!(verify(source, false)["kind"], "counterexample");
    let result = verify(source, true);
    assert_eq!(result["kind"], "counterexample", "{result}");
}

#[test]
fn finite_payment_has_exact_positive_and_mutated_negative_controls() {
    let source = include_str!("fixtures/finite/payment.ab");
    let valid = verify(source, true);
    assert_eq!(valid["kind"], "checked", "{valid}");
    assert_eq!(valid["depth"], 2);
    assert_eq!(valid["method"], "finite BMC / Z3");
    assert!(valid["assumptions"]
        .as_array()
        .unwrap()
        .iter()
        .any(|a| a["kind"] == "finite_store_scope"
            && a["store"] == "orders"
            && a["capacity"] == 1
            && a["min_active"] == 1));
    let mutant = source.replace("action pay() when approved", "action pay()");
    for finite in [false, true] {
        let result = verify(&mutant, finite);
        assert_eq!(result["kind"], "counterexample", "{result}");
        if finite {
            assert_eq!(result["replay"]["checked"], true, "{result}");
            assert_eq!(result["replay"]["property_violated"], true, "{result}");
            let states = result["evidence"]["payload"]["payload"]["payload"]["payload"]["behavior"]
                ["states"]
                .as_array()
                .unwrap();
            let final_state = states.last().unwrap();
            assert!(
                final_state["entity_slots"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|slot| slot["state"]["active"] == true
                        && slot["state"]["fields"]["approved"]["value"] == false
                        && slot["state"]["fields"]["status"]["value"]["variant"] == "Paid"),
                "{result}"
            );
        }
    }
    for scope in ["0", "0..1", "2"] {
        assert_eq!(
            verify(
                &source.replace("Order[1]", &format!("Order[{scope}]")),
                true
            )["kind"],
            "checked"
        );
    }
}

#[test]
fn finite_depth_frames_and_sequential_system_updates_are_preserved() {
    let source = r"
system S { first: bool = false; second: bool = false;
 command update() = { first' = true; second' = first; }
}
verify v [depth: 2] { assume { let s = S {}; stutter; } assert first == second; }
";
    assert_eq!(verify(source, true)["kind"], "checked");
    let frame = source.replace(" second' = first;", "");
    assert_eq!(
        verify(&frame.replace("depth: 2", "depth: 0"), true)["kind"],
        "checked"
    );
    for finite in [false, true] {
        assert_eq!(verify(&frame, finite)["kind"], "counterexample");
    }
}

#[test]
fn finite_deadlock_and_stutter_remain_distinct() {
    let source = r"
system S { done: bool = false; command finish() when not done = { done' = true; } }
verify v [depth: 2] { assume { let s = S {}; no stutter; } assert true; }
";
    for finite in [false, true] {
        let result = verify(source, finite);
        assert_eq!(result["kind"], "deadlock", "{result}");
        assert_eq!(result["step"], 1);
    }
    assert_eq!(
        verify(&source.replace("no stutter", "stutter"), true)["kind"],
        "checked"
    );
    assert_eq!(
        verify(&source.replace("depth: 2", "depth: 1"), true)["kind"],
        "checked"
    );
}

#[test]
fn explicit_finite_selection_rejects_unsupported_inputs_without_fallback() {
    let source = r"system S { bad: bool = false; command flip() = { bad' = not bad; } }
verify v [depth: 2] { assume { let s = S {}; stutter; } assert true; }";
    for unsupported in [
        source
            .replace("bad: bool = false", "bad: int = 0")
            .replace("not bad", "bad + 1"),
        source.replace("assert true", "assert eventually bad"),
        source.replace("stutter; }", "stutter; fair S::flip; }"),
    ] {
        let result = verify(&unsupported, true);
        assert_eq!(result["kind"], "verification_error", "{result}");
        assert_eq!(result["category"], "unsupported", "{result}");
    }
    let inconsistent = source.replace("stutter; }", "stutter; false; }");
    let result = verify(&inconsistent, true);
    assert_eq!(result["kind"], "verification_error", "{result}");
    assert_eq!(result["category"], "invalid_input", "{result}");
    assert_eq!(result["phase"], "initial_state", "{result}");
    assert!(
        result["reason"]
            .as_str()
            .unwrap()
            .contains("no initial state"),
        "{result}"
    );
}

#[test]
fn empty_store_does_not_hide_an_unsupported_field_receiver() {
    let source = include_str!("fixtures/finite/payment.ab")
        .replace("Order[1]", "Order[0]")
        .replace("o.status == @Paid implies o.approved", "not missing.bad");
    let result = verify(&source, true);
    assert_eq!(result["kind"], "verification_error", "{result}");
    assert_eq!(result["category"], "unsupported", "{result}");
}

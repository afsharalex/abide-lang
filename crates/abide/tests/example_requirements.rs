use serde_json::{json, Value};
use std::process::Command;

fn verify_mode(source: &str, name: &str, proof: bool) -> Value {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("example.ab");
    std::fs::write(&path, source).unwrap();
    let mut command = Command::new(env!("CARGO_BIN_EXE_abide"));
    let output = command
        .arg("verify")
        .arg(&path)
        .arg(if proof { "--ic3" } else { "--bounded-only" })
        .args([
            "--no-fn-verify",
            "--no-prop-verify",
            "--timeout",
            "10",
            "--report",
            "json",
        ])
        .arg(dir.path())
        .output()
        .unwrap();
    let report: Value = serde_json::from_str(
        &std::fs::read_to_string(dir.path().join("example.report.json"))
            .unwrap_or_else(|e| panic!("{e}: {output:?}")),
    )
    .unwrap();
    assert_eq!(report["diagnostics"], json!([]), "{report}");
    report["results"]
        .as_array()
        .unwrap()
        .iter()
        .find(|r| r["name"] == name)
        .unwrap()
        .clone()
}

#[test]
fn ticket_requirement_detects_reopening() {
    let source = include_str!("../../../examples/proofs_and_boundaries.ab");
    let mutant = source.replace("entity Ticket {", "entity Ticket {\n  action reopen() requires status == @Closed { status' = @Open }")
        .replace("  command close_any_open_ticket()", "  command reopen_closed_ticket() { choose t: Ticket where t.status == @Closed { t.reopen() } }\n  command close_any_open_ticket()");
    let result = verify(&mutant, "closed_tickets_stay_closed");
    assert_eq!(
        result["kind"], "counterexample",
        "reopening must violate the requirement: {result}"
    );
    let result = verify(source, "closed_tickets_stay_closed");
    assert_eq!(result["kind"], "checked", "{result}");
    assert_eq!(verify(source, "ticket_can_close")["kind"], "scene_pass");
    let legacy = mutant.replace(
        "implies always (t.status == @Closed)",
        "implies t.status == @Closed",
    );
    assert_eq!(
        verify(&legacy, "closed_tickets_stay_closed")["kind"],
        "checked"
    );
}

#[test]
fn publishing_requirement_detects_approval_bypass() {
    let source = include_str!("../../../examples/orchestration.ab");
    let mutant = source
        .replace("requires status == @Approved", "requires status == @Draft")
        .replace(
            "choose d: Document where d.status == @Approved",
            "choose d: Document where d.status == @Draft",
        );
    let result = verify(&mutant, "published_documents_leave_draft");
    assert_eq!(
        result["kind"], "counterexample",
        "approval bypass must violate the requirement: {result}"
    );
    let result = verify(source, "published_documents_leave_draft");
    assert_eq!(result["kind"], "checked", "{result}");
    assert_eq!(verify(source, "document_can_publish")["kind"], "scene_pass");
    let legacy = mutant.replace(
        "implies once (d.status == @Approved)",
        "implies not (d.status == @Draft)",
    );
    assert_eq!(
        verify(&legacy, "published_documents_leave_draft")["kind"],
        "checked"
    );
}

fn verify(source: &str, name: &str) -> Value {
    verify_mode(source, name, false)
}

#[test]
fn payment_requires_approval_without_removing_declined_outcomes() {
    let source = include_str!("../../../examples/external_payment_provider.ab");
    assert!(source.contains("return \"approved\""));
    assert!(source.contains("return \"declined\""));
    let result = verify_mode(source, "paid_requires_approval", true);
    assert_eq!(
        result["kind"], "proved",
        "declined-and-paid must be impossible: {result}"
    );
    for scene in [
        "approved_payment",
        "declined_payment",
        "checkout_observes_payment_boundary",
    ] {
        let result = verify(source, scene);
        assert_eq!(result["kind"], "scene_pass", "{result}");
    }
    let mutant = source.replace("paid' = outcome == \"approved\"", "paid' = true");
    assert_ne!(source, mutant, "mutation must change the payment condition");
    let result = verify_mode(&mutant, "paid_requires_approval", true);
    assert_eq!(result["kind"], "counterexample", "{result}");
    let declined_and_paid = mutant.replace("assert not order.paid and", "assert order.paid and");
    assert_eq!(
        verify(&declined_and_paid, "declined_payment")["kind"],
        "scene_pass"
    );
}

#[test]
fn payment_simulation_preserves_both_authorization_outcomes() {
    use abide::simulate::SimulationResult;
    use abide::witness::WitnessValue;
    let source = include_str!("../../../examples/external_payment_provider.ab").replace(
        "  dep StripeGateway",
        "  dep StripeGateway\n  command open_order() { create Order {} }",
    );
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("payment.ab");
    std::fs::write(&path, source).unwrap();
    let mut outcomes = std::collections::BTreeSet::new();
    for seed in 0..12 {
        let artifact = dir.path().join("trace.json");
        let output = Command::new(env!("CARGO_BIN_EXE_abide"))
            .arg("run")
            .arg(&path)
            .args([
                "--system", "Checkout", "--slots", "1", "--steps", "2", "--seed",
            ])
            .arg(seed.to_string())
            .arg("--trace-artifact")
            .arg(&artifact)
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
        let report: Value =
            serde_json::from_str(&std::fs::read_to_string(&artifact).unwrap()).unwrap();
        let result: SimulationResult =
            serde_json::from_value(report["artifacts"][0]["payload"]["payload"].clone()).unwrap();
        assert_eq!(result.steps_executed, 2);
        let state = result.behavior.states().last().unwrap();
        let order = state
            .entity_slots()
            .values()
            .find(|slot| slot.active())
            .unwrap();
        let WitnessValue::String(outcome) = &order.fields()["authorization"] else {
            panic!("authorization string");
        };
        assert_eq!(
            order.fields()["paid"],
            WitnessValue::Bool(outcome == "approved")
        );
        outcomes.insert(outcome.clone());
    }
    assert_eq!(
        outcomes,
        ["approved".to_owned(), "declined".to_owned()].into()
    );
}

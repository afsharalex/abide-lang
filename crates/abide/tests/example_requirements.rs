use serde_json::{json, Value};
use std::process::Command;

fn verify_mode(source: &str, name: &str, proof: bool) -> Value {
    verify_on(source, name, proof, "z3")
}

fn verify_on(source: &str, name: &str, proof: bool, solver: &str) -> Value {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("example.ab");
    std::fs::write(&path, source).unwrap();
    let mut command = Command::new(env!("CARGO_BIN_EXE_abide"));
    let output = command
        .arg("verify")
        .arg(&path)
        .arg(if proof { "--ic3" } else { "--bounded-only" })
        .args(["--solver", solver, "--target", name])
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
fn state_modeling_requirement_detects_a_lifecycle_bypass() {
    let source = include_str!("../../../examples/state_modeling.ab");
    let mutant = source.replace("Order[0..3]", "Order[1..3]")
        .replace("@Cart -> @Placed", "@Cart -> @Placed | @Delivered")
        .replace("  action place()", "  action skip_place() when status == @Cart = { status' = @Delivered; sequence' = 2; }\n  action place()")
        .replace("  command place_one()", "  command skip_one() = { choose o: Order where o.status == @Cart { o.skip_place(); } }\n  command place_one()");
    for solver in ["z3", "cvc5"] {
        assert_eq!(
            verify_on(&mutant, "state_modeling_smoke", false, solver)["kind"],
            "counterexample"
        );
        assert_eq!(
            verify_on(source, "state_modeling_smoke", false, solver)["kind"],
            "checked"
        );
        assert_eq!(
            verify_on(source, "order_can_deliver", false, solver)["kind"],
            "scene_pass"
        );
        let bad_counter = source.replace("sequence' = sequence + 1", "sequence' = sequence + 2");
        assert_eq!(
            verify_on(&bad_counter, "state_modeling_smoke", false, solver)["kind"],
            "counterexample"
        );
    }
}

#[test]
fn temporal_example_detects_a_fair_but_nonprogressing_workflow() {
    let source = include_str!("../../../examples/advanced_temporal.ab");
    let mutant = source
        .replace("Job[0..2]", "Job[1..2]")
        .replace("phase' = @Done", "phase' = @Middle");
    for solver in ["z3", "cvc5"] {
        assert_eq!(
            verify_on(&mutant, "until_and_history", false, solver)["kind"],
            "liveness_violation"
        );
        assert_eq!(
            verify_on(source, "until_and_history", false, solver)["kind"],
            "checked"
        );
        assert_eq!(
            verify_on(source, "finish_records_audit", false, solver)["kind"],
            "scene_pass"
        );
        let bypass = source.replace("phase' = @Middle", "phase' = @Done");
        assert_eq!(
            verify_on(&bypass, "until_and_history", false, solver)["kind"],
            "counterexample"
        );
        let restart = source.replace("  action advance()", "  action restart() when phase == @Done = { phase' = @Start; }\n  action advance()")
            .replace("  command advance_one()", "  command restart_one() = { choose j: Job where j.phase == @Done { j.restart(); } }\n  command advance_one()");
        assert_eq!(
            verify_on(&restart, "until_and_history", false, solver)["kind"],
            "counterexample"
        );
    }
}

#[test]
fn ticket_requirement_detects_reopening() {
    let source = include_str!("../../../examples/proofs_and_boundaries.ab");
    let mutant = source.replace("entity Ticket {", r"entity Ticket {
  action reopen() when status == @Closed = { status' = @Open; }")
        .replace("  command close_any_open_ticket()", "  command reopen_closed_ticket() = { choose t: Ticket where t.status == @Closed { t.reopen(); } }\n  command close_any_open_ticket()");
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
        .replace("when status == @Approved", "when status == @Draft")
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
        "  dep StripeGateway;",
        "  dep StripeGateway;\n  command open_order() = { create Order {} }",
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

#[test]
fn elementary_algorithm_contracts_reject_plausible_wrong_answers() {
    let source = include_str!("../../../examples/contracts.ab");
    let mutants = [
        (
            "abs",
            source
                .replace("0 - x\n", "0\n")
                .replacen("_ => x", "_ => 0", 1),
        ),
        (
            "larger_of",
            source
                .replace("_ if a >= b => a", "_ if a >= b => a + 1")
                .replace("_ => b", "_ => b + 1"),
        ),
        (
            "clamp",
            source
                .replace("_ if x > hi => hi", "_ if x > hi => lo")
                .replace("_ => x", "_ => lo"),
        ),
    ];
    for solver in ["z3", "cvc5"] {
        for (name, mutant) in &mutants {
            for (text, expected) in [
                (source, "fn_contract_proved"),
                (mutant.as_str(), "fn_contract_failed"),
            ] {
                let dir = tempfile::tempdir().unwrap();
                let path = dir.path().join("contracts.ab");
                std::fs::write(&path, text).unwrap();
                let output = Command::new(env!("CARGO_BIN_EXE_abide"))
                    .arg("verify")
                    .arg(&path)
                    .args([
                        "--target",
                        name,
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
                    &std::fs::read_to_string(dir.path().join("contracts.report.json"))
                        .unwrap_or_else(|e| panic!("{e}: {output:?}")),
                )
                .unwrap();
                assert_eq!(report["diagnostics"], json!([]), "{report}");
                assert_eq!(report["results"][0]["kind"], expected, "{report}");
            }
        }
    }
}

fn lsp_example_result(change: Option<(&str, &str, &str)>, target: &str, solver: &str) -> Value {
    const FILES: &[(&str, &str)] = &[
        (
            "project.ab",
            include_str!("../../../examples/lsp-commerce/src/project.ab"),
        ),
        (
            "domain/order.ab",
            include_str!("../../../examples/lsp-commerce/src/domain/order.ab"),
        ),
        (
            "domain/payment.ab",
            include_str!("../../../examples/lsp-commerce/src/domain/payment.ab"),
        ),
        (
            "domain/inventory.ab",
            include_str!("../../../examples/lsp-commerce/src/domain/inventory.ab"),
        ),
        (
            "domain/shipment.ab",
            include_str!("../../../examples/lsp-commerce/src/domain/shipment.ab"),
        ),
        (
            "systems/storefront.ab",
            include_str!("../../../examples/lsp-commerce/src/systems/storefront.ab"),
        ),
        (
            "policies/safety.ab",
            include_str!("../../../examples/lsp-commerce/src/policies/safety.ab"),
        ),
    ];
    let dir = tempfile::tempdir().unwrap();
    for (name, source) in FILES {
        let path = dir.path().join(name);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        let text = match change {
            Some((file, from, to)) if file == *name => {
                assert!(source.contains(from), "mutation must apply: {file}");
                source.replace(from, to)
            }
            _ => (*source).to_owned(),
        };
        std::fs::write(path, text).unwrap();
    }
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("verify")
        .arg(dir.path().join("project.ab"))
        .args([
            "--target",
            target,
            "--solver",
            solver,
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
        &std::fs::read_to_string(dir.path().join("project.report.json"))
            .unwrap_or_else(|e| panic!("{e}: {output:?}")),
    )
    .unwrap();
    assert_eq!(report["diagnostics"], json!([]), "{report}");
    report["results"]
        .as_array()
        .unwrap()
        .iter()
        .find(|r| r["name"] == target)
        .unwrap()
        .clone()
}

#[test]
fn multifile_example_requirements_have_reachable_defect_sensitive_workflows() {
    for solver in ["z3", "cvc5"] {
        for target in [
            "checkout_graph_smoke",
            "payment_status_smoke",
            "fulfillment_status_smoke",
        ] {
            let result = lsp_example_result(None, target, solver);
            assert_eq!(result["kind"], "checked", "{result}");
        }
        for target in [
            "happy_path_order",
            "authorized_payment_can_capture",
            "shipment_can_transit_then_deliver",
        ] {
            let result = lsp_example_result(None, target, solver);
            assert_eq!(result["kind"], "scene_pass", "{result}");
        }
        for (file, from, to, target) in [
            (
                "systems/storefront.ab",
                "total = total",
                "total = 0",
                "checkout_graph_smoke",
            ),
            (
                "domain/shipment.ab",
                "status' = @InTransit",
                "status' = @Delivered",
                "fulfillment_status_smoke",
            ),
        ] {
            let result = lsp_example_result(Some((file, from, to)), target, solver);
            assert_eq!(result["kind"], "counterexample", "{result}");
        }
    }
}

#[test]
fn healthcare_and_order_claims_have_witnesses_and_counterexamples() {
    let healthcare = include_str!("../../../examples/healthcare.ab");
    let order = include_str!("../../../examples/order.ab");
    for solver in ["z3", "cvc5"] {
        for (source, name, scene, from, to) in [
            (
                healthcare,
                "admitted_patients_have_rooms",
                "patient_can_be_admitted",
                "room' = room",
                "room' = 0",
            ),
            (
                order,
                "shipped_orders_have_positive_totals",
                "order_can_be_shipped",
                "status' = @Shipped",
                "status' = @Shipped;\n    total' = 0",
            ),
        ] {
            assert_eq!(verify_on(source, name, false, solver)["kind"], "checked");
            assert_eq!(
                verify_on(source, scene, false, solver)["kind"],
                "scene_pass"
            );
            let mutant = source.replace(from, to);
            assert_ne!(source, mutant);
            assert_eq!(
                verify_on(&mutant, name, false, solver)["kind"],
                "counterexample"
            );
        }
    }
}

#[test]
fn fibonacci_loop_proves_the_recurrence_and_rejects_wrong_result() {
    let source = include_str!("../../../examples/imperative.ab");
    for solver in ["z3", "cvc5"] {
        for (text, expected) in [
            (source.to_owned(), "fn_contract_proved"),
            (
                source.replace("\n  a\n}", "\n  a + 1\n}"),
                "fn_contract_failed",
            ),
        ] {
            let dir = tempfile::tempdir().unwrap();
            let path = dir.path().join("fibonacci.ab");
            std::fs::write(&path, text).unwrap();
            let output = Command::new(env!("CARGO_BIN_EXE_abide"))
                .arg("verify")
                .arg(&path)
                .args([
                    "--target",
                    "fibonacci",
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
                &std::fs::read_to_string(dir.path().join("fibonacci.report.json"))
                    .unwrap_or_else(|e| panic!("{e}: {output:?}")),
            )
            .unwrap();
            assert_eq!(report["diagnostics"], json!([]), "{report}");
            let result = report["results"]
                .as_array()
                .unwrap()
                .iter()
                .find(|r| r["name"] == "fibonacci")
                .unwrap();
            assert_eq!(result["kind"], expected, "{report}");
        }
    }
}

#[test]
fn banking_and_commerce_safety_claims_reject_value_corruption() {
    for solver in ["z3", "cvc5"] {
        let banking = include_str!("../../../examples/banking.ab");
        let fee = banking.replace(
            "balance' = balance - amount",
            "balance' = balance - amount - 1",
        );
        assert_eq!(
            verify_on(&fee, "account_safety", false, solver)["kind"],
            "counterexample"
        );
        assert_eq!(
            verify_on(banking, "successful_deposit", false, solver)["kind"],
            "scene_pass"
        );
        let commerce = include_str!("../../../examples/commerce.ab");
        let lost_total = commerce.replace("status' = @Paid", "status' = @Paid;\n    total' = 0");
        assert_eq!(
            verify_on(
                &lost_total,
                "paid_orders_have_positive_totals",
                false,
                solver
            )["kind"],
            "counterexample"
        );
        assert_eq!(
            verify_on(commerce, "payment_then_shipping", false, solver)["kind"],
            "scene_pass"
        );
    }
}

/// Every verdict claimed by `examples/fairness/` and the fairness lesson.
/// Runs in the default mode (abide-yaac: `--no-fn-verify` currently makes
/// the atomic delivery and dispatch checks inconclusive).
#[test]
fn fairness_examples_distinguish_start_and_step_fairness() {
    type Case = (
        &'static str,
        &'static str,
        &'static [(&'static str, &'static str)],
    );
    let cases: [Case; 5] = [
        (
            "delivery",
            include_str!("../../../examples/fairness/delivery.ab"),
            &[
                ("some_delivery", "proved"),
                ("second_is_delivered", "liveness_violation"),
            ],
        ),
        (
            "dispatch",
            include_str!("../../../examples/fairness/dispatch.ab"),
            &[
                ("dispatches_without_fairness", "liveness_violation"),
                ("dispatches_with_fairness", "proved"),
                ("old_job_runs", "liveness_violation"),
            ],
        ),
        (
            "payments",
            include_str!("../../../examples/fairness/payments.ab"),
            &[
                ("settles_without_fairness", "liveness_violation"),
                ("settles_with_start_fairness", "liveness_violation"),
                ("settles_with_fair_star", "checked"),
            ],
        ),
        (
            "handoff",
            include_str!("../../../examples/fairness/handoff.ab"),
            &[("first_call_finishes", "checked")],
        ),
        (
            "handoff-fixed",
            include_str!("../../../examples/fairness/handoff-fixed.ab"),
            &[("last_client_finishes", "liveness_violation")],
        ),
    ];
    for solver in ["z3", "cvc5"] {
        for (example, source, expected) in &cases {
            let dir = tempfile::tempdir().unwrap();
            let path = dir.path().join("example.ab");
            std::fs::write(&path, source).unwrap();
            let output = Command::new(env!("CARGO_BIN_EXE_abide"))
                .arg("verify")
                .arg(&path)
                .args(["--solver", solver, "--timeout", "30", "--report", "json"])
                .arg(dir.path())
                .output()
                .unwrap();
            let report: Value = serde_json::from_str(
                &std::fs::read_to_string(dir.path().join("example.report.json"))
                    .unwrap_or_else(|e| panic!("{e}: {output:?}")),
            )
            .unwrap();
            assert_eq!(report["diagnostics"], json!([]), "{report}");
            for (name, kind) in *expected {
                let result = report["results"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .find(|r| r["name"] == *name)
                    .unwrap_or_else(|| panic!("{example}: no result {name}: {report}"));
                assert_eq!(result["kind"], *kind, "{solver} {example} {name}: {report}");
            }
        }
    }
}

#[test]
fn tutorial_unused_reference_preserves_fair_exhaustion_and_until_bound() {
    let source = include_str!("../../abide-verify/tests/fixtures/tutorial/job-progress.ab");
    for solver in ["z3", "cvc5"] {
        assert_eq!(
            verify_on(source, "queued_jobs_eventually_run", true, solver)["kind"],
            "proved"
        );
        assert_eq!(
            verify_on(
                source,
                "queued_jobs_remain_queued_until_running",
                true,
                solver
            )["kind"],
            "checked"
        );
        let unfair = source.replace("fair Progress::start_job;", "");
        assert_eq!(
            verify_on(&unfair, "queued_jobs_eventually_run", true, solver)["kind"],
            "liveness_violation"
        );
    }
}

#[test]
fn tutorial_unused_reference_preserves_relational_projection_and_refutation() {
    let source =
        include_str!("../../abide-verify/tests/fixtures/tutorial/filesystem-comprehensions.ab");
    let reachable = source.replace("name: EntryName = @Slash;", "name: EntryName = @TempName;");
    let wrong = reachable.replace(
        "Rel::project(Rel::field(nodes, FsNode::name), 1)",
        "Rel((n.name) | n: FsNode in nodes where n.name == @Slash)",
    );
    let name = "deleted_nodes_appear_in_field_name_relation";
    for solver in ["z3", "cvc5"] {
        for spec in [source, reachable.as_str()] {
            assert_eq!(verify_on(spec, name, true, solver)["kind"], "checked");
        }
        assert_eq!(
            verify_on(&wrong, name, true, solver)["kind"],
            "counterexample"
        );
    }
}

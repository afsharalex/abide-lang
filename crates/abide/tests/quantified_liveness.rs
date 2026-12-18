use serde_json::Value;
use std::process::Command;

fn verify(source: &str) -> Value {
    verify_with(source, "z3")
}

fn verify_with(source: &str, solver: &str) -> Value {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("shipping.ab");
    std::fs::write(&path, source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("verify")
        .arg(&path)
        .args(["--solver", solver, "--timeout", "5", "--report", "json"])
        .arg(dir.path())
        .output()
        .unwrap();
    let report: Value = serde_json::from_str(
        &std::fs::read_to_string(dir.path().join("shipping.report.json"))
            .unwrap_or_else(|e| panic!("{e}: {output:?}")),
    )
    .unwrap();
    assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
    report["results"][0].clone()
}

// Independent interpretation of G(all active o: Paid(o) => F Shipped(o)).
// Inactive field values do not create obligations. An active trigger on a lasso
// must be followed by shipping in its remaining prefix or repeating cycle.
fn has_unanswered_active_payment(result: &Value) -> bool {
    let witness = &result["evidence"]["payload"]["payload"]["payload"]["payload"]["witness"];
    let states = witness["behavior"]["states"]
        .as_array()
        .expect("operational states");
    let loop_start =
        usize::try_from(witness["loop_start"].as_u64().expect("lasso loop start")).unwrap();
    for (t, state) in states.iter().enumerate() {
        for slot in state["entity_slots"].as_array().unwrap() {
            if slot["state"]["active"] != true
                || slot["state"]["fields"]["status"]["value"]["variant"] != "Paid"
            {
                continue;
            }
            let reference = &slot["slot_ref"];
            let responds = states.iter().skip(t.min(loop_start)).any(|future| {
                future["entity_slots"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|candidate| {
                        &candidate["slot_ref"] == reference
                            && candidate["state"]["active"] == true
                            && candidate["state"]["fields"]["status"]["value"]["variant"]
                                == "Shipped"
                    })
            });
            if !responds {
                return true;
            }
        }
    }
    false
}

#[test]
fn quantified_shipping_counterexamples_have_real_active_triggers() {
    let source = include_str!("fixtures/liveness/quantified_shipping.ab");
    let result = verify(source);
    if result["kind"] == "liveness_violation" {
        assert!(
            has_unanswered_active_payment(&result),
            "reported lasso does not violate the source property: {result}"
        );
    }
    assert_eq!(result["kind"], "checked", "fair bounded shipping: {result}");
    let unfair = verify(&source.replace("    fair Commerce::ship_order;\n", ""));
    assert_eq!(unfair["kind"], "liveness_violation", "{unfair}");
    assert!(has_unanswered_active_payment(&unfair), "{unfair}");
    // Keep fairness, but let the shipping action fail to fulfill its promise.
    let broken = verify(&source.replace("status' = @Shipped", "status' = @Paid"));
    assert_eq!(broken["kind"], "liveness_violation", "{broken}");
    assert!(has_unanswered_active_payment(&broken), "{broken}");
}

#[test]
fn unsupported_quantified_past_time_is_not_reported_as_checked() {
    let source = include_str!("fixtures/liveness/quantified_shipping.ab").replace(
        "eventually (o.status == @Shipped)",
        "eventually (once o.status == @Shipped)",
    );
    let result = verify(&source);
    assert_eq!(result["kind"], "unprovable", "{result}");
    assert!(
        result["hint"].as_str().unwrap().contains("past-time"),
        "{result}"
    );
}

#[test]
fn fair_alternation_does_not_prove_eventual_permanence() {
    let result = verify(
        r"system Signal { ready: bool = true; command flip() = { ready' = not ready; } }
verify v { assume { let signal = Signal {}; fair Signal::flip; } assert eventually always ready; }",
    );
    assert_eq!(result["kind"], "liveness_violation", "{result}");
}

const FAIR_FIGURE_EIGHT: &str = r"
enum Place = Hub | Left | Right;
system Walk {
    place: Place = @Hub;
    command left() when place == @Hub = { place' = @Left; }
    command right() when place == @Hub = { place' = @Right; }
    command back_left() when place == @Left = { place' = @Hub; }
    command back_right() when place == @Right = { place' = @Hub; }
}
verify v {
    assume { let walk = Walk {}; strong fair Walk::left; strong fair Walk::right; fair Walk::back_left; fair Walk::back_right; }
    assert eventually false;
}
";

#[test]
fn strong_fairness_allows_a_closed_walk_through_both_branches() {
    let result = verify(FAIR_FIGURE_EIGHT);
    assert_eq!(result["kind"], "liveness_violation", "{result}");
    let witness = &result["evidence"]["payload"]["payload"]["payload"]["payload"]["witness"];
    let states = witness["behavior"]["states"].as_array().unwrap();
    let loop_start = usize::try_from(witness["loop_start"].as_u64().unwrap()).unwrap();
    let places: Vec<_> = states
        .iter()
        .map(|state| {
            state["system_fields"]["Walk"]["place"]["value"]["variant"]
                .as_str()
                .unwrap()
        })
        .collect();
    for place in ["Hub", "Left", "Right"] {
        assert!(
            places[loop_start..].contains(&place),
            "fair walk misses {place}: {result}"
        );
    }
    for (from, to) in places.iter().zip(
        places
            .iter()
            .skip(1)
            .chain(std::iter::once(&places[loop_start])),
    ) {
        assert!(
            from == to
                || matches!(
                    (*from, *to),
                    ("Hub", "Left" | "Right") | ("Left" | "Right", "Hub")
                ),
            "illegal step {from}->{to}"
        );
    }
}

#[test]
fn strong_fairness_forces_branch_visits_but_weak_fairness_does_not() {
    let source =
        FAIR_FIGURE_EIGHT.replace("eventually false", "always eventually (place == @Left)");
    let strong = verify(&source);
    assert_eq!(strong["kind"], "proved", "{strong}");
    let weak = verify(&source.replace("strong fair", "fair"));
    assert_eq!(weak["kind"], "liveness_violation", "{weak}");
}

#[test]
fn fair_stabilization_proves_persistence() {
    let result = verify(
        r"system Signal { ready: bool = false; command set() = { ready' = true; } }
verify v { assume { let signal = Signal {}; fair Signal::set; } assert eventually always ready; }",
    );
    assert_eq!(result["kind"], "proved", "{result}");
}

#[test]
fn extern_result_binding_preserves_pending_cycles_and_both_replies() {
    let source = include_str!("fixtures/extern-reply.ab");
    let response = "(state == @Pending implies eventually state != @Pending)";
    for solver in ["z3", "cvc5"] {
        for model in [source.to_owned(), source.replace("return @Declined;", "")] {
            let row = verify_with(&model, solver);
            assert_eq!(row["kind"], "liveness_violation", "{solver} {row}");
            let witness = &row["evidence"]["payload"]["payload"]["payload"]["payload"]["witness"];
            let states = witness["behavior"]["states"].as_array().unwrap();
            let start = usize::try_from(row["loop_start"].as_u64().unwrap()).unwrap();
            assert_eq!(witness["loop_start"], row["loop_start"]);
            assert!(start > 0 && start < states.len() - 1);
            assert_eq!(
                states[0]["system_fields"]["Checkout"]["state"]["value"]["variant"],
                "Idle"
            );
            assert_eq!(states[start], *states.last().unwrap());
            for s in &states[start..] {
                assert_eq!(
                    s["system_fields"]["Checkout"]["state"]["value"]["variant"], "Pending",
                    "{row}"
                );
            }
        }
        for outcome in ["Approved", "Declined"] {
            let row = verify_with(
                &source.replace(response, &format!("state != @{outcome}")),
                solver,
            );
            assert_eq!(row["kind"], "counterexample", "{row}");
            assert_eq!(row["replay"]["checked"], true, "{row}");
            assert_eq!(row["replay"]["property_violated"], true, "{row}");
        }
    }
}

#[test]
fn fair_mixed_arguments_cannot_disable_a_continuously_enabled_tuple() {
    let source = include_str!("fixtures/fair-input.ab");
    for solver in ["z3", "cvc5"] {
        let unfair = verify_with(&source.replace("fair Queue::run;", ""), solver);
        assert_eq!(unfair["kind"], "liveness_violation", "{unfair}");
        for fair in ["fair", "strong fair"] {
            let model = source.replace("fair Queue", &format!("{fair} Queue"));
            let row = verify_with(&model, solver);
            assert_eq!(row["kind"], "checked", "{row}");
            assert_eq!(row["depth"], 4);
            let false_goal = model.replace("(all x: Item | x.finished)", "false");
            let bad = verify_with(&false_goal, solver);
            assert_eq!(bad["kind"], "liveness_violation", "{bad}");
            let witness = &bad["evidence"]["payload"]["payload"]["payload"]["payload"]["witness"];
            let start = usize::try_from(bad["loop_start"].as_u64().unwrap()).unwrap();
            assert!(
                witness["behavior"]["transitions"].as_array().unwrap()[start..]
                    .iter()
                    .any(|t| t["atomic_steps"][0]["command"] == "run"),
                "{bad}"
            );
        }
    }
}

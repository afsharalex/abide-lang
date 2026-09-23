use serde_json::Value;
use std::process::Command;

const SOURCE: &str =
    include_str!("../../abide-verify/tests/fixtures/adversarial/extern_parameters.ab");
const FIRE_SOURCE: &str =
    include_str!("../../abide-verify/tests/fixtures/adversarial/extern_fire.ab");

#[test]
fn extern_counterexample_carries_replayable_call_observations() {
    for bounded in [true, false] {
        let (report, _) = verify_report(SOURCE, bounded);
        let effect = report["results"]
            .as_array()
            .unwrap()
            .iter()
            .find(|result| result["name"] == "effect_is_reachable")
            .unwrap();
        assert_eq!(effect["kind"], "counterexample", "{report}");
        assert!(
            !effect["evidence"].is_null(),
            "extern witness must be extracted: {effect}"
        );
        assert_eq!(effect["replay"]["checked"], true, "{effect}");
        assert_eq!(effect["replay"]["property_violated"], true, "{effect}");
    }
}

#[test]
fn extern_fire_identity_is_invariant_under_underscore_renaming() {
    for system in ["Separate", "Gateway_mail"] {
        assert_reachable_and_observed(&FIRE_SOURCE.replace("Gateway_mail", system));
    }
}

#[test]
fn ordinary_fire_identity_is_invariant_under_underscore_renaming() {
    let source = include_str!("../../abide-verify/tests/fixtures/adversarial/command_fire.ab");
    for system in ["Separate", "Gateway_mail"] {
        let (report, status) = verify_report(&source.replace("Gateway_mail", system), true);
        assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
        assert_eq!(report["results"].as_array().unwrap().len(), 1, "{report}");
        assert_eq!(report["results"][0]["kind"], "counterexample", "{report}");
        assert!(!status.success(), "{report}");
    }
}

fn assert_reachable_and_observed(source: &str) {
    assert_reachable_and_observed_at_depth(source, 1);
}

fn assert_reachable_and_observed_at_depth(source: &str, depth: usize) {
    let (report, status) = verify_report(source, true);
    assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
    let results = report["results"].as_array().unwrap();
    assert_eq!(results.len(), 2, "{report}");
    let effect = results
        .iter()
        .find(|r| r["name"] == "effect_is_reachable")
        .unwrap();
    assert_eq!(effect["kind"], "counterexample", "{report}");
    assert!(!status.success());
    let observations = results
        .iter()
        .find(|r| r["name"] == "arguments_are_observed")
        .unwrap();
    assert_eq!(observations["kind"], "checked", "{report}");
    assert_eq!(observations["depth"], depth, "{report}");
}

fn verify_report(source: &str, bounded: bool) -> (Value, std::process::ExitStatus) {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("extern_parameters.ab");
    std::fs::write(&path, source).unwrap();
    let mut command = Command::new(env!("CARGO_BIN_EXE_abide"));
    command.arg("verify").arg(&path);
    if bounded {
        command.arg("--bounded-only");
    }
    let output = command
        .args(["--solver", "z3", "--timeout", "5", "--report", "json"])
        .arg(dir.path())
        .output()
        .unwrap();
    let report: Value = serde_json::from_str(
        &std::fs::read_to_string(dir.path().join("extern_parameters.report.json")).unwrap(),
    )
    .unwrap();
    (report, output.status)
}

#[test]
fn repeated_extern_call_is_rejected_instead_of_false_success() {
    let source = SOURCE.replace("Gateway::second", "Gateway::first");
    assert_repeated_call_rejected(&source);
    assert_repeated_call_rejected(
        &source.replace("    Gateway::first(2)", "    Gateway::first(1)"),
    );
}

fn assert_repeated_call_rejected(source: &str) {
    for bounded in [true, false] {
        let (report, status) = verify_report(source, bounded);
        assert!(!status.success(), "{report}");
        assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
        let results = report["results"].as_array().unwrap();
        assert_eq!(results.len(), 2, "{report}");
        for result in results {
            assert_eq!(result["kind"], "unprovable", "{report}");
            assert!(
                result["hint"]
                    .as_str()
                    .unwrap()
                    .contains("repeated extern call to Gateway::first"),
                "{report}"
            );
        }
    }
}

#[test]
fn repeated_extern_call_through_ordinary_command_is_rejected() {
    let source = SOURCE
        .replace("system Client", "system Relay { dep Gateway command forward(code: int) { Gateway::first(code) } }\nsystem Client")
        .replace("    Gateway::first(1)", "    Relay::forward(1)")
        .replace("    Gateway::second(2)", "    Relay::forward(2)");
    assert_repeated_call_rejected(&source);
}

#[test]
fn repeated_extern_call_with_bound_result_is_rejected() {
    let source = SOURCE
        .replace(
            "command first(code: int)",
            "command first(code: int) -> bool",
        )
        .replace("may first {}", "may first { return true return false }")
        .replace(
            "    Gateway::second(2)",
            "    let result = Gateway::first(2)",
        );
    assert_repeated_call_rejected(&source);
}

#[test]
fn repeated_extern_call_from_choose_or_for_is_rejected() {
    for body in [
        "choose request: Request where true { Gateway::first(1) Gateway::first(2) }",
        "for request: Request { Gateway::first(request.value) }",
    ] {
        let source = SOURCE
            .replace(
                "system Client {",
                "entity Request { value: int = 1 }\nsystem Client(requests: Store<Request>[2]) {",
            )
            .replace("    Gateway::first(1)\n    Gateway::second(2)", body)
            .replace(
                "let client = Client {}",
                "store requests: Request[2] let client = Client { requests: requests }",
            );
        assert_repeated_call_rejected(&source);
    }
}

#[test]
fn extern_parameter_names_do_not_change_reachability_or_observations() {
    for second_parameter in ["code", "other"] {
        assert_reachable_and_observed(&SOURCE.replace(
            "second(code: int)",
            &format!("second({second_parameter}: int)"),
        ));
    }
}

#[test]
fn extern_parameter_does_not_alias_its_callers_parameter() {
    let source = SOURCE
        .replace(
            "command work()",
            "command work(code: int) requires code == 0",
        )
        .replace("    Gateway::first(1)", "    Gateway::first(code + 1)");
    assert_reachable_and_observed(&source);
}

#[test]
fn extern_parameter_names_are_distinct_across_systems() {
    let source = SOURCE
        .replace("  command second(code: int)\n", "")
        .replace("  may second {}\n", "")
        .replace(
            "system Client",
            "extern Other { command first(code: int) may first {} }\nsystem Client",
        )
        .replace("dep Gateway", "dep Gateway\n  dep Other")
        .replace("Gateway::second", "Other::first");
    assert_reachable_and_observed(&source);
}

#[test]
fn extern_parameter_from_choose_preserves_selected_value() {
    let source = SOURCE
        .replace(
            "system Client {",
            "entity Request { value: int = 1 }\nsystem Client(requests: Store<Request>[1]) {",
        )
        .replace(
            "    Gateway::first(1)",
            "    choose request: Request where true { Gateway::first(request.value) }",
        )
        .replace(
            "let client = Client {}",
            "store requests: Request[1] let client = Client { requests: requests }",
        );
    assert_reachable_and_observed(&source);
    // Chosen slots and may outcomes are alternatives, not repeat invocations.
    assert_reachable_and_observed_at_depth(
        &source
            .replace("[1]", "[2]")
            .replace("[depth: 1]", "[depth: 2]")
            .replace(
                "command first(code: int)",
                "command first(code: int) -> bool",
            )
            .replace("may first {}", "may first { return true return false }"),
        2,
    );
    // A for block with capacity one also makes at most one observation.
    assert_reachable_and_observed(
        &source.replace("choose request: Request where true", "for request: Request"),
    );
}

#[test]
fn extern_call_preserves_multiple_may_outcomes() {
    let source = SOURCE
        .replace(
            "command first(code: int)",
            "command first(code: int) -> bool",
        )
        .replace("may first {}", "may first { return true return false }");
    assert_reachable_and_observed(&source);
}

use serde_json::Value;
use std::process::Command;

const SOURCE: &str =
    include_str!("../../abide-verify/tests/fixtures/adversarial/extern_parameters.ab");

fn assert_reachable_and_observed(source: &str) {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("extern_parameters.ab");
    std::fs::write(&path, source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("verify")
        .arg(&path)
        .args([
            "--bounded-only",
            "--solver",
            "z3",
            "--timeout",
            "5",
            "--report",
            "json",
        ])
        .arg(dir.path())
        .output()
        .unwrap();
    let report: Value = serde_json::from_str(
        &std::fs::read_to_string(dir.path().join("extern_parameters.report.json")).unwrap(),
    )
    .unwrap();
    assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
    let results = report["results"].as_array().unwrap();
    assert_eq!(results.len(), 2, "{report}");
    let effect = results
        .iter()
        .find(|r| r["name"] == "effect_is_reachable")
        .unwrap();
    assert_eq!(effect["kind"], "counterexample", "{report}");
    assert!(!output.status.success());
    let observations = results
        .iter()
        .find(|r| r["name"] == "arguments_are_observed")
        .unwrap();
    assert_eq!(observations["kind"], "checked", "{report}");
    assert_eq!(observations["depth"], 1, "{report}");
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

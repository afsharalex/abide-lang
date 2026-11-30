use serde_json::Value;
use std::process::Command;

fn verdict(source: &str, expected: &str) {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("readme.ab");
    std::fs::write(&path, source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("verify")
        .arg(&path)
        .args(["--timeout", "5", "--report", "json"])
        .arg(dir.path())
        .output()
        .unwrap();
    let report: Value = serde_json::from_str(
        &std::fs::read_to_string(dir.path().join("readme.report.json"))
            .unwrap_or_else(|e| panic!("{e}: {output:?}")),
    )
    .unwrap();
    assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
    let results = report["results"].as_array().unwrap();
    assert_eq!(results.len(), 1, "{report}");
    assert_eq!(results[0]["kind"], expected, "{report}");
    assert_eq!(output.status.success(), expected == "proved");
}

#[test]
fn readme_examples_pin_unfair_violation_and_finite_fair_proof() {
    let readme = include_str!("../../../README.md");
    let snippets: Vec<_> = readme
        .split("```abide\n")
        .skip(1)
        .map(|part| part.split("```").next().unwrap())
        .collect();
    assert_eq!(
        snippets.len(),
        2,
        "update executable README coverage when adding examples"
    );
    verdict(snippets[0], "liveness_violation");
    verdict(snippets[1], "proved");
    verdict(
        &snippets[1].replace("    fair Delivery::ship;\n", ""),
        "liveness_violation",
    );
}

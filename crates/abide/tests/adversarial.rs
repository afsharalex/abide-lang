//! CLI acceptance boundary for the reusable verifier regression corpus.
use std::{
    collections::HashMap,
    path::{Path, PathBuf},
    process::Command,
};

use serde::Deserialize;
use serde_json::Value;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Manifest {
    version: u32,
    cases: Vec<Case>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Case {
    id: String,
    fixture: String,
    target: String,
    mode: Mode,
    depth: usize,
    stores: HashMap<String, StoreScope>,
    assumptions: Vec<Value>,
    issues: Vec<String>,
    expected: Expected,
}

#[derive(Deserialize)]
#[serde(rename_all = "snake_case")]
enum Mode {
    BoundedOnly,
    Default,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct StoreScope {
    capacity: usize,
    initially_active: usize,
}

#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
enum Expected {
    Checked { method: String },
    Counterexample { steps: usize, engine: String },
}

#[test]
fn adversarial_corpus_has_exact_cli_verdicts_and_evidence() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../abide-verify/tests/fixtures/adversarial");
    let manifest: Manifest = serde_json::from_str(
        &std::fs::read_to_string(root.join("manifest.json")).expect("read corpus manifest"),
    )
    .expect("valid corpus manifest");
    assert_eq!(manifest.version, 1);
    assert!(!manifest.cases.is_empty(), "empty corpus cannot pass");
    let mut ids = std::collections::HashSet::new();
    for case in manifest.cases {
        assert!(
            ids.insert(case.id.clone()),
            "duplicate corpus ID: {}",
            case.id
        );
        assert!(!case.issues.is_empty(), "{} needs a guarded issue", case.id);
        for scope in case.stores.values() {
            assert!(scope.initially_active <= scope.capacity, "{}", case.id);
        }
        run_case(&root, &case);
    }
}

fn run_case(root: &Path, case: &Case) {
    let dir = tempfile::tempdir().expect("report directory");
    let fixture = root.join(&case.fixture);
    let trace = dir.path().join("trace.json");
    let mut command = Command::new(env!("CARGO_BIN_EXE_abide"));
    command.arg("verify");
    if matches!(case.mode, Mode::BoundedOnly) {
        command.arg("--bounded-only");
    }
    let output = command
        .arg(&fixture)
        .args(["--target", &format!("verify:{}", case.target)])
        .args(["--solver", "z3", "--witness-semantics", "operational"])
        .args(["--timeout", "5", "--report", "json"])
        .arg(dir.path())
        .arg("--trace-artifact")
        .arg(&trace)
        .output()
        .expect("run corpus CLI case");
    let diagnostics = format!(
        "{}: stdout={}, stderr={}",
        case.id,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let report_path = dir.path().join(format!(
        "{}.report.json",
        fixture.file_stem().unwrap().to_str().unwrap()
    ));
    let report: Value =
        serde_json::from_str(&std::fs::read_to_string(report_path).expect(&diagnostics))
            .expect("valid report JSON");
    assert_eq!(
        report["diagnostics"],
        serde_json::json!([]),
        "{diagnostics}"
    );
    assert_eq!(
        report["config"]["bounded_only"],
        matches!(case.mode, Mode::BoundedOnly),
        "{diagnostics}"
    );
    let results = report["results"].as_array().expect("result array");
    assert_eq!(results.len(), 1, "{diagnostics}: {report}");
    let result = &results[0];
    assert_eq!(result["name"], case.target, "{diagnostics}");
    assert!(result["span"]["start"].is_u64(), "{diagnostics}: {result}");
    assert!(result["file"].is_string(), "{diagnostics}: {result}");
    assert_eq!(
        result["assumptions"],
        serde_json::to_value(&case.assumptions).expect("serialize expected assumptions"),
        "{diagnostics}"
    );
    assert_outcome(case, result, output.status.success(), &trace, &diagnostics);
}

fn assert_outcome(case: &Case, result: &Value, success: bool, trace: &Path, diagnostics: &str) {
    match &case.expected {
        Expected::Checked { method } => {
            assert!(success, "{diagnostics}");
            assert_eq!(result["kind"], "checked", "{diagnostics}: {result}");
            assert_eq!(result["depth"], case.depth, "{diagnostics}");
            assert_eq!(result["method"], method.as_str(), "{diagnostics}");
        }
        Expected::Counterexample { steps, engine } => {
            assert!(!success, "{diagnostics}");
            assert_eq!(result["kind"], "counterexample", "{diagnostics}: {result}");
            assert!(*steps <= case.depth, "{}: witness exceeds bound", case.id);
            assert_eq!(result["replay"]["checked"], true, "{diagnostics}: {result}");
            assert_eq!(result["replay"]["property_violated"], true, "{diagnostics}");
            assert_eq!(result["replay"]["steps"], *steps, "{diagnostics}");
            assert_eq!(result["replay"]["engine"], engine.as_str(), "{diagnostics}");
            assert!(!result["evidence"].is_null(), "{diagnostics}");
            assert!(
                result["evidence_extraction_error"].is_null(),
                "{diagnostics}"
            );
            let artifact: Value = serde_json::from_str(
                &std::fs::read_to_string(trace).expect("counterexample trace artifact"),
            )
            .expect("valid trace JSON");
            assert_eq!(
                artifact["artifacts"].as_array().unwrap().len(),
                1,
                "{diagnostics}"
            );
            assert_eq!(
                artifact["artifacts"][0]["normalized_trace"]["frames"]
                    .as_array()
                    .unwrap()
                    .len(),
                steps + 1,
                "{diagnostics}"
            );
        }
    }
}

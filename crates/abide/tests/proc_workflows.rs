//! End-to-end workflow contracts: ordering, reachable outcomes and explicit roots.
use std::collections::BTreeMap;
use std::path::Path;

fn verify_report(path: &Path, solver: &str) -> serde_json::Value {
    let dir = tempfile::tempdir().unwrap();
    let output = std::process::Command::new(env!("CARGO_BIN_EXE_abide"))
        .current_dir(dir.path())
        .args(["verify"])
        .arg(path)
        .args([
            "--solver",
            solver,
            "--bounded-only",
            "--timeout",
            "30",
            "--report",
            "json",
        ])
        .arg(dir.path().join("reports"))
        .output()
        .unwrap();
    let report = std::fs::read_dir(dir.path().join("reports"))
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .find(|path| path.to_string_lossy().ends_with(".report.json"))
        .unwrap_or_else(|| {
            panic!(
                "missing report: {}",
                String::from_utf8_lossy(&output.stderr)
            )
        });
    let report: serde_json::Value =
        serde_json::from_slice(&std::fs::read(report).unwrap()).unwrap();
    assert_eq!(report["diagnostics"], serde_json::json!([]), "{report:#}");
    report
}

fn verify(path: &Path, solver: &str) -> BTreeMap<String, String> {
    verdicts(&verify_report(path, solver))
}

fn verdicts(report: &serde_json::Value) -> BTreeMap<String, String> {
    report["results"]
        .as_array()
        .unwrap()
        .iter()
        .map(|result| {
            (
                result["name"]
                    .as_str()
                    .unwrap()
                    .rsplit("::")
                    .next()
                    .unwrap()
                    .to_owned(),
                result["kind"].as_str().unwrap().to_owned(),
            )
        })
        .collect()
}

fn examples() -> std::path::PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/task-scheduler/processes")
}

fn expected(safety: &str) -> BTreeMap<String, String> {
    [
        ("workflow_safety", safety),
        ("publication_witness", "counterexample"),
        ("rejection_witness", "counterexample"),
    ]
    .into_iter()
    .map(|(a, b)| (a.to_owned(), b.to_owned()))
    .collect()
}

fn workflow_controls(solver: &str) {
    for variant in [
        "completion",
        "arrows",
        "joins",
        "conditions",
        "match",
        "nested-use",
        "reusable",
    ] {
        let report = verify_report(&examples().join(format!("{variant}.ab")), solver);
        assert_eq!(verdicts(&report), expected("checked"), "{solver} {variant}");
        for result in report["results"].as_array().unwrap().iter().skip(1) {
            let behavior =
                &result["evidence"]["payload"]["payload"]["payload"]["payload"]["behavior"];
            let transitions = behavior["transitions"]
                .as_array()
                .expect("concrete witness transitions");
            assert!(!transitions.is_empty());
            assert_eq!(transitions[0]["atomic_steps"][0]["command"], "release");
            for transition in transitions {
                for event in transition["atomic_steps"].as_array().unwrap() {
                    assert_eq!(
                        event["system"], "PackageWorkflow",
                        "bare callee event in witness: {event}"
                    );
                }
            }
            let final_state = behavior["states"].as_array().unwrap().last().unwrap();
            let package = final_state["entity_slots"]
                .as_array()
                .unwrap()
                .iter()
                .find(|slot| slot["slot_ref"]["entity"] == "Package")
                .unwrap();
            let fields = &package["state"]["fields"];
            let publication = result["name"]
                .as_str()
                .unwrap()
                .ends_with("publication_witness");
            for field in if publication {
                &["published", "approved", "built", "scanned"][..]
            } else {
                &["rejected", "declined"][..]
            } {
                assert_eq!(fields[*field]["value"], true, "{solver} {variant}: {field}");
            }
        }
    }
}

#[test]
fn proc_workflow_ordering_and_both_outcomes_z3() {
    workflow_controls("z3");
}
#[test]
fn proc_workflow_ordering_and_both_outcomes_cvc5() {
    workflow_controls("cvc5");
}

#[test]
fn proc_callee_selected_as_an_additional_root_remains_schedulable() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::copy(examples().join("model.ab"), dir.path().join("model.ab")).unwrap();
    let source = std::fs::read_to_string(examples().join("arrows.ab"))
        .unwrap()
        .replace(
            "proc workflow.release[0..1]",
            "proc workflow.release[0..1]\n    let direct = Staging { packages: packages }",
        );
    let path = dir.path().join("direct.ab");
    std::fs::write(&path, source).unwrap();
    for solver in ["z3", "cvc5"] {
        assert_eq!(
            verify(&path, solver),
            expected("counterexample"),
            "{solver}"
        );
    }
}

#[test]
fn proc_missing_publish_dependency_is_detected() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::copy(examples().join("model.ab"), dir.path().join("model.ab")).unwrap();
    let source = std::fs::read_to_string(examples().join("arrows.ab"))
        .unwrap()
        .replace(
            "decide.Approved -> build -> scan -> publish",
            "decide.Approved -> build -> scan",
        );
    let path = dir.path().join("mutant.ab");
    std::fs::write(&path, source).unwrap();
    for solver in ["z3", "cvc5"] {
        assert_eq!(
            verify(&path, solver),
            expected("counterexample"),
            "{solver}"
        );
    }
}

fn verify_source(source: &str, solver: &str) -> BTreeMap<String, String> {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("test.ab");
    std::fs::write(&path, source).unwrap();
    verify(&path, solver)
}

const PARAMETER_WORKFLOW: &str = r"module ProcParameters
entity Item { id: identity done: bool = false action finish() { done' = true } }
system Child(items: Store<Item>) {
  command finish() { choose i: Item where true { i.finish() } }
}
program Root(items: Store<Item>) {
  let child = Child { items: items }
  proc run(permit: bool) requires permit { finish = child.finish() }
}
verify reachable [depth: 2] {
  assume { store items: Item[1] let root = Root { items: items } proc root.run[0..1] }
  assert always all i: Item | not i.done
}
";

#[test]
fn proc_boolean_parameter_is_resolved_and_guarded() {
    for solver in ["z3", "cvc5"] {
        assert_eq!(
            verify_source(PARAMETER_WORKFLOW, solver)["reachable"],
            "counterexample"
        );
        let blocked =
            PARAMETER_WORKFLOW.replace("requires permit", "requires permit and not permit");
        assert_eq!(verify_source(&blocked, solver)["reachable"], "checked");
    }
}

#[test]
fn proc_entity_parameter_is_resolved_and_passed_to_command() {
    let source = PARAMETER_WORKFLOW
        .replace(
            "command finish() { choose i: Item where true { i.finish() } }",
            "command finish(i: Item) { i.finish() }",
        )
        .replace(
            "proc run(permit: bool) requires permit { finish = child.finish() }",
            "proc run(i: Item) { finish = child.finish(i) }",
        );
    for solver in ["z3", "cvc5"] {
        assert_eq!(
            verify_source(&source, solver)["reachable"],
            "counterexample"
        );
    }
}

#[test]
fn proc_direct_primed_entity_update_matches_action_update_and_frames_other_fields() {
    let source = PARAMETER_WORKFLOW
        .replace("proc run(permit: bool) requires permit", "proc run()")
        .replace(
            "done: bool = false",
            "done: bool = false untouched: int = 7",
        )
        .replace("i.finish()", "i.done' = true");
    for solver in ["z3", "cvc5"] {
        assert_eq!(
            verify_source(&source, solver)["reachable"],
            "counterexample"
        );
        let frame = source.replace("not i.done", "i.untouched == 7");
        assert_eq!(verify_source(&frame, solver)["reachable"], "checked");
        let blocked = source.replace("where true", "where false");
        assert_eq!(verify_source(&blocked, solver)["reachable"], "checked");
    }
}

#[test]
fn proc_mixed_direct_update_reports_capability_limit_not_a_verdict() {
    let source = PARAMETER_WORKFLOW
        .replace("proc run(permit: bool) requires permit", "proc run()")
        .replace("i.finish()", "i.done' = true i.finish()");
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("mixed.ab");
    std::fs::write(&path, source).unwrap();
    for solver in ["z3", "cvc5"] {
        let report = verify_report(&path, solver);
        assert_eq!(report["results"][0]["kind"], "unprovable");
        assert!(report["results"][0]["hint"]
            .as_str()
            .unwrap()
            .contains("direct entity updates mixed with action calls"));
    }
}

#[test]
fn proc_nested_direct_update_survives_inactive_foreign_iteration() {
    let source = r"module NestedUpdates
entity Outer { id: identity }
entity Item { id: identity done: bool = false action finish() { done' = true } }
system Child(outer: Store<Outer>, items: Store<Item>) {
 command finish() { for o: Outer { choose i: Item where true { i.done' = true } } }
}
program Root(outer: Store<Outer>, items: Store<Item>) {
 let child = Child { outer: outer, items: items }
 proc run() { finish = child.finish() }
}
verify reachable [depth: 2] {
 assume { store outer: Outer[1..2] store items: Item[1]
   let root = Root { outer: outer, items: items } proc root.run[0..1] }
 assert always all i: Item | not i.done
}";
    for solver in ["z3", "cvc5"] {
        let empty = source.replace("Outer[1..2]", "Outer[0..2]");
        assert_eq!(
            verify_source(&empty.replace("i.done' = true", "i.finish()"), solver)["reachable"],
            "checked",
            "no active outer iteration may update Item"
        );
        assert_eq!(verify_source(&empty, solver)["reachable"], "checked");

        assert_eq!(
            verify_source(&source.replace("i.done' = true", "i.finish()"), solver)["reachable"],
            "counterexample"
        );
        assert_eq!(verify_source(source, solver)["reachable"], "counterexample");
        assert_eq!(
            verify_source(&source.replace("where true", "where false"), solver)["reachable"],
            "checked"
        );
    }
}

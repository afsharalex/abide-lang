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
            assert_eq!(
                result["replay"]["checked"], true,
                "{solver} {variant}: {}",
                result["replay"]
            );
            assert_eq!(
                result["replay"]["property_violated"], true,
                "{solver} {variant}: {}",
                result["replay"]
            );
            let behavior =
                &result["evidence"]["payload"]["payload"]["payload"]["payload"]["behavior"];
            let transitions = behavior["transitions"]
                .as_array()
                .expect("concrete witness transitions");
            assert!(!transitions.is_empty());
            let first_command = transitions
                .iter()
                .flat_map(|transition| transition["atomic_steps"].as_array().unwrap())
                .next()
                .expect("workflow invocation");
            assert_eq!(first_command["command"], "release");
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
            r"proc workflow.release[0..1];
    let direct = Staging { packages: packages }",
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
    verdicts(&verify_source_report(source, solver))
}

fn verify_source_report(source: &str, solver: &str) -> serde_json::Value {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("test.ab");
    std::fs::write(&path, source).unwrap();
    verify_report(&path, solver)
}

const PARAMETER_WORKFLOW: &str = r"module ProcParameters;
entity Item { id: identity; done: bool = false; action finish() = { done' = true; } }
system Child(items: Store<Item>) {
  command finish() = { choose i: Item where true { i.finish(); } }
}
program Root(items: Store<Item>) {
  let child = Child { items: items };
  proc run(permit: bool) when permit { finish = child.finish(); }
}
verify reachable [depth: 2] {
  assume { store items: Item[1]; let root = Root { items: items }; proc root.run[0..1]; }
  assert always all i: Item | not i.done;
}
";

#[test]
fn proc_boolean_parameter_is_resolved_and_guarded() {
    for solver in ["z3", "cvc5"] {
        assert_eq!(
            verify_source(PARAMETER_WORKFLOW, solver)["reachable"],
            "counterexample"
        );
        let blocked = PARAMETER_WORKFLOW.replace("when permit", "when permit and not permit");
        assert_eq!(verify_source(&blocked, solver)["reachable"], "checked");
    }
}

#[test]
fn proc_entity_parameter_is_resolved_and_passed_to_command() {
    let source = PARAMETER_WORKFLOW
        .replace(
            "command finish() = { choose i: Item where true { i.finish(); } }",
            "command finish(i: Item) = { i.finish(); }",
        )
        .replace(
            "proc run(permit: bool) when permit { finish = child.finish(); }",
            "proc run(i: Item) { finish = child.finish(i); }",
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
        .replace("proc run(permit: bool) when permit", "proc run()")
        .replace(
            "done: bool = false",
            "done: bool = false; untouched: int = 7",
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
fn proc_mixed_direct_updates_and_calls_preserve_order_atomicity_and_frames() {
    let source =
        include_str!("../../abide-verify/tests/fixtures/adversarial/mixed_entity_updates.ab");
    for solver in ["z3", "cvc5"] {
        let report = verify_source_report(source, solver);
        assert_eq!(verdicts(&report)["reachable"], "counterexample");
        assert_eq!(
            report["results"][0]["replay"]["checked"], true,
            "{report:#}"
        );
        let frame = source.replace("not (i.x == 3 and i.y == 3)", "i.fixed == 7");
        assert_eq!(verify_source(&frame, solver)["reachable"], "checked");
        let blocked = source.replace("when x == 2 and y == 1", "when x == 1");
        assert_eq!(verify_source(&blocked, solver)["reachable"], "checked");
        let wrong = source.replace("i.y' = i.x;\n  }", "i.y' = 0;\n  }");
        assert_ne!(wrong, source);
        assert_eq!(verify_source(&wrong, solver)["reachable"], "checked");
        let forall = source.replace("choose i: Item where i.x == 1", "for i: Item");
        assert_eq!(
            verify_source(&forall, solver)["reachable"],
            "counterexample"
        );
        let nested = source
            .replace(
                "choose i: Item where i.x == 1",
                "for outer: Item { choose i: Item where i.x == 1",
            )
            .replace("i.y' = i.x;\n  }", "i.y' = i.x;\n  } }");
        assert_eq!(
            verify_source(&nested, solver)["reachable"],
            "counterexample"
        );
    }
}

#[test]
fn proc_mixed_entity_alias_reads_the_current_stage() {
    let source =
        include_str!("../../abide-verify/tests/fixtures/adversarial/mixed_entity_alias.ab");
    for solver in ["z3", "cvc5"] {
        let report = verify_source_report(source, solver);
        assert_eq!(verdicts(&report)["reachable"], "counterexample");
        assert_eq!(
            report["results"][0]["replay"]["checked"], true,
            "{report:#}"
        );
        let wrong = source.replace("i.y' = outer.x", "i.y' = 0");
        assert_eq!(verify_source(&wrong, solver)["reachable"], "checked");
    }
}

#[test]
fn proc_mixed_nested_and_cross_receiver_operations_replay_exactly() {
    let base =
        include_str!("../../abide-verify/tests/fixtures/adversarial/mixed_entity_updates.ab");
    for operation in [
        "for j: Item { j.advance(); }",
        "choose j: Item where j.x == 2 { j.advance(); }",
        "choose j: Item where j.x == 2 { i.advance(); }",
        "choose j: Item where j.x == 2 { j.x' = j.x + 1; }",
    ] {
        let source = base.replace("i.advance();", operation);
        for solver in ["z3", "cvc5"] {
            let report = verify_source_report(&source, solver);
            assert_eq!(
                verdicts(&report)["reachable"],
                "counterexample",
                "{solver} {operation}: {report:#}"
            );
            assert_eq!(
                report["results"][0]["replay"]["checked"], true,
                "{report:#}"
            );
            assert_eq!(
                verify_source(
                    &source.replace("not (i.x == 3 and i.y == 3)", "i.fixed == 7"),
                    solver
                )["reachable"],
                "checked"
            );
            assert_eq!(
                verify_source(
                    &source.replace("i.y' = i.x;\n  }", "i.y' = 0;\n  }"),
                    solver
                )["reachable"],
                "checked"
            );
        }
    }
}

#[test]
fn proc_mixed_updates_preserve_each_fsm_edge() {
    let source = PARAMETER_WORKFLOW
        .replace("proc run(permit: bool) when permit", "proc run()")
        .replace("entity Item { id: identity; done: bool = false; action finish() = { done' = true; } }",
            r"enum Phase = New | Ready | Done;
entity Item { phase: Phase = @New; fsm phase { @New -> @Ready; @Ready -> @Done; @Done ->; } action finish() = { phase' = @Done; } }")
        .replace("i.finish()", "i.phase' = @Ready; i.finish()")
        .replace("not i.done", "i.phase != @Done");
    for solver in ["z3", "cvc5"] {
        let report = verify_source_report(&source, solver);
        assert_eq!(verdicts(&report)["reachable"], "counterexample");
        assert_eq!(
            report["results"][0]["replay"]["checked"], true,
            "{report:#}"
        );
        let illegal = source.replace("i.phase' = @Ready", "i.phase' = @Done");
        assert_eq!(verify_source(&illegal, solver)["reachable"], "checked");
    }
}

#[test]
fn proc_nested_direct_update_survives_inactive_foreign_iteration() {
    let source = r"module NestedUpdates;
entity Outer { id: identity; }
entity Item { id: identity; done: bool = false; action finish() = { done' = true; } }
system Child(outer: Store<Outer>, items: Store<Item>) {
 command finish() = { for o: Outer { choose i: Item where true { i.done' = true; } } }
}
program Root(outer: Store<Outer>, items: Store<Item>) {
 let child = Child { outer: outer, items: items };
 proc run() { finish = child.finish(); }
}
verify reachable [depth: 2] {
 assume { store outer: Outer[1..2]; store items: Item[1];
   let root = Root { outer: outer, items: items }; proc root.run[0..1]; }
 assert always all i: Item | not i.done;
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

#[test]
fn proc_mixed_distinct_receivers_call_results_and_frames() {
    let source =
        include_str!("../../abide-verify/tests/fixtures/adversarial/mixed_nested_receivers.ab");
    for solver in ["z3", "cvc5"] {
        let report = verify_source_report(source, solver);
        assert_eq!(
            verdicts(&report)["reachable"],
            "counterexample",
            "{report:#}"
        );
        assert_eq!(verdicts(&report)["frames"], "checked", "{report:#}");
        let witness = report["results"]
            .as_array()
            .unwrap()
            .iter()
            .find(|r| r["kind"] == "counterexample")
            .unwrap();
        assert_eq!(witness["replay"]["checked"], true, "{report:#}");
        for mutant in [
            source.replace("amount == 2", "amount == 1"),
            source.replace("return item.x + 1", "return 0"),
            source.replace("counter.value' = item.x + 1", "counter.value' = 0"),
        ] {
            assert_eq!(
                verify_source(&mutant, solver)["reachable"],
                "checked",
                "{solver}"
            );
        }
    }
}

#[test]
fn proc_mixed_iteration_accumulates_and_frames_inactive_members() {
    let base =
        include_str!("../../abide-verify/tests/fixtures/adversarial/mixed_nested_receivers.ab");
    let start = base.find("    let answer = Worker::compute(item)").unwrap();
    let end = base[start..].find("\n  } }").unwrap() + start;
    let source = format!("{}    for counter: Counter {{ item.x' = item.x + 1; counter.value' = item.x; }}\n    item.y' = item.x;{}", &base[..start], &base[end..]);
    for solver in ["z3", "cvc5"] {
        for (capacity, total) in [("0..2", 2), ("1..2", 3), ("2", 4)] {
            let start = source.find("  assert always not").unwrap();
            let end = source[start..].find("\n}").unwrap() + start;
            let expected = format!("item.x == {total} and item.y == {total}");
            let source = format!(
                "{}  assert always not (exists item: Item | {expected});{}",
                &source[..start],
                &source[end..]
            )
            .replace("Counter[1]", &format!("Counter[{capacity}]"));
            let report = verify_source_report(&source, solver);
            assert_eq!(
                verdicts(&report)["reachable"],
                "counterexample",
                "{solver} {capacity}: {report:#}"
            );
            assert_eq!(verdicts(&report)["frames"], "checked");
            let result = report["results"]
                .as_array()
                .unwrap()
                .iter()
                .find(|r| r["kind"] == "counterexample")
                .unwrap();
            assert_eq!(result["replay"]["checked"], true, "{report:#}");
            let wrong = source.replace(
                &expected,
                &format!("item.x == {} and item.y == {total}", total + 1),
            );
            assert_eq!(verify_source(&wrong, solver)["reachable"], "checked");
        }
    }
}

#[test]
fn proc_mixed_typed_receiver_updates_and_post_call_returns() {
    let source = include_str!("../../abide-verify/tests/fixtures/adversarial/mixed_nested_receivers.ab")
        .replace("    choose counter: Counter where counter.value == 0", "    item.x' = item.x;\n    item.y' = 9;\n    choose counter: Counter where counter.value == 0")
        .replace("return item.x + 1", "return item.y - 6");
    for solver in ["z3", "cvc5"] {
        let report = verify_source_report(&source, solver);
        assert_eq!(
            verdicts(&report)["reachable"],
            "counterexample",
            "{report:#}"
        );
        let result = report["results"]
            .as_array()
            .unwrap()
            .iter()
            .find(|r| r["kind"] == "counterexample")
            .unwrap();
        assert_eq!(result["replay"]["checked"], true, "{report:#}");
        assert_eq!(
            verify_source(&source.replace("item.y' = 9", "item.y' = 8"), solver)["reachable"],
            "checked"
        );
    }
}

#[test]
fn proc_mixed_calls_preserve_system_state_and_command_ownership() {
    let source =
        include_str!("../../abide-verify/tests/fixtures/adversarial/mixed_nested_receivers.ab")
            .replace(
                "  command compute(item: Item)",
                "  visits: int = 0;\n  command compute(item: Item)",
            )
            .replace(
                "    choose counter: Counter where counter.value == 0",
                "    visits' = visits + 1;\n    choose counter: Counter where counter.value == 0",
            )
            .replace("return item.x + 1", "return visits + 2")
            .replace(
                "  command finish()",
                "  completed: int = 0;\n  command finish()",
            )
            .replace(
                "    item.y' = answer;",
                "    item.y' = answer;\n    completed' = completed + 1;",
            )
            .replace("compute", "finish")
            .replace(
                "counter.value == 4))",
                "counter.value == 4) and visits == 1 and completed == 1)",
            );
    for solver in ["z3", "cvc5"] {
        let report = verify_source_report(&source, solver);
        assert_eq!(
            verdicts(&report)["reachable"],
            "counterexample",
            "{report:#}"
        );
        let result = report["results"]
            .as_array()
            .unwrap()
            .iter()
            .find(|r| r["kind"] == "counterexample")
            .unwrap();
        assert_eq!(result["replay"]["checked"], true, "{report:#}");
        assert_eq!(
            verify_source(
                &source.replace("visits' = visits + 1", "visits' = visits + 2"),
                solver
            )["reachable"],
            "checked"
        );
    }
}

#[test]
fn proc_mixed_matches_retain_both_external_outcomes() {
    let base =
        include_str!("../../abide-verify/tests/fixtures/adversarial/mixed_nested_receivers.ab");
    let source = format!(r"enum Decision = Yes | No;
extern Gateway {{ command decide(code: int) -> Decision; may decide {{ return @Yes; return @No; }} }}
{base}")
        .replace("system Child(items: Store<Item>, counters: Store<Counter>) {", r"system Child(items: Store<Item>, counters: Store<Counter>) {
 dep Gateway;")
        .replace("    item.y' = answer;", "    let permit = Gateway::decide(item.x);\n    match permit { Yes => { item.y' = answer; } No => { item.y' = 5; } }");
    for solver in ["z3", "cvc5"] {
        for source in [
            source.clone(),
            source.replace(
                "let permit = Gateway::decide(item.x);\n    match permit",
                "match Gateway::decide(item.x)",
            ),
        ] {
            for outcome in [3, 5] {
                let source = source.replace("item.y == 3", &format!("item.y == {outcome}"));
                let report = verify_source_report(&source, solver);
                assert_eq!(
                    verdicts(&report)["reachable"],
                    "counterexample",
                    "{report:#}"
                );
                assert_eq!(verdicts(&report)["frames"], "checked");
                let result = report["results"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .find(|r| r["kind"] == "counterexample")
                    .unwrap();
                assert_eq!(result["replay"]["checked"], true, "{report:#}");
            }
        }
    }
}

#[test]
fn proc_mixed_iteration_captures_membership_before_allocation() {
    let base =
        include_str!("../../abide-verify/tests/fixtures/adversarial/mixed_nested_receivers.ab");
    let start = base.find("    let answer = Worker::compute(item)").unwrap();
    let end = base[start..].find("\n  } }").unwrap() + start;
    let source = format!("{}    for counter: Counter {{\n      create Counter {{ value = (counter.value + item.x); }}\n      item.x' = item.x + 1;\n    }}\n    item.y' = item.x;{}", &base[..start], &base[end..])
        .replace("Counter[1]", "Counter[1..2]").replace("counter.value == 4", "counter.value == 2");
    for solver in ["z3", "cvc5"] {
        let report = verify_source_report(&source, solver);
        assert_eq!(
            verdicts(&report)["reachable"],
            "counterexample",
            "{report:#}"
        );
        assert_eq!(verdicts(&report)["frames"], "checked");
        let result = report["results"]
            .as_array()
            .unwrap()
            .iter()
            .find(|r| r["kind"] == "counterexample")
            .unwrap();
        assert_eq!(result["replay"]["checked"], true, "{report:#}");
        assert_eq!(
            verify_source(&source.replace("Counter[1..2]", "Counter[1]"), solver)["reachable"],
            "checked"
        );
    }
}

#[test]
fn proc_mixed_fairness_uses_complete_operation_enabledness() {
    let base =
        include_str!("../../abide-verify/tests/fixtures/adversarial/mixed_entity_updates.ab");
    // System derived metadata keeps this regression on the SMT route; finite
    // explicit graph closure has an independent enabledness implementation.
    let system = base[..base.find("program Root").unwrap()]
        .replace("i.advance();", "for j: Item { j.advance(); }")
        .replace(
            "system Child(items: Store<Item>) {",
            "system Child(items: Store<Item>) { derived marker = true;",
        );
    let source = format!(
        r"{system}
verify liveness [depth: 3] {{
 assume {{ store items: Item[1]; let child = Child {{ items: items }}; fair Child::finish; stutter; }}
 assert eventually (exists i: Item | i.x == 3 and i.y == 3);
}}"
    );
    for solver in ["z3", "cvc5"] {
        for fairness in ["fair Child::finish", "strong fair Child::finish"] {
            let source = source.replace("fair Child::finish", fairness);
            let blocked = source.replace("when x == 2 and y == 1", "when x == 1");
            let report = verify_source_report(&blocked, solver);
            assert_eq!(
                verdicts(&report)["liveness"],
                "liveness_violation",
                "a disabled command imposes no fairness obligation: {report:#}"
            );
            assert_eq!(verify_source(&source, solver)["liveness"], "checked");
        }
        assert_eq!(
            verify_source(&source.replace("fair Child::finish;", ""), solver)["liveness"],
            "liveness_violation"
        );
        assert_eq!(
            verify_source(&source.replace("Item[1]", "Item[0]"), solver)["liveness"],
            "liveness_violation"
        );
        let direct = source.replace("for j: Item { j.advance(); }", "i.advance();");
        assert_eq!(verify_source(&direct, solver)["liveness"], "checked");
        assert_eq!(
            verify_source(
                &direct.replace("when x == 2 and y == 1", "when x == 1"),
                solver
            )["liveness"],
            "liveness_violation"
        );
    }
}

#[test]
fn proc_mixed_commands_do_not_implicitly_forward_bare_call_returns() {
    let base =
        include_str!("../../abide-verify/tests/fixtures/adversarial/mixed_nested_receivers.ab");
    let source = format!(
        r"system Oracle {{ command value() -> int = {{ return 3; }} }}
{base}"
    )
    .replace("return item.x + 1", "Oracle::value()");
    for solver in ["z3", "cvc5"] {
        let report = verify_source_report(&source, solver);
        assert_eq!(
            verdicts(&report)["reachable"],
            "unprovable",
            "a declared but absent return is not supplied by a bare call: {report:#}"
        );
        assert!(
            report["results"]
                .as_array()
                .unwrap()
                .iter()
                .all(|r| r["kind"] == "unprovable"),
            "{report:#}"
        );
    }
}

#[test]
fn outcome_call_contract_needs_an_eligible_workflow_instance() {
    let file =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/workflow-outcome-admission.ab");
    for solver in ["z3", "cvc5"] {
        let report = verify_report(&file, solver);
        let rows = report["results"].as_array().unwrap();
        assert_eq!(rows.len(), 2);
        let row = |name| rows.iter().find(|r| r["name"] == name).unwrap();
        assert_eq!(row("no_instances")["kind"], "checked", "{solver}: {rows:?}");
        assert_eq!(
            row("reached_call")["kind"],
            "unprovable",
            "{solver}: {rows:?}"
        );
        assert!(row("reached_call")["hint"]
            .as_str()
            .unwrap()
            .contains("Service::inspect"));
    }
}

#[test]
fn stored_workflow_receivers_replay_publication_and_veto() {
    let file = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/workflow-receiver.ab");
    for solver in ["z3", "cvc5"] {
        let report = verify_report(&file, solver);
        let rows = report["results"].as_array().unwrap();
        assert_eq!(rows.len(), 2);
        for name in ["published", "vetoed"] {
            let row = rows.iter().find(|row| row["name"] == name).unwrap();
            assert_eq!(row["kind"], "counterexample", "{row}");
            assert_eq!(row["replay"]["steps"], 3, "{row}");
            assert_eq!(row["replay"]["checked"], true, "{row}");
            assert_eq!(row["replay"]["property_violated"], true, "{row}");
        }
    }
}

#[test]
fn unrelated_system_state_does_not_block_scoped_process_scenes() {
    let file = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/scene-scope-calls.ab");
    for solver in ["z3", "cvc5"] {
        let report = verify_report(&file, solver);
        let row = |name| {
            report["results"]
                .as_array()
                .unwrap()
                .iter()
                .find(|r| r["name"] == name)
                .unwrap()
        };
        assert_eq!(row("completed")["kind"], "scene_pass", "{report}");
        assert_eq!(row("wrong_state")["kind"], "scene_fail", "{report}");
        assert_eq!(row("refused")["kind"], "scene_unknown", "{report}");
        assert!(row("refused")["reason"]
            .as_str()
            .unwrap()
            .contains("precondition failed: Callee::allowed"));
    }
}

#[test]
fn workflow_witness_preserves_the_repository_ref_name() {
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("ref-name.ab");
    let source = include_str!("fixtures/workflow-receiver.ab").replace(
        "entity Item {",
        "entity Item { ref_name: string = \"refs/heads/main\";",
    );
    std::fs::write(&file, source).unwrap();
    for solver in ["z3", "cvc5"] {
        let report = verify_report(&file, solver);
        let rows = report["results"].as_array().unwrap();
        assert_eq!(rows.len(), 2);
        for row in rows {
            assert_eq!(row["kind"], "counterexample", "{solver}: {row}");
            assert_eq!(row["replay"]["checked"], true, "{solver}: {row}");
            assert_eq!(row["replay"]["property_violated"], true, "{solver}: {row}");
            assert_eq!(row["replay"]["steps"], 3);
        }
    }
}

#[test]
fn repository_workflow_replays_empty_commit_with_concrete_inputs() {
    let file = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../abide-verify/tests/fixtures/adversarial/git_workflow_replay.ab");
    for solver in ["z3", "cvc5"] {
        let report = verify_report(&file, solver);
        let row = &report["results"][0];
        assert_eq!(row["kind"], "counterexample", "{row}");
        assert_eq!(row["replay"]["steps"], 2, "{row}");
        assert_eq!(
            row["replay"]["checked"], true,
            "{solver}: {}",
            row["replay"]
        );
        assert_eq!(row["replay"]["property_violated"], true);
        let behavior = &row["evidence"]["payload"]["payload"]["payload"]["payload"]["behavior"];
        let mut phases = Vec::new();
        for state in behavior["states"].as_array().unwrap() {
            let slots = state["entity_slots"].as_array().unwrap();
            let case = slots
                .iter()
                .find(|slot| slot["slot_ref"]["entity"] == "Case")
                .unwrap();
            assert_eq!(case["state"]["active"], true);
            phases.push(
                case["state"]["fields"]["phase"]["value"]["variant"]
                    .as_str()
                    .unwrap(),
            );
        }
        assert_eq!(phases, ["Fresh", "Fresh", "Empty"]);
        let steps = behavior["transitions"].as_array().unwrap();
        assert_eq!(steps[0]["atomic_steps"][0]["command"], "commit");
        assert_eq!(
            steps[1]["atomic_steps"][0]["command"],
            "__abide_proc_commit__node__prepare"
        );
    }
}

#[test]
fn repository_witness_never_decodes_populated_collections_as_empty() {
    let source =
        include_str!("../../abide-verify/tests/fixtures/adversarial/git_workflow_replay.ab")
            .replace("refs: Map()", "refs: Map(\"unrelated\", \"tip\")")
            .replace("= Set();", "= Set(\"topic\");");
    for solver in ["z3", "cvc5"] {
        let report = verify_source_report(&source, solver);
        let result = &report["results"][0];
        assert_eq!(result["kind"], "counterexample");
        let slots = result["evidence"]["payload"]["payload"]["payload"]["payload"]["behavior"]
            ["states"][0]["entity_slots"]
            .as_array()
            .unwrap();
        let fields = &slots
            .iter()
            .find(|s| s["slot_ref"]["entity"] == "Case")
            .unwrap()["state"]["fields"];
        for array in [&fields["data"]["value"]["refs"], &fields["output"]] {
            assert_eq!(array["kind"], "opaque", "{array}");
        }
        assert_eq!(result["replay"]["checked"], false);
    }
}

const WORKFLOW_WRITE: &str = include_str!("fixtures/workflow-direct-write.ab");

#[test]
fn proc_callee_direct_update_reaches_the_selected_parameter() {
    let rejected = WORKFLOW_WRITE.replace("return @ok;", "return @err;");
    for solver in ["z3", "cvc5"] {
        for (source, steps) in [
            (WORKFLOW_WRITE.replace("status' = 1;", "status' = 3;"), 2),
            (WORKFLOW_WRITE.to_owned(), 3),
        ] {
            let row = &verify_source_report(&source, solver)["results"][0];
            assert_eq!(row["kind"], "counterexample", "{solver} {row}");
            assert_eq!(row["replay"]["checked"], true, "{row}");
            assert_eq!(row["replay"]["property_violated"], true, "{row}");
            assert_eq!(row["replay"]["steps"], steps, "{row}");
        }
        assert_eq!(
            verify_source(&rejected, solver)["fulfill_is_safe"],
            "checked"
        );
    }
}

#[test]
fn proc_inactive_arguments_do_not_break_active_reference_replay() {
    let source = WORKFLOW_WRITE
        .replace(
            "status: int = 0;",
            "status: int = 0; action bump() = { status' = 3; }",
        )
        .replace("order.status' = 1;", "order.bump();");
    for solver in ["z3", "cvc5"] {
        let row = &verify_source_report(&source, solver)["results"][0];
        assert_eq!(row["kind"], "counterexample", "{row}");
        assert_eq!(row["replay"]["checked"], true, "{row}");
        assert_eq!(row["replay"]["property_violated"], true, "{row}");
        assert_eq!(row["replay"]["steps"], 2, "{row}");
    }
}

use serde_json::{json, Value};
use std::process::Command;

#[test]
fn cli_verify_preserves_explicit_capacities_with_unequal_stores() {
    let (report, _) = verify_report(
        r"
module ExactScopes;
entity Cell { ok: bool = true; }
entity Tag { ok: bool = true; }
system Registry(cells: Store<Cell>, tags: Store<Tag>) {}
verify stable [depth: 5] {
  assume {
    store cells: Cell[1];
    store tags: Tag[3];
    let registry = Registry { cells: cells, tags: tags };
    stutter;
  }
  assert always all c: Cell | all d: Cell | c.ok and d.ok;
}
",
        &["--unbounded-only"],
    );
    let result = &report["results"][0];
    assert_eq!(result["kind"], "proved", "{report}");
    let scopes: Vec<_> = result["assumptions"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|a| a["kind"] == "finite_entity_scope")
        .cloned()
        .collect();
    assert_eq!(
        scopes,
        vec![
            json!({"kind":"finite_entity_scope", "entity":"Cell", "slots":1}),
            json!({"kind":"finite_entity_scope", "entity":"Tag", "slots":3}),
        ],
        "{report}"
    );
}

fn verify_report(source: &str, flags: &[&str]) -> (Value, String) {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("scoped_proof.ab");
    std::fs::write(&path, source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("verify")
        .args(flags)
        .arg(&path)
        .args(["--timeout", "5", "--report", "json"])
        .arg(dir.path())
        .output()
        .unwrap();
    let report: Value = serde_json::from_str(
        &std::fs::read_to_string(dir.path().join("scoped_proof.report.json")).unwrap(),
    )
    .unwrap();
    assert!(
        output.status.success(),
        "{report}; {}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(report["diagnostics"], json!([]), "{report}");
    let rendered = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    (report, rendered)
}

#[test]
fn cli_theorem_reports_exact_finite_entity_scopes() {
    let (report, rendered) = verify_report(
        r"
module ScopedProof;
entity Cell { ok: bool = true; }
entity Tag { ok: bool = true; }
system Registry(cells: Store<Cell>[1], tags: Store<Tag>[3]) {}
theorem stable for Registry { show always all c: Cell | c.ok; }
",
        &[],
    );
    let result = &report["results"][0];
    assert_eq!(result["kind"], "proved", "{report}");
    let scopes: Vec<_> = result["assumptions"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|a| a["kind"] == "finite_entity_scope")
        .cloned()
        .collect();
    assert_eq!(
        scopes,
        vec![
            json!({"kind": "finite_entity_scope", "entity": "Cell", "slots": 1}),
            json!({"kind": "finite_entity_scope", "entity": "Tag", "slots": 3}),
        ],
        "{report}"
    );
    assert!(
        result["method"]
            .as_str()
            .unwrap()
            .contains("finite entity scope: Cell=1, Tag=3"),
        "{report}"
    );
    assert!(rendered.contains("finite entity scope"), "{rendered}");
}

#[test]
fn cli_exhaustive_proof_discloses_its_finite_model() {
    let (report, _) = verify_report(
        r"
module ScopedProof;
entity Cell { ok: bool = true; }
system Registry(cells: Store<Cell>[1]) {}
verify stable [depth: 1] {
  assume { store cells: Cell[1]; let registry = Registry { cells: cells }; stutter; }
  assert always all c: Cell | c.ok;
}
",
        &["--unbounded-only"],
    );
    let result = &report["results"][0];
    assert_eq!(result["kind"], "proved", "{report}");
    assert!(
        result["method"]
            .as_str()
            .unwrap()
            .starts_with("explicit-state exhaustive search"),
        "{report}"
    );
    assert!(
        result["assumptions"]
            .as_array()
            .unwrap()
            .contains(&json!({"kind":"finite_entity_scope", "entity":"Cell", "slots":1})),
        "{report}"
    );
}

#[test]
fn cli_explicit_transition_depth_is_not_widened_by_store_capacity() {
    for depth in [0, 1] {
        let source = format!(
            r"
module DepthBound;
entity Counter {{
  value: int = 0;
  action increment() = {{ value' = value + 1; }}
}}
system Counters(counters: Store<Counter>) {{
  command increment() = {{ choose c: Counter where true {{ c.increment(); }} }}
}}
verify shallow [depth: {depth}] {{
  assume {{ store counters: Counter[4];
    let sys = Counters {{ counters: counters }}; stutter; }}
  assert always all c: Counter | c.value < 2;
}}
"
        );
        for flags in [vec![], vec!["--bounded-only"]] {
            let (report, _) = verify_report(&source, &flags);
            assert_eq!(report["results"].as_array().unwrap().len(), 1, "{report}");
            let result = &report["results"][0];
            assert_eq!(result["kind"], "checked", "{report}");
            assert_eq!(result["depth"], depth, "{report}");
        }
    }
}

#[test]
fn cli_zero_depth_checks_initial_state_without_requiring_a_successor() {
    for flags in [vec![], vec!["--bounded-only"]] {
        let (report, _) = verify_report(
            r"
module InitialOnly;
entity Cell { ok: bool = true; }
system Cells(cells: Store<Cell>) {}
verify initial [depth: 0] {
  assume { store cells: Cell[4]; let sys = Cells { cells: cells }; no stutter; }
  assert always all c: Cell | c.ok;
}
",
            &flags,
        );
        assert_eq!(report["results"][0]["kind"], "checked", "{report}");
        assert_eq!(report["results"][0]["depth"], 0, "{report}");
    }
}

#[test]
fn cli_ordinary_finite_search_respects_explicit_depth() {
    for depth in [0, 1] {
        let source = format!(
            r"
module FiniteDepth;
enum Phase = Ready | Armed | Bad;
entity Cell {{
  phase: Phase = @Ready;
  action arm() when phase == @Ready = {{ phase' = @Armed; }}
  action fail() when phase == @Armed = {{ phase' = @Bad; }}
}}
system Cells(cells: Store<Cell>) {{
  command arm() = {{ choose c: Cell where c.phase == @Ready {{ c.arm(); }} }}
  command fail() = {{ choose c: Cell where c.phase == @Armed {{ c.fail(); }} }}
}}
verify shallow [depth: {depth}] {{
  assume {{ store cells: Cell[1]; let sys = Cells {{ cells: cells }}; stutter; }}
  assert always all c: Cell | c.phase != @Bad;
}}
"
        );
        let (report, _) = verify_report(&source, &[]);
        assert_eq!(report["results"][0]["kind"], "checked", "{report}");
        assert_eq!(report["results"][0]["depth"], depth, "{report}");
    }
}

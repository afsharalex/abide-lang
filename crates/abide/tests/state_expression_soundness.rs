use serde_json::Value;
use std::process::Command;

fn verify(source: &str, solver: &str) -> Value {
    let dir = tempfile::tempdir().unwrap();
    let input = dir.path().join("check.ab");
    std::fs::write(&input, source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("verify")
        .arg(input)
        .args(["--solver", solver, "--timeout", "8", "--report", "json"])
        .arg(dir.path())
        .output()
        .unwrap();
    serde_json::from_slice(
        &std::fs::read(dir.path().join("check.report.json"))
            .unwrap_or_else(|error| panic!("{solver}: {error}: {output:?}")),
    )
    .unwrap()
}

fn check_verdicts(source: &str, expected: &[(&str, &str)]) {
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver);
        assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
        let rows = report["results"].as_array().unwrap();
        assert_eq!(rows.len(), expected.len(), "{solver}: {rows:?}");
        for (name, kind) in expected {
            let row = rows.iter().find(|r| r["name"] == *name).unwrap();
            assert_eq!(row["kind"], *kind, "{solver}: {row}");
        }
    }
}

fn publication_scene(observation: &str) -> String {
    r"
    entity CommitCase { tip: int = 1; action publish() = { tip' = 2; } }
    system HeadRef(cases: Store<CommitCase>) {
      query points(c: CommitCase, n: int { $ > 0 }) = c.tip == n;
      query published() = exists c: CommitCase in cases | c.tip == 2;
      command update(c: CommitCase) = { c.publish(); }
    }
    scene observed {
      given {
        store work: CommitCase[1]; store spare: CommitCase[1];
        let refs = HeadRef { cases: work };
        let other = HeadRef { cases: spare };
        let c = one CommitCase in work;
      }
      when { refs.update(c); }
      then { assert OBSERVATION; }
    }
    "
    .replace("OBSERVATION", observation)
}

#[test]
fn scene_query_reads_the_published_tip() {
    for (expr, verdict) in [
        ("c.tip == 2", "scene_pass"),
        ("refs.points(c,2)", "scene_pass"),
        ("refs.points(c,1)", "scene_fail"),
    ] {
        check_verdicts(&publication_scene(expr), &[("observed", verdict)]);
    }
}

#[test]
fn scene_query_keeps_receiver_store_wiring() {
    for (expr, verdict) in [
        ("refs.published() and not other.published()", "scene_pass"),
        ("other.published()", "scene_fail"),
    ] {
        check_verdicts(&publication_scene(expr), &[("observed", verdict)]);
    }
}

#[test]
fn scene_query_checks_the_argument_domain() {
    for solver in ["z3", "cvc5"] {
        let report = verify(&publication_scene("not refs.points(c,0)"), solver);
        let row = &report["results"][0];
        assert_eq!(row["kind"], "verification_error", "{report}");
        assert_eq!(row["category"], "invalid_input", "{row}");
        assert!(
            row["reason"].as_str().unwrap().contains("precondition"),
            "{row}"
        );
    }
}

#[test]
fn scene_query_checks_argument_types_and_arity() {
    for expr in ["refs.points(c,true)", "refs.points(c)"] {
        let report = verify(&publication_scene(expr), "z3");
        assert!(
            report["diagnostics"].to_string().contains("points"),
            "{report}"
        );
        assert_eq!(report["results"], serde_json::json!([]));
    }
}

#[test]
fn unresolved_membership_cannot_prove_a_property() {
    let source = "system S { command noop() = {} }
        verify unknown_set { assume { let s = S {}; } assert always not (1 in missing_set); }";
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver);
        assert!(
            report["diagnostics"]
                .to_string()
                .contains("requires a collection"),
            "{report}"
        );
        assert_eq!(report["results"], serde_json::json!([]), "{report}");
    }
}

#[test]
fn system_map_read_observes_publication_in_verify_and_scene() {
    check_verdicts(
        r#"
        system S {
          refs: Map<string, int> = Map("master", 0);
          command set() = { refs' = refs["master" := 9]; }
        }
        verify stays_empty [depth: 3] { assume { let s = S {}; } assert always refs["master"] == 0; }
        scene reads_written { given { let s = S {}; } when { s.set(); } then { assert refs["master"] == 9; } }
        scene wrong_tip { given { let s = S {}; } when { s.set(); } then { assert refs["master"] == 0; } }
        "#,
        &[
            ("stays_empty", "counterexample"),
            ("reads_written", "scene_pass"),
            ("wrong_tip", "scene_fail"),
        ],
    );
}
#[test]
fn system_set_membership_observes_writes_in_verify_and_scene() {
    check_verdicts(
        r"
        system S {
          xs: Set<int> = Set();
          command add() = { xs' = xs[1 := true]; }
        }
        verify never_added [depth: 3] {
          assume { let s = S {}; } assert always not (1 in xs);
        }
        scene present { given { let s = S {}; } when { s.add(); } then { assert 1 in xs; } }
        scene absent { given { let s = S {}; } when { s.add(); } then { assert 2 in xs; } }
        ",
        &[
            ("never_added", "counterexample"),
            ("present", "scene_pass"),
            ("absent", "scene_fail"),
        ],
    );
}

#[test]
fn adt_helper_arguments_remain_in_the_callers_scope() {
    check_verdicts(
        r#"
        enum Head = Symbolic | Direct { target: string };
        fn moved(h: Head, oid: string): Head {
          match h { Symbolic => h Direct { target: prev } => @Direct { target: oid } }
        }
        fn target(h: Head): string {
          match h { Symbolic => "" Direct { target: oid } => oid }
        }
        fn correct(oid: string): bool ensures result {
          target(moved(@Direct { target: "old" }, "fixed")) == "fixed"
        }
        fn wrong(oid: string): bool requires oid != "fixed" ensures result {
          target(moved(@Direct { target: "old" }, "fixed")) == oid
        }
        fn renamed(other: string): bool requires other != "fixed" ensures result {
          target(moved(@Direct { target: "old" }, "fixed")) == other
        }
        "#,
        &[
            ("correct", "fn_contract_proved"),
            ("wrong", "fn_contract_failed"),
            ("renamed", "fn_contract_failed"),
        ],
    );
}

#[test]
fn later_formals_do_not_capture_state_in_earlier_arguments() {
    check_verdicts(
        "fn first(a: int, b: int): int = a;
         system S { b: int = 1; command noop() = {} }
         verify correct [depth: 2] { assume { let s = S {}; } assert always first(b, 9) == b; }
         verify wrong [depth: 2] { assume { let s = S {}; } assert always first(b, 9) == 9; }",
        &[("correct", "proved"), ("wrong", "counterexample")],
    );
}

#[test]
fn payload_state_scenes_agree_on_the_written_value() {
    check_verdicts(
        "enum Head = Sym { target: int } | Det { oid: int };
         system Repository {
             head: Head = @Sym { target: 10 };
             command detach() = { head' = @Det { oid: 23 }; }
         }
         scene detached { given { let r = Repository {}; } when { r.detach(); }
             then { assert match head { Det { oid: x } => x == 23 Sym { target: _ } => false }; } }
         scene wrong_value { given { let r = Repository {}; } when { r.detach(); }
             then { assert match head { Det { oid: x } => x == 24 Sym { target: _ } => false }; } }",
        &[("detached", "scene_pass"), ("wrong_value", "scene_fail")],
    );
}

#[test]
fn map_lookup_needs_a_present_key_on_the_executed_path() {
    let source = r#"
        fn absent(): int ensures result == 0 { Map("main", 42)["topic"] }
        fn present(): int ensures result == 42 { Map("main", 42)["main"] }
        fn guarded(m: Map<string, int>, k: string): int
          requires Map::has(m, k) ensures result == m[k] { m[k] }
        fn fallback(m: Map<string, int>, k: string): int
          ensures (not Map::has(m, k)) implies result == 7 {
            if Map::has(m, k) { m[k] } else { 7 }
          }
        fn bad_req(m: Map<string, int>): int requires m["missing"] == 0 ensures result == 1 { 1 }
    "#;
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver);
        assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
        for name in ["absent", "bad_req"] {
            let row = report["results"]
                .as_array()
                .unwrap()
                .iter()
                .find(|r| r["name"] == name || r["name"] == format!("fn_{name}"))
                .unwrap();
            assert_eq!(row["kind"], "unprovable", "{solver}: {row}");
            assert!(row.to_string().contains("map key"), "{solver}: {row}");
        }
        for name in ["present", "guarded", "fallback"] {
            let row = report["results"]
                .as_array()
                .unwrap()
                .iter()
                .find(|r| r["name"] == name)
                .unwrap();
            assert_eq!(row["kind"], "fn_contract_proved", "{solver}: {row}");
        }
    }
}

#[test]
fn missing_map_keys_cannot_supply_a_property_or_a_scene_witness() {
    let source = r#"
        system S {
          refs: Map<string, int> = Map("main", 42);
          command noop() = {}
        }
        verify missing [depth: 2] { assume { let s = S {}; } assert always refs["topic"] == refs["topic"]; }
        scene absent { given { let s = S {}; } when { s.noop(); } then { assert refs["topic"] == refs["topic"]; } }
        scene present { given { let s = S {}; } when { s.noop(); } then { assert refs["main"] == 42; } }
        scene guard { given { let s = S {}; } when { s.noop(); } then { assert not Map::has(refs, "topic") or refs["topic"] == 10; } }
    "#;
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver);
        assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
        let rows = report["results"].as_array().unwrap();
        for (name, kind) in [
            ("missing", "unprovable"),
            ("absent", "verification_error"),
            ("present", "scene_pass"),
            ("guard", "scene_pass"),
        ] {
            let row = rows.iter().find(|r| r["name"] == name).unwrap();
            assert_eq!(row["kind"], kind, "{solver}: {row}");
            if name == "absent" || name == "missing" {
                assert!(row.to_string().contains("map key"), "{row}");
            }
        }
    }
}

#[test]
fn a_command_cannot_read_a_missing_key_even_when_its_result_is_discarded() {
    let source = r#"
        system S {
          value: int = 0;
          command bad() = { value' = Map("main", 42)["topic"]; }
        }
        verify valid [depth: 2] { assume { let s = S {}; } assert always value == value; }
        scene ran { given { let s = S {}; } when { s.bad(); } then { assert true; } }
    "#;
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver);
        assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
        for (name, kind) in [("valid", "unprovable"), ("ran", "verification_error")] {
            let row = report["results"]
                .as_array()
                .unwrap()
                .iter()
                .find(|r| r["name"] == name)
                .unwrap();
            assert_eq!(row["kind"], kind, "{solver}: {row}");
            assert!(row.to_string().contains("map key"), "{row}");
        }
    }
}

#[test]
fn undefined_arguments_and_initializers_cannot_disappear_from_state_checks() {
    for solver in ["z3", "cvc5"] {
        let source = "fn ignore(x: int): int = 1;
          system S { n: int = 0; command noop() = {} }
          verify dropped [depth: 2] { assume { let s = S {}; } assert always ignore(Map(1, 0)[2]) == 1; }";
        let report = verify(source, solver);
        let row = &report["results"][0];
        assert_eq!(row["name"], "dropped", "{report}");
        assert_eq!(row["kind"], "unprovable", "{row}");
        assert!(row.to_string().contains("map key"), "{row}");
        let initializer = "system S { n: int = Map(1, 0)[2]; command noop() = {} }
          scene initialized { given { let s = S {}; } when { s.noop(); } then { assert n == n; } }";
        let report = verify(initializer, solver);
        let row = &report["results"][0];
        assert_eq!(row["name"], "initialized", "{report}");
        assert_eq!(row["kind"], "verification_error", "{row}");
        assert!(row.to_string().contains("map key"), "{row}");
    }
}

#[test]
fn temporal_verdicts_check_map_reads_before_inlining_helpers() {
    check_verdicts(
        "fn ignore(x: int): bool = true;
         fn erase(): bool = ignore(Map(1, 7)[2]);
         system Ref { published: bool = false; command publish() = { published' = true; } }
         verify hidden [depth: 3] { assume { let r = Ref {}; } assert always erase(); }
         verify eventual [depth: 3] { assume { let r = Ref {}; } assert eventually erase(); }
         verify response [depth: 3] { assume { let r = Ref {}; } assert always (published implies eventually erase()); }
         verify good [depth: 3] { assume { let r = Ref {}; } assert eventually ignore(Map(1, 0)[1]); }",
        &[("hidden", "unprovable"), ("eventual", "unprovable"), ("response", "unprovable"), ("good", "proved")],
    );
}

#[test]
fn mixed_enum_store_defaults_preserve_tag_and_payload() {
    let source = r"enum Head = Empty | Direct { oid: int };
entity Repo { identity id; head: Head = @Direct { oid: 7 }; backup: Head = @Empty; }
system Refs(rs: Store<Repo>) {}
verify original [depth: 2] { assume { store rs: Repo[1]; let s = Refs { rs: rs }; }
  assert always all r: Repo in rs | (match r.head { Direct { oid: n } => n == 7 Empty => false }) and r.backup == @Empty; }
verify wrong [depth: 2] { assume { store rs: Repo[1]; let s = Refs { rs: rs }; }
  assert always all r: Repo in rs | r.head == @Empty; }
";
    check_verdicts(
        source,
        &[("original", "checked"), ("wrong", "counterexample")],
    );
}

#[test]
fn duplicate_keys_observe_the_last_write_in_contracts_and_system_checks() {
    check_verdicts(
        "fn last(): int ensures result == 8 { Map(1, 3, 1, 8)[1] }
         system Refs { live: bool = true; command noop() = {} }
         verify right [depth: 2] { assume { let r = Refs {}; } assert always Map(1, 3, 1, 8)[1] == 8; }
         verify wrong [depth: 2] { assume { let r = Refs {}; } assert always Map(1, 3, 1, 8)[1] == 3; }",
        &[("last","fn_contract_proved"),("right","proved"),("wrong","counterexample")]);
}

fn run_refs_once(source: &str) -> std::collections::BTreeMap<String, abide::witness::WitnessValue> {
    let dir = tempfile::tempdir().unwrap();
    let input = dir.path().join("refs.ab");
    let artifact = dir.path().join("trace.json");
    std::fs::write(&input, source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("run")
        .arg(&input)
        .args([
            "--system",
            "Refs",
            "--slots",
            "1",
            "--steps",
            "1",
            "--seed",
            "1",
            "--trace-artifact",
        ])
        .arg(&artifact)
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    let report: Value = serde_json::from_slice(&std::fs::read(artifact).unwrap()).unwrap();
    let result: abide::simulate::SimulationResult =
        serde_json::from_value(report["artifacts"][0]["payload"]["payload"].clone()).unwrap();
    assert_eq!(result.steps_executed, 1);
    result.behavior.states().last().unwrap().system_fields()["Refs"].clone()
}

#[test]
fn execution_counts_each_map_key_once_and_reads_the_last_value() {
    let fields = run_refs_once(
        "system Refs {
      tip: int = 0; entries: int = 0;
      command read() = { tip' = Map(1, 3, 1, 8)[1]; entries' = #Map(1, 3, 1, 8); }
    }",
    );
    assert_eq!(fields["tip"], abide::witness::WitnessValue::Int(8));
    assert_eq!(fields["entries"], abide::witness::WitnessValue::Int(1));
}

#[test]
fn present_map_entries_preserve_record_fields_across_contracts_and_scenes() {
    check_verdicts(
        r"struct Entry { tree: int, author: string }
fn store_read(m: Map<int, Entry>, key: int, entry: Entry): bool ensures result {
    m[key := entry][key].tree == entry.tree
}
fn wrong_field(m: Map<int, Entry>, key: int, entry: Entry): bool
    requires entry.tree != 7 ensures result {
    m[key := entry][key].tree == 7
}
",
        &[
            ("store_read", "fn_contract_proved"),
            ("wrong_field", "fn_contract_failed"),
        ],
    );
    check_verdicts(
        r#"struct Entry { tree: int, author: string }
system Refs {
  catalog: Map<int, Entry> = Map(1, Entry {tree: 11, author: "one"});
  command publish() = { catalog' = catalog[2 := Entry {tree: 27, author: "two"}]; }
}
scene correct { given { let r = Refs {}; } when { r.publish(); } then { assert catalog[2].tree == 27; } }
scene wrong { given { let r = Refs {}; } when { r.publish(); } then { assert catalog[2].tree == 11; } }
"#,
        &[("correct", "scene_pass"), ("wrong", "scene_fail")],
    );
}

#[test]
fn recursive_lookup_proves_only_with_membership_and_decreasing_fuel() {
    let walk = "struct Commit { parent: int }
        fn walk(cs: Map<int, Commit>, from: int, fuel: int): int
          requires fuel >= 0 decreases fuel {
            if fuel == 0 or not (from in cs) { from } else {
               walk(cs, cs[from].parent, fuel - 1)
            }
          }";
    check_verdicts(walk, &[("walk", "fn_contract_proved")]);
    let local = walk.replace(
        "walk(cs, cs[from].parent, fuel - 1)",
        "let next = cs[from].parent in walk(cs, next, fuel - 1)",
    );
    check_verdicts(&local, &[("walk", "fn_contract_proved")]);
    for solver in ["z3", "cvc5"] {
        for (mutant, diagnostic) in [
            (walk.replace(" or not (from in cs)", ""), "map key"),
            (walk.replace("fuel - 1", "fuel"), "decreas"),
        ] {
            let report = verify(&mutant, solver);
            let rows = report["results"].as_array().unwrap();
            assert_eq!(rows.len(), 1, "{report}");
            let row = &rows[0];
            assert_eq!(row["kind"], "unprovable", "{report}");
            assert!(row.to_string().contains(diagnostic), "{report}");
        }
    }
}

#[test]
fn consecutive_entity_actions_read_the_present_map_entry() {
    let src = r"
entity Cell {
  values: Map<int,int> = Map();
  seen: int = 0;
  action put() = { values' = values[2 := 17]; }
  action observe() = { seen' = values[2]; }
}
system S(cells: Store<Cell>) {
  command open() = { create Cell {} }
  command run() = { choose c: Cell where true { c.put(); c.observe(); } }
}
verify visible [depth: 3] {
  assume { store cells: Cell[0..1]; let s = S { cells: cells }; stutter; }
  assert always (all c: Cell | c.seen != 17);
}
";
    check_verdicts(src, &[("visible", "counterexample")]);
    for solver in ["z3", "cvc5"] {
        let report = verify(
            &src.replace("seen' = values[2]", "seen' = values[3]"),
            solver,
        );
        let row = &report["results"][0];
        assert_eq!(row["kind"], "unprovable", "{row}");
        assert!(row.to_string().contains("map key"), "{row}");
    }
}

#[test]
fn scenes_count_map_keys_by_value() {
    check_verdicts(
        r"
        system Refs { tip: int = 4; command noop() = {} }
        scene one_entry { given { let s = Refs {}; } when { s.noop(); }
          then { assert #Map(tip, 1, tip + 0, 2) == 1; } }
        scene two { given { let s = Refs {}; } when { s.noop(); }
          then { assert #Map(1, 1, 1, 2) == 2; } }
        scene distinct { given { let s = Refs {}; } when { s.noop(); }
          then { assert #Map(tip, 1, tip + 1, 2) == 2; } }
        ",
        &[
            ("one_entry", "scene_pass"),
            ("two", "scene_fail"),
            ("distinct", "scene_pass"),
        ],
    );
}

#[test]
fn counting_a_collection_evaluates_its_values() {
    let functions = r"
        fn missing(): int ensures result == 1 { #Seq(Map(1, 3)[2]) }
        fn present(): int ensures result == 1 { #Seq(Map(1, 3)[1]) }
    ";
    let scenes = r"
        system S { command noop() = {} }
        scene missing_seq { given { let s = S {}; } when { s.noop(); }
          then { assert #Seq(Map(1, 3)[2]) == 1; } }
        scene missing_value { given { let s = S {}; } when { s.noop(); }
          then { assert #Map(true, Map(1, 3)[2]) == 1; } }
    ";
    for solver in ["z3", "cvc5"] {
        for (source, expected) in [
            (
                functions,
                [
                    ("fn_missing", "unprovable"),
                    ("present", "fn_contract_proved"),
                ],
            ),
            (
                scenes,
                [
                    ("missing_seq", "verification_error"),
                    ("missing_value", "verification_error"),
                ],
            ),
        ] {
            let report = verify(source, solver);
            assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
            let rows = report["results"].as_array().unwrap();
            assert_eq!(rows.len(), expected.len());
            for (name, kind) in expected {
                let row = rows.iter().find(|row| row["name"] == name).unwrap();
                assert_eq!(row["kind"], kind, "{row}");
                if name != "present" {
                    assert!(row.to_string().contains("map key"), "{row}");
                }
            }
        }
    }
}

#[test]
fn simulated_branch_table_distinguishes_missing_names_from_stored_zero() {
    use abide::witness::WitnessValue::{Bool, Int};
    let fields = run_refs_once(
        r#"
        system Refs {
          refs: Map<string, int> = Map("main", 0);
          seen: bool = false; absent: bool = true; tip: int = 9; fallback: int = 9;
          command inspect() = {
            seen' = "main" in refs; absent' = "topic" in refs;
            tip' = if "main" in refs { refs["main"] } else { 7 };
            fallback' = if "topic" in refs { refs["topic"] } else { 7 };
          }
        }"#,
    );
    assert_eq!(fields["seen"], Bool(true));
    assert_eq!(fields["absent"], Bool(false));
    assert_eq!(fields["tip"], Int(0));
    assert_eq!(fields["fallback"], Int(7));
}

#[test]
fn only_active_policies_require_map_entries() {
    let source = r"
        entity Policy { refs: Map<int, int> = Map(2, 20); }
        system Planning(s: Store<Policy>) { command add() = { create Policy {} } }
        verify limits [depth: 3] {
          assume { store s: Policy[0..2]; let p = Planning { s: s }; }
          assert always all x: Policy | x.refs[2] == 20;
        }
    ";
    check_verdicts(source, &[("limits", "checked")]);
    check_verdicts(
        &source.replace("Map(2, 20)", "Map(2, 21)"),
        &[("limits", "counterexample")],
    );
    check_verdicts(
        &source.replace("Map(2, 20)", "Map(1, 20)"),
        &[("limits", "unprovable")],
    );
}

#[test]
fn git_root_commit_preserves_the_tree_and_refutes_a_wrong_oid() {
    check_verdicts(
        include_str!("fixtures/git-parents.ab"),
        &[
            ("preserves_tree", "fn_contract_proved"),
            ("wrong_tree", "fn_contract_failed"),
        ],
    );
}

#[test]
fn checkout_scene_sees_the_updated_index_and_refutes_the_old_value() {
    check_verdicts(
        include_str!("fixtures/git-checkout.ab"),
        &[
            ("staged_is_visible", "scene_pass"),
            ("wrong_old_index", "scene_fail"),
        ],
    );
}

#[test]
fn checkout_projected_write_preserves_its_sibling_and_the_other_owner() {
    check_verdicts(
        include_str!("fixtures/git-checkout-frames.ab"),
        &[
            ("correct", "scene_pass"),
            ("changed_sibling", "scene_fail"),
            ("wrong_owner", "scene_fail"),
        ],
    );
}

#[test]
fn sampled_checkout_initializes_the_index_before_staging() {
    let fields = run_refs_once(
        "struct IndexState { staged: int, retained: int }
        fn seed(): IndexState = IndexState { staged: 3, retained: 8 };
        system Refs { index: IndexState = seed();
        command stage() = { index.staged' = index.staged + 2; } }",
    );
    assert_eq!(fields["index.staged"], abide::witness::WitnessValue::Int(5));
    assert_eq!(
        fields["index.retained"],
        abide::witness::WitnessValue::Int(8)
    );
}

#[test]
fn an_unspecified_checkout_status_has_only_declared_variants() {
    check_verdicts(
        include_str!("fixtures/git-checkout-domain.ab"),
        &[("genuine", "scene_pass"), ("impossible", "scene_fail")],
    );
}

#[test]
fn nested_checkout_update_changes_only_one_leaf() {
    check_verdicts(
        include_str!("fixtures/git-deep-update.ab"),
        &[("correct", "scene_pass"), ("wrong", "scene_fail")],
    );
}

#[test]
fn a_record_initializer_cannot_hide_a_nested_precondition() {
    let source = "struct IndexState { staged: int }
        fn forbidden(): IndexState requires false { IndexState { staged: 7 } }
        fn seed(): IndexState = forbidden();
        system Checkout { index: IndexState = seed(); command idle() = {} }
        scene admitted { given { let repo = Checkout {}; } when { repo.idle(); }
            then { assert repo.index.staged == 7; } }";
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver);
        let row = &report["results"][0];
        assert_eq!(row["name"], "admitted", "{report}");
        assert_eq!(row["kind"], "verification_error", "{row}");
        assert_eq!(
            row["reason"], "unsupported record initializer `seed`",
            "{row}"
        );
    }
}

#[test]
fn checkout_witness_names_the_staged_field_before_and_after_the_command() {
    for solver in ["z3", "cvc5"] {
        let report = verify(include_str!("fixtures/git-checkout.ab"), solver);
        let row = &report["results"][0];
        assert_eq!(row["name"], "staged_is_visible", "{report}");
        assert_eq!(row["kind"], "scene_pass", "{row}");
        let behavior = row
            .pointer("/evidence/payload/payload/payload/payload/behavior")
            .unwrap();
        let states = behavior["states"].as_array().unwrap();
        assert_eq!(states.len(), 2);
        for (index, state) in states.iter().enumerate() {
            assert_eq!(
                state["system_fields"]["Checkout"]["index"],
                serde_json::json!({
                    "kind":"record", "value":{"staged":{"kind":"int", "value":index}}
                }),
                "{state}"
            );
        }
        let step = &behavior["transitions"][0]["atomic_steps"][0];
        assert_eq!(step["system"], "Checkout");
        assert_eq!(step["command"], "stage");
    }
}

#[test]
fn detached_checkout_preserves_the_oid_in_its_variant_payload() {
    check_verdicts(
        include_str!("fixtures/git-detached-head.ab"),
        &[("detached", "scene_pass"), ("wrong", "scene_fail")],
    );
}

#[test]
fn git_conditional_publication_executes_only_the_selected_actions_in_order() {
    check_verdicts(
        include_str!("fixtures/git-publication-choice.ab"),
        &[
            ("accepted", "scene_pass"),
            ("rejected", "scene_pass"),
            ("skipped_tail", "scene_fail"),
        ],
    );
}

fn publication_choice(filter: &str, receiver: &str, target: &str) -> String {
    r#"
    entity Repository {
        refs: Map<string,int> = Map();
        action publish() = { refs' = refs["main" := 1]; }
    }
    system References(repos: Store<Repository>) {
        command publish() = { choose r: Repository where FILTER { r.publish(); } }
    }
    program Git(local: Store<Repository>[..1]) {
        let refs = References { repos: local };
        proc commit() { publish = refs.publish(); }
    }
    scene publish_tip {
        given {
            store spare: Repository[1]; store work: Repository[1];
            let app = RECEIVER;
            let selected = one Repository in work;
            let other = one Repository in spare;
        }
        when { CALL; }
        then { assert OBSERVE; }
    }
    "#
    .replace("FILTER", filter)
    .replace(
        "RECEIVER",
        if receiver == "Git" {
            "Git { local: work }"
        } else {
            "References { repos: work }"
        },
    )
    .replace(
        "CALL",
        if receiver == "Git" {
            "app.commit()"
        } else {
            "app.publish()"
        },
    )
    .replace("OBSERVE", target)
}

#[test]
fn git_store_choice_checks_preconditions_on_the_selected_instance() {
    for solver in ["z3", "cvc5"] {
        let report = verify(include_str!("fixtures/git-store-contract.ab"), solver);
        assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
        let rows = report["results"].as_array().unwrap();
        assert_eq!(rows.len(), 2, "{report}");
        let ready = rows.iter().find(|r| r["name"] == "selected_ready").unwrap();
        assert_eq!(ready["kind"], "scene_pass", "{ready}");
        let fault = rows
            .iter()
            .find(|r| r["name"] == "selected_unready")
            .unwrap();
        assert_eq!(fault["kind"], "verification_error", "{fault}");
        assert_eq!(fault["category"], "invalid_input", "{fault}");
        assert!(
            fault["reason"]
                .as_str()
                .unwrap()
                .contains("precondition of 'Repository::publish'"),
            "{fault}"
        );
    }
}

#[test]
fn git_store_choice_cannot_publish_without_a_repository() {
    for receiver in ["References", "Git"] {
        let source = publication_choice("r in repos", receiver, "true")
            .replace("let selected = one Repository in work;", "")
            .replace("let other = one Repository in spare;", "")
            .replace("work: Repository[1]", "work: Repository[0..0]");
        // Neither an active spare nor an entirely empty pool can supply a member.
        for case in [&source, &source.replace("store spare: Repository[1];", "")] {
            check_verdicts(case, &[("publish_tip", "scene_fail")]);
        }
    }
}

#[test]
fn git_store_choice_publishes_only_to_the_wired_repository() {
    for receiver in ["References", "Git"] {
        for (filter, observation, verdict) in [
            (
                "r in repos",
                r#"selected.refs["main"] == 1 and not ("main" in other.refs)"#,
                "scene_pass",
            ),
            ("r in repos", r#""main" in other.refs"#, "scene_fail"),
            ("not (r in repos)", r#""main" in other.refs"#, "scene_pass"),
            ("true", r#""main" in other.refs"#, "scene_pass"),
        ] {
            check_verdicts(
                &publication_choice(filter, receiver, observation),
                &[("publish_tip", verdict)],
            );
        }
    }
}

#[test]
fn git_proc_branch_listing_includes_each_present_key() {
    check_verdicts(
        include_str!("fixtures/git-proc-list.ab"),
        &[("listed", "scene_pass"), ("omitted", "scene_fail")],
    );
}

#[test]
fn git_proc_scene_completes_the_selected_route_and_shows_each_step() {
    for solver in ["z3", "cvc5"] {
        let report = verify(include_str!("fixtures/git-proc-completion.ab"), solver);
        assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
        let rows = report["results"].as_array().unwrap();
        assert_eq!(rows.len(), 4, "{report}");
        for (name, steps) in [
            ("committed", 4),
            ("refused", 2),
            ("unfinished", 0),
            ("refused_cannot_publish", 0),
        ] {
            let row = rows.iter().find(|r| r["name"] == name).unwrap();
            if steps == 0 {
                assert_eq!(row["kind"], "scene_fail", "{row}");
                continue;
            }
            assert_eq!(row["kind"], "scene_pass", "{row}");
            let behavior = row
                .pointer("/evidence/payload/payload/payload/payload/behavior")
                .unwrap();
            assert_eq!(behavior["states"].as_array().unwrap().len(), steps + 1);
            let transitions = behavior["transitions"].as_array().unwrap();
            assert_eq!(transitions.len(), steps);
            for (step, cmd) in transitions.iter().zip([
                "commit",
                "__abide_proc_commit__node__prepare",
                "__abide_proc_commit__node__write",
                "__abide_proc_commit__node__publish",
            ]) {
                assert_eq!(step["atomic_steps"][0]["command"], cmd);
            }
        }
    }
}

#[test]
fn git_proc_scene_checks_node_contract_before_the_desired_outcome() {
    let original = include_str!("fixtures/git-proc-completion.ab");
    for source in [
        original.replace(
            "action write() when",
            "action write() requires tip == 7 when",
        ),
        original.replace(
            "when phase == 1 =",
            "when phase == 1 ensures phase' == 44 =",
        ),
    ] {
        for solver in ["z3", "cvc5"] {
            let report = verify(&source, solver);
            let rows = report["results"].as_array().unwrap();
            let row = |name: &str| rows.iter().find(|r| r["name"] == name).unwrap();
            for name in ["committed", "unfinished"] {
                let result = row(name);
                assert_eq!(result["kind"], "verification_error", "{result}");
                assert_eq!(result["category"], "invalid_input", "{result}");
                assert!(
                    result["reason"]
                        .as_str()
                        .unwrap()
                        .contains("CommitCase::write"),
                    "{result}"
                );
            }
            assert_eq!(row("refused")["kind"], "scene_pass", "{}", row("refused"));
            assert_eq!(row("refused_cannot_publish")["kind"], "scene_fail");
        }
    }
}

#[test]
fn git_proc_scene_diagnoses_ambiguous_completion_before_solving() {
    let original = include_str!("fixtures/git-proc-completion.ab");
    for (source, reason) in [
        (
            original.replace("prepare.Ready -> write -> publish;", ""),
            "single chain",
        ),
        (
            original.replace(
                "git.commit(c, false);",
                "let a = git.commit(c, false); let b = git.commit(c, false); assume a -> b;",
            ),
            "one invocation",
        ),
    ] {
        let report = verify(&source, "z3");
        let row = &report["results"][0];
        assert_eq!(row["kind"], "verification_error", "{report}");
        assert_eq!(row["category"], "unsupported");
        assert!(row["reason"].as_str().unwrap().contains(reason), "{row}");
    }
}

#[test]
fn git_proc_scene_cannot_stop_at_a_blocked_successor() {
    let source = include_str!("fixtures/git-proc-completion.ab")
        .replace(
            "command write(c: CommitCase) =",
            "command write(c: CommitCase) when false =",
        )
        .replace("assert c.phase < 3;", "assert c.phase == 1;");
    check_verdicts(
        &source,
        &[
            ("committed", "scene_fail"),
            ("refused", "scene_pass"),
            ("unfinished", "scene_fail"),
            ("refused_cannot_publish", "scene_fail"),
        ],
    );
}

#[test]
fn a_git_proc_entry_reports_the_missing_ref_and_the_observation_step() {
    for solver in ["z3", "cvc5"] {
        let report = verify(include_str!("fixtures/git-proc-map.ab"), solver);
        assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
        let rows = report["results"].as_array().unwrap();
        for (name, kind) in [
            ("at_entry", "scene_fail"),
            ("entry_read", "scene_pass"),
            ("missing_after_commit", "verification_error"),
            ("published", "scene_pass"),
            ("wrong_tip", "scene_fail"),
        ] {
            let row = rows.iter().find(|row| row["name"] == name).unwrap();
            assert_eq!(row["kind"], kind, "{row}");
            if name == "missing_after_commit" {
                assert_eq!(row["category"], "invalid_input", "{row}");
                let reason = row["reason"].as_str().unwrap();
                assert!(
                    reason.contains(r#"r.refs["missing"]"#)
                        && reason.contains("at state 2")
                        && reason.contains("can be absent"),
                    "{reason}"
                );
            }
        }
    }
}

#[test]
fn skipped_publication_arm_cannot_fault_its_sibling() {
    let source =
        include_str!("fixtures/git-publication-choice.ab").replace("r.write(3);", "r.write(0);");
    for solver in ["z3", "cvc5"] {
        let report = verify(&source, solver);
        assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
        let rows = report["results"].as_array().unwrap();
        let row = |name: &str| rows.iter().find(|r| r["name"] == name).unwrap();
        assert_eq!(row("accepted")["kind"], "scene_pass");
        assert_eq!(row("rejected")["kind"], "scene_unknown");
        assert!(row("rejected")["reason"]
            .as_str()
            .unwrap()
            .contains("operation precondition failed: Ref::write"));
        assert_eq!(row("skipped_tail")["kind"], "scene_fail");
    }
}

#[test]
fn listing_refs_can_write_output_but_cannot_move_the_selected_ref() {
    check_verdicts(
        include_str!("fixtures/git-list-frame.ab"),
        &[
            ("lists", "scene_pass"),
            ("invented_write", "scene_fail"),
            ("real_write", "scene_pass"),
            ("one_change", "scene_pass"),
            ("phantom", "scene_fail"),
            ("inspect_writes", "scene_fail"),
            ("each_writes", "scene_fail"),
        ],
    );
}

#[test]
fn same_type_transfer_reaches_the_new_total_without_deadlocking() {
    let source = include_str!("fixtures/same-type-transfer.ab");
    check_verdicts(
        source,
        &[
            ("sum_never22", "counterexample"),
            ("sum_stays20", "counterexample"),
            ("sum_at_least20", "checked"),
            ("both_distinct", "scene_pass"),
            ("both_aliased", "scene_pass"),
            ("wrong_total", "scene_fail"),
        ],
    );
}

#[test]
fn transfer_balance_counterexample_replays_its_receiver_arguments() {
    for solver in ["z3", "cvc5"] {
        let report = verify(include_str!("fixtures/same-type-transfer.ab"), solver);
        let row = &report["results"][0];
        assert_eq!(row["name"], "sum_never22");
        assert_eq!(row["kind"], "counterexample");
        assert_eq!(
            row["replay"]["checked"], true,
            "{solver}: {}",
            row["replay"]
        );
        assert_eq!(row["replay"]["property_violated"], true);
        assert_eq!(row["replay"]["steps"], 1);
    }
}

#[test]
fn symbolic_deadlock_probe_distinguishes_a_dead_branch_from_its_live_sibling() {
    let source = r"
system Choice {
  marker: int;
  phase: int = 0;
  command stay_live() when phase == 0 = {}
  command stop() when phase == 0 = { phase' = 1; }
}
verify reachable_dead_branch [depth: 2] {
  assume { let choice = Choice {}; no stutter; }
  assert always true;
}
";
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver);
        assert_eq!(report["diagnostics"], serde_json::json!([]));
        let row = &report["results"][0];
        assert_eq!(row["kind"], "deadlock", "{solver}: {row}");
        assert_eq!(row["step"], 1, "{solver}: {row}");
    }
}

#[test]
fn temporal_record_predicates_resolve_calls_in_conditional_helpers() {
    check_verdicts(
        include_str!("fixtures/nested_record_predicate.ab"),
        &[("safe", "checked"), ("stuck", "counterexample")],
    );
}

#[test]
fn record_scheduler_safety_covers_all_six_claims_at_depth_twelve() {
    let source = include_str!("fixtures/scheduler_record_safety.ab");
    check_verdicts(
        source,
        &[("preferred", "fn_contract_proved"), ("safety", "checked")],
    );
    let broken = source.replace(
        "owner1 := if candidate(s,core) == 0 { core }",
        "owner1 := if candidate(s,core) == 0 { core + 1 }",
    );
    assert_ne!(broken, source);
    check_verdicts(
        &broken,
        &[
            ("preferred", "fn_contract_proved"),
            ("safety", "counterexample"),
        ],
    );
}

#[test]
fn persistent_entity_responses_remember_the_receiver_after_the_trigger_clears() {
    let source = r"
enum Phase = Idle | Started;
enum Light = Off | On;
entity Job {
  phase:Phase = @Idle; lamp:Light = @Off;
  action start() = { phase' = @Started; lamp' = @On; }
  action finish() when phase == @Started = { phase' = @Idle; lamp' = @Off; }
}
system Jobs(js:Store<Job>) {
 command start() = {choose j:Job where true { j.start(); }}
 command finish() = {choose j:Job where true { j.finish(); }}
}
verify persistent [depth:2] {
 assume {store js:Job[2]; let sys=Jobs{js:js};}
 assert always all j:Job | j.phase == @Started implies always (j.lamp == @On);
}";
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver);
        let row = &report["results"][0];
        assert_eq!(row["kind"], "counterexample", "{report}");
        assert_eq!(row["replay"]["property_violated"], true, "{row}");
        assert_eq!(row["replay"]["steps"], 2, "{row}");
    }
    check_verdicts(
        &source.replace("depth:2", "depth:1"),
        &[("persistent", "checked")],
    );
    check_verdicts(
        &source.replace("phase' = @Idle; lamp' = @Off;", "phase' = @Idle;"),
        &[("persistent", "checked")],
    );
    check_verdicts(
        &source.replace("phase' = @Started; lamp' = @On;", "phase' = @Started;"),
        &[("persistent", "counterexample")],
    );
}

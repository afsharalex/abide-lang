use serde_json::Value;
use std::process::Command;

fn verify(library: &str, main: &str, solver: &str) -> (Value, bool) {
    verify_with_options(library, main, solver, &[])
}

fn verify_with_options(library: &str, main: &str, solver: &str, options: &[&str]) -> (Value, bool) {
    verify_in_module("module Application;", library, main, solver, options)
}

fn verify_in_module(
    module: &str,
    library: &str,
    main: &str,
    solver: &str,
    options: &[&str],
) -> (Value, bool) {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(
        dir.path().join("library.ab"),
        format!(
            r"module Library;
{library}"
        ),
    )
    .unwrap();
    let path = dir.path().join("main.ab");
    std::fs::write(
        &path,
        format!(
            r#"{module}
include "library.ab";
{main}"#
        ),
    )
    .unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("verify")
        .arg(&path)
        .args(options)
        .args(["--solver", solver, "--timeout", "5", "--report", "json"])
        .arg(dir.path())
        .output()
        .unwrap();
    let report = std::fs::read_to_string(dir.path().join("main.report.json"))
        .unwrap_or_else(|_| panic!("{output:?}"));
    (
        serde_json::from_str(&report).unwrap(),
        output.status.success(),
    )
}

fn assert_result(report: &Value, name: &str, expected: &str) {
    assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
    let result = report["results"]
        .as_array()
        .unwrap()
        .iter()
        .find(|r| r["name"] == name)
        .unwrap_or_else(|| panic!("{report}"));
    assert_eq!(result["kind"], expected, "{report}");
}

#[test]
fn namespace_alias_cannot_replace_a_local_definition() {
    for solver in ["z3", "cvc5"] {
        let (report, ok) = verify(
            "fn answer(): int = 1;",
            "use Library::answer as pick; fn pick(): int = 2;
             fn check_scope(): int ensures result == 1 { pick() }",
            solver,
        );
        assert!(
            !ok && report["results"] == serde_json::json!([]),
            "{report}"
        );
        assert!(
            report["diagnostics"].to_string().contains("pick"),
            "{report}"
        );
    }
}

#[test]
fn namespace_calls_keep_defining_scope_and_qualified_types() {
    for solver in ["z3", "cvc5"] {
        for (import, ns) in [
            ("use Library::* as L;", "L"),
            ("use Library::*;", "Library"),
        ] {
            for (expected, kind) in [(1, "fn_contract_proved"), (2, "fn_contract_failed")] {
                let local = if ns == "L" {
                    "fn answer(): int = 2; enum Flag = Off;"
                } else {
                    ""
                };
                let (report, ok) = verify(
                    "enum Flag = On | Off; fn helper(): int = 1; fn answer(): int { helper() }",
                    &format!(
                        "{import} {local}
                    fn check_scope(x: {ns}::Flag): int ensures result == {expected} {{
                      if x == @{ns}::Flag::On {{ {ns}::answer() }} else {{ 1 }}
                    }}"
                    ),
                    solver,
                );
                assert_result(&report, "check_scope", kind);
                assert_eq!(ok, expected == 1, "{report}");
            }
        }
    }
}

#[test]
fn namespace_program_uses_the_imported_component() {
    for solver in ["z3", "cvc5"] {
        for (value, verdict) in [(1, "scene_pass"), (2, "scene_fail")] {
            let (report, _) = verify(
                "entity Cell { value: int = 0; action put() = { value' = 1; } }
                 system Counter(cells: Store<Cell>) { command put() = { choose c: Cell where true { c.put(); } } }",
                &format!("use Library::* as L;
                    program App(cells: Store<L::Cell>[..1]) {{
                      let counter = L::Counter {{ cells: cells }};
                      proc publish() {{ write = counter.put(); }}
                    }}
                    scene observed {{
                      given {{ store cells: L::Cell[1]; let app = App {{ cells: cells }}; let c = one L::Cell in cells; }}
                      when {{ app.publish(); }} then {{ assert c.value == {value}; }}
                    }}"),
                solver,
            );
            assert_result(&report, "observed", verdict);
        }
    }
}

#[test]
fn alias_target_requires_kind_when_a_lemma_has_the_same_name() {
    for solver in ["z3", "cvc5"] {
        let (report, ok) = verify_with_options(
            "fn answer(): int ensures result == 1 { 1 }",
            "use Library::answer as renamed; lemma renamed { true; }",
            solver,
            &["--target", "renamed"],
        );
        assert!(
            !ok && report["results"][0]["kind"] == "unprovable",
            "{report}"
        );
        assert!(
            report["results"][0]["hint"]
                .as_str()
                .unwrap()
                .contains("ambiguous"),
            "{report}"
        );
    }
}

#[test]
fn alias_target_selects_the_canonical_function_only() {
    for solver in ["z3", "cvc5"] {
        for target in [
            "fn:renamed",
            "renamed",
            "Library::answer",
            "fn:Library::answer",
        ] {
            let (report, ok) = verify_with_options(
                "fn answer(): int ensures result == 1 { 1 }",
                "use Library::answer as renamed; fn unrelated(): int ensures result == 0 { 1 }",
                solver,
                &["--target", target],
            );
            assert_result(&report, "Library::answer", "fn_contract_proved");
            assert!(
                ok && report["results"].as_array().unwrap().len() == 1,
                "{report}"
            );
        }
    }
}

#[test]
fn alias_target_keeps_dependencies_and_rejects_disabled_targets() {
    for solver in ["z3", "cvc5"] {
        let library = "fn helper(n: int): int ensures result == n { n + 1 }
                       fn answer(n: int): int ensures result == n { helper(n) }";
        for target in ["L::answer", "fn:L::answer", "Library::answer"] {
            let (report, ok) = verify_with_options(
                library,
                "use Library::* as L;",
                solver,
                &["--target", target],
            );
            assert_result(&report, "Library::helper", "fn_contract_failed");
            assert!(!ok, "{report}");
        }
        for (target, hint) in [
            ("fn:L::answer", "disabled"),
            ("fn:answer", "unknown"),
            ("lemma:L::answer", "unknown"),
        ] {
            let (report, ok) = verify_with_options(
                library,
                "use Library::* as L;",
                solver,
                &["--target", target, "--no-fn-verify"],
            );
            assert!(
                !ok && report["results"][0]["kind"] == "unprovable",
                "{report}"
            );
            assert!(
                report["results"][0]["hint"]
                    .as_str()
                    .unwrap()
                    .contains(hint),
                "{report}"
            );
        }
    }
}

#[test]
fn alias_target_observes_the_imported_proposition() {
    for solver in ["z3", "cvc5"] {
        let (report, ok) = verify_with_options(
            "system Counter { value: int = 0; command up() = { value' = 1; } }
             prop zero for Counter = always value == 0;",
            "use Library::* as L; system Counter { value: int = 0; command idle() = { value' = 0; } }",
            solver, &["--target", "prop:L::zero", "--bounded-only"]);
        assert_result(&report, "prop_Library::zero", "counterexample");
        assert!(!ok, "{report}");
    }
}

#[test]
fn namespace_external_uses_the_original_declaration() {
    let application = "use Library::* as L;
entity Cell { value: int = 0; action set(x: int) = { value' = x; } }
system Runner(cells: Store<Cell>) { dep L::Gateway; command pick() = { let result = L::Gateway::pick(); choose c: Cell where true { c.set(result); } } }
scene identity { given { store cells: Cell[1]; let runner = Runner { cells: cells }; let c = one Cell in cells; } when { runner.pick(); } then { assert c.value == 1; assert saw L::Gateway::pick(); } }";
    for solver in ["z3", "cvc5"] {
        for (source, ok_case) in [
            (application.to_owned(), true),
            (application.replace("== 1", "== 3"), false),
        ] {
            let (report, ok) = verify(
                "interface Provider { command pick() -> int; }
extern Gateway implements Provider { command pick() -> int; may pick { return 1; return 2; } }",
                &source,
                solver,
            );
            assert_result(
                &report,
                "identity",
                if ok_case { "scene_pass" } else { "scene_fail" },
            );
            assert_eq!(ok, ok_case, "{report}");
        }
    }
}

#[test]
fn namespace_let_uses_the_original_declaration() {
    let application = "use Library::* as L;
system Runner { value: int = 0; command pick() = { let x = L::answer(); value' = x; } }
scene identity { given { let r = Runner {}; } when { r.pick(); } then { assert r.value == 1; } }";
    for solver in ["z3", "cvc5"] {
        for (source, ok_case) in [
            (application.to_owned(), true),
            (application.replace("== 1", "== 2"), false),
        ] {
            let (report, ok) = verify("fn answer(): int = 1;", &source, solver);
            assert_result(
                &report,
                "identity",
                if ok_case { "scene_pass" } else { "scene_fail" },
            );
            assert_eq!(ok, ok_case, "{report}");
        }
    }
}

#[test]
fn namespace_fairness_and_returns_share_the_operation() {
    let application = "use Library::* as L;
verify done [depth: 6] { assume { let r = L::Runner {}; stutter; fair* L::Runner::pick; } assert returns L::Runner::pick; }";
    for solver in ["z3", "cvc5"] {
        for (source, ok_case) in [
            (application.to_owned(), true),
            (application.replace("fair* L::Runner::pick;", ""), false),
        ] {
            let (report, ok) = verify(
                "system Runner { value: int = 0; command pick() { value' = 1; } }",
                &source,
                solver,
            );
            assert_result(
                &report,
                "done",
                if ok_case {
                    "checked"
                } else {
                    "liveness_violation"
                },
            );
            assert_eq!(ok, ok_case, "{report}");
        }
    }
}

#[test]
fn namespace_constructors_preserve_payloads() {
    let application = "use Library::* as L;
fn get(): int ensures result == 1 { let p = L::Pair { x: 1 } in p.x }
fn get2(): int ensures result == 1 { let v = @L::Token::Value { payload: 1 } in match v { Value { payload: n } => n Other => 2 } }";
    for solver in ["z3", "cvc5"] {
        for (source, ok_case) in [
            (application.to_owned(), true),
            (application.replace("payload: 1", "payload: 3"), false),
        ] {
            let (report, ok) = verify(
                "struct Pair { x: int }
enum Token = Value { payload: int } | Other;",
                &source,
                solver,
            );
            assert_result(
                &report,
                "get2",
                if ok_case {
                    "fn_contract_proved"
                } else {
                    "fn_contract_failed"
                },
            );
            assert_result(&report, "get", "fn_contract_proved");
            assert_eq!(ok, ok_case, "{report}");
        }
    }
}

#[test]
fn namespace_proc_rejects_a_same_named_foreign_receiver() {
    let library = "entity Cell { value: int = 0; action put() = { value' = 1; } }
        system Counter(cells: Store<Cell>) { command put() = { choose c: Cell where true { c.put(); } } }
        proc publish(counter: Counter) { write = counter.put(); }";
    for solver in ["z3", "cvc5"] {
        let (report, ok) = verify(library,
            "use Library::{Cell, publish};
             system Counter(cells: Store<Cell>) { command put() = {} }
             program App(cells: Store<Cell>[..1]) { let counter = Counter { cells: cells }; use publish(counter); }
             scene observed { given { store cells: Cell[1]; let app = App { cells: cells }; let c = one Cell in cells; }
             when { app.publish(); } then { assert c.value == 0; } }", solver);
        assert!(
            !ok && report["results"] == serde_json::json!([]),
            "{report}"
        );
        assert!(
            report["diagnostics"]
                .to_string()
                .contains("Library::Counter"),
            "{report}"
        );
        for (value, kind) in [(1, "scene_pass"), (0, "scene_fail")] {
            let (report, _) = verify(library, &format!("use Library::* as L;
                program App(cells: Store<L::Cell>[..1]) {{ let counter = L::Counter {{ cells: cells }}; use L::publish(counter); }}
                scene observed {{ given {{ store cells: L::Cell[1]; let app = App {{ cells: cells }}; let c = one L::Cell in cells; }}
                when {{ app.publish(); }} then {{ assert c.value == {value}; }} }}"), solver);
            assert_result(&report, "observed", kind);
        }
    }
}

#[test]
fn namespace_proc_arguments_use_the_defining_helper() {
    for solver in ["z3", "cvc5"] {
        for (value, kind) in [(2, "scene_fail"), (1, "scene_pass")] {
            let (report, _) = verify(
                "fn amount(): int = 1;
                 entity Cell { value: int = 0; action put(n: int) = { value' = n; } }
                 system Counter(cells: Store<Cell>) { command put(n: int) = { choose c: Cell where true { c.put(n); } } }
                 proc publish(counter: Counter) { write = counter.put(amount()); }",
                &format!("use Library::{{Cell, Counter, publish}};
                  fn amount(): int = 2;
                  program App(cells: Store<Cell>[..1]) {{ let counter = Counter {{ cells: cells }}; use publish(counter); }}
                  scene observed {{ given {{ store cells: Cell[1]; let app = App {{ cells: cells }}; let c = one Cell in cells; }}
                  when {{ app.publish(); }} then {{ assert c.value == {value}; }} }}"), solver);
            assert_result(&report, "observed", kind);
        }
    }
}

#[test]
fn namespace_prefix_is_exclusive_and_does_not_open_the_module() {
    for conflict in [
        "enum L = Local;",
        "use Library::* as L;",
        "use Library::answer as L;",
    ] {
        let (report, ok) = verify(
            "fn answer(): int = 1;",
            &format!("use Library::* as L; {conflict} fn read(): int ensures result == 1 {{ L::answer() }}"),
            "z3",
        );
        assert!(
            !ok && report["results"] == serde_json::json!([]),
            "{report}"
        );
        assert!(
            report["diagnostics"].to_string().contains("ambiguous"),
            "{report}"
        );
    }
    let (report, ok) = verify(
        "fn answer(): int = 1;",
        "use Library::* as L; fn read(): int ensures result == 1 { answer() }",
        "z3",
    );
    assert!(
        !ok && report["results"][0]["kind"] == "unprovable",
        "{report}"
    );
    assert!(
        report["results"][0]["hint"]
            .as_str()
            .unwrap()
            .contains("unbound variable"),
        "{report}"
    );
}

#[test]
fn namespace_unnamed_entry_keeps_its_own_scope() {
    for solver in ["z3", "cvc5"] {
        let library = "fn answer(): int = 1;";
        let (report, ok) = verify_in_module(
            "",
            library,
            "use Library::* as L; fn read(): int ensures result == 1 { answer() }",
            solver,
            &[],
        );
        assert!(
            !ok && report["results"][0]["kind"] == "unprovable",
            "{report}"
        );
        assert!(
            report["results"][0]["hint"]
                .as_str()
                .unwrap()
                .contains("unbound variable"),
            "{report}"
        );
        for expression in ["L::answer()", "chosen()"] {
            let (report, ok) = verify_in_module(
                "",
                library,
                &format!(
                    "use Library::* as L; use Library::answer as chosen;
                  fn read(): int ensures result == 1 {{ {expression} }}"
                ),
                solver,
                &[],
            );
            assert_result(&report, "read", "fn_contract_proved");
            assert!(ok);
        }
    }
}

#[test]
fn relation_sources_only_see_preceding_binders() {
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("model.ab");
    let model = "const x = false; const pairs = Rel((x,y) | x: int in Set(1), y: int in Set(x) where true);";
    let emit = |text: &str| {
        std::fs::write(&file, text).unwrap();
        Command::new(env!("CARGO_BIN_EXE_abide"))
            .arg("emit-ir")
            .arg(&file)
            .output()
            .unwrap()
    };
    let out = emit(model);
    assert!(out.status.success(), "{out:?}");
    let ir: Value = serde_json::from_slice(&out.stdout).unwrap();
    let pairs = ir["constants"]
        .as_array()
        .unwrap()
        .iter()
        .find(|v| v["name"] == "::pairs")
        .unwrap();
    let x = &pairs["value"]["bindings"][1]["source"]["elements"][0];
    assert_eq!(x["name"], "x", "{x}");
    assert_eq!(x["type"]["tag"], "Int");
    let dup = emit(&model.replace('y', "x"));
    assert!(!dup.status.success());
    assert!(
        String::from_utf8_lossy(&dup.stderr).contains("duplicate relation binder"),
        "{dup:?}"
    );
}

#[test]
fn quantified_source_keeps_outer_name_when_binder_is_renamed() {
    for solver in ["z3", "cvc5"] {
        for name in ["member", "x"] {
            for (expected, kind) in [(1, "proved"), (2, "counterexample")] {
                let input = format!("lemma singleton {{ let x = 1 in all {name}: int in Seq(x) | {name} == {expected}; }}");
                let (report, ok) = verify("", &input, solver);
                assert_result(&report, "singleton", kind);
                assert_eq!(ok, expected == 1);
            }
        }
    }
}

#[test]
fn store_source_survives_quantifier_and_aggregate_shadowing() {
    let model = r"
entity Item { value: int = 0; action keep() = { value' = value; } }
system Items(left: Store<Item>, right: Store<Item>) {
    command keep() = { choose i: Item where true { i.keep(); } }
}
verify isolated [depth: 1] {
    assume { store left: Item[2]; store right: Item[1];
             let sys = Items { left: left, right: right }; stutter; }
    assert always (CLAIM);
}";
    for solver in ["z3", "cvc5"] {
        for (claim, valid) in [
            ("one right: Item in right | right.value == 0", true),
            ("exists right: Item in right | right.value == 1", false),
            ("one left: Item in left | true", false),
            ("(sum right: Item in right | right.value + 1) == 1", true),
            (
                "(count right: Item in right | right.value == 0) == 2",
                false,
            ),
        ] {
            let (report, ok) = verify_with_options(
                "",
                &model.replace("CLAIM", claim),
                solver,
                &["--bounded-only"],
            );
            assert_result(
                &report,
                "isolated",
                if valid { "checked" } else { "counterexample" },
            );
            assert_eq!(ok, valid);
        }
    }
}

#[test]
fn computed_constants_keep_exact_declaring_scope() {
    let library = r"
const limit = increment(base);
const base = 4;
fn increment(n: int): int requires n > 0 ensures result > 0 { n + 1 }";
    for solver in ["z3", "cvc5"] {
        for (claim, kind) in [(5, "fn_contract_proved"), (6, "fn_contract_failed")] {
            let main = format!(
                r"use Library::limit;
fn increment(n: int): int = n + 2;
fn check_scope(base: int): int ensures result == {claim} {{ limit }}"
            );
            let (report, ok) =
                verify_with_options(library, &main, solver, &["--target", "fn:check_scope"]);
            assert_result(&report, "check_scope", kind);
            assert_result(&report, "Library::limit", "fn_contract_proved");
            assert_eq!(ok, claim == 5, "{report}");
        }
    }
}

#[test]
fn computed_constants_are_checked_even_unused_but_only_when_selected() {
    for solver in ["z3", "cvc5"] {
        let source = "const bad = 1 / 0; lemma independent { 1 == 1; }";
        let (whole, ok) = verify("", source, solver);
        assert!(!ok, "undefined constant silently accepted: {whole}");
        assert_result(&whole, "fn_Application::bad", "unprovable");
        assert!(whole["results"].to_string().contains("zero"), "{whole}");
        let (focused, ok) =
            verify_with_options("", source, solver, &["--target", "lemma:independent"]);
        assert!(ok, "{focused}");
        assert_result(&focused, "independent", "proved");
        assert_eq!(focused["results"].as_array().unwrap().len(), 1);
    }
}

#[test]
fn computed_constants_check_transitive_calls_and_block_dependents() {
    let main = r"
fn positive(n: int): int requires n > 0 { n + 1 }
const bad = positive(0);
const indirect = bad + 1;
fn check_scope(): int ensures result == 2 { indirect }";
    for solver in ["z3", "cvc5"] {
        let (report, ok) = verify_with_options("", main, solver, &["--target", "fn:check_scope"]);
        assert!(!ok, "{report}");
        for name in [
            "fn_Application::bad",
            "fn_Application::indirect",
            "fn_check_scope",
        ] {
            assert_result(&report, name, "unprovable");
        }
        assert!(
            report["results"].to_string().contains("precondition"),
            "{report}"
        );
    }
}

#[test]
fn computed_constants_feed_state_checks_and_scenes() {
    let source = r"
const limit = 4 + 1;
system Counter {
  n: int = 0;
  command set() = { n' = limit; }
}
verify bound [depth: 1] { assume { let c = Counter {}; stutter; } assert always c.n <= 5; }
scene exact { given { let c = Counter {}; } when { c.set(); } then { assert c.n == 5; } }";
    for solver in ["z3", "cvc5"] {
        for (n, kind) in [(5, "scene_pass"), (6, "scene_fail")] {
            let (report, ok) = verify("", &source.replace("n == 5", &format!("n == {n}")), solver);
            assert_result(&report, "bound", "checked");
            assert_result(&report, "exact", kind);
            assert_eq!(ok, n == 5, "{report}");
        }
    }
}

#[test]
fn computed_constants_refuse_cycles_choice_and_skipped_verification() {
    for (source, expected) in [
        (
            "const a = read_b(); const b = a + 1; fn read_b(): int { b }",
            "cyclic constant",
        ),
        ("const a = a + 1;", "cyclic constant"),
        ("const a = choose i: int where i == 3;", "choose"),
        (
            "fn get(n: int): int { choose i: int where i == n } const a = get(3);",
            "choose",
        ),
    ] {
        let (report, ok) = verify("", &format!("{source} lemma independent {{ true; }}"), "z3");
        assert!(!ok, "{report}");
        assert_result(&report, "fn_Application::a", "unprovable");
        assert!(report["results"].to_string().contains(expected), "{report}");
    }
    let (report, ok) = verify_with_options(
        "",
        "const a = 4 + 1; lemma check_limit { a == 5; }",
        "z3",
        &["--no-fn-verify"],
    );
    assert!(!ok, "{report}");
    assert_result(&report, "check_limit", "unprovable");
}

#[test]
fn computed_constants_check_partial_reads_and_exact_reals() {
    for solver in ["z3", "cvc5"] {
        let valid = "const ratio = 1.0 / 3.0; const value = Map(1, 9)[1]; lemma exact { ratio * 3.0 == 1.0 and value == 9; }";
        let (report, ok) = verify("", valid, solver);
        assert!(ok, "{report}");
        assert_result(&report, "exact", "proved");
        for (expr, reason) in [("Map(1, 9)[2]", "map key presence"), ("1 % 0", "zero")] {
            let (report, ok) = verify("", &format!("const invalid = {expr};"), solver);
            assert!(!ok, "{report}");
            assert_result(&report, "fn_Application::invalid", "unprovable");
            assert!(report["results"].to_string().contains(reason), "{report}");
        }
    }
}

#[test]
fn computed_constants_focus_on_scene_inputs_without_unrelated_faults() {
    let source = r"
const bad = 1 / 0;
const safe = 4 + 1;
const wanted = 2 + 3;
system Counter { serial: int = 1; command tick() = { serial' = safe; } }
scene valid { given { let c = Counter {}; } when { c.tick(); } then { assert c.serial == wanted; } }";
    for solver in ["z3", "cvc5"] {
        let (report, ok) = verify_with_options("", source, solver, &["--target", "scene:valid"]);
        assert!(ok, "{report}");
        for name in ["Application::safe", "Application::wanted"] {
            assert_result(&report, name, "fn_contract_proved");
        }
        assert_result(&report, "valid", "scene_pass");
        assert_eq!(report["results"].as_array().unwrap().len(), 3);
    }
}

#[test]
fn imported_predicate_keeps_private_helper_scope() {
    for solver in ["z3", "cvc5"] {
        for (claim, expected) in [
            ("not result", "fn_contract_proved"),
            ("result", "fn_contract_failed"),
        ] {
            let (report, success) = verify(
                r"fn limit(unused: int): int = 1;
pred allowed(value: int) = value <= limit(0);",
                &format!(
                    r"use Library::allowed;
fn limit(unused: int): int = 2;
fn check_scope(): bool ensures {claim} {{ allowed(2) }}"
                ),
                solver,
            );
            assert_result(&report, "check_scope", expected);
            assert_eq!(success, expected == "fn_contract_proved", "{report}");
        }
    }
}

#[test]
fn imported_entity_action_keeps_private_helper_scope() {
    for solver in ["z3", "cvc5"] {
        for (bound, expected) in [(1, "checked"), (0, "counterexample")] {
            let (report, success) = verify(
                r"fn limit(unused: int): int = 1;
entity Cell { value: int = 0; action set() = { value' = limit(0); } }",
                &format!(
                    r"use Library::Cell;
fn limit(unused: int): int = 2;
system Runner(cells: Store<Cell>) {{ command set() = {{ choose c: Cell where true {{ c.set(); }} }} }}
verify module_scope [depth: 1] {{ assume {{ store cells: Cell[1]; let runner = Runner {{ cells: cells }}; stutter; }} assert always all c: Cell in cells | c.value <= {bound}; }}"
                ),
                solver,
            );
            assert_result(&report, "module_scope", expected);
            assert_eq!(success, expected == "checked", "{report}");
        }
    }
}

#[test]
fn imported_system_query_keeps_private_helper_scope() {
    for solver in ["z3", "cvc5"] {
        for (bound, expected) in [(1, "checked"), (0, "counterexample")] {
            let (report, success) = verify(
                r"fn limit(unused: int): int = 1;
entity Cell { value: int = 0; action set() = { value' = 1; } }
system Runner(cells: Store<Cell>) { query allowed(unused: int) = limit(0) == 1; command set() when allowed(0) = { choose c: Cell where true { c.set(); } } }",
                &format!(
                    r"use Library::Cell;
use Library::Runner;
fn limit(unused: int): int = 2;
verify module_scope [depth: 1] {{ assume {{ store cells: Cell[1]; let runner = Runner {{ cells: cells }}; stutter; }} assert always all c: Cell in cells | c.value <= {bound}; }}"
                ),
                solver,
            );
            assert_result(&report, "module_scope", expected);
            assert_eq!(success, expected == "checked", "{report}");
        }
    }
}

#[test]
fn imported_nominal_types_keep_their_module_identity() {
    for solver in ["z3", "cvc5"] {
        for (definition, foreign_value, local_value) in [
            (
                "struct Token { value: int }",
                "Foreign { value: 1 }",
                "Token { value: 1 }",
            ),
            ("type Token(int);", "Foreign(1)", "Token(1)"),
            ("enum Token = Good | Bad;", "@Foreign::Good", "@Token::Good"),
        ] {
            for (value, valid) in [(foreign_value, true), (local_value, false)] {
                let (report, success) = verify(
                    definition,
                    &format!(
                        r"use Library::Token as Foreign;
{definition}
fn accept(value: Foreign): bool = true;
fn check_identity(): bool ensures result {{ accept({value}) }}"
                    ),
                    solver,
                );
                if valid {
                    assert_result(&report, "check_identity", "fn_contract_proved");
                    assert!(success, "{report}");
                } else {
                    assert!(!success, "distinct nominal types were accepted: {report}");
                    assert!(
                        report["diagnostics"].to_string().contains("type mismatch"),
                        "{report}"
                    );
                    assert!(report["results"].as_array().unwrap().is_empty(), "{report}");
                }
            }
        }
    }
}

#[test]
fn imported_entity_types_keep_their_module_identity() {
    // Entity parameters are admitted by the language, but general function
    // contract proofs over entity parameters are a separate unsupported route.
    // This test checks type admission/rejection, never treats admission as proof.
    for (parameter, valid) in [("Foreign", true), ("Token", false)] {
        let (report, success) = verify(
            "entity Token { value: int = 0; }",
            &format!(
                r"use Library::Token as Foreign;
entity Token {{ value: int = 0; }}
fn accept(value: Foreign): bool = true;
fn check_identity(value: {parameter}): bool {{ accept(value) }}"
            ),
            "z3",
        );
        assert_eq!(success, valid, "{report}");
        assert!(report["results"].as_array().unwrap().is_empty(), "{report}");
        if valid {
            assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
        } else {
            assert!(
                report["diagnostics"].to_string().contains("type mismatch"),
                "{report}"
            );
        }
    }
}

#[test]
fn imported_system_alias_selects_the_defining_system() {
    for solver in ["z3", "cvc5"] {
        for (system, expected_value) in [("Foreign", 1), ("Counter", 2)] {
            for value in [1, 2] {
                let (report, success) = verify(
                    r"entity Cell { value: int = 0; action set(value: int) = { value' = value; } }
system Counter(cells: Store<Cell>) { command set() = { choose c: Cell where true { c.set(1); } } }",
                    &format!(
                        r"use Library::Cell;
use Library::Counter as Foreign;
system Counter(cells: Store<Cell>) {{ command set() = {{ choose c: Cell where true {{ c.set(2); }} }} }}
scene identity {{ given {{ store cells: Cell[1]; let counter = {system} {{ cells: cells }}; let c = one Cell in cells; }} when {{ counter.set(); }} then {{ assert c.value == {value}; }} }}"
                    ),
                    solver,
                );
                assert_result(
                    &report,
                    "identity",
                    if value == expected_value {
                        "scene_pass"
                    } else {
                        "scene_fail"
                    },
                );
                assert_eq!(success, value == expected_value, "{report}");
            }
        }
    }
}

#[test]
fn imported_property_keeps_its_private_helper_scope() {
    for solver in ["z3", "cvc5"] {
        for (claim, expected) in [
            ("result", "fn_contract_proved"),
            ("not result", "fn_contract_failed"),
        ] {
            let (report, _) = verify(
                r"fn limit(x: int): int = 1;
prop correct = limit(0) == 1;",
                &format!(
                    r"use Library::correct;
fn limit(x: int): int = 2;
fn check_scope(): bool ensures {claim} {{ correct }}"
                ),
                solver,
            );
            assert_result(&report, "check_scope", expected);
        }
    }
}

#[test]
fn imported_external_and_interface_keep_identity_and_all_outcomes() {
    for solver in ["z3", "cvc5"] {
        for value in [1, 2, 3] {
            let (report, success) = verify(
                r"interface Provider { command pick() -> int; }
extern Gateway implements Provider { command pick() -> int; may pick { return 1; return 2; } }",
                &format!(
                    r"use Library::Provider as ForeignProvider;
use Library::Gateway as Foreign;
interface Provider {{ command pick() -> bool; }}
extern Gateway {{ command pick() -> int; may pick {{ return 3; }} }}
entity Cell {{ value: int = 0; action set(x: int) = {{ value' = x; }} }}
system Runner(cells: Store<Cell>) {{ dep Foreign; command pick() = {{ let result = Foreign::pick(); choose c: Cell where true {{ c.set(result); }} }} }}
scene identity {{ given {{ store cells: Cell[1]; let runner = Runner {{ cells: cells }}; let c = one Cell in cells; }} when {{ runner.pick(); }} then {{ assert c.value == {value}; assert saw Foreign::pick(); }} }}"
                ),
                solver,
            );
            assert_result(
                &report,
                "identity",
                if value < 3 {
                    "scene_pass"
                } else {
                    "scene_fail"
                },
            );
            assert_eq!(success, value < 3, "{report}");
        }
    }
}

#[test]
fn imported_generic_payloads_keep_identity_and_field_sorts() {
    for solver in ["z3", "cvc5"] {
        for (parameter, valid) in [("Foreign<int>", true), ("Token<int>", false)] {
            let (report, success) = verify(
                "enum Token<T> = Value { payload: T };",
                &format!(
                    r"use Library::Token as Foreign;
enum Token<T> = Value {{ payload: T }};
fn take(value: Foreign<int>): int = match value {{ Value {{ payload: n }} => n }};
fn check_identity(value: {parameter}): int ensures result == 1 {{ take(value) }}"
                ),
                solver,
            );
            if valid {
                // The payload is arbitrary, so claiming it is always one must fail.
                assert_result(&report, "check_identity", "fn_contract_failed");
                assert!(!success, "{report}");
            } else {
                assert!(!success, "{report}");
                assert!(
                    report["diagnostics"].to_string().contains("type mismatch"),
                    "{report}"
                );
                assert!(report["results"].as_array().unwrap().is_empty(), "{report}");
            }
        }
    }
}

#[test]
fn enum_comparison_cannot_coerce_a_different_module_identity() {
    for solver in ["z3", "cvc5"] {
        let (report, success) = verify(
            "enum Token = Good | Bad;",
            r"use Library::Token as Foreign;
enum Token = Good | Bad;
fn invalid_compare(): bool ensures result { @Foreign::Good == @Token::Good }",
            solver,
        );
        assert!(!success, "{report}");
        assert!(
            report["diagnostics"].to_string().contains("type mismatch"),
            "{report}"
        );
        assert!(report["results"].as_array().unwrap().is_empty(), "{report}");
    }
}

#[test]
fn generic_aliases_of_the_same_type_are_interchangeable() {
    for solver in ["z3", "cvc5"] {
        for (claim, expected) in [
            ("result", "fn_contract_proved"),
            ("not result", "fn_contract_failed"),
        ] {
            let (report, _) = verify(
                "enum Token<T> = Value { payload: T };",
                &format!(
                    r"use Library::Token as First;
use Library::Token as Second;
fn take(value: First<int>): bool = true;
fn check_identity(value: Second<int>): bool ensures {claim} {{ take(value) }}"
                ),
                solver,
            );
            assert_result(&report, "check_identity", expected);
        }
    }
}

#[test]
fn aliases_of_one_payload_enum_do_not_make_its_constructor_ambiguous() {
    for solver in ["z3", "cvc5"] {
        for expected in [1, 2] {
            let (report, success) = verify(
                "enum Token = Value { payload: int };",
                &format!(
                    r"use Library::Token as First;
use Library::Token as Second;
fn check_alias(): int ensures result == {expected} {{ let value = @Value {{ payload: 1 }} in match value {{ Value {{ payload: n }} => n }} }}"
                ),
                solver,
            );
            assert_result(
                &report,
                "check_alias",
                if expected == 1 {
                    "fn_contract_proved"
                } else {
                    "fn_contract_failed"
                },
            );
            assert_eq!(success, expected == 1, "{report}");
        }
    }
}

#[test]
fn imported_fsm_preserves_legal_transitions_and_counterexamples() {
    for solver in ["z3", "cvc5"] {
        let library = r"enum State = Open | Done;
entity Cell { status: State = @Open; fsm status { @Open -> @Done;
 @Done ->; } action finish() = { status' = @Done; } }
system Machine { status: State = @Open; fsm status { @Open -> @Done;
 @Done ->; } command finish() = { status' = @Done; } }";
        let (report, success) = verify(
            library,
            r"use Library::*;
verify moves [depth: 1] { assume { let machine = Machine {}; stutter; } assert always status == @Open; }",
            solver,
        );
        assert_result(&report, "moves", "counterexample");
        assert!(!success, "{report}");
        for expected in ["Done", "Open"] {
            let (report, success) = verify(
                library,
                &format!(
                    r"use Library::*;
system Runner(cells: Store<Cell>) {{ command finish() = {{ choose c: Cell where true {{ c.finish(); }} }} }}
scene moves {{ given {{ store cells: Cell[1]; let runner = Runner {{ cells: cells }}; let c = one Cell in cells; }} when {{ runner.finish(); }} then {{ assert c.status == @{expected}; }} }}"
                ),
                solver,
            );
            assert_result(
                &report,
                "moves",
                if expected == "Done" {
                    "scene_pass"
                } else {
                    "scene_fail"
                },
            );
            assert_eq!(success, expected == "Done", "{report}");
        }
    }
}

#[test]
fn imported_record_state_constructors_preserve_exact_scene_outcomes() {
    for solver in ["z3", "cvc5"] {
        for expected in [1, 2] {
            let (report, success) = verify(
                "struct Reservation { units: int }",
                &format!(
                    r"use Library::*;
entity Job {{ reservation: Reservation = Reservation {{ units: 1 }}; action keep() = {{ reservation' = reservation; }} }}
system Runner(jobs: Store<Job>) {{ command keep() = {{ choose j: Job where true {{ j.keep(); }} }} }}
scene record_state {{ given {{ store jobs: Job[1]; let runner = Runner {{ jobs: jobs }}; let j = one Job in jobs; }} when {{ runner.keep(); }} then {{ assert j.reservation.units == {expected}; }} }}"
                ),
                solver,
            );
            assert_result(
                &report,
                "record_state",
                if expected == 1 {
                    "scene_pass"
                } else {
                    "scene_fail"
                },
            );
            assert_eq!(success, expected == 1, "{report}");
        }
    }
}

#[test]
fn invalid_record_construction_reports_diagnostics_before_lowering() {
    let (report, success) = verify(
        "struct Record { value: int }",
        r"use Library::Record;
entity Cell { value: Missing = Missing { value: 1 }; }",
        "z3",
    );
    assert!(!success, "{report}");
    assert!(
        report["diagnostics"].to_string().contains("unknown type"),
        "{report}"
    );
    assert!(report["results"].as_array().unwrap().is_empty(), "{report}");
}

#[test]
fn imported_property_retains_target_system_identity_and_field_scope() {
    // Both induction and the bounded route must use the declaring system,
    // even when the importer has an identically named idle one.
    for solver in ["z3", "cvc5"] {
        for (options, positive) in [(&[][..], "proved"), (&["--bounded-only"][..], "checked")] {
            for (bound, expected) in [(1, positive), (0, "counterexample")] {
                let (baseline, baseline_success) = verify_with_options(
                    "",
                    &format!(
                        r"system Counter {{ value: int = 0; command up() = {{ value' = 1; }} }}
prop state_bound for Counter = always value <= {bound};"
                    ),
                    solver,
                    options,
                );
                assert_result(&baseline, "prop_state_bound", expected);
                assert_eq!(baseline_success, bound == 1, "{baseline}");
                let (report, success) = verify_with_options(
                    &format!(
                        r"system Counter {{ value: int = 0; command up() = {{ value' = 1; }} }}
prop state_bound for Counter = always value <= {bound};"
                    ),
                    r"use Library::Counter as Foreign;
use Library::state_bound;
system Counter { value: int = 0; command idle() = { value' = 0; } }",
                    solver,
                    options,
                );
                assert_result(&report, "prop_Library::state_bound", expected);
                assert_eq!(success, bound == 1, "{report}");
            }
        }
    }
}

#[test]
fn multi_module_qa_keeps_colliding_entities_distinct() {
    let dir = tempfile::tempdir().unwrap();
    for (module, state) in [("Alpha", "Open"), ("Beta", "Closed")] {
        std::fs::write(dir.path().join(format!("{module}.ab")), format!(
            r"module {module};
enum Status = Open | Closed;
entity Cell {{ status: Status = @{state}; action keep_open() when status == @Open = {{ status' = @Open; }} action keep_closed() when status == @Closed = {{ status' = @Closed; }} }}"
        )).unwrap();
    }
    let script = dir.path().join("check.qa");
    std::fs::write(&script, "load \"Alpha.ab\"\nload \"Beta.ab\"\nassert initial Alpha::Cell.status == { @Open }\nassert initial Beta::Cell.status == { @Closed }\n").unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("qa")
        .arg(&script)
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    std::fs::write(
        &script,
        "load \"Alpha.ab\"\nload \"Beta.ab\"\nassert initial Cell.status == { @Open }\n",
    )
    .unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("qa")
        .arg(&script)
        .output()
        .unwrap();
    assert!(!output.status.success(), "{output:?}");
    assert!(
        format!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )
        .contains("ambiguous"),
        "{output:?}"
    );
}

#[test]
fn imported_command_results_remain_local_in_nested_actions() {
    let library = r"extern Gateway { command get() -> int; may get { return 1; return 2; } }
entity Cell { value: int = 0; action set(value: int) = { value' = value; } }
system Client(cells: Store<Cell>) { dep Gateway; command set() = { let outcome = Gateway::get(); choose c: Cell where true { c.set(outcome); } } }";
    for solver in ["z3", "cvc5"] {
        for expected in [1, 2, 3] {
            let (report, success) = verify(
                library,
                &format!(
                    r"use Library::*;
scene result_scope {{ given {{ store cells: Cell[1]; let client = Client {{ cells: cells }}; let c = one Cell in cells; }} when {{ client.set(); }} then {{ assert c.value == {expected}; }} }}"
                ),
                solver,
            );
            assert_result(
                &report,
                "result_scope",
                if expected <= 2 {
                    "scene_pass"
                } else {
                    "scene_fail"
                },
            );
            assert_eq!(success, expected <= 2, "{report}");
        }
    }
}

#[test]
fn imported_operation_categories_and_caller_contracts_cannot_become_atomic_guards() {
    let main = "use Library::*; system App { command run() = { Worker::step(); } }";
    let (report, success) = verify(
        "system Worker { command step() when true = {} }",
        main,
        "z3",
    );
    assert!(success, "{report}");
    assert_eq!(report["diagnostics"], serde_json::json!([]));
    for (definition, reason) in [
        ("system Worker { command step() { Worker::step(); } }", "process"),
        ("entity Cell { value: int = 0; action advance() { value' = value + 1; } } system Worker(cells: Store<Cell>) { command step() = { choose c: Cell where true { c.advance(); } } }", "process"),
    ] {
        let (report, success) = verify(definition, main, "z3");
        assert!(!success, "unsupported imported operation accepted: {report}");
        assert!(report["diagnostics"].to_string().contains(reason), "{report}");
        assert!(report["results"].as_array().unwrap().is_empty(), "{report}");
    }
    // An imported caller contract is an obligation at the importing call
    // site, never an atomic guard that hides the call (abide-69cg.6).
    let checked = format!(
        "{main} verify calls [depth: 2] {{ assume {{ let a = App {{}}; }} assert always true; }}"
    );
    let (report, success) = verify(
        "system Worker { command step() requires false = {} }",
        &checked,
        "z3",
    );
    assert!(!success, "{report}");
    assert_eq!(report["results"][0]["kind"], "unprovable", "{report}");
    assert!(
        report["results"][0]["hint"]
            .as_str()
            .unwrap()
            .contains("Worker::step' may not hold"),
        "{report}"
    );
}

#[test]
fn qualified_imported_constructor_matches_the_detached_head() {
    let library = r"type Oid = string;
enum Head = Branch { refname: string } | Direct { target: Oid };";
    let application = r#"use Library::Head;
type Oid = int;
system Checkout {
  head: Head = @Head::Branch { refname: "main" };
  command detach() = { head' = @Head::Direct { target: "root" }; }
}
scene moved { given { let repo = Checkout {}; } when { repo.detach(); } then { assert repo.head == @Head::Direct { target: "root" }; } }
scene wrong { given { let repo = Checkout {}; } when { repo.detach(); } then { assert repo.head == @Head::Direct { target: "other" }; } }"#;
    for solver in ["z3", "cvc5"] {
        let (report, _) = verify(library, application, solver);
        assert_result(&report, "moved", "scene_pass");
        assert_result(&report, "wrong", "scene_fail");
    }
}

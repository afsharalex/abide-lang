use serde_json::Value;
use std::process::Command;

fn simulate_derived(source: &str) -> Result<String, String> {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("derived.ab");
    std::fs::write(&path, source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("run")
        .arg(path)
        .args(["--steps", "2", "--system", "Counter"])
        .output()
        .unwrap();
    if output.status.success() {
        Ok(String::from_utf8(output.stdout).unwrap())
    } else {
        Err(String::from_utf8(output.stderr).unwrap())
    }
}

const DERIVED: &str = r"
fn fit(): int requires false { 42 }
system Counter {
  serial: int = 1;
  derived fit = next_value + 1;
  derived next_value = serial + 2;
  command tick() when fit <= 7 = { serial' = fit; }
}
verify safe [depth: 2] { assume { let c = Counter {}; } assert always (serial == 1 or serial == 4 or serial == 7); }
verify changed [depth: 2] { assume { let c = Counter {}; } assert always (serial < 7); }
scene twice { given { let c = Counter {}; } when { c.tick(); c.tick(); } then { assert c.serial == 7; } }
";

#[test]
fn computed_constants_cannot_read_the_callers_state_in_simulation() {
    let source = r"
const limit = serial + 1;
system Counter {
  serial: int = 1;
  command tick() = { serial' = limit; }
}";
    let error = simulate_derived(source).unwrap_err();
    assert!(error.contains("serial"), "{error}");
    let trace = simulate_derived(&source.replace("serial + 1", "4 + 1")).unwrap();
    assert!(trace.contains("serial: 1 -> 5"), "{trace}");
}

#[test]
fn computed_constants_replay_the_exact_helper_result() {
    let source = r"
fn increment(x: int): int requires x > 0 { x + 1 }
const limit = increment(4);
system Counter {
  serial: int = 1;
  command tick() = { serial' = limit; }
}
verify changed [depth: 1] { assume { let c = Counter {}; } assert always serial < 5; }";
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver);
        assert_kind(&report, "changed", "counterexample");
        let result = report["results"]
            .as_array()
            .unwrap()
            .iter()
            .find(|r| r["name"] == "changed")
            .unwrap();
        assert_eq!(result["replay"]["checked"], true, "{result}");
        assert_eq!(result["replay"]["property_violated"], true, "{result}");
        assert_eq!(
            behavior(result).unwrap()["states"][1]["system_fields"]["Counter"]["serial"]["value"],
            5
        );
    }
}

#[test]
fn computed_constants_seed_the_same_initial_state_in_simulation_and_replay() {
    let source = r"
const base = 4; const limit = base + 1;
system Counter { serial: int = limit; command idle() = {} }
verify positive [depth: 1] { assume { let c = Counter {}; stutter; } assert always serial == 5; }
verify negative [depth: 1] { assume { let c = Counter {}; stutter; } assert always serial == 6; }";
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver);
        assert_kind(&report, "positive", "checked");
        assert_kind(&report, "negative", "counterexample");
        let result = report["results"]
            .as_array()
            .unwrap()
            .iter()
            .find(|r| r["name"] == "negative")
            .unwrap();
        assert_eq!(result["replay"]["checked"], true, "{result}");
        assert_eq!(result["replay"]["property_violated"], true, "{result}");
        assert_eq!(
            behavior(result).unwrap()["states"][0]["system_fields"]["Counter"]["serial"]["value"],
            5
        );
    }
    let run = simulate_derived(source).unwrap();
    assert!(run.contains("serial = 5"), "{run}");
    let error = simulate_derived(&source.replace("base + 1", "base / 0")).unwrap_err();
    assert!(error.contains("zero"), "{error}");
}

#[test]
fn system_derived_reads_recompute_and_replay_the_same_snapshots() {
    for solver in ["z3", "cvc5"] {
        let report = verify(DERIVED, solver);
        assert_kind(&report, "safe", "checked");
        assert_kind(&report, "twice", "scene_pass");
        assert_kind(&report, "changed", "counterexample");
        let result = report["results"]
            .as_array()
            .unwrap()
            .iter()
            .find(|r| r["name"] == "changed")
            .unwrap();
        assert_eq!(result["replay"]["checked"], true, "{result}");
        assert_eq!(result["replay"]["property_violated"], true, "{result}");
        assert_eq!(result["replay"]["steps"], 2, "{result}");
        let trace = behavior(result).unwrap();
        for (step, value) in [1, 4, 7].iter().enumerate() {
            assert_eq!(
                trace["states"][step]["system_fields"]["Counter"]["serial"]["value"], *value,
                "{trace}"
            );
        }
    }
}

#[test]
fn system_derived_simulation_distinguishes_the_same_named_function() {
    let trace = simulate_derived(DERIVED).unwrap();
    assert!(
        trace.contains("serial: 1 -> 4") && trace.contains("serial: 4 -> 7"),
        "{trace}"
    );
    let called = DERIVED.replace("serial' = fit;", "serial' = fit();");
    let error = simulate_derived(&called).unwrap_err();
    assert!(error.contains("precondition of `fit` failed"), "{error}");
}

#[test]
fn system_derived_dependencies_preserve_helper_preconditions() {
    let source = r"
fn positive(x: int): int requires x > 0 { x + 1 }
system Counter {
  serial: int = 0;
  derived fit = positive(serial);
  command tick() = { serial' = fit; }
}
verify blocked [depth: 1] { assume { let c = Counter {}; } assert always serial <= 1; }
scene bad { given { let c = Counter {}; } when { c.tick(); } then { assert c.serial == 1; } }";
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver);
        assert_kind(&report, "blocked", "unprovable");
        assert_kind(&report, "bad", "verification_error");
        for result in report["results"].as_array().unwrap() {
            assert!(
                result.to_string().contains("precondition of 'positive'"),
                "{result}"
            );
        }
    }
    let error = simulate_derived(source).unwrap_err();
    assert!(
        error.contains("precondition of `positive` failed"),
        "{error}"
    );
    // The partial dependency is only demanded after serial becomes positive.
    let guarded = source
        .replace(
            "serial' = fit;",
            "serial' = if serial > 0 { fit } else { 2 };",
        )
        .replace("serial <= 1", "serial <= 2")
        .replace("c.serial == 1", "c.serial == 2");
    for solver in ["z3", "cvc5"] {
        let report = verify(&guarded, solver);
        assert_kind(&report, "blocked", "checked");
        assert_kind(&report, "bad", "scene_pass");
    }
    let trace = simulate_derived(&guarded).unwrap();
    assert!(
        trace.contains("serial: 0 -> 2") && trace.contains("serial: 2 -> 3"),
        "{trace}"
    );
}

fn nullary_source(field: &str, requires: bool, update: &str) -> String {
    format!(
        r"fn fit(): int requires {requires} {{ 42 }}
system Counter {{
  {field} serial: int = 256;
  command tick() = {{ serial' = {update}; }}
}}
verify collision [depth: 1] {{
  assume {{ let c = Counter {{}}; }}
  assert always (serial == 256 or serial == 5);
}}"
    )
}

#[test]
fn nullary_name_without_a_binding_is_a_source_error_before_execution() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("bare.ab");
    for requires in [false, true] {
        std::fs::write(&path, nullary_source("", requires, "fit")).unwrap();
        for (cmd, args) in [
            ("emit-ir", &[][..]),
            ("run", &["--system", "Counter", "--steps", "1"][..]),
            (
                "verify",
                &["--solver", "z3", "--bounded-only", "--timeout", "15"][..],
            ),
            (
                "verify",
                &["--solver", "cvc5", "--bounded-only", "--timeout", "15"][..],
            ),
        ] {
            let mut cli = Command::new(env!("CARGO_BIN_EXE_abide"));
            cli.arg(cmd).arg(&path).args(args);
            let reports = tempfile::tempdir().unwrap();
            if cmd == "verify" {
                cli.args(["--report", "json"]).arg(reports.path());
            }
            let output = cli.output().unwrap();
            let err = String::from_utf8_lossy(&output.stderr);
            assert!(
                !output.status.success(),
                "{cmd} accepted a bare function name"
            );
            assert!(
                err.contains("fit()") && err.contains("serial' = fit;"),
                "{cmd}: {err}"
            );
            assert!(
                !err.contains("slot variable") && !err.contains("UNPROVABLE"),
                "{err}"
            );
            if cmd == "verify" {
                let report: Value = serde_json::from_slice(
                    &std::fs::read(reports.path().join("bare.report.json")).unwrap(),
                )
                .unwrap();
                assert_eq!(report["results"], serde_json::json!([]), "{report}");
                let diagnostics = report["diagnostics"].as_array().unwrap();
                assert_eq!(diagnostics.len(), 1, "{report}");
                assert_eq!(diagnostics[0]["code"], "abide::E002");
                assert!(diagnostics[0]["message"]
                    .as_str()
                    .unwrap()
                    .contains("fit()"));
            }
        }
    }
}

#[test]
fn nullary_diagnostic_suggests_the_import_alias_and_respects_local_shadowing() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(
        dir.path().join("library.ab"),
        "module Library; fn answer(): int = 5;",
    )
    .unwrap();
    let path = dir.path().join("main.ab");
    let emit = |body: &str| {
        std::fs::write(
            &path,
            format!(
                r#"module Application;
include "library.ab";
use Library::answer as fit;
fn read(x: int): int {{ {body} }}"#
            ),
        )
        .unwrap();
        Command::new(env!("CARGO_BIN_EXE_abide"))
            .arg("emit-ir")
            .arg(&path)
            .output()
            .unwrap()
    };
    let bare = emit("fit");
    let err = String::from_utf8_lossy(&bare.stderr);
    assert!(!bare.status.success() && err.contains("fit()"), "{err}");
    for body in ["fit()", "let fit = x in fit", "var fit: int = x; fit"] {
        let output = emit(body);
        assert!(
            output.status.success(),
            "{body}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
}

#[test]
fn nullary_call_checks_domain_even_with_a_same_named_field() {
    for solver in ["z3", "cvc5"] {
        for field in ["fit: int = 5;", "fit: bool = true;", "derived fit = 5;", ""] {
            let report = verify(&nullary_source(field, false, "fit()"), solver);
            assert_kind(&report, "collision", "unprovable");
            let result = &report["results"][0];
            assert!(
                result.to_string().contains("precondition of 'fit'"),
                "{result}"
            );
        }
    }
}

#[test]
fn nullary_scene_uses_helper_type_and_domain_even_with_a_boolean_field() {
    let source = r"fn fit(): int requires false { 42 }
system Counter { fit: bool = true; serial: int = 256; command tick() = { serial' = fit(); } }
scene called {
 given { let c = Counter {}; }
 when { c.tick(); }
 then { assert c.serial == 42; assert c.fit; }
}";
    for solver in ["z3", "cvc5"] {
        let bad = verify(source, solver);
        assert_kind(&bad, "called", "verification_error");
        assert!(bad.to_string().contains("precondition of 'fit'"), "{bad}");
        let good = verify(&source.replace("requires false", "requires true"), solver);
        assert_kind(&good, "called", "scene_pass");
    }
}

#[test]
fn nullary_call_replays_helper_value_and_bare_read_keeps_field() {
    for solver in ["z3", "cvc5"] {
        let field = "fit: int = 5;";
        let bare = verify(&nullary_source(field, false, "fit"), solver);
        assert_kind(&bare, "collision", "checked");
        let called = verify(&nullary_source(field, true, "fit()"), solver);
        assert_kind(&called, "collision", "counterexample");
        let result = &called["results"][0];
        assert_eq!(result["replay"]["checked"], true, "{result}");
        assert_eq!(result["replay"]["property_violated"], true, "{result}");
        assert_eq!(result["replay"]["steps"], 1, "{result}");
        let trace = behavior(result).unwrap();
        assert_eq!(
            trace["states"][1]["system_fields"]["Counter"]["serial"]["value"], 42,
            "{trace}"
        );
    }
}

#[test]
fn nullary_property_keeps_bare_field_and_checks_only_explicit_call() {
    for solver in ["z3", "cvc5"] {
        for (requires, claim, kind) in [
            (false, "fit == 5", "checked"),
            (true, "fit == 5 and fit() == 42", "checked"),
            (false, "fit() == 42", "unprovable"),
        ] {
            let source = nullary_source("fit: int = 5;", requires, "fit")
                .replace("serial == 256 or serial == 5", claim);
            let report = verify(&source, solver);
            assert_kind(&report, "collision", kind);
            if !requires && claim.contains("()") {
                assert!(
                    report["results"][0]["hint"]
                        .as_str()
                        .unwrap()
                        .contains("precondition of 'fit'"),
                    "{report}"
                );
            }
        }
    }
}

#[test]
fn nullary_call_ignores_caller_parameter_but_keeps_its_use_as_a_value() {
    for solver in ["z3", "cvc5"] {
        let source = "fn fit(): int requires true { 42 }
            fn use_it(fit: int): int ensures result == fit + 42 { fit() + fit }";
        assert_kind(&verify(source, solver), "use_it", "fn_contract_proved");
        let bad = verify(&source.replace("requires true", "requires false"), solver);
        assert_kind(&bad, "fn_use_it", "unprovable");
        assert!(
            bad["results"][0]["hint"]
                .as_str()
                .unwrap()
                .contains("precondition"),
            "{bad}"
        );
    }
}

#[test]
fn nullary_record_initializer_resolves_nested_calls_without_assuming_domains() {
    let source = r"struct Cell { value: int, retained: int }
fn answer(): int { 42 }
fn initial(): Cell { Cell { value: answer(), retained: 7 } }
system Counter {
 cell: Cell = initial(); serial: int = 0;
 command tick() = { serial' = cell.value; }
}
verify kept [depth: 1] { assume { let c = Counter {}; } assert always (serial == 0 or serial == 42); }";
    for solver in ["z3", "cvc5"] {
        assert_kind(&verify(source, solver), "kept", "checked");
        let bad = source.replace("answer(): int", "answer(): int requires false");
        assert_kind(&verify(&bad, solver), "kept", "unprovable");
    }
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("record.ab");
    std::fs::write(&path, source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("run")
        .arg(&path)
        .args(["--system", "Counter", "--steps", "1"])
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.contains("serial: 0 -> 42"), "{stdout}");
}

#[test]
fn nullary_simulation_distinguishes_field_from_call() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("collision.ab");
    for (requires, update, expected) in [
        (false, "fit", Some(5)),
        (true, "fit()", Some(42)),
        (false, "fit()", None),
    ] {
        std::fs::write(&path, nullary_source("fit: int = 5;", requires, update)).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_abide"))
            .arg("run")
            .arg(&path)
            .args(["--system", "Counter", "--steps", "1"])
            .output()
            .unwrap();
        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);
        if let Some(value) = expected {
            assert!(output.status.success(), "{stderr}");
            assert!(
                stdout.contains(&format!("serial: 256 -> {value}")),
                "{stdout}"
            );
        } else {
            assert!(!output.status.success(), "{stdout}");
            assert!(stderr.contains("precondition of `fit` failed"), "{stderr}");
        }
    }
}

const SYSTEM: &str = r"
entity Counter {
  value: int = 0;
  unchanged: int = 41;
  action tick() when value < 2 = { value' = increment(value); }
}
system Runner(counters: Store<Counter>) {
  command tick() = { choose c: Counter where true { c.tick(); } }
}
verify bounded [depth: 3] {
  assume { store counters: Counter[1]; let runner = Runner { counters: counters }; stutter; }
  assert always all c: Counter in counters | c.value <= 2;
}
scene one_tick {
  given { store counters: Counter[1]; let runner = Runner { counters: counters }; let c = one Counter in counters; }
  when { runner.tick(); }
  then { assert c.value == 1; }
}
";

fn source(body: &str) -> String {
    format!(
        r"fn increment(n: int): int requires n >= 0 ensures result == n + 1 {{ {body} }}
{SYSTEM}"
    )
}

fn verify(source: &str, solver: &str) -> Value {
    verify_with_options(source, solver, &[])
}

fn verify_with_options(source: &str, solver: &str, options: &[&str]) -> Value {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("helpers.ab");
    std::fs::write(&path, source).unwrap();
    let mut command = Command::new(env!("CARGO_BIN_EXE_abide"));
    command.arg("verify").arg(&path);
    if !options.contains(&"--unbounded-only") {
        command.arg("--bounded-only");
    }
    let output = command
        .args(["--solver", solver, "--timeout", "5", "--report", "json"])
        .arg(dir.path())
        .args(options)
        .output()
        .unwrap();
    let report: Value = serde_json::from_str(
        &std::fs::read_to_string(dir.path().join("helpers.report.json"))
            .unwrap_or_else(|e| panic!("{e}: {output:?}")),
    )
    .unwrap();
    assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
    report
}

fn behavior(value: &Value) -> Option<&Value> {
    if value.get("states").is_some() && value.get("transitions").is_some() {
        return Some(value);
    }
    match value {
        Value::Object(fields) => fields.values().find_map(behavior),
        Value::Array(values) => values.iter().find_map(behavior),
        _ => None,
    }
}

fn assert_concrete_trace(report: &Value, name: &str, final_value: i64, steps: usize) {
    let result = report["results"]
        .as_array()
        .unwrap()
        .iter()
        .find(|r| r["name"] == name)
        .unwrap();
    let trace = behavior(result).unwrap_or_else(|| panic!("missing behavior: {result}"));
    let states = trace["states"].as_array().unwrap();
    let values: Vec<_> = states
        .iter()
        .map(|s| {
            s["entity_slots"][0]["state"]["fields"]["value"]["value"]
                .as_i64()
                .unwrap()
        })
        .collect();
    for state in states {
        assert_eq!(
            state["entity_slots"][0]["state"]["fields"]["unchanged"]["value"],
            41
        );
    }
    assert_eq!(values[0], 0);
    assert_eq!(*values.last().unwrap(), final_value);
    assert_eq!(trace["transitions"].as_array().unwrap().len(), steps);
    for pair in values.windows(2) {
        assert!(
            pair[1] == pair[0] || (pair[0] < 2 && pair[1] == pair[0] + 1),
            "{trace}"
        );
    }
}

fn assert_kind(report: &Value, name: &str, kind: &str) {
    let result = report["results"]
        .as_array()
        .unwrap()
        .iter()
        .find(|r| r["name"] == name)
        .unwrap_or_else(|| panic!("missing {name}: {report}"));
    assert_eq!(result["kind"], kind, "{report}");
}

#[test]
fn cli_transition_and_scene_reject_out_of_domain_helper_calls() {
    for solver in ["z3", "cvc5"] {
        let text = source("n + 1")
            .replace("value: int = 0", "value: int = -1")
            .replace("c.value == 1", "c.value == 0");
        let report = verify(&text, solver);
        assert_kind(&report, "increment", "fn_contract_proved");
        assert_kind(&report, "bounded", "unprovable");
        assert_kind(&report, "one_tick", "verification_error");
        for name in ["bounded", "one_tick"] {
            let result = report["results"]
                .as_array()
                .unwrap()
                .iter()
                .find(|r| r["name"] == name)
                .unwrap();
            assert!(result.to_string().contains("precondition"), "{result}");
        }
    }
}

#[test]
fn cli_scene_assertions_check_helper_domains_before_the_desired_outcome() {
    for solver in ["z3", "cvc5"] {
        for assertion in ["increment(-1) == 0", "increment(-1) == 99"] {
            let text = source("n + 1").replace("c.value == 1", assertion);
            let report = verify(&text, solver);
            assert_kind(&report, "bounded", "checked");
            assert_kind(&report, "one_tick", "verification_error");
        }
    }
}

#[test]
fn cli_helper_call_domains_respect_guards_and_reachable_prefixes() {
    for solver in ["z3", "cvc5"] {
        let guarded = source("n + 1")
            .replace("value: int = 0", "value: int = -1")
            .replace(
                "value' = increment(value)",
                "value' = if value >= 0 { increment(value) } else { value + 1 }",
            )
            .replace("c.value == 1", "c.value == 0");
        let report = verify(&guarded, solver);
        assert_kind(&report, "bounded", "checked");
        assert_kind(&report, "one_tick", "scene_pass");

        let matched = guarded.replace(
            "if value >= 0 { increment(value) } else { value + 1 }",
            "match value { n if n >= 0 => increment(n)\n _ => value + 1 }",
        );
        let report = verify(&matched, solver);
        assert_kind(&report, "bounded", "checked");
        assert_kind(&report, "one_tick", "scene_pass");

        // This fixture has one store; named-store parity is checked separately.
        let proof_source = source("n + 1").replace("all c: Counter in counters", "all c: Counter");
        let unbounded = verify_with_options(&proof_source, solver, &["--unbounded-only", "--ic3"]);
        // The state-only helper domain is now discovered as an invariant and
        // checked at initialization and across every transition before reuse.
        assert_kind(&unbounded, "bounded", "proved");
        for bad in [
            proof_source.replace("value: int = 0", "value: int = -1"),
            proof_source.replace("value' = increment(value)", "value' = increment(value) - 2"),
        ] {
            let report = verify_with_options(&bad, solver, &["--unbounded-only", "--ic3"]);
            assert_kind(&report, "bounded", "unprovable");
        }
        let guarded_unbounded =
            proof_source.replace("when value < 2", "when value >= 0 and value < 2");
        let report =
            verify_with_options(&guarded_unbounded, solver, &["--unbounded-only", "--ic3"]);
        assert_kind(&report, "bounded", "proved");

        let invariant_source = proof_source.replace(
            "action tick()",
            "invariant nonnegative { value >= 0 }\n  action tick()",
        );
        let report = verify_with_options(&invariant_source, solver, &["--unbounded-only", "--ic3"]);
        assert_kind(&report, "bounded", "proved");
        for bad in [
            invariant_source.replace("value: int = 0", "value: int = -1"),
            invariant_source.replace("value' = increment(value)", "value' = increment(value) - 2"),
        ] {
            let report = verify_with_options(&bad, solver, &["--unbounded-only", "--ic3"]);
            assert_kind(&report, "bounded", "unprovable");
        }

        let disabled = source("n + 1")
            .replace("value: int = 0", "value: int = -1")
            .replace("when value < 2", "when value >= 0 and value < 2");
        let report = verify(&disabled, solver);
        assert_kind(&report, "bounded", "checked");
        assert_kind(&report, "one_tick", "scene_fail");

        let terminal = source("n + 1")
            .replace("value: int = 0", "value: int = -1")
            .replace("when value < 2", "when value < 0")
            .replace(" stutter; }", " no stutter; }");
        let report = verify(&terminal, solver);
        assert_kind(&report, "bounded", "unprovable");
        assert_kind(&report, "one_tick", "verification_error");

        let late = source("n - 1")
            .replace("ensures result == n + 1", "ensures result == n - 1")
            .replace("c.value == 1", "c.value == -1");
        let shallow = verify(&late.replace("depth: 3", "depth: 1"), solver);
        assert_kind(&shallow, "bounded", "checked");
        assert_kind(&shallow, "one_tick", "scene_pass");
        let deeper = verify(&late.replace("depth: 3", "depth: 2"), solver);
        assert_kind(&deeper, "bounded", "unprovable");

        let unused = source("n + 1")
            .replace(
                "fn increment",
                r"fn ignore(n: int): int { 0 }
fn increment",
            )
            .replace(
                "value' = increment(value)",
                "value' = ignore(increment(-1))",
            );
        let report = verify(&unused, solver);
        assert_kind(&report, "bounded", "unprovable");
        assert_kind(&report, "one_tick", "verification_error");
    }
}

#[test]
fn cli_system_verification_uses_exact_imperative_helpers() {
    let bodies = [
        "n + 1",
        "var answer = n;\n answer = answer + 1;\n answer",
        "var answer = n;\n var i = 0;\n while i < 1 invariant i >= 0 and i <= 1 invariant answer == n + i decreases 1 - i { answer = answer + 1;\n i = i + 1; }\n answer",
    ];
    for solver in ["z3", "cvc5"] {
        for body in bodies {
            let text = source(body);
            let report = verify(&text, solver);
            assert_kind(&report, "increment", "fn_contract_proved");
            assert_kind(&report, "bounded", "checked");
            assert_kind(&report, "one_tick", "scene_pass");
            assert_concrete_trace(&report, "one_tick", 1, 1);
            let bad = verify(
                &text
                    .replace("c.value <= 2", "c.value < 2")
                    .replace("c.value == 1", "c.value == 99"),
                solver,
            );
            assert_kind(&bad, "bounded", "counterexample");
            assert_kind(&bad, "one_tick", "scene_fail");
            assert_concrete_trace(&bad, "bounded", 2, 2);
            let wrong = verify(
                &text.replace("ensures result == n + 1", "ensures result == n + 2"),
                solver,
            );
            assert_kind(&wrong, "increment", "fn_contract_failed");
            // The system targets are not checked against an unproved helper,
            // and each is reported as blocked rather than dropped.
            let results = wrong["results"].as_array().unwrap();
            assert_eq!(results.len(), 3, "{wrong}");
            for blocked in ["bounded", "one_tick"] {
                assert_kind(&wrong, blocked, "unprovable");
                let hint = results
                    .iter()
                    .find(|result| result["name"] == blocked)
                    .and_then(|result| result["hint"].as_str())
                    .unwrap_or_else(|| panic!("{blocked}: {wrong}"));
                assert!(
                    hint.contains("not checked") && hint.contains("`increment`"),
                    "{wrong}"
                );
            }
        }
    }
}

#[test]
fn cli_skipping_helper_proofs_does_not_enable_imperative_transitions() {
    for solver in ["z3", "cvc5"] {
        let report = verify_with_options(
            &source("var answer = n + 1;\n answer"),
            solver,
            &["--no-fn-verify"],
        );
        assert_kind(&report, "bounded", "unprovable");
        assert_kind(&report, "one_tick", "verification_error");
    }
}

#[test]
fn cli_exact_body_execution_does_not_need_a_complete_postcondition() {
    let cases = [
        source("var answer = n + 1;\n answer").replace("result == n + 1", "result > n"),
        source("var answer = if n >= 0 { n + 1 } else { 99 };\n answer"),
    ];
    for solver in ["z3", "cvc5"] {
        for text in &cases {
            let report = verify(text, solver);
            assert_kind(&report, "bounded", "checked");
            assert_kind(&report, "one_tick", "scene_pass");
            assert_concrete_trace(&report, "one_tick", 1, 1);
            // These are the original formerly-unsupported bodies and contracts.
            // Execution uses their actual bodies, not the weaker postcondition:
            // result > n would permit 99, but that is not a concrete successor.
            let wrong = verify(&text.replace("c.value == 1", "c.value == 99"), solver);
            assert_kind(&wrong, "one_tick", "scene_fail");
            let invalid = verify(&text.replace("value: int = 0", "value: int = -1"), solver);
            assert_kind(&invalid, "bounded", "unprovable");
            assert_kind(&invalid, "one_tick", "verification_error");
        }
    }
}

#[test]
fn cli_nonterminating_or_admitted_bodies_do_not_define_transitions() {
    let looping =
        source("var answer = n;\n while true invariant answer == n { answer = answer; }\n answer");
    let admitted = source("assume false;\n var answer = 99;\n answer");
    for solver in ["z3", "cvc5"] {
        // The loop now blocks both targets before either encoder runs.
        let report = verify(&looping, solver);
        let rows = report["results"].as_array().unwrap();
        assert_eq!(rows.len(), 3, "{report}");
        for name in ["fn_increment", "bounded", "one_tick"] {
            assert_kind(&report, name, "unprovable");
            let row = rows.iter().find(|r| r["name"] == name).unwrap();
            let hint = row["hint"].as_str().unwrap();
            if name == "fn_increment" {
                assert!(
                    hint.contains("partial correctness") && hint.contains("termination"),
                    "{report}"
                );
            } else {
                assert!(
                    hint.contains("not checked") && hint.contains("`increment`"),
                    "{report}"
                );
            }
            assert!(behavior(row).is_none(), "{row}");
        }

        let report = verify(&admitted, solver);
        assert_kind(&report, "increment", "fn_contract_admitted");
        assert_kind(&report, "bounded", "unprovable");
        assert_kind(&report, "one_tick", "verification_error");
    }
}

#[test]
fn cli_unbounded_store_qualified_invariants_match_entity_scope() {
    let original = source("n + 1").replace("when value < 2", "when value >= 0 and value < 2");
    for solver in ["z3", "cvc5"] {
        for text in [original.clone(), original.replace(" in counters |", " |")] {
            let report = verify_with_options(&text, solver, &["--unbounded-only", "--ic3"]);
            assert_kind(&report, "bounded", "proved");
            let mutant = text.replace("c.value <= 2", "c.value < 2");
            let report = verify_with_options(&mutant, solver, &["--unbounded-only", "--ic3"]);
            assert_kind(&report, "bounded", "counterexample");
            assert_concrete_trace(&report, "bounded", 2, 2);
        }
    }
}

#[test]
fn cli_unbounded_quantifiers_preserve_named_store_ranges() {
    let template = r"
entity Item {
  value: int = 0;
  action keep() = { value' = value; }
}
system Items(left: Store<Item>, right: Store<Item>, empty: Store<Item>) {
  command keep() = { choose i: Item where true { i.keep(); } }
}
verify isolated {
  assume {
    store left: Item[2]; store right: Item[1]; store empty: Item[0];
    let sys = Items { left: left, right: right, empty: empty };
    stutter;
  }
  assert always (CLAIM);
}
";
    for solver in ["z3", "cvc5"] {
        for (claim, kind) in [
            ("one i: Item in right | i.value == 0", "proved"),
            ("lone i: Item in right | true", "proved"),
            ("one i: Item in left | true", "counterexample"),
            ("lone i: Item in left | true", "counterexample"),
            ("exists i: Item in empty | true", "counterexample"),
            ("all i: Item in empty | false", "proved"),
            ("(all l: Item in left | exists r: Item in right | r.value == l.value) and not (exists e: Item in empty | true)", "proved"),
            ("all l: Item in left | exists e: Item in empty | e.value == l.value", "counterexample"),
        ] {
            for text in [
                template.to_owned(),
                template.replace("store left: Item[2]; store right: Item[1]", "store right: Item[1]; store left: Item[2]"),
            ] {
                let report = verify_with_options(&text.replace("CLAIM", claim), solver, &["--unbounded-only", "--ic3"]);
                assert_eq!(report["results"][0]["kind"], kind, "{solver}: {claim}\n{text}\n{report}");
                if kind == "counterexample" {
                    let result = &report["results"][0];
                    assert_eq!(result["replay"]["checked"], true, "{result}");
                    assert_eq!(result["replay"]["property_violated"], true, "{result}");
                    assert_eq!(result["replay"]["steps"], 0, "{result}");
                }
            }
        }
    }
}

#[test]
fn cli_mixed_global_safety_conjunctions_have_identical_verdicts() {
    let template = r"
entity Item {
  value: int = 0;
  action keep() = { value' = value; }
}

system Items(left: Store<Item>, right: Store<Item>, empty: Store<Item>) {
  command keep() = { choose i: Item where true { i.keep(); } }
}
verify isolated {
  assume {
    store left: Item[2]; store right: Item[1]; store empty: Item[0];
    let sys = Items { left: left, right: right, empty: empty };
    stutter;
  }
  assert CLAIM;
}
";
    let p = "(all l: Item in left | exists r: Item in right | r.value == l.value)";
    for solver in ["cvc5", "z3"] {
        for (q, kind) in [
            ("not (exists e: Item in empty | true)", "proved"),
            ("exists e: Item in empty | true", "counterexample"),
        ] {
            for claim in [
                format!("always {p} and ({q})"),
                format!("always ({p} and ({q}))"),
                format!("({q}) and always always {p}"),
            ] {
                let report = verify_with_options(
                    &template.replace("CLAIM", &claim),
                    solver,
                    &["--unbounded-only", "--ic3"],
                );
                assert_kind(&report, "isolated", kind);
                if kind == "counterexample" {
                    assert_eq!(report["results"][0]["replay"]["checked"], true, "{report}");
                    assert_eq!(
                        report["results"][0]["replay"]["property_violated"], true,
                        "{report}"
                    );
                }
            }
        }

        // A plain second conjunct is an invariant, not just an initial fact.
        for claim in [
            "always (all c: Counter | c.value <= 2) and (all c: Counter | c.value < 2)",
            "always ((all c: Counter | c.value <= 2) and (all c: Counter | c.value < 2))",
        ] {
            let text = source("n + 1")
                // A separately proved invariant supplies the helper's domain;
                // it adds no guard and removes no transition from the model.
                .replace(
                    "unchanged: int = 41;",
                    "unchanged: int = 41;\n  invariant nonnegative { value >= 0 }",
                )
                .replace("always all c: Counter in counters | c.value <= 2", claim);
            let report = verify_with_options(&text, solver, &["--unbounded-only", "--ic3"]);
            assert_kind(&report, "bounded", "counterexample");
            assert_concrete_trace(&report, "bounded", 2, 2);
        }
    }
}

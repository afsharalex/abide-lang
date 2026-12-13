use serde_json::Value;
use std::process::Command;

fn report(source: &str, solver: &str, bounded: bool) -> (Value, bool) {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("scope.ab");
    std::fs::write(&path, source).unwrap();
    let mut command = Command::new(env!("CARGO_BIN_EXE_abide"));
    command.arg("verify").arg(&path);
    if bounded {
        command.arg("--bounded-only");
    }
    let output = command
        .args(["--solver", solver, "--timeout", "10", "--report", "json"])
        .arg(dir.path())
        .output()
        .unwrap();
    let report: Value = serde_json::from_str(
        &std::fs::read_to_string(dir.path().join("scope.report.json"))
            .unwrap_or_else(|error| panic!("{error}: {output:?}")),
    )
    .unwrap();
    (report, output.status.success())
}

fn verdict(source: &str, solver: &str, bounded: bool, expected: &str) -> Value {
    let (report, success) = report(source, solver, bounded);
    assert_eq!(
        report["diagnostics"],
        serde_json::json!([]),
        "{source}\n{report}"
    );
    assert_eq!(report["results"].as_array().unwrap().len(), 1, "{report}");
    assert_eq!(report["results"][0]["kind"], expected, "{source}\n{report}");
    assert_eq!(
        success,
        matches!(expected, "checked" | "scene_pass"),
        "{report}"
    );
    report
}

#[test]
fn invalid_map_updates_are_rejected_before_backend_execution() {
    for solver in ["z3", "cvc5"] {
        let source = "verify update { assert Map((1, 10), (2, 20))[1 := 15][1] == 15; }";
        let (report, success) = report(source, solver, false);
        assert!(!success, "{report}");
        assert!(
            report["diagnostics"].as_array().unwrap().iter().any(|d| {
                d["severity"] == "Error"
                    && d["message"]
                        .as_str()
                        .is_some_and(|s| s.contains("update") && s.contains("expects"))
            }),
            "{report}"
        );
        assert!(report["results"].as_array().unwrap().is_empty(), "{report}");
        for (expected, kind) in [(15, "checked"), (16, "counterexample")] {
            verdict(
                &format!("verify update {{ assert Map(1, 10, 2, 20)[1 := 15][1] == {expected}; }}"),
                solver,
                false,
                kind,
            );
        }
    }
}

#[test]
fn set_membership_updates_preserve_insertion_deletion_and_other_members() {
    for solver in ["z3", "cvc5"] {
        for (claim, expected) in [
            ("3 in Set(1, 2)[3 := true]", "checked"),
            ("not (3 in Set(1, 2)[3 := true])", "counterexample"),
            ("not (3 in Set(1, 2, 3)[3 := false])", "checked"),
            ("3 in Set(1, 2, 3)[3 := false]", "counterexample"),
            ("1 in Set(1, 2, 3)[3 := false]", "checked"),
        ] {
            verdict(
                &format!("verify membership {{ assert {claim}; }}"),
                solver,
                false,
                expected,
            );
        }
    }
}

#[test]
fn unknown_collection_operations_name_the_operation_and_the_alternatives() {
    // `Seq::slice` previously surfaced as "named type `Seq` reached IR lowering".
    for (call, operation, alternative) in [
        ("Seq::slice(xs, 0, 2)", "Seq::slice", "`tail`"),
        ("Seq::reverse(xs)", "Seq::reverse", "`concat`"),
        ("Set::size(Set(1, 2))", "Set::size", "`union`"),
        ("Map::keys(Map(1, 2))", "Map::keys", "`domain`"),
    ] {
        let source = format!(
            "module Ops;\nfn f(xs: Seq<int>): bool\n  ensures true\n{{ {call} == {call} }}\n"
        );
        let (report, success) = report(&source, "z3", false);
        assert!(!success, "{source}\n{report}");
        let messages: Vec<&str> = report["diagnostics"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|d| d["severity"] == "Error")
            .map(|d| d["message"].as_str().unwrap())
            .collect();
        assert!(
            messages
                .iter()
                .any(|message| message.contains(&format!("`{operation}`"))
                    && message.contains(alternative)),
            "{source}\n{messages:?}"
        );
        assert!(
            !messages
                .iter()
                .any(|message| message.contains("reached IR lowering")),
            "{messages:?}"
        );
        assert!(report["results"].as_array().unwrap().is_empty(), "{report}");
    }
    // A known operation with the wrong number of arguments says so.
    let source =
        "module Ops;\nfn f(xs: Seq<int>): Seq<int>\n  ensures true\n{ Seq::tail(xs, 1) }\n";
    let (report, success) = report(source, "z3", false);
    assert!(!success, "{report}");
    assert!(
        report["diagnostics"]
            .as_array()
            .unwrap()
            .iter()
            .any(|d| d["message"]
                .as_str()
                .is_some_and(|m| m.contains("`Seq::tail`") && m.contains("1 argument"))),
        "{report}"
    );
}

#[test]
fn supported_collection_operations_still_verify() {
    let source = "module Ops;
fn parts(xs: Seq<int>, ys: Seq<int>): int
  requires #xs > 0
  ensures result == #xs + #ys
{ if Seq::empty(ys) { 1 + Seq::length(Seq::tail(xs)) } else { #Seq::concat(xs, ys) } }
fn first(xs: Seq<int>): int
  requires #xs > 0
  ensures result == xs[0]
{ Seq::head(xs) }
fn keys(m: Map<int, int>, k: int): bool
  ensures result == (k in m)
{ Map::has(m, k) }
";
    for solver in ["z3", "cvc5"] {
        let (report, _) = report(source, solver, false);
        assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
        let results = report["results"].as_array().unwrap();
        assert_eq!(results.len(), 3, "{report}");
        assert!(
            results.iter().all(|r| r["kind"] == "fn_contract_proved"),
            "{report}"
        );
    }
}

#[test]
fn sequence_membership_uses_values_and_checks_element_types() {
    for solver in ["z3", "cvc5"] {
        for (claim, expected) in [
            ("10 in Seq(20, 10, 10)", "checked"),
            ("0 in Seq(20, 10, 10)", "counterexample"),
            ("true in Seq(false)", "counterexample"),
            ("true in Seq()", "counterexample"),
            ("true in Seq()[..0]", "counterexample"),
            ("Seq(1) in Seq(Seq(1), Seq(2))", "checked"),
        ] {
            verdict(
                &format!("verify member {{ assert {claim}; }}"),
                solver,
                true,
                expected,
            );
        }
        if solver == "z3" {
            verdict(
                "verify signed_zero { assert 0.0f in Seq(-0.0f); }",
                solver,
                true,
                "checked",
            );
        }
        let (r, ok) = report("verify wrong { assert true in Seq(1); }", solver, true);
        assert!(
            !ok && r["results"] == serde_json::json!([])
                && r["diagnostics"].to_string().contains("sequence"),
            "{r}"
        );
    }
}

#[test]
fn sequence_slice_packet_and_symbolic_contracts() {
    for solver in ["z3", "cvc5"] {
        for body in [
            "type Byte = int { $ >= 0 and $ <= 255 }; fn header(bs: Seq<Byte>): Seq<Byte> requires #bs >= 2 ensures #result == 2 and result[0] == bs[0] and result[1] == bs[1] { bs[..2] }",
            "type Byte = int { $ >= 0 and $ <= 255 }; type Packet = Seq<Byte>; fn read(bs: Packet): int requires #bs >= 1 ensures 0 <= result and result <= 255 { bs[..1][0] }",
            "fn middle(xs: Seq<int>, i: int, j: int): Seq<int> requires 0 <= i and i <= j and j <= #xs ensures #result == j - i { xs[i..j] }",
            "fn fragment(xs: Seq<int>, lo: int, hi: int, j: int): Seq<int> requires 0 <= lo and lo <= hi and hi <= #xs requires 0 <= j and j < hi - lo ensures result[j] == xs[lo + j] { xs[lo..hi] }",
            "fn present(xs: Seq<int>, i: int): bool requires 0 <= i and i < #xs ensures result { xs[i] in xs }",
            "fn split(xs: Seq<int>, i: int): Seq<int> requires 0 <= i and i <= #xs ensures result == xs { xs[..i] <> xs[i..] }",
            "fn safe(xs: Seq<int>): Seq<int> ensures #result <= 2 { if #xs >= 2 { xs[..2] } else { xs } }",
        ] {
            let (r, ok) = report(body, solver, false);
            assert!(ok && r["results"].as_array().unwrap().len() == 1 && r["results"][0]["kind"] == "fn_contract_proved", "{body}\n{r}");
        }
        for (claim, expected) in [
            ("Seq(2, 4, 4, 6)[1..3] == Seq(4, 4)", "checked"),
            ("6 in Seq(2, 4, 4, 6)[1..3]", "counterexample"),
            ("4 in Seq(2, 4, 4, 6)[1..1]", "counterexample"),
            ("#Seq(2, 4)[2..] == 0", "checked"),
            ("Seq(2, 4)[1..][0] == 4", "checked"),
        ] {
            verdict(
                &format!("verify cut {{ assert {claim}; }}"),
                solver,
                true,
                expected,
            );
        }
    }
}

#[test]
fn sequence_slice_bounds_are_obligations_even_for_trivial_claims() {
    for solver in ["z3", "cvc5"] {
        let (r, ok) = report(
            "verify invalid { assert #Seq(1)[1..0] == 0; }",
            solver,
            false,
        );
        assert!(
            !ok && r["diagnostics"] == serde_json::json!([])
                && r["results"][0]["kind"] == "unprovable"
                && r["results"][0]["hint"]
                    .as_str()
                    .unwrap()
                    .contains("sequence slice"),
            "{r}"
        );
        let (r, ok) = report("fn eat(xs: Seq<int>): bool = true; fn lost(): bool ensures result { eat(Seq(1)[..2]) }",solver,false);
        assert!(
            !ok && r["results"][0]["kind"] == "unprovable"
                && r["results"][0]["hint"]
                    .as_str()
                    .unwrap()
                    .contains("sequence slice"),
            "{r}"
        );
        for bounds in ["-1..1", "2..1", "..3", "3..", "..-1"] {
            let (r, ok) = report(
                &format!("fn cut(): Seq<int> ensures true {{ Seq(4, 8)[{bounds}] }}"),
                solver,
                false,
            );
            assert!(
                !ok && r["diagnostics"] == serde_json::json!([])
                    && r["results"][0]["kind"] == "unprovable"
                    && r["results"].to_string().contains("slice"),
                "{r}"
            );
        }
    }
}

#[test]
fn sequence_slice_system_consumes_only_reached_valid_prefixes() {
    let model = r"
    system Packet {
      bytes: Seq<int> = Seq(10, 20, 30);
      command consume() when #bytes >= 2 = { bytes' = bytes[2..]; }
    }";
    for solver in ["z3", "cvc5"] {
        let scene = format!(
            "{model}
            scene consume_two {{ given {{ let p = Packet {{}}; }} when {{ p.consume(); }}
            then {{ assert bytes == Seq(30) and 30 in bytes and not (10 in bytes); }} }}"
        );
        verdict(&scene, solver, true, "scene_pass");
        verdict(
            &scene.replace("Seq(30)", "Seq(20)"),
            solver,
            true,
            "scene_fail",
        );
        let safety = format!(
            "{model}
            verify stays [depth: 3] {{ assume {{ let p = Packet {{}}; }}
            assert always (30 in bytes); }}"
        );
        verdict(&safety, solver, true, "checked");
        let failed = verdict(
            &safety.replace("30 in bytes", "10 in bytes"),
            solver,
            true,
            "counterexample",
        );
        let replay = &failed["results"][0]["replay"];
        assert_eq!(replay["checked"], true, "{failed}");
        assert_eq!(replay["property_violated"], true, "{failed}");
        assert_eq!(replay["steps"], 1, "{failed}");
        verdict(
            &safety.replace("#bytes >= 2", "10 in bytes"),
            solver,
            true,
            "checked",
        );
        let invalid_read = safety.replace("30 in bytes", "#bytes[..2] >= 0");
        let (r, ok) = report(&invalid_read, solver, true);
        assert!(
            !ok && r["results"][0]["kind"] == "unprovable"
                && r["results"].to_string().contains("slice"),
            "{r}"
        );
        let guarded = safety
            .replace("#bytes >= 2", "#bytes >= 2 and 10 in bytes[..2]")
            .replace("30 in bytes", "#bytes < 2 or 10 in bytes[..2]");
        verdict(&guarded, solver, true, "checked");
        let invalid_scene = scene.replace("bytes[2..]", "bytes[4..]");
        let (r, ok) = report(&invalid_scene, solver, true);
        assert!(
            !ok && r["results"][0]["kind"] == "verification_error"
                && r["results"][0]["reason"]
                    .as_str()
                    .unwrap()
                    .contains("sequence slice"),
            "{r}"
        );
        let unsafe_call = safety
            .replace("when #bytes >= 2", "")
            .replace("30 in bytes", "#bytes >= 0");
        let (r, ok) = report(&unsafe_call, solver, true);
        assert!(
            !ok && r["diagnostics"] == serde_json::json!([])
                && r["results"][0]["kind"] == "unprovable"
                && r["results"].to_string().contains("slice"),
            "{r}"
        );
    }
}

#[test]
fn sequence_slice_rejects_wrong_base_and_endpoint_types() {
    for source in [
        "Seq(1)[true..]",
        "Seq(1)[..1.0]",
        "Set(1)[..1]",
        "Map(0, 1)[0..]",
    ] {
        let (r, ok) = report(
            &format!("verify invalid {{ assert #{source} == 0; }}"),
            "z3",
            true,
        );
        assert!(
            !ok && r["results"] == serde_json::json!([])
                && r["diagnostics"].to_string().contains("sequence slice"),
            "{r}"
        );
    }
}

#[test]
fn let_membership_preserves_true_and_false_verdicts() {
    for solver in ["z3", "cvc5"] {
        for (element, expected) in [(2, "fn_contract_proved"), (3, "fn_contract_failed")] {
            let source =
                format!("fn pick(): bool ensures result = let b = ({element} in Seq(1, 2)) in b;");
            let (report, success) = report(&source, solver, false);
            assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
            assert_eq!(report["results"][0]["kind"], expected, "{report}");
            assert_eq!(success, element == 2);
        }
    }
}

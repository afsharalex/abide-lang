//! Symbolic inputs remain unbounded, even for small stores and short traces.
use serde_json::Value;
use std::process::Command;

const CPU: &str = include_str!("fixtures/collection-state/cpu.ab");
const CHANNEL: &str = include_str!("fixtures/collection-state/channel.ab");

fn check(source: &str, target: &str, solver: &str, kind: &str, depth: u64) {
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("model.ab");
    std::fs::write(&file, source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("verify")
        .arg(file)
        .args([
            "--solver",
            solver,
            "--target",
            target,
            "--timeout",
            "15",
            "--report",
            "json",
        ])
        .arg(dir.path())
        .output()
        .unwrap();
    let report: Value = serde_json::from_slice(
        &std::fs::read(dir.path().join("model.report.json"))
            .unwrap_or_else(|err| panic!("{err}: {output:?}")),
    )
    .unwrap();
    assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
    let row = report["results"]
        .as_array()
        .unwrap()
        .iter()
        .find(|r| r["name"] == target)
        .unwrap_or_else(|| panic!("{report}"));
    assert_eq!(row["kind"], kind, "{solver}: {row}");
    if kind == "proved" && target == "machine_bytes_inductive" {
        assert_eq!(row["method"], "1-induction (finite entity scope: Cpu=2)");
        assert!(row["assumptions"]
            .as_array()
            .unwrap()
            .contains(&serde_json::json!({"kind":"finite_entity_scope","entity":"Cpu","slots":2})));
        assert!(output.status.success());
        assert!(
            row["time_ms"].as_u64().unwrap() < 5_000,
            "insufficient margin inside the 15-second worker deadline: {row}"
        );
    }
    if kind == "checked" {
        assert_eq!(row["depth"], depth, "{row}");
        assert!(output.status.success(), "{output:?}");
    } else if kind == "verification_error" {
        assert_eq!(row["phase"], "scene_transition_encoding");
        assert!(
            row["reason"]
                .as_str()
                .unwrap()
                .contains("sequence update index"),
            "{row}"
        );
    } else if kind == "unprovable" && target == "length_kept" {
        assert!(
            row["hint"]
                .as_str()
                .unwrap()
                .contains("unbounded call-domain proof"),
            "{row}"
        );
    } else if kind == "unprovable" {
        assert!(
            row["hint"]
                .as_str()
                .unwrap()
                .contains("sequence update index"),
            "{row}"
        );
    } else if kind == "counterexample" {
        assert_counterexample(row, solver, target, source);
    }
}

fn assert_counterexample(row: &Value, solver: &str, target: &str, source: &str) {
    let behavior = &row["evidence"]["payload"]["payload"]["payload"]["payload"]["behavior"];
    assert_eq!(row["replay"]["checked"], true, "{solver} {target} {row}");
    assert_eq!(
        row["replay"]["property_violated"], true,
        "{solver} {target} {row}"
    );
    for state in behavior["states"].as_array().unwrap() {
        let fields = &state["entity_slots"][0]["state"]["fields"];
        for field in if target == "registers_are_bytes" {
            &["regs"][..]
        } else {
            &["wire", "rx"][..]
        } {
            assert_eq!(fields[field]["kind"], "seq", "{fields}");
        }
    }
    let steps = behavior["transitions"]
        .as_array()
        .unwrap_or_else(|| panic!("{row}"));
    let expected: &[&str] = if source.contains("mem[a := 256]") {
        &["store"]
    } else if target == "registers_are_bytes" {
        &["load_imm"]
    } else if target == "bytes_only" {
        &["send", "deliver"]
    } else {
        &["send", "dup"]
    };
    assert_eq!(steps.len(), expected.len(), "{row}");
    for (step, command) in steps.iter().zip(expected) {
        assert_eq!(step["atomic_steps"][0]["command"], *command, "{row}");
    }
    if expected == ["load_imm"] {
        assert_eq!(
            steps[0]["atomic_steps"][0]["params"][1]["value"]["value"], 256,
            "{row}"
        );
    }
}

#[test]
fn cpu_quantified_registers_and_memory() {
    for solver in ["z3", "cvc5"] {
        check(CPU, "registers_are_bytes", solver, "checked", 3);
        for bad in [
            CPU.replace("v <= 255", "v <= 256"),
            CPU.replace("mem[a := regs[s]]", "mem[a := 256]"),
        ] {
            check(&bad, "registers_are_bytes", solver, "counterexample", 3);
        }
    }
}

#[test]
fn channel_quantified_count_and_delivery() {
    for solver in ["z3", "cvc5"] {
        for (target, bad) in [
            (
                "counts_match_wire",
                CHANNEL.replace(
                    "copies(inflight, Seq::head(wire)) + 1",
                    "copies(inflight, Seq::head(wire)) + 2",
                ),
            ),
            (
                "bytes_only",
                CHANNEL.replace(
                    "Seq::concat(rx, Seq(Seq::head(wire)))",
                    "Seq::concat(rx, Seq(256))",
                ),
            ),
        ] {
            check(CHANNEL, target, solver, "checked", 4);
            check(&bad, target, solver, "counterexample", 4);
        }
    }
}

const BUFFER: &str = include_str!("fixtures/collection-state/buffer.ab");

#[test]
fn action_writes_use_proved_lengths_without_repeating_guards() {
    let cpu = CPU.replace("when #regs == 4 and ", "when ");
    assert!(!cpu.contains("when #regs"));
    for solver in ["z3", "cvc5"] {
        check(&cpu, "registers_are_bytes", solver, "checked", 3);
        check(BUFFER, "writes", solver, "checked", 2);
        for bad in [
            BUFFER.replace("i < 2", "i <= 2"),
            BUFFER.replace("i >= 0", "i >= -1"),
            BUFFER.replace("Seq(1,1)", "Seq(1)"),
        ] {
            check(&bad, "writes", solver, "unprovable", 2);
        }
    }
}

#[test]
fn action_write_domains_cover_theorems_and_scene_prefixes() {
    let bad = BUFFER
        .replace("i < 2", "i <= 2")
        .replace("w.put(1)", "w.put(2)");
    for solver in ["z3", "cvc5"] {
        check(BUFFER, "write_works", solver, "scene_pass", 0);
        check(BUFFER, "length_kept", solver, "proved", 0);
        check(&bad, "write_works", solver, "verification_error", 0);
        check(&bad, "length_kept", solver, "unprovable", 0);
    }
}

#[test]
fn cpu_two_slot_induction_without_length_guards() {
    let cpu = CPU.replace("when #regs == 4 and ", "when ");
    let source = format!(
        "{cpu}\n{}",
        include_str!("fixtures/collection-state/induction.ab")
    );
    check(&source, "machine_bytes_inductive", "z3", "proved", 0);
}

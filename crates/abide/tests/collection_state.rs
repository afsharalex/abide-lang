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
    if kind == "checked" {
        assert_eq!(row["depth"], depth, "{row}");
        assert!(output.status.success(), "{output:?}");
    } else if kind == "counterexample" {
        let behavior = &row["evidence"]["payload"]["payload"]["payload"]["payload"]["behavior"];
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

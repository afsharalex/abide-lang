use serde_json::Value;
use std::process::Command;

#[test]
fn cli_symbolic_sequence_liveness_preserves_saved_state_sorts() {
    let base = include_str!("fixtures/sequence_temporal.ab")
        .split("verify fair_drain")
        .next()
        .unwrap();
    // A real-valued field keeps this regression on the symbolic temporal path.
    let source = base.replace(
        "pending: Seq<int>",
        "marker: real = 0.0;\n  pending: Seq<int>",
    ) + r"
verify fair_snapshot {
  assume { store queues: Queue[1]; let drain = Drain { queues: queues }; fair Drain::tick; }
  assert all q: Queue | eventually q.done;
}
verify unfair {
  assume { store queues: Queue[1]; let drain = Drain { queues: queues }; }
  assert all q: Queue | eventually q.done;
}
";
    for solver in ["z3", "cvc5"] {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("saved.ab");
        std::fs::write(&path, &source).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_abide"))
            .arg("verify")
            .arg(&path)
            .args(["--solver", solver, "--timeout", "15", "--report", "json"])
            .arg(dir.path())
            .output()
            .unwrap();
        let report: Value = serde_json::from_str(
            &std::fs::read_to_string(dir.path().join("saved.report.json"))
                .unwrap_or_else(|err| panic!("{solver}: {err}: {output:?}")),
        )
        .unwrap();
        assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
        // Incompleteness must remain a reported verdict, not a native sort
        // error or false counterexample. Exhaustive fairness has its own test.
        assert!(
            report["results"]
                .as_array()
                .unwrap()
                .iter()
                .any(|r| r["name"] == "fair_snapshot"
                    && matches!(
                        r["kind"].as_str(),
                        Some("proved" | "checked" | "unprovable")
                    )),
            "{report}"
        );
        assert!(
            report["results"]
                .as_array()
                .unwrap()
                .iter()
                .any(|r| r["name"] == "unfair" && r["kind"] == "liveness_violation"),
            "{report}"
        );
        assert!(!output.status.success());
    }
}

//! QA must report the declarations faithfully, with parseable machine output.
const MODEL: &str = r#"
entity Ticket {
  id: identity
  authorization: string = "pending"
  amount: int = 0
  invariant bounded_amount { amount >= 0 }
  action issue() requires authorization == "approved" { amount' = amount + 1 }
}
entity Empty { id: identity }
system Ledger {
  open: bool = true
  invariant ledger_open { open }
  command tick() { }
}
"#;

fn qa(query: &str, json: bool) -> (i32, String) {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("model.ab"), MODEL).unwrap();
    std::fs::write(
        dir.path().join("check.qa"),
        format!("load \"model.ab\"\n{query}\n"),
    )
    .unwrap();
    let mut command = std::process::Command::new(env!("CARGO_BIN_EXE_abide"));
    command.current_dir(dir.path()).args(["qa", "check.qa"]);
    if json {
        command.args(["--format", "json"]);
    }
    let output = command.output().unwrap();
    assert!(
        output.stderr.is_empty(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    (
        output.status.code().unwrap(),
        String::from_utf8(output.stdout).unwrap(),
    )
}

#[test]
fn qa_json_preserves_quoted_contracts() {
    let (code, output) = qa("ask contracts on Ticket.issue", true);
    assert_eq!(code, 0, "{output}");
    let rows: Vec<serde_json::Value> = output
        .lines()
        .filter(|line| !line.is_empty())
        .map(|line| {
            serde_json::from_str(line).unwrap_or_else(|e| panic!("invalid QA JSON: {e}: {line}"))
        })
        .collect();
    assert_eq!(rows.len(), 1, "{output}");
    assert_eq!(
        rows[0]["names"][0],
        "requires authorization == \"approved\""
    );
    assert_eq!(rows[0]["status"], "ok");
}

#[test]
fn qa_invariants_lists_declared_entity_and_system_invariants_not_guards() {
    for (query, name, body) in [
        ("ask invariants on Ticket", "bounded_amount", "amount >= 0"),
        ("explain invariants on Ledger", "ledger_open", "open"),
    ] {
        let (code, output) = qa(query, false);
        assert_eq!(code, 0, "{output}");
        assert!(output.contains(name) && output.contains(body), "{output}");
        assert!(
            !output.contains("requires") && !output.contains("approved"),
            "{output}"
        );
        assert!(!output.contains("PROVED"), "listing is not proof: {output}");
    }
}

#[test]
fn qa_invariants_distinguishes_empty_and_unknown_owners() {
    let (_, output) = qa("ask invariants on Empty", true);
    let row: serde_json::Value = serde_json::from_str(output.trim()).unwrap();
    assert_eq!(row["names"], serde_json::json!([]), "{output}");
    let (_, output) = qa("ask invariants on Missing", true);
    let row: serde_json::Value = serde_json::from_str(output.trim()).unwrap();
    assert_eq!(row["status"], "error", "{output}");
}

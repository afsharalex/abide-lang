//! QA must report the declarations faithfully, with parseable machine output.
const MODEL: &str = r#"
entity Ticket {
  id: identity;
  authorization: string = "pending";
  amount: int = 0;
  invariant bounded_amount { amount >= 0 }
  action issue() when authorization == "approved" = { amount' = amount + 1; }
}
entity Empty { id: identity; }
system Ledger {
  open: bool = true;
  invariant ledger_open { open }
  command tick() = { }
}
"#;

fn qa(query: &str, json: bool) -> (i32, String) {
    qa_model(MODEL, query, json)
}

fn qa_model(model: &str, query: &str, json: bool) -> (i32, String) {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("model.ab"), model).unwrap();
    std::fs::write(
        dir.path().join("check.qa"),
        format!("load \"model.ab\"\n{query}\n"),
    )
    .unwrap();
    qa_script(&dir.path().join("check.qa"), json)
}

fn qa_script(path: &std::path::Path, json: bool) -> (i32, String) {
    let mut command = std::process::Command::new(env!("CARGO_BIN_EXE_abide"));
    command.arg("qa").arg(path);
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
fn qa_overlay_scheduler_emits_json_lines_and_preserves_text_counts() {
    let script = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples/task-scheduler/qa/hypotheticals.qa");
    let (code, output) = qa_script(&script, false);
    assert_eq!(code, 0);
    assert!(output.contains("  OK: abide block applied (in-memory)\n"));
    assert!(output.contains("=== QA: 2 passed, 0 failed (3 executed) ==="));
    let (code, output) = qa_script(&script, true);
    assert_eq!(code, 0);
    let rows = json_lines(&output);
    let pass = serde_json::json!({"verb":"assert", "status":"pass", "value":true});
    assert_eq!(
        rows,
        vec![
            pass.clone(),
            serde_json::json!({"verb":"abide", "status":"ok", "invalidated":0}),
            pass,
            serde_json::json!({"verb":"explain", "status":"ok", "path":[{"action":"reopen","state":"Draft"}]}),
        ]
    );
}

fn json_lines(output: &str) -> Vec<serde_json::Value> {
    output
        .lines()
        .map(|line| {
            serde_json::from_str(line).unwrap_or_else(|e| panic!("invalid JSON line {line:?}: {e}"))
        })
        .collect()
}

#[test]
fn qa_overlay_rebuild_failure_exits_nonzero_even_with_passing_assertion() {
    let model = "enum TicketStatus = Open | Closed;
        entity Ticket { identity id; status: TicketStatus = @Open; }";
    let query = "assert not cycles Ticket.status\nabide { entity Broken { status: MissingType; } }";
    let (code, output) = qa_model(model, query, true);
    assert_eq!(code, 1, "{output}");
    let rows = json_lines(&output);
    assert_eq!(rows[0]["status"], "pass");
    assert!(rows.len() >= 2);
    for error in &rows[1..] {
        assert_eq!(error["verb"], "abide");
        assert_eq!(error["status"], "error");
        assert_eq!(error["stage"], "rebuild");
    }
    assert!(output.contains("MissingType"));
}

#[test]
fn qa_contracts_keep_git_caller_obligations_and_record_updates() {
    let model = r#"type Oid = string;
struct CommitObject { message: string }
struct Repo { head: string, objects: Map<Oid, CommitObject> }
entity LocalRepository {
  identity id;
  data: Repo;
  action store_object(oid: Oid, obj: CommitObject)
    requires oid != "" and (not (oid in data.objects) or data.objects[oid] == obj) = {
    data' = data[objects := data.objects[oid := obj]];
  }
  action publish(oid: Oid) when data.head != oid requires oid != "" requires data.head != "" ensures data'.head == oid = {
    data' = data[head := oid];
  }
}
"#;
    for (action, expected) in [
        (
            "store_object",
            vec![
                "when true",
                r#"requires oid != "" and (not (oid in data.objects) or data.objects[oid] == obj)"#,
                "updates data' = data[objects := data.objects[oid := obj]]",
            ],
        ),
        (
            "publish",
            vec![
                "when data.head != oid",
                r#"requires oid != """#,
                r#"requires data.head != """#,
                "ensures data'.head == oid",
                "updates data' = data[head := oid]",
            ],
        ),
    ] {
        let query = format!("ask contracts on LocalRepository.{action}");
        let (code, output) = qa_model(model, &query, true);
        assert_eq!(code, 0, "{output}");
        let row: serde_json::Value = serde_json::from_str(&output).unwrap();
        assert_eq!(
            row,
            serde_json::json!({"verb":"ask","status":"ok","names":expected})
        );
        let (code, output) = qa_model(model, &query, false);
        assert_eq!(code, 0, "{output}");
        assert_eq!(output.lines().next(), Some(expected.join(", ").as_str()));
    }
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
    assert_eq!(rows[0]["names"][0], "when authorization == \"approved\"");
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
            !output.contains("when") && !output.contains("approved"),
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

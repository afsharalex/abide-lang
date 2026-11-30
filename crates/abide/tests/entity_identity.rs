use serde_json::Value;
use std::process::Command;

const AUTH: &str = include_str!("fixtures/auth_identity.ab");

#[test]
fn auth_lockout_cannot_lock_another_user_with_the_same_identity() {
    assert_scene(AUTH, "lockout_after_5_failures", "scene_pass");
    let mutant = AUTH.replace("assert u.status == @locked", "assert u.status == @active");
    assert_ne!(mutant, AUTH);
    assert_scene(&mutant, "lockout_after_5_failures", "scene_fail");
}

#[test]
fn intrinsic_identity_allows_shared_references_and_duplicate_business_ids() {
    let source = r"
type ExternalUserId = int;
entity User { identity key; external_id: ExternalUserId; }
entity Session { identity session_key; user_id: identity; }
system Auth(users: Store<User>, sessions: Store<Session>) {}
scene shared_references {
  given {
    store users: User[2];
    store sessions: Session[2];
    let auth = Auth { users: users, sessions: sessions };
  }
  when {}
  then {
    assert all a: User | (count b: User | b.key == a.key) == 1;
    assert all u: User | u.external_id == 7;
    assert all s: Session | exists u: User | s.user_id == u.key;
    assert all a: Session | all b: Session | a.user_id == b.user_id;
    assert all u: User | all s: Session | u.key != s.session_key;
  }
}
";
    assert_scene(source, "shared_references", "scene_pass");
    assert_scene(
        &source.replace(
            "(count b: User | b.key == a.key) == 1",
            "(count b: User | b.key == a.key) == 2",
        ),
        "shared_references",
        "scene_fail",
    );
}

#[test]
fn intrinsic_identity_is_allocated_for_created_entities() {
    let source = r"
entity User { identity key; }
system Auth(users: Store<User>) { command add() = { create User {} } }
scene created_identities {
  given { store users: User[0..2]; let auth = Auth { users: users }; }
  when { auth.add(){2}; }
  then {
    assert (count u: User | true) == 2;
    assert all a: User | (count b: User | b.key == a.key) == 1;
  }
}
";
    assert_scene(source, "created_identities", "scene_pass");
    assert_scene(
        &source.replace(
            "(count b: User | b.key == a.key) == 1",
            "(count b: User | b.key == a.key) == 2",
        ),
        "created_identities",
        "scene_fail",
    );
}

fn assert_scene(source: &str, name: &str, expected: &str) {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("auth_identity.ab");
    std::fs::write(&path, source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("verify")
        .arg(&path)
        .args([
            "--target",
            &format!("scene:{name}"),
            "--solver",
            "z3",
            "--timeout",
            "10",
            "--report",
            "json",
        ])
        .arg(dir.path())
        .output()
        .unwrap();
    let report = std::fs::read_to_string(dir.path().join("auth_identity.report.json"))
        .unwrap_or_else(|error| {
            panic!(
                "missing report: {error}; {}",
                String::from_utf8_lossy(&output.stderr)
            )
        });
    let report: Value = serde_json::from_str(&report).unwrap();
    assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
    let results = report["results"].as_array().unwrap();
    assert_eq!(results.len(), 1, "{report}");
    assert_eq!(results[0]["name"], name, "{report}");
    assert_eq!(results[0]["kind"], expected, "{report}");
    if expected == "scene_fail" {
        assert_eq!(
            results[0]["reason"],
            "scenario is unsatisfiable — no execution matches given+when+then",
            "{report}"
        );
    }
    assert_eq!(
        output.status.success(),
        expected == "scene_pass",
        "{report}"
    );
}

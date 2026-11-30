use serde_json::{json, Value};
use std::process::Command;

fn check_scene(source: &str, expected: &str) {
    for solver in ["z3", "cvc5"] {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("scene.ab");
        std::fs::write(&path, source).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_abide"))
            .arg("verify")
            .arg(&path)
            .args(["--solver", solver, "--timeout", "5", "--report", "json"])
            .arg(dir.path())
            .output()
            .unwrap();
        let report: Value = serde_json::from_str(
            &std::fs::read_to_string(dir.path().join("scene.report.json"))
                .unwrap_or_else(|error| panic!("{error}: {output:?}")),
        )
        .unwrap();
        assert_eq!(report["diagnostics"], json!([]), "{report}");
        let results = report["results"].as_array().unwrap();
        assert_eq!(results.len(), 1, "{report}");
        assert_eq!(results[0]["kind"], expected, "{solver}: {report}");
        assert_eq!(
            output.status.success(),
            expected == "scene_pass",
            "{output:?}"
        );
        if expected == "verification_error" {
            assert_eq!(results[0]["category"], "unsupported", "{report}");
            assert_eq!(results[0]["phase"], "scene_encoding", "{report}");
            assert_eq!(results[0]["backend"], solver, "{report}");
            assert!(results[0]["span"].is_object(), "{report}");
            assert!(
                results[0]["reason"]
                    .as_str()
                    .unwrap()
                    .contains("variable not found"),
                "{report}"
            );
        }
    }
}

#[test]
fn cli_scene_given_quantifiers_constrain_initial_population() {
    for (scope, predicate, expected) in [
        ("0..1", "not (exists i: Item in items | true)", "scene_pass"),
        ("1", "not (exists i: Item in items | true)", "scene_fail"),
        ("1", "all i: Item in items | i.value == 0", "scene_pass"),
        ("1", "all i: Item in items | i.value == 1", "scene_fail"),
    ] {
        check_scene(
            &format!(
                r"
module GivenQuery;
entity Item {{ value: int = 0; }}
system Items(target: Store<Item>) {{ command idle() = {{}} }}
scene selected {{
  given {{ store items: Item[{scope}];
    let sys = Items {{ target: items }};
    assume {predicate};
  }}
  when {{ sys.idle(); }}
  then {{ assert true; }}
}}
"
            ),
            expected,
        );
    }
}

#[test]
fn cli_scene_entity_equality_reports_unsupported_separately_from_unsat() {
    let source = r"
entity User { identity key; }
system Auth(users: Store<User>) {}
scene identity_equality {
  given { store users: User[2]; let auth = Auth { users: users }; }
  when {}
  then { assert all a: User | all b: User | a.key == b.key implies a == b; }
}
";
    check_scene(source, "verification_error");
    check_scene(&source.replace("a == b", "a.key == b.key"), "scene_pass");
    check_scene(&source.replace("a == b", "false"), "scene_fail");
}

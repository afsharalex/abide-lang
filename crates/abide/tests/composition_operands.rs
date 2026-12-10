//! `&`, `|`, `||`, `^|` and `->` compose steps and conditions. Applied to a
//! plain value such as an integer they have no meaning and are rejected at
//! the source boundary instead of failing inside a solver encoding.

use serde_json::Value;
use std::process::Command;

fn report(source: &str) -> (Value, bool) {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("compose.ab");
    std::fs::write(&path, source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("verify")
        .arg(&path)
        .args(["--timeout", "10", "--report", "json"])
        .arg(dir.path())
        .output()
        .unwrap();
    let report: Value = serde_json::from_str(
        &std::fs::read_to_string(dir.path().join("compose.report.json"))
            .unwrap_or_else(|error| panic!("{error}: {output:?}")),
    )
    .unwrap();
    (report, output.status.success())
}

const OPERATORS: [&str; 5] = ["&", "|", "||", "^|", "->"];

#[test]
fn composition_operators_reject_plain_value_operands() {
    for operator in OPERATORS {
        for (ty, result) in [("int", "int"), ("real", "real"), ("Seq<int>", "Seq<int>")] {
            let source = format!(
                "module Compose;\nfn f(a: {ty}, b: {ty}): {result}\n  ensures true\n{{ a {operator} b }}\n"
            );
            let (report, success) = report(&source);
            assert!(!success, "{source}\n{report}");
            assert!(
                report["diagnostics"].as_array().unwrap().iter().any(|d| {
                    d["severity"] == "Error"
                        && d["message"].as_str().is_some_and(|message| {
                            message.contains(&format!("`{operator}`"))
                                && message.contains("composes")
                        })
                }),
                "{source}\n{report}"
            );
            assert!(report["results"].as_array().unwrap().is_empty(), "{report}");
        }
    }
}

#[test]
fn composition_of_conditions_and_steps_is_unchanged() {
    // Boolean operands keep their existing verdicts.
    for operator in OPERATORS {
        let source = format!(
            "module Compose;\nfn g(p: bool, q: bool): bool\n  ensures true\n{{ p {operator} q }}\n"
        );
        let (report, _) = report(&source);
        assert_eq!(report["diagnostics"], serde_json::json!([]), "{source}");
        assert_eq!(
            report["results"][0]["kind"], "fn_contract_proved",
            "{report}"
        );
    }
    // Composing command invocations in a scene still elaborates and runs,
    // whatever the commands return.
    let source = r"module Compose;
entity Light { id: identity; on: bool = false; hits: int = 0;
  action switch() = { on' = true; }
  action tally() = { hits' = hits + 1; } }
system Room(lights: Store<Light>) {
  command switch() = { choose l: Light where true { l.switch(); } }
  command tally() -> int = { choose l: Light where true { l.tally(); } return 1; }
}
scene both {
  given { store lights: Light[1]; let room = Room { lights: lights }; let l = one Light in lights; }
  when { let a = room.switch(); let b = room.tally(); assume a -> b; }
  then { assert l.on and l.hits == 1; }
}
";
    let (report, success) = report(source);
    assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
    assert!(success, "{report}");
    assert_eq!(report["results"][0]["kind"], "scene_pass", "{report}");
}

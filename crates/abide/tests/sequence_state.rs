use serde_json::Value;
use std::process::Command;

fn verify_source(source: &str) -> Value {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("sequences.ab");
    std::fs::write(&path, source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("verify")
        .arg(path)
        .args(["--bounded-only", "--timeout", "5", "--report", "json"])
        .arg(dir.path())
        .output()
        .unwrap();
    let json: Value = serde_json::from_str(
        &std::fs::read_to_string(dir.path().join("sequences.report.json"))
            .unwrap_or_else(|err| panic!("{err}: {output:?}")),
    )
    .unwrap();
    assert_eq!(json["diagnostics"], serde_json::json!([]), "{json}");
    json
}

#[test]
fn cli_sequence_fields_preserve_types_in_action_guards_and_updates() {
    let source = r"
module SequenceState
entity Machine {
  code: Seq<int> = Seq(5, 9)
  pc: int = 0
  consumed: int = 0
  action tick() requires pc < #code {
    consumed' = code[pc]
    pc' = pc + 1
  }
}
system Runner(machines: Store<Machine>) {
  command tick() { choose m: Machine where true { m.tick() } }
}
scene reads_code {
  given {
    store machines: Machine[1]
    let runner = Runner { machines: machines }
    let m = one Machine in machines
  }
  when { runner.tick() }
  then { assert m.pc == 1 and m.consumed == 5 and #m.code == 2 }
}
";
    let report = verify_source(source);
    assert_eq!(report["results"][0]["kind"], "scene_pass", "{report}");
    for wrong in ["m.consumed == 9", "m.consumed == 5 and #m.code == 3"] {
        let report = verify_source(&source.replace("m.consumed == 5", wrong));
        assert_eq!(report["results"][0]["kind"], "scene_fail", "{report}");
        assert!(
            report["results"][0]["reason"]
                .as_str()
                .unwrap()
                .contains("unsatisfiable"),
            "{report}"
        );
    }
}

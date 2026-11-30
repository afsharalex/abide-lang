use serde_json::Value;
use std::process::Command;

#[test]
fn cli_scene_encoding_failures_are_distinct_from_unsat_and_preserve_other_results() {
    let source = r"
module SceneErrors;
fn imperative_increment(x: int): int {
  var value = x;
  value = value + 1;
  value
}
entity Counter {
  value: int = 0;
  action tick() = { value' = value + 1; }
}
entity ImperativeCounter {
  value: int = 0;
  action tick() = { value' = imperative_increment(value); }
}
system Good(counters: Store<Counter>) {
  command tick() = { choose c: Counter where true { c.tick(); } }
}
system Unsupported(counters: Store<ImperativeCounter>) {
  command tick() = { choose c: ImperativeCounter where true { c.tick(); } }
}
scene possible {
  given { store counters: Counter[1]; let runner = Good { counters: counters }; let c = one Counter in counters; }
  when { runner.tick(); }
  then { assert c.value == 1; }
}
scene impossible {
  given { store counters: Counter[1]; let runner = Good { counters: counters }; let c = one Counter in counters; }
  when { runner.tick(); }
  then { assert c.value == 2; }
}
scene unsupported {
  given { store counters: ImperativeCounter[1]; let runner = Unsupported { counters: counters }; let c = one ImperativeCounter in counters; }
  when { runner.tick(); }
  then { assert c.value == 1; }
}
";
    for solver in ["z3", "cvc5"] {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("categories.ab");
        std::fs::write(&path, source).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_abide"))
            .arg("verify")
            .arg(&path)
            .args(["--solver", solver, "--timeout", "5", "--report", "json"])
            .arg(dir.path())
            .output()
            .unwrap();
        let report: Value = serde_json::from_str(
            &std::fs::read_to_string(dir.path().join("categories.report.json"))
                .unwrap_or_else(|error| panic!("{error}: {output:?}")),
        )
        .unwrap();
        assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
        let results = report["results"].as_array().unwrap();
        let named = |name| {
            results
                .iter()
                .find(|result| result["name"] == name)
                .unwrap()
        };
        assert_eq!(named("possible")["kind"], "scene_pass", "{report}");
        assert_eq!(named("impossible")["kind"], "scene_fail", "{report}");
        let error = named("unsupported");
        assert_eq!(error["kind"], "verification_error", "{report}");
        assert_eq!(error["category"], "unsupported", "{report}");
        assert_eq!(error["phase"], "scene_transition_encoding", "{report}");
        assert_eq!(error["backend"], solver, "{report}");
        assert!(
            error["span"].is_object() && error["file"].as_str().is_some(),
            "{report}"
        );
        assert!(!output.status.success());
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            stderr.contains("ERROR") && stderr.contains("unsupported"),
            "{stderr}"
        );
    }
}

use serde_json::{json, Value};
use std::process::Command;

fn check(safety: &str, solver: &str) -> Value {
    // Strong until uses the lasso route; its deliberately trivial requirement
    // isolates whether the separate, nontrivial safety assertion is checked.
    let source = format!(
        r"
entity Switch {{ id: identity; flag: bool = false; action turn_on() = {{ flag' = true; }} }}
system Switches(switches: Store<Switch>) {{
  command turn_on() = {{ choose s: Switch where true {{ s.turn_on(); }} }}
}}
verify mixed {{
  assume {{ store switches: Switch[1]; let sys = Switches {{ switches: switches }}; }}
  assert {safety};
  assert true until true;
}}"
    );
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("mixed.ab");
    std::fs::write(&path, source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("verify")
        .arg(&path)
        .args([
            "--bounded-only",
            "--solver",
            solver,
            "--timeout",
            "10",
            "--report",
            "json",
        ])
        .arg(dir.path())
        .output()
        .unwrap();
    let report: Value = serde_json::from_str(
        &std::fs::read_to_string(dir.path().join("mixed.report.json"))
            .unwrap_or_else(|e| panic!("{e}: {output:?}")),
    )
    .unwrap();
    assert_eq!(report["diagnostics"], json!([]), "{report}");
    report["results"][0].clone()
}

#[test]
fn lasso_checks_initial_and_reachable_safety_prefixes_on_both_solvers() {
    for solver in ["z3", "cvc5"] {
        let good = check(
            "always all s: Switch | s.flag implies once (not s.flag)",
            solver,
        );
        assert_eq!(good["kind"], "checked", "{good}");
        for property in [
            "always all s: Switch | s.flag",
            "always all s: Switch | not s.flag",
        ] {
            let bad = check(property, solver);
            assert_eq!(bad["kind"], "counterexample", "{bad}");
            assert!(
                bad["evidence"].is_object(),
                "a concrete safety witness is required: {bad}"
            );
        }
    }
}

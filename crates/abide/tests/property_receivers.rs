use serde_json::Value;
use std::process::Command;

const SOURCE: &str = r"
module ReceiverSelection;
entity Item {
  identity id;
  ready: bool;
}
system Items(items: Store<Item>) {
  command noop() = { }
}
scene selected_fields {
  given {
    store items: Item[2];
    activate {a, b} in items;
    assume a.ready == true;
    assume b.ready == false;
    let sys = Items { items: items };
  }
  when { sys.noop(); }
  then { assert RECEIVER_COMPARISON; }
}
";

fn report(comparison: &str) -> Value {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("receivers.ab");
    std::fs::write(&path, SOURCE.replace("RECEIVER_COMPARISON", comparison)).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("verify")
        .arg(path)
        .args(["--solver", "z3", "--timeout", "5", "--report", "json"])
        .arg(dir.path())
        .output()
        .unwrap();
    let report_path = dir.path().join("receivers.report.json");
    let json: Value = serde_json::from_str(
        &std::fs::read_to_string(&report_path).unwrap_or_else(|err| panic!("{err}: {output:?}")),
    )
    .unwrap();
    assert_eq!(json["diagnostics"], serde_json::json!([]), "{json}");
    assert_eq!(json["results"].as_array().unwrap().len(), 1, "{json}");
    json["results"][0].clone()
}

#[test]
fn cli_property_receivers_never_borrow_an_unrelated_entity_field() {
    // The direct receivers establish satisfiable and unsatisfiable controls.
    assert_eq!(report("a.ready != b.ready")["kind"], "scene_pass");
    let impossible = report("a.ready == b.ready");
    assert_eq!(impossible["kind"], "scene_fail", "{impossible}");
    assert!(impossible["reason"]
        .as_str()
        .unwrap()
        .contains("unsatisfiable"));

    for operator in ["==", "!="] {
        let result = report(&format!(
            "(if true {{ a }} else {{ b }}).ready {operator} (if true {{ b }} else {{ a }}).ready"
        ));
        // This receiver shape is not supported by the property encoder. It
        // must report that limitation, never manufacture SAT or UNSAT by
        // substituting an arbitrary bound entity. Error-category uniformity
        // across scene routes is separately tracked by abide-egha.
        let reason = result["reason"]
            .as_str()
            .or_else(|| result["hint"].as_str());
        assert!(
            reason.is_some_and(|reason| reason.contains("unsupported field receiver")),
            "expected an explicit receiver diagnostic, got {result}"
        );
    }
}

use serde_json::Value;
use std::process::Command;

fn verify(source: &str, solver: &str) -> Value {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("record_helper.ab");
    std::fs::write(&path, source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("verify")
        .arg(&path)
        .args(["--solver", solver, "--timeout", "10", "--report", "json"])
        .arg(dir.path())
        .output()
        .unwrap();
    let report: Value = serde_json::from_slice(
        &std::fs::read(dir.path().join("record_helper.report.json"))
            .unwrap_or_else(|e| panic!("{e}: {output:?}")),
    )
    .unwrap();
    assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
    report
}

#[test]
fn cli_record_update_helpers_compose_in_scenes_without_losing_frames() {
    let source = r"struct Cell { value: int, retained: int }
fn changed(c: Cell): Cell ensures result.value == 1 and result.retained == c.retained { c[value := 1] }
entity Holder {
 identity id;
 cell: Cell = Cell { value: 0, retained: 7 };
 action change() = { cell' = changed(cell); }
}
system Editing(holders: Store<Holder>) {
 command change() = { choose h: Holder where true { h.change(); } }
}
scene edits_one_field {
 given { store holders: Holder[1]; let editing = Editing { holders: holders }; let h = one Holder in holders; }
 when { editing.change(); }
 then { assert h.cell.value == 1 and h.cell.retained == 7; }
}
";
    for solver in ["z3", "cvc5"] {
        for chained in [false, true] {
            let source = if chained {
                source.replace("c[value := 1]", "c[value := 1][retained := c.retained]")
            } else {
                source.to_owned()
            };
            for expected in [1, 2] {
                let input =
                    source.replace("h.cell.value == 1", &format!("h.cell.value == {expected}"));
                let report = verify(&input, solver);
                let results = report["results"].as_array().unwrap();
                assert_eq!(results.len(), 2, "{report}");
                let contract = results.iter().find(|r| r["name"] == "changed").unwrap();
                assert_eq!(contract["kind"], "fn_contract_proved", "{report}");
                let scene = results
                    .iter()
                    .find(|r| r["name"] == "edits_one_field")
                    .unwrap();
                assert_eq!(
                    scene["kind"],
                    if expected == 1 {
                        "scene_pass"
                    } else {
                        "scene_fail"
                    },
                    "{solver}: {report}"
                );
            }
        }
    }
}

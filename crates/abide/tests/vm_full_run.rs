use serde_json::Value;
use std::process::{Command, ExitStatus, Stdio};
use std::time::{Duration, Instant};

fn verify_vm(source: &str, solver: &str) -> (Value, ExitStatus, String) {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("vm.ab");
    std::fs::write(&path, source).unwrap();
    let stdout = std::fs::File::create(dir.path().join("stdout")).unwrap();
    let stderr = std::fs::File::create(dir.path().join("stderr")).unwrap();
    let mut child = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("verify")
        .arg(&path)
        .args(["--solver", solver, "--timeout", "15", "--report", "json"])
        .arg(dir.path())
        .stdout(Stdio::from(stdout))
        .stderr(Stdio::from(stderr))
        .spawn()
        .unwrap();
    let started = Instant::now();
    let status = loop {
        if let Some(status) = child.try_wait().unwrap() {
            break status;
        }
        if started.elapsed() > Duration::from_secs(45) {
            child.kill().unwrap();
            child.wait().unwrap();
            panic!("VM verification exceeded the wall-clock bound (including encoding)");
        }
        std::thread::sleep(Duration::from_millis(25));
    };
    let output = std::fs::read_to_string(dir.path().join("stdout")).unwrap()
        + &std::fs::read_to_string(dir.path().join("stderr")).unwrap();
    let report: Value = serde_json::from_str(
        &std::fs::read_to_string(dir.path().join("vm.report.json"))
            .unwrap_or_else(|err| panic!("{err}: {output:?}")),
    )
    .unwrap();
    assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
    (report, status, output)
}

fn vm_source() -> String {
    include_str!("fixtures/vm/vm.ab").to_owned()
        + &include_str!("fixtures/vm/full_run.ab").replace("module VM", "")
}

#[test]
fn cli_proves_general_vm_run_refinement_and_termination() {
    for solver in ["z3", "cvc5"] {
        let (report, status, output) = verify_vm(&vm_source(), solver);
        let results = report["results"].as_array().unwrap();
        for name in [
            "state_remaining",
            "tick_state",
            "execute_state",
            "resume_state",
            "reset_state",
            "run_state",
        ] {
            let result = results
                .iter()
                .find(|r| r["name"] == name || r["name"] == format!("fn_{name}"))
                .unwrap_or_else(|| panic!("missing {name}: {report}"));
            assert_eq!(result["kind"], "fn_contract_proved", "{report}");
        }
        assert!(status.success(), "{output}");
    }
}

#[test]
fn cli_rejects_vm_run_that_discards_the_final_state() {
    let source = vm_source().replace(
        "  answer\n}",
        r#"  VMState {
      code: answer.code, operands: answer.operands, pc: answer.pc,
      stack: Seq(), output: Seq(), stopped: answer.stopped, ok: answer.ok
    }
}"#,
    );
    assert_ne!(source, vm_source());
    for solver in ["z3", "cvc5"] {
        let (report, status, _) = verify_vm(&source, solver);
        assert!(!status.success(), "{report}");
        assert!(
            report["results"]
                .as_array()
                .unwrap()
                .iter()
                .any(|r| r["name"] == "run_state" && r["kind"] == "fn_contract_failed"),
            "{report}"
        );
    }
}

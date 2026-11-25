use serde_json::Value;
use std::process::Command;

fn verify(source: &str, solver: &str, extra: &[&str]) -> Value {
    verify_with_timeout(source, solver, extra, "5")
}

fn verify_with_timeout(source: &str, solver: &str, extra: &[&str], timeout: &str) -> Value {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("escrow.ab");
    std::fs::write(&path, source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("verify")
        .arg(&path)
        .args(["--solver", solver, "--timeout", timeout, "--report", "json"])
        .arg(dir.path())
        .args(extra)
        .output()
        .unwrap();
    let report: Value = serde_json::from_str(
        &std::fs::read_to_string(dir.path().join("escrow.report.json"))
            .unwrap_or_else(|e| panic!("{e}: {output:?}")),
    )
    .unwrap();
    assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
    report
}

#[test]
fn cli_rejects_nondecreasing_recursion_after_sibling_local_binding() {
    for solver in ["z3", "cvc5"] {
        for binding in ["let n = 0 in 0", "var n = 0\n0"] {
            for decreasing in [false, true] {
                let argument = if decreasing { "n - 1" } else { "n" };
                let source = format!("fn recurse(n: int): int requires n >= 0 ensures result == 0 decreases n {{ if n == 0 {{ {binding} }} else {{ recurse({argument}) }} }}");
                let report = verify(&source, solver, &[]);
                assert_eq!(
                    report["results"][0]["kind"],
                    if decreasing {
                        "fn_contract_proved"
                    } else {
                        "unprovable"
                    },
                    "{report}"
                );
                if !decreasing {
                    assert!(
                        report["results"][0]["hint"]
                            .as_str()
                            .unwrap()
                            .contains("decrease"),
                        "{report}"
                    );
                }
            }
        }
    }
}

#[test]
fn cli_checks_actual_mutated_arguments_for_recursive_termination() {
    for solver in ["z3", "cvc5"] {
        for assignment in ["k = n", "if n > 0 { k = n } else { k = 0 }"] {
            let source = format!("fn recurse(n: int): int requires n >= 0 ensures result == 0 decreases n {{ if n == 0 {{ 0 }} else {{ var k = n - 1\n{assignment}\nrecurse(k) }} }}");
            let report = verify(&source, solver, &[]);
            assert_eq!(report["results"][0]["kind"], "unprovable", "{report}");
            assert!(
                report["results"][0]["hint"]
                    .as_str()
                    .unwrap()
                    .contains("decrease"),
                "{report}"
            );
            let good = verify(&source.replace("k = n", "k = n - 1"), solver, &[]);
            assert_eq!(good["results"][0]["kind"], "fn_contract_proved", "{good}");
        }
    }
}

#[test]
fn cli_does_not_prove_recursion_using_pre_loop_argument_values() {
    let source = r"fn recurse(n: int): int
 requires n >= 0 ensures result == 0 decreases n
{ if n == 0 { 0 } else {
 var k = n - 1
 while k < n invariant k >= 0 and k <= n decreases n - k { k = k + 1 }
 recurse(k)
} }";
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver, &[]);
        assert_eq!(report["results"][0]["kind"], "unprovable", "{report}");
    }
}

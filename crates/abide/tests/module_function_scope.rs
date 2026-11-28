use serde_json::Value;
use std::process::Command;

#[test]
fn imported_function_keeps_its_defining_module_scope() {
    for solver in ["z3", "cvc5"] {
        for expected in [1, 2] {
            let dir = tempfile::tempdir().unwrap();
            std::fs::write(
                dir.path().join("library.ab"),
                "module Library\nfn hidden(): int = 1\nfn answer(): int = hidden()",
            )
            .unwrap();
            let path = dir.path().join("main.ab");
            std::fs::write(
                &path,
                format!("module Application\ninclude \"library.ab\"\nuse Library::answer\nfn hidden(): int = 2\nfn check_scope(): int ensures result == {expected} {{ answer() }}"),
            )
            .unwrap();
            let output = Command::new(env!("CARGO_BIN_EXE_abide"))
                .arg("verify")
                .arg(&path)
                .args(["--solver", solver, "--timeout", "10", "--report", "json"])
                .arg(dir.path())
                .output()
                .unwrap();
            let report: Value = serde_json::from_str(
                &std::fs::read_to_string(dir.path().join("main.report.json")).unwrap(),
            )
            .unwrap();
            assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
            let result = report["results"]
                .as_array()
                .unwrap()
                .iter()
                .find(|result| result["name"] == "check_scope")
                .unwrap();
            assert_eq!(
                result["kind"],
                if expected == 1 {
                    "fn_contract_proved"
                } else {
                    "fn_contract_failed"
                },
                "{solver}, {expected}: {report}"
            );
            assert_eq!(output.status.success(), expected == 1, "{report}");
        }
    }
}

#[test]
fn imported_function_dependencies_and_aliases_keep_identity() {
    for (library, imports, local, expression, value) in [
        (
            "const limit = 1\nfn answer(): int = limit",
            "use Library::answer",
            "const limit = 2",
            "answer()",
            1,
        ),
        (
            "fn hidden(): int = 1\nfn answer(x: int{$ >= hidden()}): int = x",
            "use Library::answer",
            "fn hidden(): int = 2",
            "answer(1)",
            1,
        ),
        (
            "fn hidden(): int = 1\nfn answer(): int = hidden()",
            "use Library::answer as first\nuse Other::answer as second",
            "fn hidden(): int = 9",
            "first() * 10 + second()",
            12,
        ),
        (
            "use Other::answer as secret\nfn answer(): int = secret()",
            "use Library::answer",
            "fn secret(): int = 9",
            "answer()",
            2,
        ),
        (
            "fn hidden(): int = 1\nfn answer(): int ensures result == hidden() { hidden() }",
            "use Library::answer",
            "fn hidden(): int = 2",
            "answer()",
            1,
        ),
    ] {
        for solver in ["z3", "cvc5"] {
            for expected in [value, value + 100] {
                let source = format!("{imports}\n{local}\nfn check_scope(): int ensures result == {expected} {{ {expression} }}");
                let (report, status) = verify_fixture(library, &source, solver);
                assert_eq!(
                    report["diagnostics"],
                    serde_json::json!([]),
                    "{source}\n{report}"
                );
                let result = report["results"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .find(|result| result["name"] == "check_scope")
                    .unwrap_or_else(|| panic!("{source}\n{report}"));
                assert_eq!(
                    result["kind"],
                    if expected == value {
                        "fn_contract_proved"
                    } else {
                        "fn_contract_failed"
                    },
                    "{solver}: {source}\n{report}"
                );
                assert_eq!(status.success(), expected == value, "{report}");
            }
        }
    }
}

fn verify_fixture(library: &str, main: &str, solver: &str) -> (Value, std::process::ExitStatus) {
    verify_fixture_in_root(library, main, solver, "module Application")
}

fn verify_fixture_in_root(
    library: &str,
    main: &str,
    solver: &str,
    root: &str,
) -> (Value, std::process::ExitStatus) {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(
        dir.path().join("library.ab"),
        format!("module Library\n{library}"),
    )
    .unwrap();
    std::fs::write(
        dir.path().join("other.ab"),
        "module Other\nfn hidden(): int = 2\nfn answer(): int = hidden()",
    )
    .unwrap();
    let path = dir.path().join("main.ab");
    std::fs::write(
        &path,
        format!("{root}\ninclude \"library.ab\"\ninclude \"other.ab\"\n{main}"),
    )
    .unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("verify")
        .arg(&path)
        .args(["--solver", solver, "--timeout", "10", "--report", "json"])
        .arg(dir.path())
        .output()
        .unwrap();
    let report = serde_json::from_str(
        &std::fs::read_to_string(dir.path().join("main.report.json")).unwrap(),
    )
    .unwrap();
    (report, output.status)
}

#[test]
fn imported_preconditions_cannot_be_weakened_by_importer_helpers() {
    for solver in ["z3", "cvc5"] {
        let (report, status) = verify_fixture(
            "fn hidden(): int = 1\nfn answer(x: int{$ >= hidden()}): int = x",
            "use Library::answer\nfn hidden(): int = 0\nfn check_scope(): int ensures result == 0 { answer(0) }",
            solver,
        );
        assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
        let result = report["results"]
            .as_array()
            .unwrap()
            .iter()
            .find(|result| result["name"] == "fn_check_scope")
            .unwrap_or_else(|| panic!("{report}"));
        // A rejected call domain uses the existing unprovable diagnostic,
        // not a counterexample to a postcondition of an undefined call.
        assert_eq!(result["kind"], "unprovable", "{report}");
        assert_eq!(
            result["hint"], "precondition of called function may not hold at this call site",
            "{report}"
        );
        assert!(
            !report["results"]
                .as_array()
                .unwrap()
                .iter()
                .any(|result| result["kind"] == "fn_contract_proved"),
            "{report}"
        );
        assert!(!status.success(), "{report}");
    }
}

#[test]
fn helper_constant_cannot_capture_a_callers_parameter() {
    for solver in ["z3", "cvc5"] {
        for (postcondition, kind) in [
            ("result == 1", "fn_contract_proved"),
            ("result == limit", "fn_contract_failed"),
        ] {
            let main = format!("const limit = 1\nfn read_limit(): int = limit\nfn check_scope(limit: int): int ensures {postcondition} {{ read_limit() }}");
            let (report, status) = verify_fixture("", &main, solver);
            assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
            let result = report["results"]
                .as_array()
                .unwrap()
                .iter()
                .find(|result| result["name"] == "check_scope")
                .unwrap_or_else(|| panic!("{report}"));
            assert_eq!(result["kind"], kind, "{report}");
            assert_eq!(status.success(), kind == "fn_contract_proved", "{report}");
        }
    }
}

#[test]
fn unnamed_root_cannot_capture_imported_helpers() {
    for (library, local) in [
        (
            "fn hidden(): int = 1\nfn answer(): int = hidden()",
            "fn hidden(): int = 2",
        ),
        (
            "const hidden = 1\nfn answer(): int = hidden",
            "const hidden = 2",
        ),
        (
            "fn hidden(): int = 1\nfn answer(): int ensures result == hidden() { hidden() }",
            "fn hidden(): int = 2",
        ),
    ] {
        for solver in ["z3", "cvc5"] {
            for expected in [1, 2] {
                let source = format!("use Library::answer\n{local}\nfn check_scope(): int ensures result == {expected} {{ answer() }}");
                let (report, status) = verify_fixture_in_root(library, &source, solver, "");
                assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
                let result = report["results"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .find(|result| result["name"] == "check_scope")
                    .unwrap_or_else(|| panic!("{report}"));
                assert_eq!(
                    result["kind"],
                    if expected == 1 {
                        "fn_contract_proved"
                    } else {
                        "fn_contract_failed"
                    },
                    "{solver}, {library}, expected {expected}: {report}"
                );
                assert_eq!(status.success(), expected == 1, "{report}");
            }
        }
    }
}

#[test]
fn unnamed_root_cannot_weaken_imported_preconditions() {
    for solver in ["z3", "cvc5"] {
        let (report, status) = verify_fixture_in_root(
            "fn hidden(): int = 1\nfn answer(x: int{$ >= hidden()}): int = x",
            "use Library::answer\nfn hidden(): int = 0\nfn check_scope(): int ensures result == 0 { answer(0) }",
            solver, "",
        );
        assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
        let result = report["results"]
            .as_array()
            .unwrap()
            .iter()
            .find(|result| result["name"] == "fn_check_scope")
            .unwrap_or_else(|| panic!("{report}"));
        assert_eq!(result["kind"], "unprovable", "{report}");
        assert_eq!(
            result["hint"], "precondition of called function may not hold at this call site",
            "{report}"
        );
        assert!(!status.success(), "{report}");
    }
}

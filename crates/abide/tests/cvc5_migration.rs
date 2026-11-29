//! Native API errors must be recoverable evidence failures, never process aborts.
use abide::verify::solver::{AbideSolver, Cvc5Backend, SatResult, SolverBackend, SolverFamily};
use std::process::Command;

#[test]
fn malformed_cvc5_operations_return_errors_without_terminating_the_caller() {
    let output = Command::new(std::env::current_exe().unwrap())
        .args(["--exact", "cvc5_native_failure_child", "--nocapture"])
        .env("ABIDE_NATIVE_ERROR_CHILD", "1")
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "native error killed the caller: {output:?}"
    );
    assert!(String::from_utf8_lossy(&output.stdout).contains("structured native errors retained"));
}

#[test]
fn cvc5_native_failure_child() {
    if std::env::var_os("ABIDE_NATIVE_ERROR_CHILD").is_none() {
        return;
    }
    let ctx = Cvc5Backend::context_new();
    // Deliberately malformed adapter input: term construction and assertion
    // each cross the real C API. No injected error or parser failure here.
    let integer = Cvc5Backend::int_lit(&ctx, 1);
    let invalid = Cvc5Backend::bool_not(&ctx, &integer);
    let solver = AbideSolver::<Cvc5Backend>::new();
    solver.assert(&invalid);
    assert!(
        matches!(solver.check(), SatResult::Error(error) if error.backend == SolverFamily::Cvc5)
    );

    let solver = AbideSolver::<Cvc5Backend>::new();
    solver.assert(&integer);
    assert!(
        matches!(solver.check(), SatResult::Error(error) if error.backend == SolverFamily::Cvc5)
    );
    // A fresh well-formed session must still work after both native failures.
    let clean = AbideSolver::<Cvc5Backend>::new();
    clean.assert(Cvc5Backend::bool_const(&ctx, true));
    assert_eq!(clean.check(), SatResult::Sat);
    println!("structured native errors retained");
}

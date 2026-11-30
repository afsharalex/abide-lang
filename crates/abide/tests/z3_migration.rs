//! Native construction failures must reach the public API as errors.
use abide::verify::smt;
use abide::verify::solver::{AbideSolver, SatResult, SolverBackend, Z3Backend};
use std::process::Command;

#[test]
fn malformed_z3_datatype_returns_error_without_terminating_the_caller() {
    let output = Command::new(std::env::current_exe().unwrap())
        .args(["--exact", "z3_native_failure_child", "--nocapture"])
        .env("ABIDE_Z3_ERROR_CHILD", "1")
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "native failure escaped: {output:?}"
    );
    assert!(String::from_utf8_lossy(&output.stdout).contains("structured Z3 error retained"));
}

#[test]
fn z3_native_failure_child() {
    if std::env::var_os("ABIDE_Z3_ERROR_CHILD").is_none() {
        return;
    }
    // Actual native datatype construction, not a parser or injected failure.
    let result = smt::datatype_builder_finish(smt::datatype_builder("NoConstructors"));
    assert!(matches!(result, Err(error) if error.contains("Z3") && error.contains("datatype")));
    let clean = AbideSolver::<Z3Backend>::new();
    clean.assert(Z3Backend::bool_const(&(), true));
    assert_eq!(clean.check(), SatResult::Sat);
    println!("structured Z3 error retained");
}

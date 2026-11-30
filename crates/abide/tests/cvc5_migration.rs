//! Native API errors must be recoverable evidence failures, never process aborts.
use abide::ir::types::{IRRecordField, IRType, IRVariant};
use abide::verify::solver::{AbideSolver, Cvc5Backend, SatResult, SolverBackend, SolverFamily};
use std::process::Command;

#[test]
fn malformed_cvc5_operations_return_errors_without_terminating_the_caller() {
    // Each child must survive native teardown, not merely print success before
    // an intermittent heap failure. Keep the fresh processes serial and small.
    for attempt in 0..32 {
        let mut child = Command::new(std::env::current_exe().unwrap());
        child
            .args(["--exact", "cvc5_native_failure_child", "--nocapture"])
            .env("ABIDE_NATIVE_ERROR_CHILD", "1");
        // On macOS the freed error-string allocation can remain writable and
        // hide the fault. GuardMalloc makes the native use-after-free fail at
        // its source. Only this small test child uses the diagnostic allocator.
        #[cfg(target_os = "macos")]
        child.env("DYLD_INSERT_LIBRARIES", "/usr/lib/libgmalloc.dylib");
        let output = child.output().unwrap();
        assert!(
            output.status.success(),
            "native error killed the caller on attempt {attempt}: {output:?}"
        );
        assert!(
            String::from_utf8_lossy(&output.stdout).contains("structured native errors retained")
        );
    }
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

    // Exercise the facade's owning context and datatype caches as well as the
    // direct adapter. A fix limited to CVC5_CONTEXT leaves these behind.
    abide::verify::solver::set_active_solver_family(SolverFamily::Cvc5).unwrap();
    let truth = abide::verify::smt::bool_const(true);
    let facade = abide::verify::smt::AbideSolver::new();
    facade.assert(truth);
    assert_eq!(facade.check(), SatResult::Sat);
    abide::verify::smt::map_option_sort(&IRType::Int).unwrap();
    abide::verify::smt::tuple_sort(&[IRType::Int]).unwrap();
    abide::verify::smt::enum_sort("TeardownEnum", &[IRVariant::simple("Ready")]).unwrap();
    abide::verify::smt::record_sort(
        "TeardownRecord",
        &[IRRecordField {
            name: "value".into(),
            ty: IRType::Int,
        }],
    )
    .unwrap();
    println!("structured native errors retained");
}

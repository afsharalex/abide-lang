use super::*;

#[test]
fn linked_versions_require_a_working_native_solver() {
    let error = failure_probe::with_failure("solver_new", native_versions).unwrap_err();
    assert_eq!(error.backend, SolverFamily::Cvc5);
    assert_eq!(error.operation, "solver_new");
    assert_eq!(native_versions().unwrap(), ("5.4.1.0", "1.4.2".into()));
}

#[test]
fn z3_native_version_matches_the_pinned_source_release() {
    assert_eq!(z3::full_version(), "5.4.1.0");
}

#[test]
fn z3_native_datatype_error_is_recoverable() {
    let empty = Z3Backend::datatype_builder_new(&(), "NoConstructors");
    assert!(matches!(Z3Backend::datatype_builder_finish(&(), empty),
        Err(error) if error.backend == SolverFamily::Z3 && error.operation == "datatype"));
    let valid = Z3Backend::datatype_builder_variant(
        &(),
        Z3Backend::datatype_builder_new(&(), "ValidAfterError"),
        "Unit",
        vec![],
    );
    let datatype = Z3Backend::datatype_builder_finish(&(), valid).unwrap();
    assert_eq!(datatype.variants.len(), 1);
}

#[test]
fn z3_native_pop_underflow_returns_a_backend_error() {
    let backend = Z3Backend::solver_new(&()).unwrap();
    // Bypass the facade's depth guard to exercise the actual native API.
    let result = backend.solver_pop();
    assert!(
        matches!(result, Err(error) if error.backend == SolverFamily::Z3 && error.operation == "pop")
    );
}

#[test]
fn malformed_native_datatype_returns_a_backend_error() {
    let ctx = Cvc5Backend::context_new();
    let empty = Cvc5Backend::datatype_builder_new(&ctx, "NoConstructors");
    let result = Cvc5Backend::datatype_builder_finish(&ctx, empty);
    assert!(matches!(result, Err(error) if error.backend == SolverFamily::Cvc5));
}

fn session_controls<B: SolverBackend>() {
    let ctx = B::context_new();
    let solver = AbideSolver::<B>::new();
    solver.set_timeout(234);
    failure_probe::with_failure("timeout", || solver.set_timeout(987));
    assert_eq!(solver.configured_timeout_ms(), Some(234));
    assert!(matches!(
        solver.check(),
        SatResult::Error(BackendError {
            operation: "timeout",
            ..
        })
    ));

    let solver = AbideSolver::<B>::new();
    solver.push();
    solver.assert(B::bool_const(&ctx, false));
    assert_eq!(solver.check(), SatResult::Unsat);
    failure_probe::with_failure("pop", || solver.pop());
    // Neither a second pop nor a new timeout can revive a failed session.
    solver.pop();
    solver.set_timeout(50);
    assert!(matches!(
        solver.check(),
        SatResult::Error(BackendError {
            operation: "pop",
            ..
        })
    ));
    assert!(solver.try_get_model().is_err());

    let solver = AbideSolver::<B>::new();
    solver.pop();
    assert!(matches!(
        solver.check(),
        SatResult::Error(BackendError {
            operation: "pop",
            ..
        })
    ));

    let solver = AbideSolver::<B>::new();
    solver.push();
    solver.assert(B::bool_const(&ctx, false));
    assert_eq!(solver.check(), SatResult::Unsat);
    solver.pop();
    assert_eq!(solver.check(), SatResult::Sat);
    assert!(solver.try_get_model().unwrap().is_some());
}

#[test]
fn backend_failed_pop_invalidates_reuse_and_timeout_metadata_is_transactional() {
    session_controls::<Z3Backend>();
    session_controls::<Cvc5Backend>();
}

#[test]
fn backend_failure_scopes_do_not_leak_between_runs() {
    let _outer = FailureScope::enter();
    let solver = AbideSolver::<Z3Backend>::new();
    failure_probe::with_failure("assert", || solver.assert(Z3Bool::from_bool(false)));
    assert!(pending_error().is_some());
    {
        let _inner = FailureScope::enter();
        assert!(pending_error().is_none());
    }
    assert_eq!(pending_error().unwrap().operation, "assert");
}

#[test]
fn interrupted_push_cannot_return_sat_for_a_contradiction() {
    let solver = AbideSolver::<Z3Backend>::new();
    let x = Z3Bool::new_const("interrupt_x");
    solver.assert(&x);
    // Reproduce a context deadline firing after a different check has ended.
    z3::Context::thread_local().handle().interrupt();
    solver.push();
    solver.assert(x.not());
    let result = solver.check();
    assert!(
        matches!(result, SatResult::Error(ref e) if e.operation == "push"),
        "{result:?}"
    );
    assert!(solver.try_get_model().is_err());
    assert_eq!(solver.depth.get(), 0);
}

#[test]
fn z3_backend_propagates_native_push_cancellation() {
    let backend = Z3Backend::solver_new(&()).unwrap();
    backend.solver_assert(&Z3Bool::new_const("base")).unwrap();
    z3::Context::thread_local().handle().interrupt();
    let error = backend.solver_push().unwrap_err();
    assert_eq!(error.operation, "push");
    assert!(error.message.contains("cancel"), "{error}");
}

#[test]
fn z3_timeout_keeps_the_next_incremental_scope_usable() {
    let expensive = AbideSolver::<Z3Backend>::new();
    let pigeons: Vec<_> = (0..32)
        .map(|i| Z3Int::new_const(format!("pigeon_{i}")))
        .collect();
    for pigeon in &pigeons {
        expensive.assert(pigeon.ge(0));
        expensive.assert(pigeon.lt(31));
    }
    expensive.assert(Z3Int::distinct(&pigeons.iter().collect::<Vec<_>>()));
    assert!(
        matches!(expensive.check_with_limits(SolverLimits::from_timeout_ms(1)),
        SatResult::Unknown(reason) if reason.contains("timeout") || reason.contains("canceled"))
    );

    let next = AbideSolver::<Z3Backend>::new();
    let x = Z3Bool::new_const("next_x");
    next.assert(&x);
    next.push();
    next.assert(x.not());
    assert_eq!(next.check(), SatResult::Unsat);
    next.pop();
    assert_eq!(next.check(), SatResult::Sat);
}

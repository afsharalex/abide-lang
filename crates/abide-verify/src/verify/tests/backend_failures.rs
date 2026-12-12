use super::*;

#[test]
fn backend_failed_assertion_never_certifies_a_function_or_its_dependent() {
    let ir = lower_source_file(
        "backend_failure.ab",
        r"
        fn identity(n: int): int ensures result == n { n }
        fn caller(n: int): int ensures result == n { identity(n) }
    ",
    );
    for family in [SolverFamily::Z3, SolverFamily::Cvc5] {
        let config = short_solver_regression_config();
        let results = solver::failure_probe::with_failure("assert", || {
            verify_all_single(
                &ir,
                &config,
                family,
                family,
                SolverFamily::Z3,
                &mut ignore_verification_stream_event,
            )
        });
        assert!(
            results.iter().any(|result| matches!(result,
            VerificationResult::VerificationError { reason, .. }
                if reason.contains("assert"))),
            "expected a backend failure, got {results:?}"
        );
        assert!(
            !results
                .iter()
                .any(|result| matches!(result, VerificationResult::FnContractProved { .. })),
            "failed proof leaked to caller: {results:?}"
        );
    }
}

fn run_fault(source: &str, operation: &'static str, family: SolverFamily) {
    let ir = lower_source_file("backend_failure.ab", source);
    let config = short_solver_regression_config();
    let mut events = Vec::new();
    let results = solver::failure_probe::with_failure(operation, || {
        verify_all_single(
            &ir,
            &config,
            family,
            family,
            SolverFamily::Z3,
            &mut |event| events.push(event.clone()),
        )
    });
    assert!(results.iter().any(|result| matches!(result,
        VerificationResult::VerificationError { category: VerificationErrorCategory::BackendFailure, reason, .. }
        if reason.contains(operation))), "{operation} on {family:?}: {results:?}");
    assert!(!results.iter().any(has_evidence), "{results:?}");
    for event in events {
        if let VerificationStreamEvent::ResultReady { result } = event {
            assert!(!has_evidence(&result), "stream leaked evidence: {result:?}");
        }
    }
    // A later independent run must recover; failures are not global state.
    let clean = lower_source_file(
        "clean_backend.ab",
        "fn identity(n: int): int ensures result == n { n }",
    );
    let results = verify_all_single(
        &clean,
        &config,
        family,
        family,
        SolverFamily::Z3,
        &mut ignore_verification_stream_event,
    );
    assert!(
        results
            .iter()
            .any(|result| matches!(result, VerificationResult::FnContractProved { .. })),
        "{results:?}"
    );
}

#[test]
fn backend_lifecycle_failures_never_become_proofs_or_counterexamples() {
    for family in [SolverFamily::Z3, SolverFamily::Cvc5] {
        for operation in ["new", "term", "assert", "push", "timeout", "check"] {
            run_fault(
                "fn identity(n: int): int ensures result == n { n }",
                operation,
                family,
            );
        }
        for operation in ["pop", "model", "model_read"] {
            run_fault(
                "fn wrong(n: int): int ensures result == n { n + 1 }",
                operation,
                family,
            );
        }
    }
}

#[test]
fn backend_datatype_failure_cannot_replace_a_record_with_a_placeholder() {
    for family in [SolverFamily::Z3, SolverFamily::Cvc5] {
        run_fault("struct FailureCell { n: int } fn cell(c: FailureCell): FailureCell ensures result == c { c }", "datatype", family);
    }
}

#[test]
fn backend_failures_are_reported_by_focused_function_verification() {
    let ir = lower_source_file(
        "focused_failure.ab",
        "fn identity(n: int): int ensures result == n { n }",
    );
    let results = solver::failure_probe::with_failure("assert", || {
        verify_function_contracts_only(&ir, &short_solver_regression_config())
    });
    assert!(
        matches!(
            results.as_slice(),
            [VerificationResult::VerificationError {
                category: VerificationErrorCategory::BackendFailure,
                ..
            }]
        ),
        "{results:?}"
    );
}

fn has_evidence(result: &VerificationResult) -> bool {
    matches!(
        result,
        VerificationResult::Proved { .. }
            | VerificationResult::Checked { .. }
            | VerificationResult::Counterexample { .. }
            | VerificationResult::FnContractProved { .. }
            | VerificationResult::FnContractFailed { .. }
            | VerificationResult::ScenePass { .. }
            | VerificationResult::SceneFail { .. }
    )
}

const FAILURE_SIBLINGS: &str = "
fn aaa(n: int): int ensures result == n { n }
fn bbb(n: int): int ensures result == n { aaa(n) }
fn ccc(n: int): int ensures result == n { n }
fn plain(n: int): int { n }
";

#[test]
fn backend_failure_reports_each_contract_in_results_and_stream() {
    let ir = lower_source_file("siblings.ab", FAILURE_SIBLINGS);
    for family in [SolverFamily::Z3, SolverFamily::Cvc5] {
        let mut events = vec![];
        let results = solver::failure_probe::with_failure("assert", || {
            verify_all_single(
                &ir,
                &short_solver_regression_config(),
                family,
                family,
                SolverFamily::Z3,
                &mut |e| {
                    if let VerificationStreamEvent::ResultReady { result } = e {
                        events.push(result.name().to_string());
                    }
                },
            )
        });
        assert_eq!(results.len(), 3, "{results:?}");
        assert_eq!(
            events,
            results
                .iter()
                .map(|r| r.name().to_owned())
                .collect::<Vec<_>>()
        );
        assert!(
            matches!(&results[0],VerificationResult::VerificationError{category:VerificationErrorCategory::BackendFailure,reason,..} if reason.contains("assert"))
        );
        let mut names = vec![];
        for (idx, r) in results.iter().enumerate() {
            names.push(r.name().trim_start_matches("fn_"));
            if idx > 0 {
                assert!(
                    matches!(r,VerificationResult::Unprovable{hint,span:Some(_),..} if hint.contains("not checked")&&hint.contains("backend")),
                    "{r:?}"
                );
            }
        }
        names.sort();
        assert_eq!(names, ["aaa", "bbb", "ccc"]);
        let clean = verify_all_single(
            &ir,
            &short_solver_regression_config(),
            family,
            family,
            SolverFamily::Z3,
            &mut ignore_verification_stream_event,
        );
        assert_eq!(clean.len(), 3);
        assert!(clean
            .iter()
            .all(|r| matches!(r, VerificationResult::FnContractProved { .. })));
    }
}

#[test]
fn backend_failure_marks_remaining_batch_members_unchecked() {
    let ir = lower_source_file("batch.ab", FAILURE_SIBLINGS);
    let _scope = solver::FailureScope::enter();
    let vctx = context::VerifyContext::from_ir(&ir);
    let defs = defenv::DefEnv::from_ir(&ir);
    let mut results = Vec::new();
    solver::failure_probe::with_failure("assert", || {
        fn_verify::verify_fn_contracts(
            &ir,
            &vctx,
            &defs,
            &short_solver_regression_config(),
            None,
            &mut |r| results.push(r),
        )
    });
    assert_eq!(results.len(), 3, "{results:?}");
    assert!(results[1..].iter().all(
        |r| matches!(r,VerificationResult::Unprovable{hint,..} if hint.contains("not checked"))
    ));
}

//! Function contract verification — ensures/requires, Hoare-logic loops,
//! termination, recursive call encoding.

#![allow(clippy::collapsible_match)]

use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet};
use std::panic::{self, AssertUnwindSafe};
use std::time::Instant;

use crate::ir::types::{IRExpr, IRFunction, IRProgram};

use super::context::VerifyContext;
use super::defenv;
#[allow(clippy::wildcard_imports)]
use super::encode::*;
use super::smt::{self, AbideSolver, Bool, SatResult, SmtValue};
#[allow(clippy::wildcard_imports)]
use super::walkers::*;
use super::{remaining_budget_ms, verification_timeout_hint, VerificationResult, VerifyConfig};

// ── Thread-local accumulators ───────────────────────────────────────

/// Global counter for generating fresh post-loop variable names.
static LOOP_VAR_COUNTER: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

// Thread-local accumulator for ensures constraints from recursive self-calls.
// When encode_recursive_self_call creates a fresh result variable, it also
// encodes the function's ensures clauses (with actual args + result var
// substituted) and pushes them here. The caller asserts them on the main solver.
thread_local! {
    static RECURSIVE_CALL_CONSTRAINTS: RefCell<Vec<RecursiveFact>> =
        const { RefCell::new(Vec::new()) };
    static FN_SOLVER_TIMEOUT_MS: Cell<u64> = const { Cell::new(0) };
    static FN_TYPE_DOMAINS: RefCell<Vec<Bool>> = const { RefCell::new(Vec::new()) };
    static PARTIAL_LOOP_REACH: RefCell<Vec<Bool>> = const { RefCell::new(Vec::new()) };
    static SELF_CALL_REACH: RefCell<Vec<Bool>> = const { RefCell::new(Vec::new()) };
}

pub(super) fn clear_native_thread_state() {
    let _ = RECURSIVE_CALL_CONSTRAINTS.try_with(|items| items.borrow_mut().clear());
    let _ = FN_TYPE_DOMAINS.try_with(|items| items.borrow_mut().clear());
    let _ = PARTIAL_LOOP_REACH.try_with(|items| items.borrow_mut().clear());
    let _ = SELF_CALL_REACH.try_with(|items| items.borrow_mut().clear());
    let _ = LAMBDA_AXIOMS.try_with(|items| items.borrow_mut().clear());
}

/// Try the larger SMT domain first: UNSAT there is also a proof over source
/// values. Only a non-proof needs the full typed domain (which may quantify
/// over sequence indices). Never publish an unconstrained SAT countermodel.
pub(super) fn check_with_fn_domains(solver: &AbideSolver) -> SatResult {
    let first = solver.check();
    if first == SatResult::Unsat {
        return first;
    }
    let domains = FN_TYPE_DOMAINS.with(|domains| domains.borrow().clone());
    if domains.is_empty() {
        return first;
    }
    for domain in domains {
        solver.assert(domain);
    }
    solver.check()
}

#[derive(Clone)]
struct RecursiveFact {
    formula: Bool,
    frame: Option<IndexFrame>,
}

#[derive(Clone)]
struct IndexFrame {
    reached: Bool,
    env: HashMap<String, SmtValue>,
    clause: IRExpr,
}

fn take_recursive_call_constraints() -> Vec<RecursiveFact> {
    RECURSIVE_CALL_CONSTRAINTS.with(|v| std::mem::take(&mut *v.borrow_mut()))
}

fn set_fn_solver_timeout_ms(timeout_ms: u64) {
    FN_SOLVER_TIMEOUT_MS.with(|cell| cell.set(timeout_ms));
}

pub(super) fn new_timed_solver() -> AbideSolver {
    let solver = AbideSolver::new();
    let timeout_ms = FN_SOLVER_TIMEOUT_MS.with(Cell::get);
    if timeout_ms > 0 {
        solver.set_timeout(timeout_ms);
    }
    solver
}

fn fn_solver_timeout_ms(config: &VerifyConfig, deadline: Option<Instant>) -> u64 {
    remaining_budget_ms(deadline)
        .map(|remaining| {
            if config.induction_timeout_ms == 0 {
                remaining
            } else {
                config.induction_timeout_ms.min(remaining)
            }
        })
        .unwrap_or(config.induction_timeout_ms)
}

type RecursiveCallSite = (
    Vec<Bool>,
    Vec<IRExpr>,
    HashMap<String, SmtValue>,
    Option<crate::span::Span>,
);

#[derive(Clone, Copy)]
pub(super) struct FnBodyCtx<'a> {
    fn_requires: &'a [IRExpr],
    extra_assumptions: &'a [Bool],
    self_fn: Option<&'a IRFunction>,
    self_measures: Option<&'a [SmtValue]>,
    vctx: &'a VerifyContext,
    defs: &'a defenv::DefEnv,
}

impl<'a> FnBodyCtx<'a> {
    fn precheck(self) -> PrecheckCtx<'a> {
        PrecheckCtx {
            fn_requires: self.fn_requires,
            extra_assumptions: self.extra_assumptions,
            self_fn: self.self_fn,
            self_measures: self.self_measures,
        }
    }

    fn loop_vc(self) -> LoopVcCtx<'a> {
        LoopVcCtx {
            fn_requires: self.fn_requires,
            extra_assumptions: self.extra_assumptions,
            vctx: self.vctx,
            defs: self.defs,
        }
    }
}

#[derive(Clone, Copy)]
struct LoopVcCtx<'a> {
    fn_requires: &'a [IRExpr],
    extra_assumptions: &'a [Bool],
    vctx: &'a VerifyContext,
    defs: &'a defenv::DefEnv,
}

struct RecursiveCallSearch<'a, 'b> {
    fn_name: &'a str,
    params: &'a [(String, crate::ir::types::IRType)],
    vctx: &'a VerifyContext,
    defs: &'a defenv::DefEnv,
    path_conds: &'b mut Vec<Bool>,
    call_sites: &'b mut Vec<RecursiveCallSite>,
}

#[derive(Clone)]
enum ProofFact {
    Definition(Bool),
    TailIdentity(Bool),
}

// Thread-local accumulator for definitional facts: lambda axioms and guarded
// ground equations of already-proved terminating recursive functions.
// When a lambda is encoded as a Z3 uninterpreted function, its
// definitional axiom (forall params. f(params) == body) is pushed here.
// The caller asserts them on the main solver.
thread_local! {
    static LAMBDA_AXIOMS: RefCell<Vec<ProofFact>> =
        const { RefCell::new(Vec::new()) };
}

pub(super) fn push_lambda_axiom(axiom: Bool) {
    LAMBDA_AXIOMS.with(|v| v.borrow_mut().push(ProofFact::Definition(axiom)));
}

pub(super) fn push_tail_identity(identity: Bool) {
    LAMBDA_AXIOMS.with(|v| v.borrow_mut().push(ProofFact::TailIdentity(identity)));
}

/// Get a copy of all accumulated lambda axioms (non-destructive).
/// Every solver that may encounter lambda applications needs these.
pub(super) fn clone_lambda_axioms() -> Vec<Bool> {
    LAMBDA_AXIOMS.with(|v| {
        v.borrow()
            .iter()
            .map(|fact| match fact {
                ProofFact::Definition(term) | ProofFact::TailIdentity(term) => term.clone(),
            })
            .collect()
    })
}

/// Clear all accumulated lambda axioms (call between verification targets).
pub(super) fn clear_lambda_axioms() {
    LAMBDA_AXIOMS.with(|v| v.borrow_mut().clear());
}

/// Assert all accumulated lambda axioms on a solver.
/// Call this on every fresh VC solver (assert, loop, precondition checks).
pub(super) fn assert_lambda_axioms_on(solver: &AbideSolver) {
    for axiom in &clone_lambda_axioms() {
        solver.assert(axiom);
    }
}

// Facts generated while proving a function may include induction hypotheses.
// They must leave scope on success, error, and unwind. Proved contracts are
// published separately through the definition registry, never this accumulator.
struct FunctionProofFacts;

impl Drop for FunctionProofFacts {
    fn drop(&mut self) {
        clear_lambda_axioms();
        take_recursive_call_constraints();
        FN_TYPE_DOMAINS.with(|domains| domains.borrow_mut().clear());
        super::recursive::clear_pending_unfolds();
        PARTIAL_LOOP_REACH.with(|guards| guards.borrow_mut().clear());
        SELF_CALL_REACH.with(|guards| guards.borrow_mut().clear());
    }
}

// Definitions and induction hypotheses created for arbitrary loop-iteration
// states belong to those side obligations. Re-encoding the post-loop invariant
// supplies the facts needed by the enclosing contract, without unrelated VCs.
struct LoopProofFacts {
    lambdas: Vec<ProofFact>,
    recursive: Vec<RecursiveFact>,
}

impl LoopProofFacts {
    fn enter() -> Self {
        Self {
            lambdas: LAMBDA_AXIOMS.with(|facts| facts.borrow().clone()),
            recursive: RECURSIVE_CALL_CONSTRAINTS.with(|facts| facts.borrow().clone()),
        }
    }
}

impl Drop for LoopProofFacts {
    fn drop(&mut self) {
        LAMBDA_AXIOMS.with(|facts| *facts.borrow_mut() = std::mem::take(&mut self.lambdas));
        RECURSIVE_CALL_CONSTRAINTS
            .with(|facts| *facts.borrow_mut() = std::mem::take(&mut self.recursive));
    }
}

/// Optional generated lemmas use the ordinary contract and well-founded
/// self-call checker. This entry point is invoked between source obligations,
/// never inside an active caller proof. No generated fact survives failure.
pub(super) fn verify_inferred_contract(
    function: &IRFunction,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
) -> bool {
    struct Timeout(u64);
    impl Drop for Timeout {
        fn drop(&mut self) {
            set_fn_solver_timeout_ms(self.0);
        }
    }
    let previous = FN_SOLVER_TIMEOUT_MS.with(Cell::get);
    let _timeout = Timeout(previous);
    set_fn_solver_timeout_ms(if previous == 0 {
        200
    } else {
        previous.min(200)
    });
    matches!(
        panic::catch_unwind(AssertUnwindSafe(|| verify_single_fn_contract(
            function, vctx, defs
        ))),
        Ok(Ok(()))
    )
}

// ── Top-level fn contract verification ──────────────────────────────

///
/// For each fn with non-empty `ensures` and no `prop_target` (i.e., not a prop):
/// - Declare Z3 variables for each parameter
/// - Assert requires as assumptions
/// - Assert NOT(ensures[result:= body]) and check for counterexample
/// - UNSAT = postcondition holds; SAT = counterexample
pub(super) fn verify_fn_contracts(
    ir: &IRProgram,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    config: &VerifyConfig,
    deadline: Option<Instant>,
    emit: &mut dyn FnMut(VerificationResult),
) {
    let required = super::recursive::required_function_names(ir, config);
    let functions: HashMap<_, _> = ir.functions.iter().map(|f| (f.name.as_str(), f)).collect();
    let mut unavailable = std::collections::HashSet::new();
    let mut blocked_constants = std::collections::HashSet::new();
    for group in super::recursive::groups(ir) {
        let members: Vec<_> = group
            .iter()
            .filter(|n| required.contains(*n))
            .map(|n| functions[n.as_str()])
            .collect();
        if members.is_empty() {
            continue;
        }
        let unavailable_dependency = if unavailable.is_empty() {
            None
        } else {
            members
                .iter()
                .flat_map(|f| super::recursive::function_dependencies(f))
                .filter(|n| unavailable.contains(n))
                .min()
        };
        let initializer = members.iter().find(|f| defs.is_computed_constant(&f.name));
        let blocked = if blocked_constants.is_empty() {
            None
        } else {
            members
                .iter()
                .flat_map(|f| super::recursive::function_dependencies(f))
                .filter(|n| blocked_constants.contains(n))
                .min()
        };
        let reason = if let Some(constant) = initializer {
            if let Some(name) = &unavailable_dependency {
                Some(format!("constant depends on unproved definition '{name}'"))
            } else {
                defs.constant_error(&constant.name).map(str::to_owned)
            }
        } else {
            blocked.map(|name| format!("depends on unproved constant definition '{name}'"))
        };
        if let Some(hint) = reason {
            for member in members {
                unavailable.insert(member.name.clone());
                blocked_constants.insert(member.name.clone());
                emit(VerificationResult::Unprovable {
                    name: format!("fn_{}", member.name),
                    hint: hint.clone(),
                    assumptions: Vec::new(),
                    span: member.span,
                    file: member.file.clone(),
                });
            }
            continue;
        }
        if members.len() == 1 {
            let mut failed = unavailable_dependency.is_some();
            verify_function_batch(&members, vctx, defs, config, deadline, &mut |result| {
                failed |= !matches!(result, VerificationResult::FnContractProved { .. });
                emit(result);
            });
            if failed {
                unavailable.insert(members[0].name.clone());
                if initializer.is_some() {
                    blocked_constants.insert(members[0].name.clone());
                }
            }
            continue;
        }
        if let Some(dependency) =
            unavailable_dependency.filter(|_| super::solver::pending_error().is_none())
        {
            for member in &members {
                unavailable.insert(member.name.clone());
                emit(VerificationResult::Unprovable {
                    name: format!("fn_{}", member.name),
                    hint: format!(
                        "mutually recursive group depends on unproved function '{dependency}'"
                    ),
                    assumptions: Vec::new(),
                    span: member.span,
                    file: member.file.clone(),
                });
            }
            continue;
        }
        let mut results = Vec::new();
        verify_function_batch(&members, vctx, defs, config, deadline, &mut |r| {
            results.push(r)
        });
        let succeeded = results.len() == members.len()
            && results
                .iter()
                .all(|r| matches!(r, VerificationResult::FnContractProved { .. }))
            && super::solver::pending_error().is_none()
            && remaining_budget_ms(deadline) != Some(0);
        let mut publication = Err("mutually recursive group has an unproved obligation".to_owned());
        if succeeded {
            let staged = defs.clone();
            publication = members
                .iter()
                .try_for_each(|member| super::recursive::register(member, &staged));
            if publication.is_ok() {
                let registered = staged.recursive_functions.borrow();
                let mut target = defs.recursive_functions.borrow_mut();
                for member in &members {
                    target.insert(member.name.clone(), registered[&member.name].clone());
                }
            }
        }
        if publication.is_err() {
            unavailable.extend(group);
        }
        for result in results {
            if let (
                Err(reason),
                VerificationResult::FnContractProved {
                    name, span, file, ..
                },
            ) = (&publication, &result)
            {
                emit(VerificationResult::Unprovable {
                    name: format!("fn_{name}"),
                    hint: reason.clone(),
                    assumptions: Vec::new(),
                    span: *span,
                    file: file.clone(),
                });
            } else {
                emit(result);
            }
        }
    }
}

pub(super) const BACKEND_BLOCKED: &str =
    "not checked because a previous function encountered a solver backend failure";

fn verify_function_batch(
    members: &[&IRFunction],
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    config: &VerifyConfig,
    deadline: Option<Instant>,
    emit: &mut dyn FnMut(VerificationResult),
) {
    for &func in members {
        // Skip props (system-level properties, not fn contracts)
        if func.prop_target.is_some() {
            continue;
        }

        // Skip fns without ensures clauses AND without assert/assume/sorry/todo.
        // Functions with assert must be verified even without ensures — the
        // assert itself is a verification obligation. Functions with sorry or
        // todo should report ADMITTED even without ensures.
        let has_asserts = body_contains_assert(&func.body);
        let admitted_stub = if body_contains_sorry(&func.body) {
            Some("sorry")
        } else if body_contains_todo(&func.body) {
            Some("todo")
        } else {
            None
        };
        let mutual = defs.mutual_members.contains_key(&func.name);
        let recursive = mutual || super::recursive::is_recursive(func);
        if func.ensures.is_empty()
            && !has_asserts
            && admitted_stub.is_none()
            && !recursive
            && !func.is_atomic_computation
            && !defs.is_computed_constant(&func.name)
        {
            continue;
        }

        // A native failure poisons the run. Keep reporting the remaining
        // obligations without touching the backend or publishing summaries.
        if super::solver::pending_error().is_some() {
            emit(VerificationResult::Unprovable {
                name: format!("fn_{}", func.name),
                hint: BACKEND_BLOCKED.to_owned(),
                assumptions: Vec::new(),
                span: func.span,
                file: func.file.clone(),
            });
            continue;
        }
        if matches!(remaining_budget_ms(deadline), Some(0)) {
            emit(VerificationResult::Unprovable {
                assumptions: Vec::new(),
                name: format!("fn_{}", func.name),
                hint: verification_timeout_hint(config),
                span: func.span,
                file: func.file.clone(),
            });
            continue;
        }
        set_fn_solver_timeout_ms(fn_solver_timeout_ms(config, deadline));
        // Sorry/todo in body: admit the entire proof obligation — postcondition,
        // termination, everything — without attempting any verification.
        // Sorry means "I know this is unproved" (like Lean's sorry or Agda's
        // postulate); todo is the same scoped admission with a different
        // disclosure. Checked before termination so recursive bodies don't
        // report spurious termination failures.
        if let Some(keyword) = admitted_stub {
            emit(VerificationResult::FnContractAdmitted {
                name: func.name.clone(),
                reason: format!("{keyword} in body"),
                time_ms: 0,
                span: func.span,
                file: func.file.clone(),
            });
            continue;
        }

        if recursive && !func.decreases.as_ref().is_some_and(|dec| !dec.star) {
            emit(VerificationResult::Unprovable {
                assumptions: Vec::new(),
                name: format!("fn_{}", func.name),
                hint: "recursive induction requires a proved termination measure".to_owned(),
                span: func.span,
                file: func.file.clone(),
            });
            continue;
        }

        clear_lambda_axioms();
        take_recursive_call_constraints();
        FN_TYPE_DOMAINS.with(|domains| domains.borrow_mut().clear());

        // Functions with postconditions check domain/decrease and guarded
        // recursive hypotheses jointly in the body VC below. Termination-only
        // functions retain the conservative call-site traversal.
        let mut termination_failed = false;
        if let Some(ref dec) = func.decreases {
            if !mutual && !dec.star && func.ensures.is_empty() {
                let start = Instant::now();
                let term_result = panic::catch_unwind(AssertUnwindSafe(|| {
                    verify_fn_termination(func, vctx, defs)
                }))
                .unwrap_or_else(|payload| {
                    Err(FnContractError::EncodingError(
                        super::internal_verifier_hint(
                            "checking function termination",
                            &super::panic_message(payload),
                        ),
                    ))
                });
                let _time_ms = elapsed_ms(&start);
                if let Err(err) = term_result {
                    let (hint, obligation_span) = err.into_message_and_span();
                    emit(VerificationResult::Unprovable {
                        assumptions: Vec::new(),
                        name: format!("fn_{}", func.name),
                        hint,
                        span: obligation_span.or(func.span),
                        file: func.file.clone(),
                    });
                    termination_failed = true;
                }
            }
        }

        // Skip postcondition verification if termination failed — the
        // recursive-call ensures assumptions are unsound without valid
        // termination + callee preconditions at recursive call sites.
        if termination_failed {
            continue;
        }

        let start = Instant::now();
        let result = panic::catch_unwind(AssertUnwindSafe(|| {
            verify_single_fn_contract(func, vctx, defs)
        }))
        .unwrap_or_else(|payload| {
            Err(FnContractError::EncodingError(
                super::internal_verifier_hint(
                    "verifying function contract",
                    &super::panic_message(payload),
                ),
            ))
        });
        if let Some(error) = super::solver::pending_error() {
            emit(
                super::backend_failure_result(&func.name, &error)
                    .with_source(func.span, func.file.clone()),
            );
            continue;
        }
        let has_assume = body_contains_assume(&func.body);
        // A postcondition proved under a loop exit assumption says nothing
        // about whether that exit is reached. Keep failures and admissions
        // intact, and stop before publishing any total computation evidence.
        if result.is_ok() && !has_assume && !super::summaries::every_loop_has_measure(&func.body) {
            emit(VerificationResult::Unprovable {
                name: format!("fn_{}", func.name),
                hint: "partial correctness only: loop termination was not proved. Supply a non-wildcard `decreases` measure for every loop.".to_owned(),
                assumptions: Vec::new(),
                span: func.span,
                file: func.file.clone(),
            });
            continue;
        }
        if recursive && !mutual && result.is_ok() && !has_assume {
            if let Err(reason) = super::recursive::register(func, defs) {
                emit(VerificationResult::Unprovable {
                    assumptions: Vec::new(),
                    name: func.name.clone(),
                    hint: reason,
                    span: func.span,
                    file: func.file.clone(),
                });
                continue;
            }
            if remaining_budget_ms(deadline) != Some(0) {
                if let Some(summary) = super::recursive::infer_fold_idempotence(func, vctx, defs) {
                    let mut strengthened = func.clone();
                    strengthened.ensures.push(summary);
                    if let Err(reason) = super::recursive::register(&strengthened, defs) {
                        emit(VerificationResult::Unprovable {
                            assumptions: Vec::new(),
                            name: func.name.clone(),
                            hint: reason,
                            span: func.span,
                            file: func.file.clone(),
                        });
                        continue;
                    }
                }
            }
        }
        // A checked contract becomes reusable only after its own complete proof.
        // An unencodable signature publishes nothing: callers then report the
        // missing summary instead of reusing an unchecked contract.
        if !recursive && result.is_ok() && !has_assume && super::summaries::eligible(func, defs) {
            let _unpublished_on_error = super::summaries::register(func, defs);
        }
        if !recursive && result.is_ok() && !has_assume && remaining_budget_ms(deadline) != Some(0) {
            defs.register_checked_computation(&func.name);
            vctx.defs.register_checked_computation(&func.name);
            set_fn_solver_timeout_ms(fn_solver_timeout_ms(config, deadline));
            // Optional exactness certification must never convert a solver
            // error, unknown, admission or timeout into a transition fact.
            if let Ok(Some(body)) = panic::catch_unwind(AssertUnwindSafe(|| {
                super::exact_helpers::prove(func, vctx, defs)
            })) {
                if super::solver::pending_error().is_none() {
                    defs.register_exact_helper(&func.name, body.clone());
                    vctx.defs.register_exact_helper(&func.name, body);
                }
            }
        }
        if let Some(error) = super::solver::pending_error() {
            emit(
                super::backend_failure_result(&func.name, &error)
                    .with_source(func.span, func.file.clone()),
            );
            continue;
        }
        let time_ms = elapsed_ms(&start);
        let vr = match result {
            Ok(()) if has_assume => VerificationResult::FnContractAdmitted {
                name: func.name.clone(),
                reason: "assume in body".to_owned(),
                time_ms,
                span: func.span,
                file: func.file.clone(),
            },
            Ok(()) => VerificationResult::FnContractProved {
                name: func.name.clone(),
                time_ms,
                span: func.span,
                file: func.file.clone(),
            },
            Err(FnContractError::Counterexample(ce)) => VerificationResult::FnContractFailed {
                name: func.name.clone(),
                counterexample: ce,
                span: func.span,
                file: func.file.clone(),
            },
            Err(err) => {
                let (hint, obligation_span) = err.into_message_and_span();
                VerificationResult::Unprovable {
                    assumptions: Vec::new(),
                    name: format!("fn_{}", func.name),
                    hint,
                    span: obligation_span.or(func.span),
                    file: func.file.clone(),
                }
            }
        };

        emit(vr);
    }
}

/// Error from fn contract verification.
pub(super) enum FnContractError {
    /// Counterexample: parameter assignments that violate the ensures clause.
    Counterexample(Vec<(String, String)>),
    /// Encoding error: couldn't translate the expression to Z3.
    EncodingError(String),
    /// Encoding or proof error tied to a more specific obligation span.
    SpannedEncodingError {
        message: String,
        span: Option<crate::span::Span>,
    },
}

impl FnContractError {
    fn spanned(message: impl Into<String>, span: Option<crate::span::Span>) -> Self {
        Self::SpannedEncodingError {
            message: message.into(),
            span,
        }
    }

    pub(super) fn into_message_and_span(self) -> (String, Option<crate::span::Span>) {
        match self {
            Self::EncodingError(message) => (message, None),
            Self::SpannedEncodingError { message, span } => (message, span),
            Self::Counterexample(_) => unreachable!("counterexamples are handled separately"),
        }
    }
}

impl From<String> for FnContractError {
    fn from(message: String) -> Self {
        let span = take_fn_precondition_failure_span();
        if span.is_some() {
            Self::spanned(message, span)
        } else {
            Self::EncodingError(message)
        }
    }
}

/// Verify a single function's ensures clauses against its body.
///
/// For `fn f(x: Int, y: Int): Int requires P ensures Q = body`:
/// Check: ∀ x, y. P(x, y) → Q[result:= body(x, y)]
/// Negated: ∃ x, y. P(x, y) ∧ ¬Q[result:= body(x, y)]
/// UNSAT = proved, SAT = counterexample
pub(super) fn verify_single_fn_contract(
    func: &crate::ir::types::IRFunction,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
) -> Result<(), FnContractError> {
    let entry = defs.get(&func.name).ok_or_else(|| {
        FnContractError::EncodingError(format!("function '{}' not found in DefEnv", func.name))
    })?;
    verify_contract_of(func, &entry.params, &entry.body, vctx, defs)
}

/// Prove claims that call proved recursive functions.
///
/// The claims are checked as the postconditions of a function with no
/// parameters whose body is `true`. They therefore get what a function
/// contract gets: each call's precondition is an obligation, the callee's
/// proved contract is available, and its definition is unfolded on demand.
pub(super) fn verify_claims_as_contract(
    name: &str,
    claims: Vec<IRExpr>,
    span: Option<crate::span::Span>,
    file: Option<String>,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    config: &VerifyConfig,
) -> Result<(), FnContractError> {
    let body = IRExpr::Lit {
        ty: crate::ir::types::IRType::Bool,
        value: crate::ir::types::LitVal::Bool { value: true },
        span,
    };
    let claim = crate::ir::types::IRFunction {
        is_nullary_fn: false,
        is_atomic_computation: false,
        name: name.to_owned(),
        ty: crate::ir::types::IRType::Bool,
        body: body.clone(),
        prop_target: None,
        requires: Vec::new(),
        ensures: claims,
        decreases: None,
        span,
        file,
    };
    clear_lambda_axioms();
    take_recursive_call_constraints();
    FN_TYPE_DOMAINS.with(|domains| domains.borrow_mut().clear());
    set_fn_solver_timeout_ms(fn_solver_timeout_ms(config, None));
    panic::catch_unwind(AssertUnwindSafe(|| {
        verify_contract_of(&claim, &[], &body, vctx, defs)
    }))
    .unwrap_or_else(|payload| {
        Err(FnContractError::EncodingError(
            super::internal_verifier_hint("proving lemma", &super::panic_message(payload)),
        ))
    })
}

// Select symbolic roots only for the optional proof pass. The ordinary
// termination check must independently establish a strict decrease.
fn structural_root(measure: &IRExpr) -> Option<&str> {
    use crate::ir::types::IRType;
    match measure {
        IRExpr::Var {
            name,
            ty: IRType::Enum { .. },
            ..
        } => Some(name),
        IRExpr::Card { expr, .. } => match expr.as_ref() {
            IRExpr::Var {
                name,
                ty: IRType::Seq { .. },
                ..
            } => Some(name),
            _ => None,
        },
        _ => None,
    }
}

// Integer induction can traverse an enum with fuel, or produce a sequence
// from the measured integer. Select equations for the input only. The
// hypothesis still requires the original domain and decrease checks.
fn numeric_roots<'a>(
    func: &'a IRFunction,
    params: &'a [(String, crate::ir::types::IRType)],
) -> impl Iterator<Item = &'a str> {
    use crate::ir::types::IRType;
    fn produces_sequence(expr: &IRExpr, measure: &str) -> bool {
        if matches!(expr, IRExpr::App {arg: Some(arg), ty: IRType::Seq { .. }, ..}
            if matches!(arg.as_ref(), IRExpr::Var {name, ..} if name == measure))
        {
            return true;
        }
        let mut found = false;
        expr.for_each_child(&mut |child| found = found || produces_sequence(child, measure));
        found
    }
    let measure = func
        .decreases
        .as_ref()
        .and_then(|d| match d.measures.as_slice() {
            [IRExpr::Var {
                name,
                ty: IRType::Int,
                ..
            }] => Some(name.as_str()),
            _ => None,
        });
    let producer = measure.filter(|m| func.ensures.iter().any(|e| produces_sequence(e, m)));
    params.iter().filter_map(move |(name, ty)| {
        (measure.is_some()
            && (matches!(ty, IRType::Enum { .. }) || producer == Some(name.as_str())))
        .then_some(name.as_str())
    })
}

fn verify_contract_of(
    func: &crate::ir::types::IRFunction,
    params: &[(String, crate::ir::types::IRType)],
    body: &IRExpr,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
) -> Result<(), FnContractError> {
    let structural = func
        .decreases
        .as_ref()
        .is_some_and(|d| d.measures.iter().any(|m| structural_root(m).is_some()))
        || numeric_roots(func, params).next().is_some();
    if structural && verify_contract_attempt(func, params, body, vctx, defs, true).is_ok() {
        return Ok(());
    }
    verify_contract_attempt(func, params, body, vctx, defs, false)
}

/// For a generated field domain followed by an exact input equality,
/// evaluate the domain at the concrete value. The equality itself remains
/// asserted on the symbolic parameter. Never pull an equality across a
/// user precondition, or use it to justify its own construction.
fn fixed_domain_input(requires: &[IRExpr]) -> Option<(&str, &IRExpr)> {
    fn literal(e: &IRExpr) -> bool {
        match e {
            IRExpr::Lit { .. } => true,
            IRExpr::Ctor { args, .. } => args.iter().all(|(_, arg)| literal(arg)),
            IRExpr::SeqLit { elements, .. } => elements.iter().all(literal),
            IRExpr::MapLit { entries, .. } => entries.iter().all(|(k, v)| literal(k) && literal(v)),
            _ => false,
        }
    }
    let [IRExpr::Match {
        scrutinee, arms, ..
    }, IRExpr::BinOp {
        op, left, right, ..
    }] = requires
    else {
        return None;
    };
    let IRExpr::Var { name, .. } = &**left else {
        return None;
    };
    if op == "OpEq"
        && matches!(&**scrutinee, IRExpr::Var { name: n, .. } if n == name)
        && matches!(&**right, IRExpr::Ctor { .. })
        && literal(right)
        && arms.iter().any(generated_domain_arm)
    {
        Some((name, right))
    } else {
        None
    }
}

// Split an induction goal on the constructor of its input. The ranking
// measure can be the input itself or a separate fuel counter.
// Fields (including recursive children) and all other arguments
// stay symbolic. Use the complement for the last case so the proof covers
// the whole domain even without assuming disjoint or exhaustive testers.
fn prove_by_constructor(
    facts: &[&Bool],
    root: &smt::Dynamic,
    base: Option<Bool>,
    vctx: &VerifyContext,
    goal: &Bool,
) -> bool {
    let sort = smt::dynamic_sort(root);
    let Some(dt) = vctx.adt_sorts.values().find(|dt| dt.sort() == sort) else {
        return false;
    };
    if dt.variants.len() < 2 {
        return false;
    }
    let timeout = FN_SOLVER_TIMEOUT_MS.with(Cell::get);
    let mut rest = smt::bool_const(true);
    let mut cases = Vec::from_iter(base);
    for ctor in dt.variants.iter().take(dt.variants.len() - 1) {
        let Some(case) = smt::dynamic_as_bool(&smt::func_decl_apply(&ctor.tester, &[root])) else {
            return false;
        };
        cases.push(case);
    }
    for case in cases.into_iter().map(Some).chain(std::iter::once(None)) {
        let solver = new_timed_solver();
        solver.set_timeout(if timeout == 0 { 500 } else { timeout.min(500) });
        solver.assert(&rest);
        if let Some(case) = case {
            solver.assert(&case);
            rest = smt::bool_and(&[&rest, &smt::bool_not(&case)]);
        }
        solver.assert(smt::bool_not(goal));
        for fact in facts {
            solver.assert(*fact);
        }
        let result = check_with_fn_domains(&solver);
        if result != SatResult::Unsat {
            return false;
        }
    }
    true
}

// For a universal postcondition, a fresh, unrestricted index is an arbitrary
// witness for its negation. A recursive call may provide the corresponding
// fact at that index or one earlier (a tail). These are consequences of the
// original guarded hypothesis, never bounds on the sequence or its indices.
fn index_instance(
    clause: &IRExpr,
    env: &HashMap<String, SmtValue>,
    index: &smt::Int,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
) -> Option<Bool> {
    let IRExpr::Forall {
        var,
        domain: crate::ir::types::IRType::Int,
        body,
        ..
    } = clause
    else {
        return None;
    };
    // Re-encode only local data expressions. In particular, don't unfold a
    // helper or introduce new proof facts while attempting this shortcut.
    fn local_term(expr: &IRExpr, var: &str, env: &HashMap<String, SmtValue>) -> bool {
        match expr {
            IRExpr::Lit { .. } => true,
            IRExpr::Var { name, .. } => name == var || env.contains_key(name),
            IRExpr::BinOp { .. }
            | IRExpr::IfElse { .. }
            | IRExpr::Card { .. }
            | IRExpr::Index { .. }
            | IRExpr::UnOp { .. } => {
                let mut local = true;
                expr.for_each_child(&mut |child| local &= local_term(child, var, env));
                local
            }
            _ => false,
        }
    }
    if !local_term(body, var, env) {
        return None;
    }
    let mut scope = env.clone();
    scope.insert(var.clone(), SmtValue::Int(index.clone()));
    encode_pure_expr(body, &scope, vctx, defs)
        .ok()?
        .to_bool()
        .ok()
}

fn verify_contract_attempt(
    func: &IRFunction,
    params: &[(String, crate::ir::types::IRType)],
    body: &IRExpr,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    structural: bool,
) -> Result<(), FnContractError> {
    let solver = new_timed_solver();

    // Clear lambda axioms from any prior verification target
    clear_lambda_axioms();
    clear_fn_precondition_failure_span();
    take_recursive_call_constraints();
    let _proof_facts = FunctionProofFacts;
    super::recursive::clear_pending_unfolds();
    PARTIAL_LOOP_REACH.with(|guards| guards.borrow_mut().clear());
    SELF_CALL_REACH.with(|guards| guards.borrow_mut().clear());

    // Create Z3 variables for each parameter (using vctx for ADT-encoded enums)
    let mut env: HashMap<String, SmtValue> = HashMap::new();
    let mut domains = Vec::new();
    for (name, ty) in params {
        let var = make_z3_var_ctx(name, ty, Some(vctx)).map_err(FnContractError::EncodingError)?;
        super::harness::append_value_enum_domains(vctx, ty, &var, &mut domains)?;
        env.insert(name.clone(), var);
    }
    FN_TYPE_DOMAINS.with(|slot| *slot.borrow_mut() = domains);
    let _structural_scope = structural.then(|| {
        let roots = func
            .decreases
            .iter()
            .flat_map(|d| &d.measures)
            .filter_map(structural_root)
            .chain(numeric_roots(func, params))
            .filter_map(|name| env.get(name).map(SmtValue::to_dynamic))
            .collect();
        super::recursive::structural_scope(roots)
    });
    let entry_env = env.clone();

    // Freeze type domains and requires before parameters can mutate.
    let mut entry_assumptions = Vec::new();
    if smt::uses_nested_collections() {
        if let Some((name, literal)) = fixed_domain_input(&func.requires) {
            let context = PrecheckCtx {
                fn_requires: &[],
                extra_assumptions: &[],
                self_fn: None,
                self_measures: None,
            };
            let value = encode_pure_expr_checked(literal, &entry_env, vctx, defs, &context)?;
            env.insert(name.to_owned(), value);
        }
    }
    for req in &func.requires {
        let context = PrecheckCtx {
            fn_requires: &[],
            extra_assumptions: &entry_assumptions,
            self_fn: None,
            self_measures: None,
        };
        let bindings = if entry_assumptions.is_empty() {
            &env
        } else {
            &entry_env
        };
        let req_val = encode_pure_expr_checked(req, bindings, vctx, defs, &context)?;
        let req_bool = req_val.to_bool().map_err(FnContractError::EncodingError)?;
        solver.assert(&req_bool);
        entry_assumptions.push(req_bool);
    }

    let entry_has_abstract_calls = super::recursive::has_pending_unfolds();

    // Encode the body using the imperative-aware encoder.
    // This handles While loops via Hoare-logic:
    // - Verifies loop invariant init/preservation/termination as side conditions
    // - Accumulates post-loop constraints (invariant ∧ ¬cond), properly guarded
    // by branch conditions when inside if/else
    // - Updates env with fresh post-loop variables
    // Freeze the ranking tuple before assignments or shadowing. Hypotheses
    // become available only for calls strictly below this entry tuple.
    let self_measures =
        if defs.mutual_members.contains_key(&func.name) || super::recursive::is_recursive(func) {
            let dec = func
                .decreases
                .as_ref()
                .filter(|dec| !dec.star)
                .ok_or_else(|| {
                    FnContractError::EncodingError(
                        "recursive induction requires a proved termination measure".to_owned(),
                    )
                })?;
            Some(
                dec.measures
                    .iter()
                    .map(|m| encode_pure_expr(m, &env, vctx, defs))
                    .collect::<Result<Vec<_>, _>>()?,
            )
        } else {
            None
        };
    let mut solver_constraints = Vec::new();
    let body_ctx = FnBodyCtx {
        fn_requires: &[],
        extra_assumptions: &entry_assumptions,
        self_fn: Some(func),
        self_measures: self_measures.as_deref(),
        vctx,
        defs,
    };
    let body_val = encode_fn_body(body, &mut env, &mut solver_constraints, body_ctx)?;

    // Assert accumulated constraints (post-loop invariants, branch-guarded)
    for c in &solver_constraints {
        solver.assert(c);
    }

    // Assert ensures constraints from recursive self-calls (modular reasoning).
    // These assume the function's postcondition holds for recursive calls,
    // which is sound because proves the postcondition by induction.
    let recursive_facts = take_recursive_call_constraints();
    let recursive_constraints: Vec<_> = recursive_facts.iter().map(|f| f.formula.clone()).collect();
    for c in &recursive_constraints {
        solver.assert(c);
    }

    // A proof of the postcondition also requires a value of the declared
    // result sort. Check actual solver sorts, including collection parameters,
    // independently of frontend annotations and before assuming any ensures.
    if matches!(body_val, SmtValue::Func(_)) {
        return Err(FnContractError::EncodingError(
            "function-valued results are not supported in contract verification".to_owned(),
        ));
    }
    let actual_sort = smt::dynamic_sort(&body_val.to_dynamic());
    let expected_sort = smt::ir_type_to_sort(&extract_return_type(&func.ty))?;
    if actual_sort != expected_sort {
        return Err(FnContractError::EncodingError(format!(
            "function result type mismatch: expected {}, found {}",
            smt::sort_name(&expected_sort),
            smt::sort_name(&actual_sort)
        )));
    }
    env.insert("result".to_owned(), body_val);

    // Assert negation of ensures: looking for counterexample to postcondition
    let mut ensures_bools = Vec::new();
    let mut post_assumptions = entry_assumptions.clone();
    post_assumptions.extend(solver_constraints.iter().cloned());
    let post_context = PrecheckCtx {
        fn_requires: &[],
        extra_assumptions: &post_assumptions,
        self_fn: None,
        self_measures: None,
    };
    for ens in &func.ensures {
        let ens_val = encode_pure_expr_checked(ens, &env, vctx, defs, &post_context)
            .map_err(FnContractError::from)?;
        let ens_bool = ens_val.to_bool().map_err(FnContractError::EncodingError)?;
        ensures_bools.push(ens_bool);
    }

    let ensures_refs: Vec<&Bool> = ensures_bools.iter().collect();
    let all_ensures = smt::bool_and(&ensures_refs);

    // Assert lambda definitional axioms AFTER all encoding (body + ensures).
    // Lambdas may appear in either body or ensures; all their axioms must be
    // available before the solver check.
    if structural {
        super::recursive::unfold_pending_symbolic_calls(vctx, defs, &mut 64)?;
    }
    let axioms = clone_lambda_axioms();
    for axiom in &axioms {
        solver.assert(axiom);
    }

    // A closed quantified expression has a single source input, (). If its
    // postcondition is inconsistent even without assumptions, UNSAT is an
    // independent proof of failure at that input. This polarity matters for
    // quantified arrays: finding a model for the negation can be expensive.
    // Exclude partial admissions and all auxiliary assumptions from this path.
    if params.is_empty()
        && func.requires.is_empty()
        && matches!(body, IRExpr::Exists { .. } | IRExpr::Forall { .. })
        && total_logic_expression(body)
        && func.ensures.iter().all(total_logic_expression)
        && solver_constraints.is_empty()
        && recursive_constraints.is_empty()
        && axioms.is_empty()
        && !super::recursive::has_pending_unfolds()
    {
        let dual = new_timed_solver();
        let timeout = FN_SOLVER_TIMEOUT_MS.with(Cell::get);
        dual.set_timeout(if timeout == 0 { 100 } else { timeout.min(100) });
        dual.assert(&all_ensures);
        if dual.check() == SatResult::Unsat {
            return Err(FnContractError::Counterexample(Vec::new()));
        }
    }

    // Solvers can spend their structural budget decomposing unrelated stack
    // tails across match arms. Try the full goal per constructor without
    // those redundant identities. Only UNSAT in every case can prove it.
    // The ordinary attempts below retain all facts and all diagnostics.
    if structural {
        let enum_input = params.iter().find_map(|(name, ty)| match ty {
            crate::ir::types::IRType::Enum { .. } => entry_env.get(name),
            _ => None,
        });
        if let Some(SmtValue::Dynamic(root)) = enum_input {
            let definitions: Vec<_> = LAMBDA_AXIOMS.with(|slot| {
                slot.borrow()
                    .iter()
                    .filter_map(|fact| match fact {
                        ProofFact::Definition(term) => Some(term.clone()),
                        ProofFact::TailIdentity(_) => None,
                    })
                    .collect()
            });
            let facts: Vec<_> = entry_assumptions
                .iter()
                .chain(&solver_constraints)
                .chain(&recursive_constraints)
                .chain(&definitions)
                .collect();
            let base = match self_measures.as_deref() {
                Some([SmtValue::Int(n)]) => Some(smt::int_eq(n, &smt::int_lit(0))),
                _ => None,
            };
            if definitions.len() < axioms.len()
                && prove_by_constructor(&facts, root, base, vctx, &all_ensures)
            {
                return Ok(());
            }
        }
    }

    // All original obligations have already been encoded and checked for
    // definedness. Omitted hypotheses weaken this attempt. Only UNSAT can
    // discharge it, otherwise keep the original quantified query and model.
    if structural && recursive_facts.iter().any(|f| f.frame.is_some()) {
        let _local = LoopProofFacts::enter();
        let proof = new_timed_solver();
        let timeout = FN_SOLVER_TIMEOUT_MS.with(Cell::get);
        proof.set_timeout(if timeout == 0 { 200 } else { timeout.min(200) });
        let index = smt::dynamic_as_int(&smt::dynamic_fresh("frame_index", &smt::sort_int()))
            .ok_or_else(|| FnContractError::EncodingError("invalid frame index".to_owned()))?;
        for fact in entry_assumptions.iter().chain(&solver_constraints) {
            proof.assert(fact);
        }
        for fact in &recursive_facts {
            if let Some(frame) = &fact.frame {
                for j in [&index, &smt::int_sub(&[&index, &smt::int_lit(1)])] {
                    if let Some(term) = index_instance(&frame.clause, &frame.env, j, vctx, defs) {
                        proof.assert(smt::bool_implies(&frame.reached, &term));
                    }
                }
            } else {
                proof.assert(&fact.formula);
            }
        }
        let goals: Vec<_> = func
            .ensures
            .iter()
            .zip(&ensures_bools)
            .map(|(clause, original)| {
                index_instance(clause, &env, &index, vctx, defs).unwrap_or_else(|| original.clone())
            })
            .collect();
        proof.assert(smt::bool_not(&smt::bool_and(
            &goals.iter().collect::<Vec<_>>(),
        )));
        if proof.check() == SatResult::Unsat {
            return Ok(());
        }
    }

    // A large disjunction of failed postconditions can obscure small,
    // independent proofs. Try every conjunct over the full source domain;
    // one failed/unknown query leaves the original joint diagnostic unchanged.
    if ensures_bools.len() > 1 {
        // Use a separate solver: optional proof attempts must not perturb the
        // model search used by the original counterexample diagnostics.
        let proof_solver = new_timed_solver();
        for constraint in entry_assumptions
            .iter()
            .chain(&solver_constraints)
            .chain(&recursive_constraints)
            .chain(&axioms)
        {
            proof_solver.assert(constraint);
        }
        let timeout = FN_SOLVER_TIMEOUT_MS.with(Cell::get);
        proof_solver.set_timeout(if timeout == 0 { 100 } else { timeout.min(100) });
        let proved = ensures_bools.iter().all(|postcondition| {
            proof_solver.push();
            proof_solver.assert(smt::bool_not(postcondition));
            let proved = check_with_fn_domains(&proof_solver) == SatResult::Unsat;
            proof_solver.pop();
            proved
        });
        if proved {
            return Ok(());
        }
    }

    if structural {
        solver.assert(smt::bool_not(&all_ensures));
        let timeout = FN_SOLVER_TIMEOUT_MS.with(Cell::get);
        solver.set_timeout(if timeout == 0 { 500 } else { timeout.min(500) });
        return match check_with_fn_domains(&solver) {
            SatResult::Unsat => Ok(()),
            _ => Err("structural proof pass was inconclusive".to_owned().into()),
        };
    }

    let mut unfold_budget = 16;
    let mut last_error = None;
    let mut probes = Vec::new();
    let mut finite_collections = Vec::new();
    for (name, ty) in params {
        append_counterexample_probes(ty, &entry_env[name], &mut probes, &mut finite_collections)?;
    }
    if !finite_collections.is_empty() {
        probes.insert(
            probes.len().min(2),
            smt::bool_and(&finite_collections.iter().collect::<Vec<_>>()),
        );
    }
    // A nonempty recursive collection can make even a satisfiable query
    // diverge. Test a concrete example in isolation. It must satisfy the
    // same assumptions and undergo the normal countermodel validation.
    let roots = params
        .iter()
        .filter_map(|(name, _)| entry_env.get(name).cloned())
        .collect::<Vec<_>>();
    let mut candidate = None;
    if let Some(example) = singleton_example(&roots, vctx, Some(body))? {
        let probe = AbideSolver::new();
        let limit = FN_SOLVER_TIMEOUT_MS.with(Cell::get);
        probe.set_timeout(if limit == 0 { 200 } else { limit.min(200) });
        probe.assert(example);
        for fact in entry_assumptions
            .iter()
            .chain(&solver_constraints)
            .chain(&recursive_constraints)
            .chain(&axioms)
        {
            probe.assert(fact);
        }
        FN_TYPE_DOMAINS.with(|slot| {
            for domain in slot.borrow().iter() {
                probe.assert(domain);
            }
        });
        probe.assert(smt::bool_not(&all_ensures));
        match probe.check() {
            SatResult::Sat => candidate = probe.get_model(),
            SatResult::Error(e) => return Err(e.to_string().into()),
            SatResult::Unsat | SatResult::Unknown(_) => {}
        }
    }
    // Only the unrestricted query may license a proof.
    let attempts = candidate
        .into_iter()
        .map(|m| (Some(m), None))
        .chain(std::iter::once((None, None)))
        .chain(probes.iter().take(8).map(|p| (None, Some(p))));
    'attempts: for (model, probe) in attempts {
        solver.push();
        let status = if model.is_some() {
            SatResult::Sat
        } else {
            if let Some(guard) = probe {
                solver.assert(guard);
            }
            solver.assert(smt::bool_not(&all_ensures));
            check_with_fn_domains(&solver)
        };
        match status {
            SatResult::Unsat if probe.is_none() && model.is_none() => return Ok(()),
            SatResult::Unsat => {
                solver.pop();
                continue;
            }
            SatResult::Sat => {
                let model = model.or_else(|| solver.get_model()).ok_or_else(|| {
                    FnContractError::EncodingError(
                        "solver reported sat but did not provide a model".to_owned(),
                    )
                })?;
                let mut ce = Vec::new();
                let mut input_values = Vec::new();
                let mut concrete_env = HashMap::new();
                for (name, ty) in params {
                    let val = entry_env.get(name).ok_or_else(|| {
                        FnContractError::EncodingError(format!(
                            "missing parameter `{name}` in function contract environment"
                        ))
                    })?;
                    let val_str = match extract_model_value(&model, val, vctx, ty) {
                        Ok(value) => value,
                        Err(reason) => {
                            solver.pop();
                            last_error = Some(FnContractError::EncodingError(reason));
                            continue 'attempts;
                        }
                    };
                    let value = val.to_dynamic();
                    let concrete = model.eval(&value, true).ok_or_else(|| {
                        FnContractError::EncodingError(
                            "could not fix countermodel input".to_owned(),
                        )
                    })?;
                    concrete_env.insert(
                        name.clone(),
                        smt::dynamic_to_typed_value(concrete.clone(), ty),
                    );
                    input_values.push(smt::dynamic_eq(&value, &concrete));
                    ce.push((name.clone(), val_str));
                }
                solver.pop();
                if entry_has_abstract_calls
                    && !confirm_recursive_entry(func, &concrete_env, vctx, defs)?
                {
                    last_error = Some(FnContractError::EncodingError(
                        "recursive precondition could not be established at the candidate input"
                            .to_owned(),
                    ));
                    continue;
                }
                if !SELF_CALL_REACH.with(|guards| guards.borrow().is_empty()) {
                    match validate_recursive_countermodel(func, concrete_env, vctx, defs) {
                        Ok(true) => return Err(FnContractError::Counterexample(ce)),
                        Ok(false) => {
                            last_error = Some(FnContractError::EncodingError(
                                "abstract induction countermodel has no confirmed body execution"
                                    .to_owned(),
                            ))
                        }
                        Err(error) => last_error = Some(error),
                    }
                    continue;
                }
                // If every completion at every input violates, the typed SAT
                // model already witnesses failure. Avoid pinning array models
                // with solver-specific as-array terms in this common case.
                if PARTIAL_LOOP_REACH.with(|guards| guards.borrow().is_empty())
                    && SELF_CALL_REACH.with(|guards| guards.borrow().is_empty())
                {
                    // This optional shortcut must not consume the command's
                    // entire budget before fixed-input diagnostics can run.
                    let timeout = FN_SOLVER_TIMEOUT_MS.with(Cell::get);
                    solver.set_timeout(if timeout == 0 { 100 } else { timeout.min(100) });
                    solver.push();
                    solver.assert(&all_ensures);
                    let all_violate = solver.check() == SatResult::Unsat;
                    solver.pop();
                    solver.set_timeout(timeout);
                    if all_violate {
                        return Err(FnContractError::Counterexample(ce));
                    }
                }
                // Fix source inputs, never abstract results or loop post-states.
                solver.push();
                for input in input_values {
                    solver.assert(input);
                }
                let confirmed =
                    validate_countermodel(&solver, &all_ensures, vctx, defs, &mut unfold_budget);
                solver.pop();
                match confirmed {
                    Ok(true) => return Err(FnContractError::Counterexample(ce)),
                    Ok(false) if params.is_empty() => {
                        // Ground unfolding may already have supplied the exact
                        // equations a closed goal needs. Recheck the original
                        // negation outside the diagnostic scope, before adding
                        // more symbolic unfoldings. A discarded countermodel
                        // alone never licenses a proof.
                        solver.push();
                        assert_lambda_axioms_on(&solver);
                        solver.assert(smt::bool_not(&all_ensures));
                        let proved = check_with_fn_domains(&solver) == SatResult::Unsat;
                        solver.pop();
                        if proved {
                            return Ok(());
                        }
                    }
                    Ok(false) => {}
                    Err(error) => last_error = Some(error),
                }
                // A spurious input may hide a real violation at a different
                // input. Try the next structural probe. Keep potentially costly
                // ground definitions inside validation of a fixed input.
            }
            SatResult::Error(error) => return Err(error.to_string().into()),
            SatResult::Unknown(reason) => {
                solver.pop();
                let hint = if reason == super::solver::NESTED_INCONCLUSIVE {
                    reason
                } else {
                    "solver returned unknown (timeout or incomplete theory)".to_owned()
                };
                last_error = Some(FnContractError::EncodingError(hint));
            }
        }
    }
    // Only after ordinary proof/counterexample search is inconclusive, try
    // additional equations over the unrestricted symbolic inputs. In particular,
    // this must not perturb the solver models used by existing diagnostics.
    let proved = {
        let _facts = LoopProofFacts::enter();
        let _pending = super::recursive::preserve_pending_unfolds();
        let _mode = super::recursive::proof_unfolding_scope();
        let timeout = FN_SOLVER_TIMEOUT_MS.with(Cell::get);
        solver.set_timeout(if timeout == 0 { 100 } else { timeout.min(100) });
        solver.push();
        solver.assert(smt::bool_not(&all_ensures));
        let mut budget = 16;
        let mut proved = false;
        // Encoding failure or budget exhaustion only ends this optional search;
        // neither is a proof, and the original diagnostic remains available.
        loop {
            match super::recursive::unfold_pending_symbolic_calls(vctx, defs, &mut budget) {
                Ok(true) => {}
                Ok(false) => break,
                Err(reason) => {
                    last_error = Some(FnContractError::EncodingError(format!(
                        "supplemental recursive proof encoding failed: {reason}"
                    )));
                    break;
                }
            }
            assert_lambda_axioms_on(&solver);
            match check_with_fn_domains(&solver) {
                SatResult::Unsat => {
                    proved = true;
                    break;
                }
                SatResult::Sat => {}
                SatResult::Error(error) => return Err(error.to_string().into()),
                SatResult::Unknown(_) => break,
            }
        }
        solver.pop();
        solver.set_timeout(timeout);
        proved
    };
    if proved {
        return Ok(());
    }
    Err(last_error.unwrap_or_else(|| {
        FnContractError::EncodingError(
            "abstract countermodels remained inconclusive after bounded diagnostic search"
                .to_owned(),
        )
    }))
}

/// Short sequences can still contain infinite SMT sets. Try a pair of
/// independent rows with empty sets so scalar differences across
/// adjacent rows can be decoded faithfully. If the example cannot be
/// constructed, leave the ordinary unrestricted query unchanged.
fn finite_record_pair(ty: &crate::ir::types::IRType, value: &SmtValue) -> Option<Bool> {
    use crate::ir::types::IRType;
    let IRType::Seq { element } = ty else {
        return None;
    };
    let IRType::Record { fields, .. } = element.as_ref() else {
        return None;
    };
    if !fields.iter().any(|f| matches!(f.ty, IRType::Set { .. })) {
        return None;
    }
    let row = || {
        let mut columns = Vec::new();
        for field in fields {
            let column = if matches!(field.ty, IRType::Set { .. }) {
                smt::dynamic_to_typed_value(smt::default_dynamic(&field.ty).ok()?, &field.ty)
            } else {
                smt::dynamic_to_typed_value(
                    smt::dynamic_fresh("diagnostic_field", &smt::ir_type_to_sort(&field.ty).ok()?),
                    &field.ty,
                )
            };
            columns.push(column);
        }
        smt::product_value(element, columns).ok()
    };
    let pair = smt::seq_literal(element, &[row()?, row()?]).ok()?;
    Some(smt::dynamic_eq(&value.to_dynamic(), &pair.to_dynamic()))
}

/// Small structural witness probes explore base cases and nonempty inputs. They only guide counterexample search, never proofs.
fn append_counterexample_probes(
    ty: &crate::ir::types::IRType,
    value: &SmtValue,
    probes: &mut Vec<Bool>,
    finite_collections: &mut Vec<Bool>,
) -> Result<(), String> {
    use crate::ir::types::IRType;
    match ty {
        IRType::Int => probes.push(smt::int_eq(value.as_int()?, &smt::int_lit(0))),
        IRType::Seq { element } => {
            let length = smt::seq_length(value, element)?;
            probes.push(smt::int_eq(length.as_int()?, &smt::int_lit(0)));
            probes.push(smt::int_eq(length.as_int()?, &smt::int_lit(1)));
            if let Some(pair) = finite_record_pair(ty, value) {
                probes.push(pair);
            }
        }
        IRType::Map {
            key,
            value: element,
        } => {
            append_finite_collection_probes(
                value,
                key,
                &smt::map_none_dynamic(element)?,
                &smt::map_some_dynamic(
                    element,
                    &smt::dynamic_to_typed_value(
                        smt::dynamic_fresh("diagnostic_value", &smt::ir_type_to_sort(element)?),
                        element,
                    ),
                )?,
                probes,
                finite_collections,
            )?;
        }
        IRType::Set { element } => {
            append_finite_collection_probes(
                value,
                element,
                &smt::bool_val(false).to_dynamic(),
                &smt::bool_val(true).to_dynamic(),
                probes,
                finite_collections,
            )?;
        }
        IRType::Record { fields, .. } => {
            for field in fields.iter().rev() {
                append_counterexample_probes(
                    &field.ty,
                    &smt::record_field(value, ty, &field.name)?,
                    probes,
                    finite_collections,
                )?;
            }
        }
        IRType::Refinement { base, .. } => {
            append_counterexample_probes(base, value, probes, finite_collections)?
        }
        _ => {}
    }
    Ok(())
}

/// The closed-claim diagnostic needs an actual value at (). In particular,
/// a call, a partial lookup, or a nonterminating computation cannot justify
/// a counterexample merely because its postcondition is inconsistent.
fn total_logic_expression(expr: &IRExpr) -> bool {
    match expr {
        IRExpr::Lit { .. } | IRExpr::Var { .. } => true,
        IRExpr::Ctor { args, .. } => args.is_empty(),
        IRExpr::SetLit { elements, .. } => elements.iter().all(total_logic_expression),
        IRExpr::Exists { body, .. } | IRExpr::Forall { body, .. } => total_logic_expression(body),
        IRExpr::UnOp { op, operand, .. } if matches!(op.as_str(), "OpNot" | "OpMapDomain") => {
            total_logic_expression(operand)
        }
        IRExpr::BinOp {
            op, left, right, ..
        } if matches!(
            op.as_str(),
            "OpEq"
                | "OpNEq"
                | "OpLt"
                | "OpLe"
                | "OpGt"
                | "OpGe"
                | "OpAnd"
                | "OpOr"
                | "OpImplies"
                | "OpMapHas"
                | "OpSetSubset"
        ) =>
        {
            total_logic_expression(left) && total_logic_expression(right)
        }
        _ => false,
    }
}

/// Prove the admission predicate independently at the proposed input. A
/// recursive call in a SAT query may still have uninterpreted descendants.
fn confirm_recursive_entry(
    func: &IRFunction,
    env: &HashMap<String, SmtValue>,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
) -> Result<bool, FnContractError> {
    let _facts = LoopProofFacts::enter();
    let _pending = super::recursive::isolated_pending_unfolds();
    clear_lambda_axioms();
    take_recursive_call_constraints();
    let mut requirements = Vec::new();
    for req in &func.requires {
        let context = PrecheckCtx {
            fn_requires: &[],
            extra_assumptions: &requirements,
            self_fn: None,
            self_measures: None,
        };
        requirements.push(encode_pure_expr_checked(req, env, vctx, defs, &context)?.to_bool()?);
    }
    let solver = new_timed_solver();
    let timeout = FN_SOLVER_TIMEOUT_MS.with(Cell::get);
    solver.set_timeout(if timeout == 0 { 200 } else { timeout.min(200) });
    solver.assert(smt::bool_not(&smt::bool_and(
        &requirements.iter().collect::<Vec<_>>(),
    )));
    let mut budget = 64;
    loop {
        assert_lambda_axioms_on(&solver);
        match solver.check() {
            SatResult::Unsat => return Ok(true),
            SatResult::Sat
                if super::recursive::unfold_pending_symbolic_calls(vctx, defs, &mut budget)? => {}
            SatResult::Error(error) => return Err(error.to_string().into()),
            _ => return Ok(false),
        }
    }
}

/// Probe related inputs together. A refutation of commutative merge needs
/// two finite maps sharing a key; subset can need one populated and one
/// empty set. Independent cells may take the absent value in either input.
fn append_finite_collection_probes(
    value: &SmtValue,
    key: &crate::ir::types::IRType,
    absent: &smt::Dynamic,
    present: &smt::Dynamic,
    probes: &mut Vec<Bool>,
    joint_probe: &mut Vec<Bool>,
) -> Result<(), String> {
    let key_sort = smt::ir_type_to_sort(key)?;
    let source = value.as_array()?;
    let empty = smt::const_array(&key_sort, absent);
    probes.push(smt::array_eq(source, &empty));
    let first = smt::dynamic_fresh("diagnostic_key", &key_sort);
    let singleton = empty.store(&first, present);
    probes.push(smt::array_eq(source, &singleton));
    let second = smt::dynamic_fresh("diagnostic_key", &key_sort);
    let cell_sort = smt::dynamic_sort(absent);
    let cell = || smt::dynamic_fresh("diagnostic_cell", &cell_sort);
    let pair = empty.store(&first, &cell()).store(&second, &cell());
    joint_probe.push(smt::array_eq(source, &pair));
    Ok(())
}

fn validate_recursive_countermodel(
    func: &IRFunction,
    mut env: HashMap<String, SmtValue>,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
) -> Result<bool, FnContractError> {
    // Discard the original induction hypotheses in this separate query. All
    // facts and diagnostic calls are restored on return, including on errors.
    let _facts = LoopProofFacts::enter();
    let _calls = super::recursive::isolate_countermodel_calls();
    clear_lambda_axioms();
    take_recursive_call_constraints();
    let (local, definition) = super::recursive::diagnostic_copy(func, defs)?;
    let entry = local.get(&func.name).expect("function definition exists");
    let assumptions = func
        .requires
        .iter()
        .map(|req| encode_pure_expr(req, &env, vctx, &local)?.to_bool())
        .collect::<Result<Vec<_>, String>>()?;
    let context = PrecheckCtx {
        fn_requires: &[],
        extra_assumptions: &assumptions,
        self_fn: None,
        self_measures: None,
    };
    let result = encode_pure_expr_checked(&entry.body, &env, vctx, &local, &context)?;
    env.insert("result".to_owned(), result);
    let ensures = func
        .ensures
        .iter()
        .map(|ens| encode_pure_expr_checked(ens, &env, vctx, &local, &context)?.to_bool())
        .collect::<Result<Vec<_>, String>>()?;
    let ensures = smt::bool_and(&ensures.iter().collect::<Vec<_>>());
    super::recursive::finish_diagnostic_calls(&definition, vctx, &local)?;
    let solver = new_timed_solver();
    for assumption in assumptions {
        solver.assert(assumption);
    }
    assert_lambda_axioms_on(&solver);
    let cutoffs = super::recursive::diagnostic_cutoffs(&definition);
    solver.push();
    solver.assert(smt::bool_or(&cutoffs.iter().collect::<Vec<_>>()));
    let complete = solver.check() == SatResult::Unsat;
    solver.pop();
    if !complete {
        return Ok(false);
    }
    solver.push();
    solver.assert(smt::bool_not(&ensures));
    let violation = solver.check() == SatResult::Sat;
    solver.pop();
    if !violation {
        return Ok(false);
    }
    solver.assert(ensures);
    Ok(solver.check() == SatResult::Unsat)
}

fn validate_countermodel(
    solver: &AbideSolver,
    ensures: &Bool,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    unfold_budget: &mut usize,
) -> Result<bool, FnContractError> {
    let timeout = FN_SOLVER_TIMEOUT_MS.with(Cell::get);
    solver.set_timeout(if timeout == 0 { 500 } else { timeout.min(500) });
    // The caller pins every parameter to a value from a model that already
    // satisfies the full typed domain. Reasserting quantified entry domains
    // here is redundant and can obstruct ground countermodel validation.
    assert_lambda_axioms_on(solver);
    loop {
        // Exact equations can remove a spurious candidate. Check that this
        // fixed input still has a violating completion before testing whether
        // every completion violates. Disappearance is not a universal proof.
        solver.push();
        solver.assert(smt::bool_not(ensures));
        let negative = solver.check();
        let calls = if negative == SatResult::Sat {
            let model = solver.get_model().ok_or_else(|| {
                FnContractError::EncodingError("missing countermodel during validation".to_owned())
            })?;
            super::recursive::ground_countermodel_calls(&model, defs)?
        } else {
            solver.pop();
            return if negative == SatResult::Unsat {
                Ok(false)
            } else {
                Err(FnContractError::EncodingError(
                    "abstract countermodel validation returned unknown".to_owned(),
                ))
            };
        };
        solver.pop();
        solver.push();
        solver.assert(ensures);
        let positive = solver.check();
        solver.pop();
        if positive == SatResult::Unsat {
            // A possibly nonterminating loop need not reach any abstract exit.
            // Confirm that every such loop is unreachable at these inputs.
            let partial_loops = PARTIAL_LOOP_REACH.with(|guards| guards.borrow().clone());
            for guard in partial_loops {
                solver.push();
                solver.assert(guard);
                let reached = solver.check();
                solver.pop();
                if reached != SatResult::Unsat {
                    return Err(FnContractError::EncodingError(
                        "abstract loop exit is not a confirmed counterexample: loop termination is unproved".to_owned(),
                    ));
                }
            }
            let self_calls = SELF_CALL_REACH.with(|guards| guards.borrow().clone());
            for guard in self_calls {
                solver.push();
                solver.assert(guard);
                let reached = solver.check();
                solver.pop();
                if reached != SatResult::Unsat {
                    return Err(FnContractError::EncodingError(
                        "abstract induction countermodel is not a confirmed violation: the recursive self-contract is still unproved".to_owned(),
                    ));
                }
            }
            return Ok(true);
        }
        if !matches!(positive, SatResult::Sat)
            || !super::recursive::refine_countermodel(calls, vctx, defs, unfold_budget)?
        {
            return Err(FnContractError::EncodingError(
                "abstract countermodel is inconclusive: these inputs may permit the postcondition; strengthen recursive contracts or loop invariants (diagnostic unfolding is bounded)".to_owned(),
            ));
        }
        assert_lambda_axioms_on(solver);
    }
}

// ── Imperative body encoding (Hoare-logic for while loops) ──────────

/// Encode a function body that may contain imperative constructs (While, `VarDecl`, Block).
///
/// Unlike `encode_pure_expr`, this function:
/// - Threads the environment through Block expressions (sequential env mutation)
/// - Verifies while-loop invariants via Hoare-logic side conditions
/// - Creates fresh post-loop variables and asserts invariant ∧ ¬cond on the solver
///   `solver_constraints` accumulates Z3 Bool assertions that must hold
///   (e.g., post-loop invariants). These are NOT asserted immediately — the
///   caller decides how to assert them (e.g., guarded by branch conditions).
///
/// `extra_assumptions` carries Z3 Bool facts known to be true in the current
/// context — e.g., branch conditions from enclosing if/else. These are threaded
/// to loop verification so that branch-local invariants (like `invariant flag`
/// inside `if flag {... }`) can be verified.
pub(super) fn encode_fn_body(
    expr: &IRExpr,
    env: &mut HashMap<String, SmtValue>,
    solver_constraints: &mut Vec<Bool>,
    ctx: FnBodyCtx<'_>,
) -> Result<SmtValue, FnContractError> {
    // Previously established facts refer to their symbolic state, so they
    // remain valid after assignments without reinterpreting old expressions.
    let facts: Vec<_> = ctx
        .extra_assumptions
        .iter()
        .chain(solver_constraints.iter())
        .cloned()
        .collect();
    let ctx = FnBodyCtx {
        extra_assumptions: &facts,
        ..ctx
    };
    let precheck = ctx.precheck();
    match expr {
        // Lam: peel off the lambda, bind the param, recurse
        IRExpr::Lam {
            param,
            param_type,
            body,
            ..
        } => {
            if !env.contains_key(param) {
                let var = make_z3_var(param, param_type).map_err(FnContractError::EncodingError)?;
                env.insert(param.clone(), var);
            }
            encode_fn_body(body, env, solver_constraints, ctx)
        }

        // VarDecl: evaluate init, extend env, recurse into rest
        IRExpr::VarDecl {
            name, init, rest, ..
        } => {
            let val = encode_pure_expr_checked(init, env, ctx.vctx, ctx.defs, &precheck)
                .map_err(FnContractError::from)?;
            let previous = env.insert(name.clone(), val);
            let result = encode_fn_body(rest, env, solver_constraints, ctx);
            // A declaration scopes over `rest`, not the enclosing branch join.
            // Keep assignments to other variables while restoring a shadowed local.
            if let Some(previous) = previous {
                env.insert(name.clone(), previous);
            } else {
                env.remove(name);
            }
            result
        }

        // Block: thread env through each expression sequentially
        IRExpr::Block { exprs, .. } => {
            if exprs.is_empty() {
                return Ok(smt::bool_val(true));
            }
            let mut last = smt::bool_val(true);
            for e in exprs {
                last = encode_fn_body(e, env, solver_constraints, ctx)?;
            }
            Ok(last)
        }

        // While: Hoare-logic verification
        IRExpr::While { .. } if ctx.self_measures.is_some() => Err(
            "termination checking for recursive functions containing loops is unsupported"
                .to_owned()
                .into(),
        ),
        IRExpr::While {
            cond,
            invariants,
            decreases,
            body,
            ..
        } => encode_while_hoare(
            cond,
            invariants,
            decreases,
            body,
            env,
            solver_constraints,
            ctx,
        ),

        // Assignment (`=`): BinOp(OpAssign, Var(name), expr) in imperative
        // context. The dedicated `OpAssign` op (distinct from equality's
        // `OpEq`) means a body-position comparison `a == b` can never be
        // mistaken for the mutation `a := b`.
        IRExpr::BinOp {
            op, left, right, ..
        } if op == "OpAssign" && matches!(left.as_ref(), IRExpr::Var { .. }) => {
            if let IRExpr::Var { name, .. } = left.as_ref() {
                let val = encode_pure_expr_checked(right, env, ctx.vctx, ctx.defs, &precheck)
                    .map_err(FnContractError::from)?;
                env.insert(name.clone(), val);
            }
            Ok(smt::bool_val(true))
        }

        // IfElse with possible imperative branches
        IRExpr::IfElse {
            cond,
            then_body,
            else_body,
            ..
        } => {
            if contains_imperative(then_body)
                || else_body.as_ref().is_some_and(|e| contains_imperative(e))
            {
                encode_imperative_if_else(
                    cond,
                    then_body,
                    else_body.as_deref(),
                    env,
                    solver_constraints,
                    ctx,
                )
            } else {
                let precheck = ctx.precheck();
                encode_pure_expr_checked(expr, env, ctx.vctx, ctx.defs, &precheck)
                    .map_err(FnContractError::from)
            }
        }

        // Assert: generate a VC to prove the assertion holds at this point,
        // then make the assertion truth available as a fact for subsequent code.
        IRExpr::Assert {
            local_domain,
            expr: assert_expr,
            span,
        } => {
            let assert_val =
                encode_pure_expr_checked(assert_expr, env, ctx.vctx, ctx.defs, &precheck)
                    .map_err(FnContractError::from)?;
            let assert_bool = assert_val
                .to_bool()
                .map_err(FnContractError::EncodingError)?;

            // VC check: prove assert_expr holds given fn_requires + extra_assumptions + accumulated constraints
            let vc_solver = new_timed_solver();
            assert_lambda_axioms_on(&vc_solver);
            // Assert function preconditions
            for req in ctx.fn_requires {
                let req_val = encode_pure_expr(req, env, ctx.vctx, ctx.defs)
                    .map_err(FnContractError::EncodingError)?;
                let req_bool = req_val.to_bool().map_err(FnContractError::EncodingError)?;
                vc_solver.assert(&req_bool);
            }
            // Assert extra assumptions (e.g., from enclosing branches)
            for assumption in ctx.extra_assumptions {
                vc_solver.assert(assumption);
            }
            // Assert all accumulated solver constraints (loop postconditions, etc.)
            for c in solver_constraints.iter() {
                vc_solver.assert(c);
            }
            // Assert negation of the assertion — looking for a counterexample
            vc_solver.assert(smt::bool_not(&assert_bool));
            assert_lambda_axioms_on(&vc_solver);

            match check_with_fn_domains(&vc_solver) {
                SatResult::Unsat => {
                    // Proved: assertion holds. Make it available as a fact.
                    solver_constraints.push(assert_bool);
                    Ok(smt::bool_val(true))
                }
                SatResult::Error(error) => Err(error.to_string().into()),
                SatResult::Sat | SatResult::Unknown(_) => Err(FnContractError::spanned(
                    crate::messages::assertion_failure(local_domain.as_deref()),
                    *span,
                )),
            }
        }

        // Assume: add the expression as a fact without proof.
        // The user takes responsibility for its truth.
        IRExpr::Assume {
            expr: assume_expr, ..
        } => {
            let assume_val =
                encode_pure_expr_checked(assume_expr, env, ctx.vctx, ctx.defs, &precheck)
                    .map_err(FnContractError::from)?;
            let assume_bool = assume_val
                .to_bool()
                .map_err(FnContractError::EncodingError)?;
            // Push as a solver constraint — assumed true for subsequent code
            solver_constraints.push(assume_bool);
            Ok(smt::bool_val(true))
        }

        // Everything else (including App): delegate to pure encoder with
        // precondition checking enabled. This ensures ALL nested function
        // calls have their preconditions verified, not just top-level ones.
        _ => {
            let precheck = ctx.precheck();
            encode_pure_expr_checked(expr, env, ctx.vctx, ctx.defs, &precheck)
                .map_err(FnContractError::from)
        }
    }
}

// ── While-loop Hoare-logic verification ─────────────────────────────

/// Encode a while loop using Hoare-logic verification.
///
/// Verification conditions:
/// 1. **Init**: invariant holds with current env values
/// 2. **Preservation**: invariant ∧ cond → invariant[after body]
/// 3. **Termination** (if decreases): measure ≥ 0 ∧ measure decreases
/// 4. **Post-loop**: create fresh vars, assert invariant ∧ ¬cond, update env
fn encode_while_hoare(
    cond: &IRExpr,
    invariants: &[IRExpr],
    decreases: &Option<crate::ir::types::IRDecreases>,
    body: &IRExpr,
    env: &mut HashMap<String, SmtValue>,
    solver_constraints: &mut Vec<Bool>,
    ctx: FnBodyCtx<'_>,
) -> Result<SmtValue, FnContractError> {
    // ── Step 1: Identify variables modified by the loop body ─────────
    let mut modified = Vec::new();
    collect_modified_vars(body, &mut modified)?;
    modified.sort();
    modified.dedup();

    // ── Step 2: Verify loop conditions (init, preservation, termination) ──
    verify_loop_conditions(
        cond,
        invariants,
        decreases,
        body,
        &modified,
        env,
        ctx.loop_vc(),
    )?;

    if decreases.as_ref().is_none_or(|dec| dec.star) {
        let condition = encode_pure_expr(cond, env, ctx.vctx, ctx.defs)?.to_bool()?;
        let mut path = ctx.extra_assumptions.to_vec();
        path.push(condition);
        let refs: Vec<_> = path.iter().collect();
        PARTIAL_LOOP_REACH.with(|guards| guards.borrow_mut().push(smt::bool_and(&refs)));
    }

    // ── Step 3: Post-loop abstraction ───────────────────────────────
    // Create fresh Z3 variables for all modified variables.
    // Assert invariant ∧ ¬cond on the main solver.
    // Update env with fresh post-loop variables.
    let counter = LOOP_VAR_COUNTER.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    for var_name in &modified {
        if let Some(old_val) = env.get(var_name) {
            // Create a fresh Z3 variable for the post-loop value
            let fresh_name = format!("{var_name}_post_{counter}");
            let fresh_var = make_z3_var_from_smt(&fresh_name, old_val);
            env.insert(var_name.clone(), fresh_var);
        }
    }

    // Accumulate post-loop constraints (invariant ∧ ¬cond).
    // These are NOT asserted directly — the caller will assert them,
    // potentially guarded by branch conditions if inside an if/else.
    for inv in invariants {
        let inv_val = encode_pure_expr(inv, env, ctx.vctx, ctx.defs)
            .map_err(FnContractError::EncodingError)?;
        let inv_bool = inv_val.to_bool().map_err(FnContractError::EncodingError)?;
        solver_constraints.push(inv_bool);
    }

    // ¬cond (loop exited)
    let cond_val =
        encode_pure_expr(cond, env, ctx.vctx, ctx.defs).map_err(FnContractError::EncodingError)?;
    let cond_bool = cond_val.to_bool().map_err(FnContractError::EncodingError)?;
    solver_constraints.push(smt::bool_not(&cond_bool));

    // The while loop itself produces no meaningful value — it's executed
    // for side effects (env mutation). Return a unit-like value.
    Ok(smt::bool_val(true))
}

/// Verify the three Hoare-logic conditions for a while loop:
/// 1. Invariant initialization
/// 2. Invariant preservation
/// 3. Termination (if decreases clause present)
fn verify_loop_conditions(
    cond: &IRExpr,
    invariants: &[IRExpr],
    decreases: &Option<crate::ir::types::IRDecreases>,
    body: &IRExpr,
    modified: &[String],
    env: &HashMap<String, SmtValue>,
    ctx: LoopVcCtx<'_>,
) -> Result<(), FnContractError> {
    let _countermodel_scope = super::recursive::isolate_countermodel_calls();
    let _loop_facts = LoopProofFacts::enter();
    if invariants.is_empty() {
        return Err(FnContractError::EncodingError(
            crate::messages::FN_LOOP_NO_INVARIANT.to_owned(),
        ));
    }

    verify_loop_init(
        invariants,
        env,
        ctx.fn_requires,
        ctx.extra_assumptions,
        ctx.vctx,
        ctx.defs,
    )?;
    verify_loop_preservation(cond, invariants, body, modified, env, ctx)?;

    if let Some(dec) = decreases {
        if !dec.star {
            verify_loop_termination(cond, invariants, &dec.measures, body, modified, env, ctx)?;
        }
    }

    Ok(())
}

/// VC1: Verify that the loop invariant holds at initialization.
///
/// Check: ¬invariant(env) is UNSAT → invariant always holds with current values.
fn verify_loop_init(
    invariants: &[IRExpr],
    env: &HashMap<String, SmtValue>,
    fn_requires: &[IRExpr],
    extra_assumptions: &[Bool],
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
) -> Result<(), FnContractError> {
    let vc_solver = new_timed_solver();
    assert_lambda_axioms_on(&vc_solver);

    // Assert function preconditions and any outer context assumptions
    for req in fn_requires {
        let req_val =
            encode_pure_expr(req, env, vctx, defs).map_err(FnContractError::EncodingError)?;
        let req_bool = req_val.to_bool().map_err(FnContractError::EncodingError)?;
        vc_solver.assert(&req_bool);
    }
    for assumption in extra_assumptions {
        vc_solver.assert(assumption);
    }

    // Assert ¬invariant — looking for counterexample to init
    let mut inv_bools = Vec::new();
    for inv in invariants {
        let inv_val =
            encode_pure_expr(inv, env, vctx, defs).map_err(FnContractError::EncodingError)?;
        let inv_bool = inv_val.to_bool().map_err(FnContractError::EncodingError)?;
        inv_bools.push(inv_bool);
    }
    let inv_refs: Vec<&Bool> = inv_bools.iter().collect();
    let all_inv = smt::bool_and(&inv_refs);
    vc_solver.assert(smt::bool_not(&all_inv));

    // Assert lambda axioms after all encoding (invariants may contain lambdas)
    assert_lambda_axioms_on(&vc_solver);

    match check_with_fn_domains(&vc_solver) {
        SatResult::Unsat => Ok(()),
        SatResult::Error(error) => Err(error.to_string().into()),
        SatResult::Sat | SatResult::Unknown(_) => Err(FnContractError::spanned(
            crate::messages::FN_LOOP_INIT_FAILED,
            invariants.first().and_then(super::expr_span),
        )),
    }
}

/// VC2: Verify invariant preservation — one iteration maintains the invariant.
///
/// Check: invariant ∧ cond ∧ body → invariant
/// Negated: invariant ∧ cond ∧ ¬invariant[`post_body`] is UNSAT
fn verify_loop_preservation(
    cond: &IRExpr,
    invariants: &[IRExpr],
    body: &IRExpr,
    modified: &[String],
    env: &HashMap<String, SmtValue>,
    ctx: LoopVcCtx<'_>,
) -> Result<(), FnContractError> {
    let vc_solver = new_timed_solver();
    assert_lambda_axioms_on(&vc_solver);

    // Create fresh "pre-iteration" variables for all modified vars.
    let counter = LOOP_VAR_COUNTER.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let mut pre_env = env.clone();
    for var_name in modified {
        if let Some(old_val) = env.get(var_name) {
            let fresh_name = format!("{var_name}_pre_{counter}");
            let fresh_var = make_z3_var_from_smt(&fresh_name, old_val);
            pre_env.insert(var_name.clone(), fresh_var);
        }
    }

    // Assume function preconditions and outer context
    for req in ctx.fn_requires {
        let req_val = encode_pure_expr(req, &pre_env, ctx.vctx, ctx.defs)
            .map_err(FnContractError::EncodingError)?;
        vc_solver.assert(&req_val.to_bool().map_err(FnContractError::EncodingError)?);
    }
    for assumption in ctx.extra_assumptions {
        vc_solver.assert(assumption);
    }

    // Assume invariant holds for pre-iteration values.
    // Collect as Bool values too, for inner loop context.
    let mut inner_assumptions: Vec<Bool> = ctx.extra_assumptions.to_vec();
    for inv in invariants {
        let inv_val = encode_pure_expr(inv, &pre_env, ctx.vctx, ctx.defs)
            .map_err(FnContractError::EncodingError)?;
        let inv_bool = inv_val.to_bool().map_err(FnContractError::EncodingError)?;
        vc_solver.assert(&inv_bool);
        inner_assumptions.push(inv_bool);
    }

    // Evaluating the condition must be valid even when its result is false.
    // Check its calls before assuming the condition for the body.
    let precheck = PrecheckCtx {
        fn_requires: ctx.fn_requires,
        extra_assumptions: &inner_assumptions,
        self_fn: None,
        self_measures: None,
    };
    let cond_val = encode_pure_expr_checked(cond, &pre_env, ctx.vctx, ctx.defs, &precheck)
        .map_err(FnContractError::from)?;
    let cond_bool = cond_val.to_bool().map_err(FnContractError::EncodingError)?;
    vc_solver.assert(&cond_bool);
    inner_assumptions.push(cond_bool);

    // Also add fn_requires as Bool for inner loop context
    for req in ctx.fn_requires {
        let req_val = encode_pure_expr(req, &pre_env, ctx.vctx, ctx.defs)
            .map_err(FnContractError::EncodingError)?;
        inner_assumptions.push(req_val.to_bool().map_err(FnContractError::EncodingError)?);
    }

    // Execute the body to get post-iteration variable values
    let mut post_env = pre_env.clone();
    let mut body_constraints = Vec::new();
    execute_loop_body(
        body,
        &mut post_env,
        &mut body_constraints,
        &inner_assumptions,
        ctx.vctx,
        ctx.defs,
    )?;

    // Assert any constraints from nested loops (inner invariant ∧ ¬inner_cond)
    for c in &body_constraints {
        vc_solver.assert(c);
    }

    // Name updated indices once, outside all invariant quantifiers. Substituting
    // a branch condition into each read can duplicate nested quantifiers.
    for name in modified {
        if let Some(SmtValue::Int(value)) = post_env.get_mut(name) {
            let fresh = smt::dynamic_fresh("loop_post", &smt::sort_int());
            let index = smt::dynamic_as_int(&fresh).ok_or_else(|| {
                FnContractError::EncodingError("invalid loop post-state integer".to_owned())
            })?;
            vc_solver.assert(smt::int_eq(&index, value));
            *value = index;
        }
    }

    // Assert ¬invariant[post] — looking for counterexample to preservation
    let mut post_inv_bools = Vec::new();
    for inv in invariants {
        let inv_val = encode_pure_expr(inv, &post_env, ctx.vctx, ctx.defs)
            .map_err(FnContractError::EncodingError)?;
        let inv_bool = inv_val.to_bool().map_err(FnContractError::EncodingError)?;
        post_inv_bools.push(inv_bool);
    }
    let post_refs: Vec<&Bool> = post_inv_bools.iter().collect();
    let all_post = smt::bool_and(&post_refs);
    vc_solver.assert(smt::bool_not(&all_post));

    // Assert lambda axioms after all encoding
    assert_lambda_axioms_on(&vc_solver);

    match check_with_fn_domains(&vc_solver) {
        SatResult::Unsat => Ok(()),
        SatResult::Error(error) => Err(error.to_string().into()),
        SatResult::Sat | SatResult::Unknown(_) => Err(FnContractError::spanned(
            crate::messages::FN_LOOP_PRESERVATION_FAILED,
            invariants.first().and_then(super::expr_span),
        )),
    }
}

/// VC3: Verify termination — decreases measure is non-negative and strictly decreases.
///
/// Check: invariant ∧ cond → D ≥ 0 ∧ D[post] < D[pre]
fn verify_loop_termination(
    cond: &IRExpr,
    invariants: &[IRExpr],
    measures: &[IRExpr],
    body: &IRExpr,
    modified: &[String],
    env: &HashMap<String, SmtValue>,
    ctx: LoopVcCtx<'_>,
) -> Result<(), FnContractError> {
    let vc_solver = new_timed_solver();
    assert_lambda_axioms_on(&vc_solver);

    // Create fresh pre-iteration variables
    let counter = LOOP_VAR_COUNTER.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let mut pre_env = env.clone();
    for var_name in modified {
        if let Some(old_val) = env.get(var_name) {
            let fresh_name = format!("{var_name}_term_{counter}");
            let fresh_var = make_z3_var_from_smt(&fresh_name, old_val);
            pre_env.insert(var_name.clone(), fresh_var);
        }
    }

    // Assume requires ∧ extra_assumptions ∧ invariant ∧ cond
    let mut inner_assumptions: Vec<Bool> = ctx.extra_assumptions.to_vec();
    for req in ctx.fn_requires {
        let req_val = encode_pure_expr(req, &pre_env, ctx.vctx, ctx.defs)
            .map_err(FnContractError::EncodingError)?;
        let req_bool = req_val.to_bool().map_err(FnContractError::EncodingError)?;
        vc_solver.assert(&req_bool);
        inner_assumptions.push(req_bool);
    }
    for assumption in ctx.extra_assumptions {
        vc_solver.assert(assumption);
    }
    for inv in invariants {
        let inv_val = encode_pure_expr(inv, &pre_env, ctx.vctx, ctx.defs)
            .map_err(FnContractError::EncodingError)?;
        let inv_bool = inv_val.to_bool().map_err(FnContractError::EncodingError)?;
        vc_solver.assert(&inv_bool);
        inner_assumptions.push(inv_bool);
    }
    let cond_val = encode_pure_expr(cond, &pre_env, ctx.vctx, ctx.defs)
        .map_err(FnContractError::EncodingError)?;
    let cond_bool = cond_val.to_bool().map_err(FnContractError::EncodingError)?;
    vc_solver.assert(&cond_bool);
    inner_assumptions.push(cond_bool);

    // Evaluate decreases measure before iteration
    let pre_measures: Vec<SmtValue> = measures
        .iter()
        .map(|m| {
            encode_pure_expr(m, &pre_env, ctx.vctx, ctx.defs)
                .map_err(FnContractError::EncodingError)
        })
        .collect::<Result<_, _>>()?;

    // Execute body
    let mut post_env = pre_env.clone();
    let mut body_constraints = Vec::new();
    execute_loop_body(
        body,
        &mut post_env,
        &mut body_constraints,
        &inner_assumptions,
        ctx.vctx,
        ctx.defs,
    )?;

    // Assert any constraints from nested loops
    for c in &body_constraints {
        vc_solver.assert(c);
    }

    // Evaluate decreases measure after iteration
    let post_measures: Vec<SmtValue> = measures
        .iter()
        .map(|m| {
            encode_pure_expr(m, &post_env, ctx.vctx, ctx.defs)
                .map_err(FnContractError::EncodingError)
        })
        .collect::<Result<_, _>>()?;

    // For single measure: assert ¬(pre ≥ 0 ∧ post < pre)
    // For multiple measures: lexicographic ordering (first that differs must decrease)
    // Start with single measure (most common)
    if pre_measures.len() == 1 {
        let pre_m = pre_measures[0]
            .as_int()
            .map_err(FnContractError::EncodingError)?;
        let post_m = post_measures[0]
            .as_int()
            .map_err(FnContractError::EncodingError)?;
        let bounded = smt::int_ge(pre_m, &smt::int_lit(0));
        let decreases_strict = smt::int_lt(post_m, pre_m);
        let term_ok = smt::bool_and(&[&bounded, &decreases_strict]);
        vc_solver.assert(smt::bool_not(&term_ok));
    } else {
        // Lexicographic: ∃ i. (∀ j < i. mⱼ_post == mⱼ_pre) ∧ mᵢ_post < mᵢ_pre ∧ mᵢ_pre ≥ 0
        let mut lex_cases = Vec::new();
        for i in 0..pre_measures.len() {
            let mut conjuncts = Vec::new();
            // All measures before i are equal
            for j in 0..i {
                let pre_j = pre_measures[j]
                    .as_int()
                    .map_err(FnContractError::EncodingError)?;
                let post_j = post_measures[j]
                    .as_int()
                    .map_err(FnContractError::EncodingError)?;
                conjuncts.push(smt::int_eq(pre_j, post_j));
            }
            // Measure i strictly decreases and is bounded
            let pre_i = pre_measures[i]
                .as_int()
                .map_err(FnContractError::EncodingError)?;
            let post_i = post_measures[i]
                .as_int()
                .map_err(FnContractError::EncodingError)?;
            conjuncts.push(smt::int_ge(pre_i, &smt::int_lit(0)));
            conjuncts.push(smt::int_lt(post_i, pre_i));
            let refs: Vec<&Bool> = conjuncts.iter().collect();
            lex_cases.push(smt::bool_and(&refs));
        }
        let lex_refs: Vec<&Bool> = lex_cases.iter().collect();
        let lex_ok = smt::bool_or(&lex_refs);
        vc_solver.assert(smt::bool_not(&lex_ok));
    }

    // Assert lambda axioms after all encoding
    assert_lambda_axioms_on(&vc_solver);

    match check_with_fn_domains(&vc_solver) {
        SatResult::Unsat => Ok(()),
        SatResult::Error(error) => Err(error.to_string().into()),
        SatResult::Sat | SatResult::Unknown(_) => Err(FnContractError::spanned(
            crate::messages::FN_LOOP_TERMINATION_FAILED,
            measures.first().and_then(super::expr_span),
        )),
    }
}

/// Execute a while loop body, updating the environment with post-iteration values.
///
/// Processes assignments (`BinOp(OpEq, Var(name), expr)`) sequentially,
/// `VarDecl` for local temporaries, nested Blocks, and nested While loops.
///
/// `constraints` accumulates Z3 Bool assertions that must hold after execution
/// (e.g., inner loop postconditions: invariant ∧ ¬cond on fresh post-loop vars).
/// `assumptions` are Z3 Bool facts known to be true in the current context
/// (e.g., outer loop invariant ∧ outer condition ∧ fn requires). These are
/// passed as additional assumptions when verifying inner loop conditions.
fn execute_loop_body(
    body: &IRExpr,
    env: &mut HashMap<String, SmtValue>,
    constraints: &mut Vec<Bool>,
    assumptions: &[Bool],
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
) -> Result<(), FnContractError> {
    let facts: Vec<_> = assumptions
        .iter()
        .chain(constraints.iter())
        .cloned()
        .collect();
    let assumptions = facts.as_slice();
    let precheck = PrecheckCtx {
        fn_requires: &[],
        extra_assumptions: assumptions,
        self_fn: None,
        self_measures: None,
    };
    match body {
        IRExpr::Block { exprs, .. } => {
            for e in exprs {
                execute_loop_body(e, env, constraints, assumptions, vctx, defs)?;
            }
            Ok(())
        }

        IRExpr::VarDecl {
            name, init, rest, ..
        } => {
            let val = encode_pure_expr_checked(init, env, vctx, defs, &precheck)
                .map_err(FnContractError::from)?;
            let previous = env.insert(name.clone(), val);
            let result = execute_loop_body(rest, env, constraints, assumptions, vctx, defs);
            if let Some(previous) = previous {
                env.insert(name.clone(), previous);
            } else {
                env.remove(name);
            }
            result
        }

        // Assignment (`=`): var = expr. Keyed on the dedicated `OpAssign`
        // op so an equality comparison is never executed as a mutation.
        IRExpr::BinOp {
            op, left, right, ..
        } if op == "OpAssign" => {
            if let IRExpr::Var { name, .. } = left.as_ref() {
                let val = encode_pure_expr_checked(right, env, vctx, defs, &precheck)
                    .map_err(FnContractError::from)?;
                env.insert(name.clone(), val);
                Ok(())
            } else {
                Err(FnContractError::EncodingError(
                    "unsupported assignment target in loop body".to_owned(),
                ))
            }
        }

        IRExpr::IfElse {
            cond,
            then_body,
            else_body,
            ..
        } => {
            let cond_val = encode_pure_expr_checked(cond, env, vctx, defs, &precheck)
                .map_err(FnContractError::from)?;
            let cond_bool = cond_val.to_bool().map_err(FnContractError::EncodingError)?;

            // Then-branch: collect constraints separately, guard with cond
            let mut then_assumptions: Vec<Bool> = assumptions.to_vec();
            then_assumptions.push(cond_bool.clone());
            let mut then_constraints: Vec<Bool> = Vec::new();
            let mut then_env = env.clone();
            execute_loop_body(
                then_body,
                &mut then_env,
                &mut then_constraints,
                &then_assumptions,
                vctx,
                defs,
            )?;

            // Else-branch: collect constraints separately, guard with ¬cond
            let mut else_assumptions: Vec<Bool> = assumptions.to_vec();
            else_assumptions.push(smt::bool_not(&cond_bool));
            let mut else_constraints: Vec<Bool> = Vec::new();
            let mut else_env = env.clone();
            if let Some(eb) = else_body {
                execute_loop_body(
                    eb,
                    &mut else_env,
                    &mut else_constraints,
                    &else_assumptions,
                    vctx,
                    defs,
                )?;
            }

            // Guard branch constraints before propagating to the shared vector
            for c in then_constraints {
                constraints.push(smt::bool_implies(&cond_bool, &c));
            }
            for c in else_constraints {
                constraints.push(smt::bool_implies(&smt::bool_not(&cond_bool), &c));
            }

            // Merge: for each variable that changed in either branch,
            // set it to ite(cond, then_val, else_val)
            let mut changes = Vec::new();
            collect_modified_vars(body, &mut changes)?;
            for key in changes {
                let then_val = then_env.get(&key);
                let else_val = else_env.get(&key);
                if let (Some(tv), Some(ev)) = (then_val, else_val) {
                    let merged =
                        encode_ite(&cond_bool, tv, ev).map_err(FnContractError::EncodingError)?;
                    env.insert(key, merged);
                }
            }
            Ok(())
        }

        // Nested while loop: apply Hoare-logic abstraction.
        // The inner loop's effects must be modeled via invariant ∧ ¬cond,
        // not silently dropped.
        IRExpr::While {
            cond: inner_cond,
            invariants: inner_invs,
            decreases: inner_dec,
            body: inner_body,
            ..
        } => {
            // Collect variables modified by the inner loop
            let mut inner_modified = Vec::new();
            collect_modified_vars(inner_body, &mut inner_modified)?;
            inner_modified.sort();
            inner_modified.dedup();

            // Verify the inner loop's own conditions (init, preservation, termination).
            // Pass the outer context (outer invariant ∧ outer cond ∧ fn requires)
            // as extra assumptions so the inner loop can depend on them.
            // Inner loops are held to the same invariant requirement as top-level loops.
            verify_loop_conditions(
                inner_cond,
                inner_invs,
                inner_dec,
                inner_body,
                &inner_modified,
                env,
                LoopVcCtx {
                    fn_requires: &[], // captured in assumptions
                    extra_assumptions: assumptions,
                    vctx,
                    defs,
                },
            )?;

            // Post-loop abstraction: havoc modified variables, then
            // add inner invariant ∧ ¬inner_cond as constraints.
            let counter = LOOP_VAR_COUNTER.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            for var_name in &inner_modified {
                if let Some(old_val) = env.get(var_name) {
                    let fresh_name = format!("{var_name}_inner_{counter}");
                    let fresh_var = make_z3_var_from_smt(&fresh_name, old_val);
                    env.insert(var_name.clone(), fresh_var);
                }
            }

            // Assert inner invariant holds for post-loop values
            for inv in inner_invs {
                let inv_val = encode_pure_expr(inv, env, vctx, defs)
                    .map_err(FnContractError::EncodingError)?;
                let inv_bool = inv_val.to_bool().map_err(FnContractError::EncodingError)?;
                constraints.push(inv_bool);
            }

            // Assert ¬inner_cond (inner loop exited)
            let cond_val = encode_pure_expr(inner_cond, env, vctx, defs)
                .map_err(FnContractError::EncodingError)?;
            let cond_bool = cond_val.to_bool().map_err(FnContractError::EncodingError)?;
            constraints.push(smt::bool_not(&cond_bool));

            Ok(())
        }

        // Assert in loop body: VC check using assumptions (invariant ∧ cond ∧ fn_requires)
        // as context. If proved, assertion becomes available as a fact for subsequent code.
        IRExpr::Assert {
            local_domain,
            expr: assert_expr,
            span,
        } => {
            let assert_val = encode_pure_expr_checked(assert_expr, env, vctx, defs, &precheck)
                .map_err(FnContractError::from)?;
            let assert_bool = assert_val
                .to_bool()
                .map_err(FnContractError::EncodingError)?;

            // VC check: prove assert_expr holds given current assumptions + constraints
            let vc_solver = new_timed_solver();
            assert_lambda_axioms_on(&vc_solver);
            for assumption in assumptions {
                vc_solver.assert(assumption);
            }
            for c in constraints.iter() {
                vc_solver.assert(c);
            }
            vc_solver.assert(smt::bool_not(&assert_bool));
            assert_lambda_axioms_on(&vc_solver);

            match check_with_fn_domains(&vc_solver) {
                SatResult::Unsat => {
                    // Proved: assertion holds in loop body. Make available as fact.
                    constraints.push(assert_bool);
                    Ok(())
                }
                SatResult::Error(error) => Err(error.to_string().into()),
                SatResult::Sat | SatResult::Unknown(_) => Err(FnContractError::spanned(
                    crate::messages::assertion_failure(local_domain.as_deref()),
                    *span,
                )),
            }
        }

        // Assume in loop body: add as a fact without proof.
        IRExpr::Assume {
            expr: assume_expr, ..
        } => {
            let assume_val = encode_pure_expr_checked(assume_expr, env, vctx, defs, &precheck)
                .map_err(FnContractError::from)?;
            let assume_bool = assume_val
                .to_bool()
                .map_err(FnContractError::EncodingError)?;
            constraints.push(assume_bool);
            Ok(())
        }

        // A discarded value still evaluates its calls and must meet their domains.
        _ => encode_pure_expr_checked(body, env, vctx, defs, &precheck)
            .map(|_| ())
            .map_err(FnContractError::from),
    }
}

/// Collect variable names that are modified by assignments in a loop body.
fn collect_modified_vars(body: &IRExpr, modified: &mut Vec<String>) -> Result<(), FnContractError> {
    match body {
        IRExpr::Block { exprs, .. } => {
            for e in exprs {
                collect_modified_vars(e, modified)?;
            }
        }
        IRExpr::VarDecl { rest, .. } => {
            collect_modified_vars(rest, modified)?;
        }
        // Only assignments (`OpAssign`) modify variables; an equality
        // comparison (`OpEq`) does not.
        IRExpr::BinOp { op, left, .. } if op == "OpAssign" => {
            if let IRExpr::Var { name, .. } = left.as_ref() {
                modified.push(name.clone());
            } else {
                return Err(FnContractError::EncodingError(
                    "unsupported assignment target in loop body".to_owned(),
                ));
            }
        }
        IRExpr::IfElse {
            then_body,
            else_body,
            ..
        } => {
            collect_modified_vars(then_body, modified)?;
            if let Some(eb) = else_body {
                collect_modified_vars(eb, modified)?;
            }
        }
        IRExpr::While { body: inner, .. } => {
            collect_modified_vars(inner, modified)?;
        }
        _ => {}
    }
    Ok(())
}

// ── Recursive call encoding ─────────────────────────────────────────

/// Encode a recursive self-call: instead of expanding the body (which
/// would diverge), return a fresh Z3 variable constrained by the
/// function's `ensures` clauses with actual arguments substituted.
///
/// This implements modular verification: we trust the postcondition for
/// recursive calls (after proves it holds for all cases via induction).
pub(super) fn encode_recursive_self_call(
    self_fn: &IRFunction,
    actual_args: &[IRExpr],
    scope: PureEncodingScope<'_>,
) -> Result<SmtValue, String> {
    let ctx = scope.precheck.ok_or("missing recursive proof context")?;
    let pre_measures = ctx
        .self_measures
        .ok_or("missing recursive entry measures")?;
    let entry = scope
        .defs
        .get(&self_fn.name)
        .ok_or("missing recursive definition")?;
    if entry.params.len() != actual_args.len() {
        return Err("recursive self-call requires full application".to_owned());
    }
    // Evaluate inside out. Each inner hypothesis is justified by its own
    // domain/decrease VC before it can help discharge an outer call's VC.
    let values = actual_args
        .iter()
        .map(|arg| encode_pure_expr_checked(arg, scope.env, scope.vctx, scope.defs, ctx))
        .collect::<Result<Vec<_>, _>>()?;
    let mut call_env = scope.env.clone();
    for ((name, _), value) in entry.params.iter().zip(values) {
        call_env.insert(name.clone(), value);
    }
    let mut context = ctx.extra_assumptions.to_vec();
    for requirement in ctx.fn_requires {
        context.push(encode_pure_expr(requirement, scope.env, scope.vctx, scope.defs)?.to_bool()?);
    }
    let callee_domain = self_fn
        .requires
        .iter()
        .map(|req| encode_pure_expr(req, &call_env, scope.vctx, scope.defs)?.to_bool())
        .collect::<Result<Vec<_>, String>>()?;
    let dec = self_fn
        .decreases
        .as_ref()
        .filter(|dec| !dec.star)
        .ok_or("recursive induction requires a proved termination measure")?;
    let post_measures = dec
        .measures
        .iter()
        .map(|measure| encode_pure_expr(measure, &call_env, scope.vctx, scope.defs))
        .collect::<Result<Vec<_>, _>>()?;
    let decrease = recursive_decrease(pre_measures, &post_measures, scope.env, scope.vctx)?;
    for (obligation, message, measures) in [
        (
            smt::bool_and(&callee_domain.iter().collect::<Vec<_>>()),
            crate::messages::FN_CALL_PRECONDITION_FAILED,
            &[][..],
        ),
        (
            decrease,
            crate::messages::FN_TERMINATION_FAILED,
            pre_measures,
        ),
    ] {
        let status = check_recursive_obligation(&context, &obligation, measures, scope.vctx)?;
        if status != SatResult::Unsat {
            return Err(message.to_owned());
        }
    }
    static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let id = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let result = make_z3_bound_var_ctx(
        &format!("{}_rec_{id}", self_fn.name),
        &extract_return_type(&self_fn.ty),
        Some(scope.vctx),
    )?;
    call_env.insert("result".to_owned(), result.clone());
    let reached = smt::bool_and(&context.iter().collect::<Vec<_>>());
    SELF_CALL_REACH.with(|guards| guards.borrow_mut().push(reached.clone()));
    for postcondition in &self_fn.ensures {
        let term = encode_pure_expr(postcondition, &call_env, scope.vctx, scope.defs)?.to_bool()?;
        let hypothesis = smt::bool_implies(&reached, &term);
        // A local well-founded induction hypothesis, never a published callee
        // theorem. Clearing per-function axioms and successful registration are
        // still required; a false base case cannot be removed by another branch.
        push_lambda_axiom(hypothesis.clone());
        let frame = matches!(
            postcondition,
            IRExpr::Forall {
                domain: crate::ir::types::IRType::Int,
                ..
            }
        )
        .then(|| IndexFrame {
            reached: reached.clone(),
            env: call_env.clone(),
            clause: postcondition.clone(),
        });
        RECURSIVE_CALL_CONSTRAINTS.with(|facts| {
            facts.borrow_mut().push(RecursiveFact {
                formula: hypothesis,
                frame,
            })
        });
    }
    Ok(result)
}

fn check_recursive_obligation(
    context: &[Bool],
    obligation: &Bool,
    measures: &[SmtValue],
    vctx: &VerifyContext,
) -> Result<SatResult, String> {
    let query = |solver: &AbideSolver| {
        assert_lambda_axioms_on(solver);
        for fact in context {
            solver.assert(fact);
        }
        solver.assert(smt::bool_not(obligation));
    };
    // Z3 can diverge constructing even one nonempty recursive sequence.
    // A concrete singleton can refute a decrease. It cannot prove one.
    // Use a separate solver so even a timeout leaves the full query intact.
    if let Some(example) = singleton_example(measures, vctx, None)? {
        let probe = AbideSolver::new();
        let limit = FN_SOLVER_TIMEOUT_MS.with(Cell::get);
        probe.set_timeout(if limit == 0 { 200 } else { limit.min(200) });
        probe.assert(example);
        query(&probe);
        FN_TYPE_DOMAINS.with(|slot| {
            for domain in slot.borrow().iter() {
                probe.assert(domain);
            }
        });
        match probe.check() {
            status @ (SatResult::Sat | SatResult::Error(_)) => return Ok(status),
            SatResult::Unsat | SatResult::Unknown(_) => {}
        }
    }
    let solver = new_timed_solver();
    query(&solver);
    Ok(check_with_fn_domains(&solver))
}

fn observed_key(expr: &IRExpr) -> Option<i64> {
    use crate::ir::types::LitVal;
    if let IRExpr::BinOp { op, right, .. } = expr {
        if op == "OpMapHas" {
            if let IRExpr::Lit {
                value: LitVal::Int { value },
                ..
            } = &**right
            {
                return Some(*value);
            }
        }
    }
    let mut key = None;
    expr.for_each_child(&mut |e| {
        if key.is_none() {
            key = observed_key(e)
        }
    });
    key
}

fn singleton_example(
    measures: &[SmtValue],
    vctx: &VerifyContext,
    body: Option<&IRExpr>,
) -> Result<Option<Bool>, String> {
    use crate::ir::types::IRType;
    for measure in measures {
        let SmtValue::Dynamic(root) = measure else {
            continue;
        };
        let Some((name, dt)) = vctx
            .adt_sorts
            .iter()
            .find(|(_, dt)| dt.sort() == smt::dynamic_sort(root))
        else {
            continue;
        };
        let Some(IRType::Enum { variants, .. }) = vctx.enum_types.get(name) else {
            continue;
        };
        let Some(leaf) = dt.variants.iter().find(|ctor| ctor.accessors.is_empty()) else {
            continue;
        };
        for (variant, ctor) in variants.iter().zip(&dt.variants) {
            for (pos, field) in variant.fields.iter().enumerate() {
                let element = match &field.ty {
                    IRType::Seq { element } => element,
                    IRType::Map { key, value } if matches!(key.as_ref(), IRType::Int) => value,
                    _ => continue,
                };
                if !matches!(element.as_ref(), IRType::Enum { name: child, .. } if name == child) {
                    continue;
                }
                let value = SmtValue::Dynamic(smt::func_decl_apply(&leaf.constructor, &[]));
                let singleton = if matches!(field.ty, IRType::Map { .. }) {
                    let Some(key) = body.and_then(observed_key) else {
                        continue;
                    };
                    let empty =
                        smt::dynamic_to_typed_value(smt::default_dynamic(&field.ty)?, &field.ty);
                    smt::map_store(&empty, &smt::int_val(key), &value, element)?
                } else {
                    smt::seq_literal(element, &[value])?
                };
                let mut args = ctor
                    .accessors
                    .iter()
                    .map(|f| smt::func_decl_apply(f, &[root]))
                    .collect::<Vec<_>>();
                *args
                    .get_mut(pos)
                    .ok_or("missing collection field accessor")? = singleton.to_dynamic();
                let witness =
                    smt::func_decl_apply(&ctor.constructor, &args.iter().collect::<Vec<_>>());
                return Ok(Some(smt::dynamic_eq(root, &witness)));
            }
        }
    }
    Ok(None)
}

/// Prove a strict decrease of the first differing component. Equal enum
/// components must denote equal values to advance to a later component.
fn recursive_decrease(
    before: &[SmtValue],
    after: &[SmtValue],
    locals: &HashMap<String, SmtValue>,
    vctx: &VerifyContext,
) -> Result<Bool, String> {
    if before.is_empty() || before.len() != after.len() {
        return Err("incompatible recursive termination measures".into());
    }
    let mut cases = Vec::new();
    let mut prefix = Vec::new();
    for (old, new) in before.iter().zip(after) {
        let smaller = match (old, new) {
            (SmtValue::Int(a), SmtValue::Int(b)) => {
                smt::bool_and(&[&smt::int_ge(b, &smt::int_lit(0)), &smt::int_lt(b, a)])
            }
            _ => structural_decrease(old, new, locals, vctx)?,
        };
        let mut clause: Vec<_> = prefix.iter().collect();
        clause.push(&smaller);
        cases.push(smt::bool_and(&clause));
        prefix.push(smt::smt_eq(old, new)?);
    }
    Ok(smt::bool_or(&cases.iter().collect::<Vec<_>>()))
}

/// Build rank comparisons only for child paths of the same enum.
/// Product projections are total. Collection selectors are partial, so
/// a read must guard the entire remaining path beneath it. Only instantiate
/// observed reads: universal rank axioms make even equal-parent failures
/// require a model of an unbounded family of recursive values.
fn structural_children(
    owner: &str,
    ty: &crate::ir::types::IRType,
    value: &smt::Dynamic,
    reads: &[(smt::Dynamic, smt::Dynamic)],
    smaller: &impl Fn(&smt::Dynamic) -> Result<Bool, String>,
    facts: &mut Vec<Bool>,
) -> Result<(), String> {
    use crate::ir::types::IRType;
    match ty {
        IRType::Enum { name, .. } if name == owner => facts.push(smaller(value)?),
        // A generated domain predicate can return to its own type through
        // another enum. Walk the finite IR expansion only. A nominal back
        // reference carries no fields and must never restart the traversal.
        IRType::Enum { name, variants } if ty.has_variant_fields() => {
            let dt = smt::enum_sort(name, variants)?;
            for (variant, ctor) in variants.iter().zip(&dt.variants) {
                let mut nested = Vec::new();
                for (field, accessor) in variant.fields.iter().zip(&ctor.accessors) {
                    let projected = smt::func_decl_apply(accessor, &[value]);
                    structural_children(owner, &field.ty, &projected, reads, smaller, &mut nested)?;
                }
                if !nested.is_empty() {
                    let active =
                        smt::dynamic_as_bool(&smt::func_decl_apply(&ctor.tester, &[value]))
                            .ok_or("expected constructor tester")?;
                    facts.extend(nested.iter().map(|fact| smt::bool_implies(&active, fact)));
                }
            }
        }
        IRType::Refinement { base, .. } => {
            structural_children(owner, base, value, reads, smaller, facts)?
        }
        IRType::Record { name, fields } => {
            let product = smt::record_sort(name, fields)?;
            for (field, accessor) in fields.iter().zip(&product.variants[0].accessors) {
                let projected = smt::func_decl_apply(accessor, &[value]);
                structural_children(owner, &field.ty, &projected, reads, smaller, facts)?;
            }
        }
        IRType::Tuple { elements } => {
            let product = smt::tuple_sort(elements)?;
            for (ty, accessor) in elements.iter().zip(&product.variants[0].accessors) {
                let projected = smt::func_decl_apply(accessor, &[value]);
                structural_children(owner, ty, &projected, reads, smaller, facts)?;
            }
        }
        IRType::Seq { element } | IRType::Map { value: element, .. } => {
            let collection = smt::dynamic_to_typed_value(value.clone(), ty);
            for (receiver, index) in reads {
                if !value.same_term(receiver) {
                    continue;
                }
                let (guard, child) = if let IRType::Map { key, .. } = ty {
                    let key = smt::dynamic_to_typed_value(index.clone(), key);
                    let present = smt::map_has(&collection, &key, element)?.to_bool()?;
                    (present, smt::map_lookup(&collection, &key, element)?)
                } else {
                    let i = smt::dynamic_to_typed_value(index.clone(), &IRType::Int);
                    let length = smt::seq_length(&collection, element)?;
                    let within = smt::bool_and(&[
                        &smt::int_ge(i.as_int()?, &smt::int_lit(0)),
                        &smt::int_lt(i.as_int()?, length.as_int()?),
                    ]);
                    (within, smt::seq_index(&collection, &i, element)?)
                };
                let mut nested = Vec::new();
                structural_children(
                    owner,
                    element,
                    &child.to_dynamic(),
                    reads,
                    smaller,
                    &mut nested,
                )?;
                for fact in nested {
                    facts.push(smt::bool_implies(&guard, &fact));
                }
            }
        }
        _ => {}
    }
    Ok(())
}

/// Every finite constructor tree admits a natural height. Instantiate only
/// the strict inequalities for active constructor children at observed terms.
/// An arbitrary interpretation satisfying these facts must imply the desired
/// decrease. The private rank never becomes an axiom of the user's program.
fn structural_decrease(
    before: &SmtValue,
    after: &SmtValue,
    locals: &HashMap<String, SmtValue>,
    vctx: &VerifyContext,
) -> Result<Bool, String> {
    let (SmtValue::Dynamic(root), SmtValue::Dynamic(next)) = (before, after) else {
        return Err("expected compatible recursive enum measures".into());
    };
    let sort = smt::dynamic_sort(root);
    let (name, dt) = vctx
        .adt_sorts
        .iter()
        .find(|(_, dt)| dt.sort() == sort)
        .ok_or("expected a recursive datatype measure")?;
    if smt::dynamic_sort(next) != sort {
        return Err("incompatible structural measures".into());
    }
    let Some(crate::ir::types::IRType::Enum { variants, .. }) = vctx.enum_types.get(name) else {
        return Err("missing recursive datatype definition".into());
    };
    let rank = smt::func_decl(
        &format!("$structural.height.{name}"),
        &[&sort],
        &smt::sort_int(),
    );
    let height = |d: &smt::Dynamic| {
        smt::dynamic_as_int(&smt::func_decl_apply(&rank, &[d]))
            .ok_or("structural height must be an integer")
    };
    let mut reads = Vec::new();
    let mut parents = Vec::new();
    for value in [before, after].into_iter().chain(locals.values()) {
        let SmtValue::Dynamic(value) = value else {
            continue;
        };
        let mut term = Some(value.clone());
        while let Some(current) = term {
            if smt::dynamic_sort(&current) == sort {
                parents.push(current.clone());
            }
            if let Some((receiver, key)) = current.collection_read()? {
                reads.push((receiver.clone(), key));
                term = Some(receiver);
            } else {
                term = current.selector_parent()?;
            }
        }
    }
    let mut facts = Vec::new();
    for parent in parents {
        let parent_height = height(&parent)?;
        for (variant, native) in variants.iter().zip(&dt.variants) {
            let mut children = Vec::new();
            for (field, accessor) in variant.fields.iter().zip(&native.accessors) {
                let value = smt::func_decl_apply(accessor, &[&parent]);
                structural_children(
                    name,
                    &field.ty,
                    &value,
                    &reads,
                    &|child| Ok(smt::int_lt(&height(child)?, &parent_height)),
                    &mut children,
                )?;
            }
            if children.is_empty() {
                continue;
            }
            let active = smt::dynamic_as_bool(&smt::func_decl_apply(&native.tester, &[&parent]))
                .ok_or("constructor test must be Boolean")?;
            for child in children {
                facts.push(smt::bool_implies(&active, &child));
            }
        }
    }
    Ok(smt::bool_implies(
        &smt::bool_and(&facts.iter().collect::<Vec<_>>()),
        &smt::int_lt(&height(next)?, &height(root)?),
    ))
}

/// Extract the return type from a (curried) function type.
pub(super) fn extract_return_type(ty: &crate::ir::types::IRType) -> crate::ir::types::IRType {
    let mut current = ty;
    while let crate::ir::types::IRType::Fn { result, .. } = current {
        current = result;
    }
    current.clone()
}

// ── Function termination verification ───────────────────────────────

/// Verify termination for a recursive function with a `decreases` clause.
///
/// Walks the function body to find all recursive call sites (calls to
/// `func.name`). For each call site, extracts the path condition (branch
/// conditions that must be true for the call to be reached) and the actual
/// arguments. Then checks:
///
/// `requires ∧ path_condition → measure(actual_args) < measure(formal_params) ∧ measure(actual_args) ≥ 0`
///
/// Returns `Ok(())` if all recursive calls provably decrease the measure,
/// or `Err(message)` if any call fails.
fn verify_fn_termination(
    func: &crate::ir::types::IRFunction,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
) -> Result<(), FnContractError> {
    let dec = func.decreases.as_ref().ok_or_else(|| {
        "internal error: verify_fn_termination called without decreases".to_owned()
    })?;
    if dec.star || !super::recursive::is_recursive(func) {
        return Ok(()); // Loop termination is checked independently by Hoare VCs.
    }

    // Uncurry the function to get params and body
    let entry = defs
        .get(&func.name)
        .ok_or_else(|| format!("function '{}' not found in DefEnv", func.name))?;
    let params = &entry.params;

    // Termination is checked over the same typed input domain as contracts.
    let _proof_facts = FunctionProofFacts;
    let mut env: HashMap<String, SmtValue> = HashMap::new();
    let mut domains = Vec::new();
    let mut requires_bools = Vec::new();
    for (name, ty) in params {
        let var = make_z3_var_ctx(name, ty, Some(vctx))?;
        super::harness::append_value_enum_domains(vctx, ty, &var, &mut domains)?;
        env.insert(name.clone(), var);
    }

    FN_TYPE_DOMAINS.with(|slot| *slot.borrow_mut() = domains);

    for req in &func.requires {
        let value = encode_termination_at_path(req, &env, vctx, defs, &requires_bools)?;
        requires_bools.push(value.to_bool()?);
    }
    // Find all recursive call sites with their path conditions
    // call_sites: (path_conditions, actual_args, env_at_call_site)
    let mut call_sites: Vec<RecursiveCallSite> = Vec::new();
    let mut body_env = env.clone();
    let mut path_conds = requires_bools.clone();
    let mut search = RecursiveCallSearch {
        fn_name: &func.name,
        params,
        vctx,
        defs,
        path_conds: &mut path_conds,
        call_sites: &mut call_sites,
    };
    collect_recursive_calls(&entry.body, &mut body_env, &mut search)?;

    if call_sites.is_empty() {
        return Ok(()); // no recursive calls — trivially terminating
    }

    // Encode the decreases measures for the formal parameters
    let pre_measures: Vec<SmtValue> = dec
        .measures
        .iter()
        .map(|m| encode_termination_at_path(m, &env, vctx, defs, &requires_bools))
        .collect::<Result<_, _>>()?;

    // Check each recursive call site
    for (path_conds, actual_args, call_env, call_span) in &call_sites {
        // Evaluate actual arg values in the call-site env
        debug_assert_eq!(
            actual_args.len(),
            params.len(),
            "recursive call collection records only full-arity self-calls"
        );
        let mut substituted_env = env.clone();
        for (i, (param_name, _)) in params.iter().enumerate() {
            let val =
                encode_termination_at_path(&actual_args[i], call_env, vctx, defs, path_conds)?;
            substituted_env.insert(param_name.clone(), val);
        }

        // Evaluate measures with actual args
        let post_measures: Vec<SmtValue> = dec
            .measures
            .iter()
            .map(|m| encode_termination_at_path(m, &substituted_env, vctx, defs, path_conds))
            .collect::<Result<_, _>>()?;

        // Evaluate callee requires with actual args (for precondition check)
        let mut callee_requires_bools: Vec<Bool> = Vec::new();
        for req in &func.requires {
            let req_val =
                encode_termination_at_path(req, &substituted_env, vctx, defs, path_conds)?;
            callee_requires_bools.push(req_val.to_bool()?);
        }

        // ── VC1: Callee precondition ────────────────────────────────
        // requires(caller) ∧ path_condition → requires(actual_args)
        {
            let vc_solver = new_timed_solver();
            assert_lambda_axioms_on(&vc_solver);
            for pc in path_conds {
                vc_solver.assert(pc);
            }
            // Assert ¬callee_requires — looking for counterexample
            let callee_refs: Vec<&Bool> = callee_requires_bools.iter().collect();
            let all_callee_req = smt::bool_and(&callee_refs);
            vc_solver.assert(smt::bool_not(&all_callee_req));
            if check_with_fn_domains(&vc_solver) != SatResult::Unsat {
                return Err(FnContractError::spanned(
                    crate::messages::FN_CALL_PRECONDITION_FAILED,
                    *call_span,
                ));
            }
        }

        // ── VC2: Measure decreases and is bounded ───────────────────
        // requires(caller) ∧ path_condition → post_measure < pre_measure ∧ post_measure ≥ 0
        {
            let decrease = recursive_decrease(&pre_measures, &post_measures, call_env, vctx)?;
            match check_recursive_obligation(path_conds, &decrease, &pre_measures, vctx)? {
                SatResult::Unsat => {}
                _ => {
                    return Err(FnContractError::spanned(
                        crate::messages::FN_TERMINATION_FAILED,
                        *call_span,
                    ));
                }
            }
        }
    }

    Ok(())
}

/// Evaluate a partial argument or measure in the caller state where it is
/// reached. The callee contract and the decrease being checked are unavailable.
fn encode_termination_at_path(
    expr: &IRExpr,
    env: &HashMap<String, SmtValue>,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    path: &[Bool],
) -> Result<SmtValue, String> {
    if path.is_empty() || !defs.needs_strict_evaluation(expr) {
        return encode_pure_expr(expr, env, vctx, defs);
    }
    let guard = smt::bool_and(&path.iter().collect::<Vec<_>>());
    super::call_domains::with_guard(guard, || encode_pure_expr(expr, env, vctx, defs))
}

// A recursive initializer's value is unavailable until its contract and
// termination have been proved. Use an unconstrained value of its declared
// type, never a stale shadowed binding or an assumed recursive postcondition.
fn termination_binding_value(
    expr: &IRExpr,
    ty: &crate::ir::types::IRType,
    env: &HashMap<String, SmtValue>,
    search: &RecursiveCallSearch<'_, '_>,
) -> Result<SmtValue, String> {
    if defenv::free_vars(expr).contains(search.fn_name) {
        let id = LOOP_VAR_COUNTER.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        make_z3_var(&format!("__termination_result_{id}"), ty)
    } else {
        encode_termination_at_path(expr, env, search.vctx, search.defs, search.path_conds)
    }
}

fn pattern_binds(pattern: &crate::ir::types::IRPattern, name: &str) -> bool {
    use crate::ir::types::IRPattern;
    match pattern {
        IRPattern::PVar { name: bound } => bound == name,
        IRPattern::PWild => false,
        IRPattern::PCtor { fields, .. } => fields
            .iter()
            .any(|field| pattern_binds(&field.pattern, name)),
        IRPattern::POr { left, right } => pattern_binds(left, name) || pattern_binds(right, name),
    }
}

/// Recursively walk a function body to find all recursive call sites.
///
/// Collects `(path_conditions, actual_arguments)` for each call to `fn_name`.
/// The path conditions are Z3 Bool expressions representing the branch
/// conditions that must hold for the call to be reached.
fn collect_recursive_calls(
    expr: &IRExpr,
    env: &mut HashMap<String, SmtValue>,
    search: &mut RecursiveCallSearch<'_, '_>,
) -> Result<(), String> {
    match expr {
        IRExpr::App { .. } => {
            if let Some((name, args)) = defenv::decompose_app_chain_public(expr) {
                if name == search.fn_name && args.len() == search.params.len() {
                    // Record the env snapshot at this call site so that
                    // local variables (let/var bindings) are available
                    // when evaluating the actual arguments later.
                    search.call_sites.push((
                        search.path_conds.clone(),
                        args,
                        env.clone(),
                        super::expr_span(expr),
                    ));
                }
            }
            if let IRExpr::App {
                func,
                arg: Some(arg),
                ..
            } = expr
            {
                collect_recursive_calls(func, env, search)?;
                collect_recursive_calls(arg, env, search)?;
            }
        }
        IRExpr::Lam {
            param,
            param_type,
            body,
            ..
        } => {
            // Lam introduces a binding — create a Z3 var for it
            if !env.contains_key(param) {
                if let Ok(var) = make_z3_var(param, param_type) {
                    env.insert(param.clone(), var);
                }
            }
            collect_recursive_calls(body, env, search)?;
        }
        IRExpr::BinOp {
            op, left, right, ..
        } if op == "OpAssign" => {
            let IRExpr::Var { name, .. } = left.as_ref() else {
                return Err("unsupported assignment target in termination checking".to_owned());
            };
            collect_recursive_calls(right, env, search)?;
            let value = encode_termination_at_path(
                right,
                env,
                search.vctx,
                search.defs,
                search.path_conds,
            )?;
            env.insert(name.clone(), value);
        }
        // Generated domain predicates visit every present map value and
        // every in-range sequence element. Check the recursive call for an
        // arbitrary fresh key/index under exactly the generated implication.
        IRExpr::Forall {
            var, domain, body, ..
        } if search.fn_name.starts_with("$domain_") && var.starts_with("$domain_") => {
            let IRExpr::BinOp {
                op, left, right, ..
            } = body.as_ref()
            else {
                return Err("expected guarded collection membership".to_owned());
            };
            if op != "OpImplies" || defenv::free_vars(left).contains(search.fn_name) {
                return Err("expected nonrecursive collection membership guard".to_owned());
            }
            let mut scoped = env.clone();
            let arbitrary = smt::dynamic_fresh("domain_index", &smt::ir_type_to_sort(domain)?);
            scoped.insert(var.clone(), smt::dynamic_to_typed_value(arbitrary, domain));
            let guard = encode_termination_at_path(
                left,
                &scoped,
                search.vctx,
                search.defs,
                search.path_conds,
            )?;
            search.path_conds.push(guard.to_bool()?);
            let result = collect_recursive_calls(right, &mut scoped, search);
            search.path_conds.pop();
            result?;
        }
        IRExpr::BinOp { left, right, .. } => {
            collect_recursive_calls(left, env, search)?;
            collect_recursive_calls(right, env, search)?;
        }
        IRExpr::Field { expr: operand, .. }
        | IRExpr::Card { expr: operand, .. }
        | IRExpr::UnOp { operand, .. } => {
            collect_recursive_calls(operand, env, search)?;
        }
        IRExpr::Tuple { elements, .. } | IRExpr::SeqLit { elements, .. } => {
            for element in elements {
                collect_recursive_calls(element, env, search)?;
            }
        }
        IRExpr::IfElse {
            cond,
            then_body,
            else_body,
            ..
        } => {
            let cond_val =
                encode_termination_at_path(cond, env, search.vctx, search.defs, search.path_conds)?;
            let cond_bool = cond_val.to_bool()?;

            let mut then_env = env.clone();
            search.path_conds.push(cond_bool.clone());
            collect_recursive_calls(then_body, &mut then_env, search)?;
            search.path_conds.pop();

            let mut else_env = env.clone();
            if let Some(eb) = else_body {
                search.path_conds.push(smt::bool_not(&cond_bool));
                collect_recursive_calls(eb, &mut else_env, search)?;
                search.path_conds.pop();
            }
            for (name, value) in env.iter_mut() {
                *value = encode_ite(&cond_bool, &then_env[name], &else_env[name])?;
            }
        }
        IRExpr::Match {
            scrutinee, arms, ..
        } => {
            collect_recursive_calls(scrutinee, env, search)?;
            let scrut_val = encode_termination_at_path(
                scrutinee,
                env,
                search.vctx,
                search.defs,
                search.path_conds,
            )?;

            // Match arms are sequential: arm k is reached only if all prior
            // arm conditions (pattern ∧ guard) were false. Accumulate the
            // negation of prior arm conditions as path context.
            let mut prior_negations: Vec<Bool> = Vec::new();
            for arm in arms {
                let pat_cond =
                    encode_pattern_cond(&scrut_val, &arm.pattern, &HashMap::new(), search.vctx)?;
                // The arm's guard and body see the variables its pattern
                // binds; they go out of scope again after the arm.
                let outer_env = env.clone();
                super::encode::bind_pattern_vars(&arm.pattern, &scrut_val, env, search.vctx)?;
                let full_arm_cond = if let Some(guard) = &arm.guard {
                    let guard_val = encode_termination_at_path(
                        guard,
                        env,
                        search.vctx,
                        search.defs,
                        search.path_conds,
                    )?;
                    let guard_bool = guard_val.to_bool()?;
                    smt::bool_and(&[&pat_cond, &guard_bool])
                } else {
                    pat_cond.clone()
                };

                // This arm's path: prior arms all failed + this arm matched
                let n_prior = prior_negations.len();
                for neg in &prior_negations {
                    search.path_conds.push(neg.clone());
                }
                search.path_conds.push(pat_cond);
                if let Some(guard) = &arm.guard {
                    let guard_val = encode_termination_at_path(
                        guard,
                        env,
                        search.vctx,
                        search.defs,
                        search.path_conds,
                    )?;
                    search.path_conds.push(guard_val.to_bool()?);
                    collect_recursive_calls(&arm.body, env, search)?;
                    search.path_conds.pop(); // guard
                } else {
                    collect_recursive_calls(&arm.body, env, search)?;
                }
                search.path_conds.pop(); // pattern
                                         // Pop prior negations
                for _ in 0..n_prior {
                    search.path_conds.pop();
                }

                // Restore the pattern's names; keep assignments the arm made
                // to variables that exist outside it.
                let arm_env = std::mem::replace(env, outer_env);
                for (name, value) in arm_env {
                    if let Some(outer) = env.get_mut(&name) {
                        if !pattern_binds(&arm.pattern, &name) {
                            *outer = value;
                        }
                    }
                }

                // For subsequent arms: this arm's condition was false
                prior_negations.push(smt::bool_not(&full_arm_cond));
            }
        }
        IRExpr::Let { bindings, body, .. } => {
            let mut local_env = env.clone();
            for b in bindings {
                collect_recursive_calls(&b.expr, &mut local_env, search)?;
                let val = termination_binding_value(&b.expr, &b.ty, &local_env, search)?;
                local_env.insert(b.name.clone(), val);
            }
            collect_recursive_calls(body, &mut local_env, search)?;
        }
        IRExpr::Block { exprs, .. } => {
            for e in exprs {
                collect_recursive_calls(e, env, search)?;
            }
        }
        IRExpr::VarDecl {
            name,
            ty,
            init,
            rest,
            ..
        } => {
            collect_recursive_calls(init, env, search)?;
            let val = termination_binding_value(init, ty, env, search)?;
            let previous = env.insert(name.clone(), val);
            let result = collect_recursive_calls(rest, env, search);
            if let Some(previous) = previous {
                env.insert(name.clone(), previous);
            } else {
                env.remove(name);
            }
            result?;
        }
        IRExpr::Assert { expr, .. } | IRExpr::Assume { expr, .. } => {
            collect_recursive_calls(expr, env, search)?;
        }
        IRExpr::While { .. } => {
            return Err(
                "termination checking for recursive functions containing loops is unsupported"
                    .to_owned(),
            );
        }
        IRExpr::Var { .. } => {}
        _ if defenv::free_vars(expr).contains(search.fn_name) => {
            return Err(
                "termination checking does not yet support this recursive expression".to_owned(),
            );
        }
        _ => {}
    }
    Ok(())
}

/// Encode an imperative if/else that may contain while loops or assignments.
///
/// Evaluates both branches with cloned environments, then merges
/// modified variables using ITE on the condition.
pub(super) fn encode_imperative_if_else(
    cond: &IRExpr,
    then_body: &IRExpr,
    else_body: Option<&IRExpr>,
    env: &mut HashMap<String, SmtValue>,
    solver_constraints: &mut Vec<Bool>,
    ctx: FnBodyCtx<'_>,
) -> Result<SmtValue, FnContractError> {
    let cond_val = encode_pure_expr_checked(cond, env, ctx.vctx, ctx.defs, &ctx.precheck())
        .map_err(FnContractError::from)?;
    let cond_bool = cond_val.to_bool().map_err(FnContractError::EncodingError)?;

    // Then-branch: condition is known true → add it as assumption.
    // Collect constraints separately so they can be guarded by cond.
    let mut then_assumptions: Vec<Bool> = ctx.extra_assumptions.to_vec();
    then_assumptions.push(cond_bool.clone());
    let mut then_constraints: Vec<Bool> = Vec::new();
    let mut then_env = env.clone();
    let then_ctx = FnBodyCtx {
        extra_assumptions: &then_assumptions,
        ..ctx
    };
    let then_val = encode_fn_body(then_body, &mut then_env, &mut then_constraints, then_ctx)?;

    // Else-branch: condition is known false → add ¬cond as assumption.
    let mut else_assumptions: Vec<Bool> = ctx.extra_assumptions.to_vec();
    else_assumptions.push(smt::bool_not(&cond_bool));
    let mut else_constraints: Vec<Bool> = Vec::new();
    let mut else_env = env.clone();
    let else_val = if let Some(eb) = else_body {
        let else_ctx = FnBodyCtx {
            extra_assumptions: &else_assumptions,
            ..ctx
        };
        encode_fn_body(eb, &mut else_env, &mut else_constraints, else_ctx)?
    } else {
        smt::bool_val(true)
    };

    // Merge environments: for variables that differ between branches, use ITE
    let all_keys: HashSet<String> = then_env.keys().chain(else_env.keys()).cloned().collect();
    for key in all_keys {
        let then_v = then_env.get(&key);
        let else_v = else_env.get(&key);
        if let (Some(tv), Some(ev)) = (then_v, else_v) {
            let merged = encode_ite(&cond_bool, tv, ev).map_err(FnContractError::EncodingError)?;
            env.insert(key, merged);
        }
    }

    // Guard branch constraints with the branch condition.
    // Then-branch constraints hold only when cond is true.
    // Else-branch constraints hold only when cond is false.
    // This prevents unreachable-branch facts from polluting the solver.
    for c in then_constraints {
        solver_constraints.push(smt::bool_implies(&cond_bool, &c));
    }
    for c in else_constraints {
        solver_constraints.push(smt::bool_implies(&smt::bool_not(&cond_bool), &c));
    }

    // A one-sided statement has unit type. Both paths have already contributed
    // their effects and guarded obligations; there is no Boolean else value to
    // merge with a tuple-valued then branch.
    if else_body.is_none() {
        smt::tuple_value(&[], Vec::new()).map_err(FnContractError::EncodingError)
    } else {
        encode_ite(&cond_bool, &then_val, &else_val).map_err(FnContractError::EncodingError)
    }
}

#[cfg(test)]
mod fn_contract_residual_mutation_tests {
    use super::*;
    use crate::ir::types::{IRProgram, IRType, LitVal};

    fn empty_ir() -> IRProgram {
        IRProgram {
            types: vec![],
            constants: vec![],
            functions: vec![],
            entities: vec![],
            interfaces: vec![],
            systems: vec![],
            verifies: vec![],
            theorems: vec![],
            axioms: vec![],
            lemmas: vec![],
            scenes: vec![],
        }
    }

    #[test]
    fn closed_enum_map_domain_is_total_but_partial_reads_are_not() {
        let ir = crate::verify::tests::lower_source_file(
            "closed.ab",
            "
enum Color = Red | Blue;
fn closed(): bool { exists m:Map<Color,int> | true }
fn partial(): bool { exists m:Map<Color,int> | m[@Red] == 7 }
",
        );
        for (name, total) in [("closed", true), ("partial", false)] {
            let f = ir.functions.iter().find(|f| f.name == name).unwrap();
            assert_eq!(total_logic_expression(&f.body), total, "{name}");
        }
    }

    #[test]
    fn direct_atomic_one_sided_branch_has_a_checked_noop_path() {
        let ir = super::super::tests::lower_source_file(
            "one_sided.ab",
            "entity Cell { x: int = 0; action run(flag: bool) = { if flag { x' = 1; } } }",
        );
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let function = ir
            .functions
            .iter()
            .find(|f| f.is_atomic_computation)
            .unwrap();
        assert!(verify_single_fn_contract(function, &vctx, &defs).is_ok());
    }

    #[test]
    fn recursive_frame_countermodel_decodes_sets_in_sequence_elements() {
        let source = include_str!("../../../abide/tests/fixtures/record_removal.ab")
            .replace("q[j+1]", "q[j]");
        let ir = super::super::tests::lower_source_file("frame.ab", &source);
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let Err(FnContractError::Counterexample(values)) =
            verify_single_fn_contract(&ir.functions[0], &vctx, &defs)
        else {
            panic!("expected a confirmed violation with finite sets on every record");
        };
        let q = &values[0].1;
        let index: usize = values[1].1.parse().unwrap();
        let len = q.matches("affinity: {").count();
        assert_eq!(q.matches("deps: {").count(), len);
        assert!(index + 1 < len && !q.contains('?'), "{values:?}");
    }

    #[test]
    fn counterexample_probes_cover_empty_recursive_inputs() {
        let ty = crate::ir::types::IRType::Seq {
            element: Box::new(crate::ir::types::IRType::Int),
        };
        let value = smt::dynamic_to_typed_value(
            smt::dynamic_fresh(
                "input_sequence",
                &smt::ir_type_to_sort(&ty).expect("valid test encoding"),
            ),
            &ty,
        );
        let mut probes = Vec::new();
        append_counterexample_probes(&ty, &value, &mut probes, &mut Vec::new()).unwrap();
        let solver = AbideSolver::new();
        let length = smt::seq_length(&value, &crate::ir::types::IRType::Int).unwrap();
        solver.assert(smt::int_eq(length.as_int().unwrap(), &smt::int_lit(0)));
        let refs: Vec<_> = probes.iter().collect();
        solver.assert(smt::bool_or(&refs));
        assert_eq!(
            solver.check(),
            SatResult::Sat,
            "base-case witnesses must remain searchable"
        );
    }

    #[test]
    fn function_entry_preserves_nested_enum_domains_without_excluding_variants() {
        let ir = super::super::tests::lower_source_file(
            "enum_domain.ab",
            r"enum Earlier = X | Y;
enum Page = A | B | C;
struct Cell { page: Page }
fn valid(xs: Seq<Cell>): bool requires #xs > 0 ensures result
{ xs[0].page == @A or xs[0].page == @B or xs[0].page == @C }
fn invalid(p: Page): bool requires p == @C ensures result { p == @A }",
        );
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let valid = ir.functions.iter().find(|f| f.name == "valid").unwrap();
        assert!(verify_single_fn_contract(valid, &vctx, &defs).is_ok());
        let invalid = ir.functions.iter().find(|f| f.name == "invalid").unwrap();
        assert!(matches!(
            verify_single_fn_contract(invalid, &vctx, &defs),
            Err(FnContractError::Counterexample(_))
        ));
    }

    fn check_quantified_sequence(
        source: &str,
        name: &str,
        family: super::super::solver::SolverFamily,
    ) {
        use super::super::solver::{active_solver_family, set_active_solver_family};
        let previous = active_solver_family();
        set_active_solver_family(family).unwrap();
        let ir = super::super::tests::lower_source_file("sequence.ab", source);
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let f = ir.functions.iter().find(|f| f.name == name).unwrap();
        let timeout = FN_SOLVER_TIMEOUT_MS.with(Cell::get);
        set_fn_solver_timeout_ms(1500);
        let result = verify_single_fn_contract(f, &vctx, &defs);
        set_fn_solver_timeout_ms(timeout);
        set_active_solver_family(previous).unwrap();
        result.unwrap_or_else(|err| panic!("{}", err.into_message_and_span().0));
    }

    #[test]
    fn quantified_sequence_scan_preserves_prefix_on_cvc5() {
        check_quantified_sequence(
            include_str!("../../../abide/tests/fixtures/atomic_selection.ab"),
            "select",
            super::super::solver::SolverFamily::Cvc5,
        );
    }

    #[test]
    fn quantified_sequence_recursive_frame_on_z3() {
        check_quantified_sequence(
            include_str!("../../../abide/tests/fixtures/record_removal.ab"),
            "remove_at",
            super::super::solver::SolverFamily::Z3,
        );
    }

    fn check_composition_pass(source: &str, name: &str) {
        let mut ir = super::super::tests::lower_source_file("composition.ab", source);
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let lemma = ir
            .functions
            .remove(ir.functions.iter().position(|f| f.name == name).unwrap());
        verify_fn_contracts(
            &ir,
            &vctx,
            &defs,
            &VerifyConfig::default(),
            None,
            &mut |_| {},
        );
        assert!(!defs.recursive_functions.borrow().contains_key(name));
        let entry = defs.get(name).unwrap();
        verify_contract_attempt(&lemma, &entry.params, &entry.body, &vctx, &defs, true)
            .unwrap_or_else(|err| panic!("{}", err.into_message_and_span().0));
        let mut wrong = lemma;
        wrong.ensures.push(IRExpr::Lit {
            ty: crate::ir::types::IRType::Bool,
            value: crate::ir::types::LitVal::Bool { value: false },
            span: None,
        });
        assert!(
            verify_contract_attempt(&wrong, &entry.params, &entry.body, &vctx, &defs, true)
                .is_err()
        );
    }

    #[test]
    fn fuel_induction_exposes_compiler_base_executions_on_cvc5() {
        use super::super::solver::{active_solver_family, set_active_solver_family, SolverFamily};
        let previous = active_solver_family();
        set_active_solver_family(SolverFamily::Cvc5).unwrap();
        check_composition_pass(
            include_str!("../../../abide/tests/fixtures/proof-composition/compiler.ab"),
            "compile_correct",
        );
        set_active_solver_family(previous).unwrap();
    }

    #[test]
    fn fuel_induction_exposes_compiler_base_executions() {
        check_composition_pass(
            include_str!("../../../abide/tests/fixtures/proof-composition/compiler.ab"),
            "compile_correct",
        );
    }

    #[test]
    fn decimal_codec_induction_composes_integer_and_sequence_recursion() {
        let (source, _) = include_str!("../../../abide/tests/fixtures/proof-composition/codec.ab")
            .split_once("fn roundtrip_wrong(")
            .unwrap();
        check_composition_pass(source, "roundtrip");
    }

    #[test]
    fn decimal_codec_induction_checks_the_prefix_on_cvc5() {
        use super::super::solver::{active_solver_family, set_active_solver_family, SolverFamily};
        let previous = active_solver_family();
        set_active_solver_family(SolverFamily::Cvc5).unwrap();
        let (prefix, _) = include_str!("../../../abide/tests/fixtures/proof-composition/codec.ab")
            .split_once("fn roundtrip(")
            .unwrap();
        check_composition_pass(prefix, "parse_concat");
        set_active_solver_family(previous).unwrap();
    }

    #[test]
    fn constructor_proof_cannot_miss_any_arm_or_restrict_the_payload() {
        use super::super::solver::{active_solver_family, set_active_solver_family, SolverFamily};
        let previous = active_solver_family();
        set_active_solver_family(SolverFamily::Cvc5).unwrap();
        let ir = super::super::tests::lower_source_file(
            "tree.ab",
            "enum Tree = Leaf { n: int } | Pair { left: Tree, right: Tree } | Neg { inner: Tree };",
        );
        let vctx = VerifyContext::from_ir(&ir);
        let dt = &vctx.adt_sorts["Tree"];
        let root = smt::dynamic_const("tree", &dt.sort());
        let cases: Vec<_> = dt
            .variants
            .iter()
            .map(|ctor| {
                smt::dynamic_as_bool(&smt::func_decl_apply(&ctor.tester, &[&root])).unwrap()
            })
            .collect();
        assert_eq!(cases.len(), 3);
        let exhaustive = smt::bool_or(&cases.iter().collect::<Vec<_>>());
        assert!(prove_by_constructor(&[], &root, None, &vctx, &exhaustive));
        let base = smt::int_eq(&smt::int_const("fuel"), &smt::int_lit(0));
        for wrong in [&base, &smt::bool_not(&base)] {
            assert!(!prove_by_constructor(
                &[],
                &root,
                Some(base.clone()),
                &vctx,
                wrong
            ));
        }
        for case in &cases {
            assert!(!prove_by_constructor(
                &[],
                &root,
                None,
                &vctx,
                &smt::bool_not(case)
            ));
        }
        let n = smt::func_decl_apply(&dt.variants[0].accessors[0], &[&root]);
        let zero = smt::int_eq(&smt::dynamic_as_int(&n).unwrap(), &smt::int_lit(0));
        assert!(!prove_by_constructor(
            &[],
            &root,
            None,
            &vctx,
            &smt::bool_implies(&cases[0], &zero)
        ));
        set_active_solver_family(previous).unwrap();
    }

    fn check_compiler_induction() {
        let (source, _) = include_str!("../../../../examples/tiny_compiler.ab")
            .split_once("fn negative_literal(")
            .unwrap();
        check_composition_pass(source, "compile_correct");
    }

    #[test]
    fn compiler_induction_proves_the_arbitrary_stack_contract_on_z3() {
        check_compiler_induction();
    }

    #[test]
    fn compiler_induction_proves_the_arbitrary_stack_contract_on_cvc5() {
        use super::super::solver::{active_solver_family, set_active_solver_family, SolverFamily};
        let previous = active_solver_family();
        set_active_solver_family(SolverFamily::Cvc5).unwrap();
        check_compiler_induction();
        set_active_solver_family(previous).unwrap();
    }

    #[test]
    fn compiler_ground_negation_checks_the_literal_stack_on_cvc5() {
        use super::super::solver::{active_solver_family, set_active_solver_family, SolverFamily};
        let previous = active_solver_family();
        set_active_solver_family(SolverFamily::Cvc5).unwrap();
        let mut ir = super::super::tests::lower_source_file(
            "compiler.ab",
            include_str!("../../../../examples/tiny_compiler.ab"),
        );
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let literal = ir.functions.remove(
            ir.functions
                .iter()
                .position(|f| f.name == "negative_literal")
                .unwrap(),
        );
        ir.functions
            .retain(|f| matches!(f.name.as_str(), "compile" | "step" | "exec"));
        verify_fn_contracts(
            &ir,
            &vctx,
            &defs,
            &VerifyConfig::default(),
            None,
            &mut |_| {},
        );
        verify_single_fn_contract(&literal, &vctx, &defs)
            .unwrap_or_else(|err| panic!("{}", err.into_message_and_span().0));
        set_active_solver_family(previous).unwrap();
    }

    #[test]
    fn sequence_length_induction_exposes_only_the_measured_prefix() {
        let source = include_str!("../../../../examples/tiny_compiler.ab");
        let mut ir = super::super::tests::lower_source_file("compiler.ab", source);
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let lemma = ir
            .functions
            .iter()
            .find(|f| f.name == "exec_concat")
            .unwrap()
            .clone();
        ir.functions
            .retain(|f| matches!(f.name.as_str(), "step" | "exec"));
        verify_fn_contracts(
            &ir,
            &vctx,
            &defs,
            &VerifyConfig::default(),
            None,
            &mut |_| {},
        );
        assert!(defs.recursive_functions.borrow().contains_key("exec"));
        assert!(!defs
            .recursive_functions
            .borrow()
            .contains_key("exec_concat"));
        let entry = defs.get(&lemma.name).unwrap();
        verify_contract_attempt(&lemma, &entry.params, &entry.body, &vctx, &defs, true)
            .unwrap_or_else(|err| panic!("{}", err.into_message_and_span().0));
        let mut wrong = lemma;
        wrong.ensures.push(IRExpr::Lit {
            ty: crate::ir::types::IRType::Bool,
            value: crate::ir::types::LitVal::Bool { value: false },
            span: None,
        });
        assert!(
            verify_contract_attempt(&wrong, &entry.params, &entry.body, &vctx, &defs, true)
                .is_err()
        );
    }

    #[test]
    fn modular_countermodels_do_not_claim_concrete_contract_violations() {
        let ir = super::super::tests::lower_source_file(
            "modular_countermodel.ab",
            r"fn countup(n: int): int requires n >= 0 ensures result >= 0 decreases n
{ if n == 0 { 0 } else { countup(n - 1) + 1 } }
fn two(): int ensures result == 2 { countup(2) }
fn bad(): int ensures result < 0 { countup(2) }",
        );
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let mut results = Vec::new();
        verify_fn_contracts(
            &ir,
            &vctx,
            &defs,
            &VerifyConfig::default(),
            None,
            &mut |r| results.push(r),
        );
        assert!(
            results.iter().any(|r| matches!(r,
            VerificationResult::FnContractProved { name, .. } if name == "two")),
            "{results:?}"
        );
        assert!(
            results.iter().any(|r| matches!(r,
            VerificationResult::FnContractFailed { name, .. } if name == "bad")),
            "{results:?}"
        );
    }

    #[test]
    fn cyclic_contracts_are_published_only_after_every_member_proves() {
        let mut ir = super::super::tests::lower_source_file(
            "peer.ab",
            "fn placeholder(n: int): int { n }
fn left(n: int): int requires n >= 0 ensures result == 0 decreases n, 1 { placeholder(n) }
fn right(n: int): int requires n >= 0 ensures result == 0 decreases n, 0
{ if n == 0 { 0 } else { left(n - 1) } }",
        );
        let peer = ir.functions.iter().find(|f| f.name == "right").unwrap();
        let replacement = IRExpr::Var {
            name: peer.name.clone(),
            ty: peer.ty.clone(),
            span: None,
        };
        let left = ir.functions.iter_mut().find(|f| f.name == "left").unwrap();
        left.body = defenv::substitute_var(left.body.clone(), "placeholder", &replacement);
        for valid in [true, false] {
            if !valid {
                let right = ir.functions.iter_mut().find(|f| f.name == "right").unwrap();
                right.ensures.push(IRExpr::Lit {
                    ty: crate::ir::types::IRType::Bool,
                    value: crate::ir::types::LitVal::Bool { value: false },
                    span: None,
                });
            }
            let vctx = VerifyContext::from_ir(&ir);
            let defs = defenv::DefEnv::from_ir(&ir);
            let mut results = Vec::new();
            verify_fn_contracts(
                &ir,
                &vctx,
                &defs,
                &VerifyConfig::default(),
                None,
                &mut |r| results.push(r),
            );
            for name in ["left", "right"] {
                assert_eq!(
                    defs.recursive_functions.borrow().contains_key(name),
                    valid,
                    "{results:?}"
                );
                assert_eq!(results.iter().any(|r| matches!(r, VerificationResult::FnContractProved { name: n, .. } if n == name)), valid, "{results:?}");
            }
        }
    }

    fn contract_results(source: &str) -> Vec<VerificationResult> {
        let ir = super::super::tests::lower_source_file("summaries.ab", source);
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let mut results = Vec::new();
        verify_fn_contracts(
            &ir,
            &vctx,
            &defs,
            &VerifyConfig::default(),
            None,
            &mut |r| results.push(r),
        );
        results
    }

    fn recursive_backend_outcomes(source: &str) -> Vec<VerificationResult> {
        let ir = super::super::tests::lower_source_file("tree.ab", source);
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let mut results = Vec::new();
        verify_fn_contracts(
            &ir,
            &vctx,
            &defs,
            &VerifyConfig {
                induction_timeout_ms: 1500,
                ..VerifyConfig::default()
            },
            None,
            &mut |r| results.push(r),
        );
        results
    }

    #[test]
    fn recursive_backend_guarded_projection() {
        use super::super::solver::{active_solver_family, set_active_solver_family, SolverFamily};
        let previous = active_solver_family();
        set_active_solver_family(SolverFamily::Cvc5).unwrap();
        let results=recursive_backend_outcomes("enum Doc = Null | Obj { entries: Map<int, Doc> };
fn impossible(j: Doc): bool requires match j { Obj { entries: fs } => 7 in fs and fs[7] == j  _ => false }
 ensures result { false }
fn select(j: Doc): bool ensures result {
 match j { Obj { entries: fs } => if 7 in fs { fs[7] != j } else { true } _ => true }
}
fn missing(j: Doc): bool ensures result {
 match j { Obj { entries: fs } => not (7 in fs) _ => true }
}
");
        set_active_solver_family(previous).unwrap();
        assert!(
            results.iter().any(
                |r| matches!(r,VerificationResult::FnContractProved{name,..} if name=="select")
            ),
            "{results:?}"
        );
        assert!(
            results.iter().any(
                |r| matches!(r,VerificationResult::FnContractFailed{name,..} if name=="missing")
            ),
            "{results:?}"
        );
    }
    #[test]
    fn recursive_backend_refined_fixed_witness() {
        let results=recursive_backend_outcomes("type Byte = int { $ >= 0 and $ <= 255 };
enum Doc = Num { n: Byte } | Obj { entries: Map<int, Doc> } | Row { items: Seq<Doc> };
fn invalid(): Doc ensures result != @Num { n: 0 } { @Obj { entries: Map(7,@Num { n: 256 }) } }
fn failure(d: Doc): int requires d == @Obj {entries: Map(0, @Num {n: 255})} ensures result < 255 {
 match d { Obj { entries: fs } => if 0 in fs { match fs[0] { Num { n: v } => v  _ => 0 } } else { 0 } _ => 0 }
}
");
        assert!(
            results.iter().any(
                |r| matches!(r,VerificationResult::FnContractFailed{name,..} if name=="failure")
            ),
            "{results:?}"
        );
    }

    #[test]
    fn recursive_backend_domain_checks_constructed_children() {
        let results = recursive_backend_outcomes(
            "type Byte = int { $ >= 0 and $ <= 255 };
enum Doc = Num { n: Byte } | Obj { entries: Map<int, Doc> } | Row { items: Seq<Doc> };
fn right(): Doc ensures result != @Num { n: 0 } { @Obj { entries: Map(7,@Num { n: 255 }) } }
fn wrong(): Doc ensures result == @Num { n: 0 } { @Obj { entries: Map(7,@Num { n: 255 }) } }
fn invalid(): Doc ensures result != @Num { n: 0 } { @Row { items: Seq(@Num { n: 256 }) } }
",
        );
        assert!(
            results.iter().any(
                |r| matches!(r, VerificationResult::FnContractProved {name,..} if name=="right")
            ),
            "{results:?}"
        );
        assert!(
            results.iter().any(
                |r| matches!(r, VerificationResult::FnContractFailed {name,..} if name=="wrong")
            ),
            "{results:?}"
        );
    }

    #[test]
    fn recursive_backend_rejects_an_infinite_key_precondition() {
        let results = recursive_backend_outcomes(
            "enum Doc = Null | Obj { entries: Map<int, Doc> };
fn finite(j: Doc): bool
  requires match j { Obj { entries: fs } => (all i: int | i in fs) _ => false }
  ensures result { false }
",
        );
        assert!(
            matches!(results.as_slice(),[VerificationResult::FnContractProved {name,..}] if name=="finite"),
            "{results:?}"
        );
    }

    #[test]
    fn recursive_backend_search_decodes_a_nonempty_tree() {
        let results = recursive_backend_outcomes(
            "enum Tree = Leaf | Next { tail: Tree } | Children { items: Seq<Tree> };
fn witness(t:Tree): bool
  requires match t { Children { items: xs } => #xs > 0 _ => false }
  ensures result { false }
",
        );
        assert!(
            matches!(results.as_slice(), [VerificationResult::FnContractFailed {name, counterexample,..}] if name=="witness" && counterexample == &[("t".to_owned(),"@Tree::Children { items: [@Tree::Leaf] }".to_owned())]),
            "{results:?}"
        );
    }

    fn lemma_results(source: &str) -> Vec<(String, String)> {
        let ir = super::super::tests::lower_source_file("lemmas.ab", source);
        super::super::verify_all(&ir, &VerifyConfig::default())
            .iter()
            .map(|result| {
                let kind = match result {
                    VerificationResult::Proved { .. } => "proved".to_owned(),
                    VerificationResult::Counterexample { .. } => "counterexample".to_owned(),
                    VerificationResult::Unprovable { hint, .. } => format!("unprovable: {hint}"),
                    other => format!("{other:?}"),
                };
                (result.name().to_owned(), kind)
            })
            .collect()
    }

    #[test]
    fn lemma_bodies_use_proved_recursive_functions() {
        let results = lemma_results(
            "fn sumto(n: int): int requires n >= 0 ensures result >= 0 decreases n
{ if n == 0 { 0 } else { n + sumto(n - 1) } }
lemma from_the_contract { sumto(3) >= 0; }
lemma by_unfolding { sumto(2) == 3; }
lemma wrong_value { sumto(2) == 4; }
lemma outside_the_domain { sumto(0 - 1) >= 0; }",
        );
        let kind = |name: &str| {
            results.iter().find(|(found, _)| found == name).map_or_else(
                || panic!("no result for {name}: {results:?}"),
                |(_, k)| k.clone(),
            )
        };
        assert_eq!(kind("from_the_contract"), "proved");
        assert_eq!(kind("by_unfolding"), "proved");
        assert_eq!(kind("wrong_value"), "counterexample");
        assert!(
            kind("outside_the_domain").contains(crate::messages::FN_CALL_PRECONDITION_FAILED),
            "{results:?}"
        );
    }

    #[test]
    fn collection_descent_proves_a_guarded_sequence_child() {
        let source = "enum Tree = Leaf | Next { tail: Tree } | Children { items: Seq<Tree> };
fn depth(t: Tree): int
 ensures result >= 0 decreases t {
 match t {
   Children { items: xs } => if t == @Children { items: Seq(@Leaf) } and #xs > 0 { 1 + depth(xs[0]) } else { 0 }
   _ => 0
 }
}";
        let ir = super::super::tests::lower_source_file("tree.ab", source);
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        verify_fn_termination(&ir.functions[0], &vctx, &defs)
            .unwrap_or_else(|e| panic!("guarded sequence child: {}", e.into_message_and_span().0));
    }

    #[test]
    fn mutual_refinement_proves_generated_descent_across_variants() {
        let mut ir = super::super::tests::lower_source_file(
            "membership.ab",
            "type Byte = int { $ >= 0 and $ < 256 };
           enum A = Stop | Next { b:B };
           enum B = Empty | Link { byte:Byte, a:A };
           fn valid(x:A):A ensures result == x { x }",
        );
        // Both the definition and a nested occurrence carry variant names.
        // Either can come first when loading an unordered type table.
        for first in ["B", "A"] {
            ir.types.sort_by_key(|entry| entry.name != first);
            let member = ir.functions.iter().find(|f| f.name == "$domain_A").unwrap();
            let vctx = VerifyContext::from_ir(&ir);
            let defs = defenv::DefEnv::from_ir(&ir);
            verify_fn_termination(member, &vctx, &defs)
                .unwrap_or_else(|e| panic!("{}", e.into_message_and_span().0));
        }
    }

    #[test]
    fn collection_descent_checks_generated_quantifiers() {
        let ir = super::super::tests::lower_source_file(
            "membership.ab",
            "type Byte = int { $ >= 0 and $ < 256 };
             enum Doc = Num { n: Byte } | Obj { entries: Map<int, Doc> } | Row { items: Seq<Doc> };
             fn valid(d: Doc): Doc ensures result == d { d }",
        );
        let membership = ir
            .functions
            .iter()
            .find(|f| f.name == "$domain_Doc")
            .unwrap();
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        verify_fn_termination(membership, &vctx, &defs).unwrap_or_else(|e| {
            panic!(
                "guarded collection membership: {}",
                e.into_message_and_span().0
            )
        });
    }

    #[test]
    fn collection_descent_reconstructed_parent_is_a_non_decrease() {
        let ir = super::super::tests::lower_source_file(
            "tree.ab",
            "enum Tree = Leaf | Next { tail: Tree } | Children { items: Seq<Tree> };",
        );
        let vctx = VerifyContext::from_ir(&ir);
        let dt = &vctx.adt_sorts["Tree"];
        let t = smt::dynamic_const("tree", &dt.sort());
        let branch = &dt.variants[2];
        let xs = smt::func_decl_apply(&branch.accessors[0], &[&t]);
        let rebuilt = smt::func_decl_apply(&branch.constructor, &[&xs]);
        let active = smt::dynamic_as_bool(&smt::func_decl_apply(&branch.tester, &[&t])).unwrap();
        let len = smt::seq_length(&SmtValue::Dynamic(xs), &vctx.enum_types["Tree"]).unwrap();
        let nonempty = smt::int_gt(len.as_int().unwrap(), &smt::int_lit(0));
        let root = SmtValue::Dynamic(t);
        let env = HashMap::from([("t".to_owned(), root.clone())]);
        let decreases =
            structural_decrease(&root, &SmtValue::Dynamic(rebuilt), &env, &vctx).unwrap();
        assert_eq!(
            check_recursive_obligation(&[active, nonempty], &decreases, &[root], &vctx).unwrap(),
            SatResult::Sat
        );
    }

    #[test]
    fn generated_membership_descends_through_product_fields() {
        let ir = super::super::tests::lower_source_file(
            "membership.ab",
            "type Byte = int { $ >= 0 and $ < 256 };
             struct Link { value: Byte, child: Tree }
             enum Tree = End | More { item: Link } | Tagged { pair: (Byte, Tree) };
             fn valid(t: Tree): Tree ensures result == t { t }",
        );
        let membership = ir
            .functions
            .iter()
            .find(|f| f.name == "$domain_Tree")
            .unwrap();
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        verify_fn_termination(membership, &vctx, &defs).unwrap_or_else(|e| {
            panic!(
                "recursive product membership must decrease: {}",
                e.into_message_and_span().0
            )
        });
    }

    #[test]
    fn recursive_enum_measure_uses_the_constructor_child() {
        let mut ir = super::super::tests::lower_source_file(
            "tree.ab",
            "enum Tree = Leaf | Node { child: Tree };
fn depth(t: Tree): int ensures result >= 0 decreases 0
{ match t { Node { child: inner } => 1 + depth(inner)  _ => 0 } }",
        );
        let ty = ir
            .types
            .iter()
            .find(|ty| ty.name == "Tree")
            .unwrap()
            .ty
            .clone();
        ir.functions[0].decreases.as_mut().unwrap().measures = vec![IRExpr::Var {
            name: "t".to_owned(),
            ty,
            span: None,
        }];
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        assert!(verify_fn_termination(&ir.functions[0], &vctx, &defs).is_ok());
    }

    #[test]
    fn termination_analysis_binds_match_arm_variables() {
        let source = "enum Tree = Leaf | Node { left: Tree, right: Tree };
fn size(t: Tree, fuel: int): int requires fuel >= 0 decreases fuel
{ if fuel == 0 { 0 } else { match t { Node { left: l, right: r } => 1 + size(l, fuel - 1) + size(r, fuel - 1)  _ => 1 } } }
fn guarded(t: Tree, fuel: int): int requires fuel >= 0 decreases fuel
{ match t { Node { left: l, right: r } if fuel > 0 => guarded(r, fuel - 1)  _ => 0 } }
fn stuck(t: Tree, fuel: int): int requires fuel >= 0 decreases fuel
{ if fuel == 0 { 0 } else { match t { Node { left: l, right: r } => 1 + stuck(l, fuel)  _ => 1 } } }";
        let results = contract_results(source);
        let unproved: Vec<_> = results
            .iter()
            .filter_map(|result| match result {
                VerificationResult::Unprovable { name, hint, .. } => {
                    Some((name.as_str(), hint.as_str()))
                }
                _ => None,
            })
            .collect();
        assert_eq!(unproved.len(), 1, "{results:?}");
        assert_eq!(unproved[0].0, "fn_stuck", "{results:?}");
        assert!(!unproved[0].1.contains("unbound variable"), "{results:?}");
    }

    #[test]
    fn contracts_construct_and_inspect_recursive_enum_values() {
        let results = contract_results(
            "enum Expr = Lit { value: int } | Add { left: Expr, right: Expr } | Neg { inner: Expr };
fn wrap(e: Expr): Expr ensures true { @Neg { inner: e } }
fn wrap_is_neg(e: Expr): bool ensures result
{ match @Neg { inner: e } { Neg { .. } => true  _ => false } }
fn unwrap_wrapped(e: Expr): Expr ensures result == e
{ match @Neg { inner: e } { Neg { inner: i } => i  _ => e } }
fn wrap_changes(e: Expr): Expr ensures result == e { @Neg { inner: e } }",
        );
        let outcome = |wanted: &str| {
            results
                .iter()
                .find_map(|result| match result {
                    VerificationResult::FnContractProved { name, .. } if name == wanted => {
                        Some("proved".to_owned())
                    }
                    VerificationResult::FnContractFailed { name, .. } if name == wanted => {
                        Some("failed".to_owned())
                    }
                    VerificationResult::Unprovable { name, hint, .. }
                        if name == &format!("fn_{wanted}") =>
                    {
                        Some(hint.clone())
                    }
                    _ => None,
                })
                .unwrap_or_else(|| panic!("no verdict for {wanted}: {results:?}"))
        };
        assert_eq!(outcome("wrap"), "proved");
        assert_eq!(outcome("wrap_is_neg"), "proved");
        assert_eq!(outcome("unwrap_wrapped"), "proved");
        assert_eq!(outcome("wrap_changes"), "failed");
    }

    #[test]
    fn nested_refinement_domains_are_entry_assumptions_for_collections() {
        // The declared domain of each parameter is a precondition that reads
        // elements under their membership or bounds guard, on the same value
        // sorts as the body.
        let results = contract_results(
            "type Byte = int { $ >= 0 and $ <= 255 };
fn value(m: Map<int, Byte>, k: int): int
  requires k in m
  ensures result >= 0 and result <= 255
{ m[k] }
fn value_too_tight(m: Map<int, Byte>, k: int): int
  requires k in m
  ensures result < 255
{ m[k] }
fn first(bs: Seq<Byte>): int
  requires #bs > 0
  ensures result >= 0 and result <= 255
{ bs[0] }
fn first_too_tight(bs: Seq<Byte>): int
  requires #bs > 0
  ensures result > 0
{ bs[0] }",
        );
        let outcome = |wanted: &str| {
            results
                .iter()
                .find_map(|result| match result {
                    VerificationResult::FnContractProved { name, .. } if name == wanted => {
                        Some("proved")
                    }
                    VerificationResult::FnContractFailed { name, .. } if name == wanted => {
                        Some("failed")
                    }
                    _ => None,
                })
                .unwrap_or_else(|| panic!("no contract verdict for {wanted}: {results:?}"))
        };
        assert_eq!(outcome("value"), "proved");
        assert_eq!(outcome("first"), "proved");
        assert_eq!(outcome("value_too_tight"), "failed");
        assert_eq!(outcome("first_too_tight"), "failed");
    }

    #[test]
    fn constructor_obligations_cover_declared_refinements_not_enum_encodings() {
        // `cells` has no refinement. The finite range of the integer-encoded
        // `Phase` is a property of the encoding, not a user obligation, so a
        // value returned by a recursive function may be stored without proof.
        let results = contract_results(
            "enum Phase = Fresh | Held;
struct Cell { phase: Phase, qty: int }
struct Ledger { stock: int, cells: Seq<Cell> }
fn copy(cs: Seq<Cell>): Seq<Cell>
  ensures #result == #cs
  decreases #cs
{ if #cs == 0 { cs } else { Seq::concat(Seq(cs[0]), copy(Seq::tail(cs))) } }
fn rebuild(s: Ledger): Ledger
  ensures #result.cells == #s.cells
{ Ledger { stock: s.stock, cells: copy(s.cells) } }",
        );
        assert!(
            results.iter().any(|result| matches!(result,
                VerificationResult::FnContractProved { name, .. } if name == "rebuild")),
            "{results:?}"
        );
    }

    #[test]
    fn constructor_fields_must_be_proved_inside_their_declared_domain() {
        let results = contract_results(
            "type Byte = int { $ >= 0 and $ <= 255 };
struct Pixel { r: Byte, g: Byte }
struct Row { cells: Seq<Byte> }
enum Packet = Data { len: Byte } | Ack;
fn in_range(n: Byte): int ensures result == n { Pixel { r: n, g: 255 }.r }
fn guarded(n: int): int ensures result >= 0
{ if n >= 0 and n <= 255 { Pixel { r: n, g: 0 }.r } else { 0 } }
fn over(): int ensures result == 256 { Pixel { r: 256, g: 0 }.r }
fn unguarded(n: int): int ensures result == n { Pixel { r: n, g: 0 }.r }
fn cells_ok(): int ensures result == 2 { #Row { cells: Seq(0, 255) }.cells }
fn cells_over(): int ensures result == 2 { #Row { cells: Seq(0, 256) }.cells }
fn payload_ok(n: Byte): int ensures result == 0
{ match @Data { len: n } { Data { len: k } => 0  _ => 0 } }
fn payload_over(n: int): int ensures result == 0
{ match @Data { len: n } { Data { len: k } => 0  _ => 0 } }",
        );
        let outcome = |wanted: &str| {
            results
                .iter()
                .find_map(|result| match result {
                    VerificationResult::FnContractProved { name, .. } if name == wanted => {
                        Some("proved".to_owned())
                    }
                    VerificationResult::Unprovable { name, hint, .. }
                        if name == &format!("fn_{wanted}") =>
                    {
                        Some(hint.clone())
                    }
                    _ => None,
                })
                .unwrap_or_else(|| panic!("no verdict for {wanted}: {results:?}"))
        };
        for name in ["in_range", "guarded", "cells_ok", "payload_ok"] {
            assert_eq!(outcome(name), "proved", "{name}");
        }
        assert!(outcome("over").contains("field `r` of `Pixel`"));
        assert!(outcome("unguarded").contains("field `r` of `Pixel`"));
        assert!(outcome("cells_over").contains("field `cells` of `Row`"));
        assert!(outcome("payload_over").contains("field `len` of `Packet`"));
    }

    const COUNTING_CALLEE: &str = r"fn count_positive(q: Seq<int>): int
  ensures result >= 0 and result <= #q
{ var n = 0; var i = 0;
  while i < #q invariant i >= 0 and i <= #q invariant n >= 0 and n <= i decreases #q - i
  { if q[i] > 0 { n = n + 1; } i = i + 1; }
  n }
";

    #[test]
    fn checked_imperative_contracts_compose_for_symbolic_arguments() {
        let results = contract_results(&format!(
            "{COUNTING_CALLEE}fn bounded(q: Seq<int>): int ensures result <= #q {{ count_positive(q) }}
fn impossible(q: Seq<int>): int ensures result > #q {{ count_positive(q) }}"
        ));
        assert!(
            results.iter().any(|r| matches!(r,
            VerificationResult::FnContractProved { name, .. } if name == "bounded")),
            "{results:?}"
        );
        // Every result admitted by the checked contract violates this claim.
        assert!(
            results.iter().any(|r| matches!(r,
            VerificationResult::FnContractFailed { name, .. } if name == "impossible")),
            "{results:?}"
        );
    }

    #[test]
    fn summaries_never_promote_weak_contracts_to_concrete_counterexamples() {
        // The callee actually returns #q, but its contract does not say so.
        let results = contract_results(&format!(
            "{COUNTING_CALLEE}fn exact(q: Seq<int>): int ensures result == 0 {{ count_positive(q) }}"
        ));
        let exact = results
            .iter()
            .find(|r| r.name().ends_with("exact"))
            .unwrap();
        assert!(
            matches!(exact, VerificationResult::Unprovable { .. }),
            "{results:?}"
        );
    }

    #[test]
    fn unsummarized_imperative_callees_report_the_missing_checked_contract() {
        let partial = COUNTING_CALLEE.replace(" decreases #q - i", "");
        let results = contract_results(&format!(
            "{partial}fn bounded(q: Seq<int>): int ensures result <= #q {{ count_positive(q) }}"
        ));
        let bounded = results
            .iter()
            .find(|r| r.name() == "fn_bounded")
            .unwrap_or_else(|| panic!("{results:?}"));
        let VerificationResult::Unprovable { hint, .. } = bounded else {
            panic!("{results:?}");
        };
        assert!(hint.contains("count_positive"), "{hint}");
        assert!(!hint.contains("loop invariant"), "{hint}");
    }

    #[test]
    fn partial_loop_contract_cannot_publish_total_success() {
        let ir = super::super::tests::lower_source_file(
            "partial.ab",
            r"fn spins(b: bool): int ensures result == 1 {
              var n = 1;
              if b { while n == 1 invariant n == 1 { n = 1; } }
              n
            }",
        );
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let mut results = Vec::new();
        verify_fn_contracts(
            &ir,
            &vctx,
            &defs,
            &VerifyConfig::default(),
            None,
            &mut |r| results.push(r),
        );
        assert!(
            matches!(results.as_slice(),
                [VerificationResult::Unprovable { hint, .. }] if hint.contains("partial correctness") && hint.contains("decreases")
            ),
            "{results:?}"
        );
    }

    #[test]
    fn partial_loop_exit_is_not_a_concrete_counterexample() {
        let ir = super::super::tests::lower_source_file(
            "partial_loop.ab",
            r"fn spins(): int ensures result == 0 { var n = 0;
while n == 0 invariant n >= 0 { n = n; }
 n }",
        );
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        assert!(matches!(
            verify_single_fn_contract(&ir.functions[0], &vctx, &defs),
            Err(FnContractError::EncodingError(_))
        ));
    }

    #[test]
    fn nested_update_call_preconditions_keep_the_calling_context() {
        let ir = super::super::tests::lower_source_file(
            "nested_updates.ab",
            r"fn put(xs: Seq<int>, i: int, v: int): Seq<int> requires i >= 0 and i < #xs
ensures #result == #xs { xs[i := v] }
fn retry(xs: Seq<int>, i: int, v: int): Seq<int> requires i >= 0 and i < #xs
ensures #result == #xs and result[i] == v { put(put(xs, i, v), i, v) }",
        );
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let retry = ir.functions.iter().find(|f| f.name == "retry").unwrap();
        assert!(verify_single_fn_contract(retry, &vctx, &defs).is_ok());
    }

    #[test]
    fn recursive_argument_domain_uses_the_reached_branch() {
        let ir = super::super::tests::lower_source_file(
            "walk.ab",
            "fn walk(m: Map<int, int>, k: int, fuel: int): int requires fuel >= 0 decreases fuel {
                if fuel == 0 or not (k in m) { k } else { walk(m, m[k], fuel - 1) }
            }",
        );
        let vctx = VerifyContext::from_ir(&ir);
        verify_fn_termination(&ir.functions[0], &vctx, &vctx.defs)
            .map_err(|error| error.into_message_and_span().0)
            .unwrap();
    }

    #[test]
    fn absent_key_in_a_function_body_cannot_establish_an_ensures() {
        let ir = super::super::tests::lower_source_file(
            "partial.ab",
            "fn missing(): int ensures result == 0 { Map(1, 0)[2] }",
        );
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let error = verify_single_fn_contract(&ir.functions[0], &vctx, &defs)
            .expect_err("the absent key must have a definedness obligation");
        assert!(error.into_message_and_span().0.contains("map key"));
    }

    #[test]
    fn map_parameter_enum_domain_excludes_impossible_payloads() {
        let ir = super::super::tests::lower_source_file(
            "map_domain.ab",
            r"enum Page = A | B | C;
fn valid(m: Map<int, Page>): bool requires Map::has(m, 0) ensures result
{ m[0] == @A or m[0] == @B or m[0] == @C }",
        );
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        assert!(verify_single_fn_contract(&ir.functions[0], &vctx, &defs).is_ok());
    }

    #[test]
    fn induction_counterexample_does_not_assume_an_unproved_self_contract() {
        let ir = super::super::tests::lower_source_file("induction_model.ab",
            "fn f(n: int): int requires n >= 0 ensures result == 0 decreases n { if n == 0 { 1 } else { f(n - 1) - 1 } }");
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let Err(FnContractError::Counterexample(values)) =
            verify_single_fn_contract(&ir.functions[0], &vctx, &defs)
        else {
            panic!("find the real base-case counterexample");
        };
        let n: i64 = values[0].1.parse().unwrap();
        assert_ne!(1 - n, 0, "reported a non-violating input: {values:?}");
    }

    #[test]
    fn recursive_step_mutation_retains_a_real_counterexample() {
        let ir = super::super::tests::lower_source_file(
            "recursive_step.ab",
            "fn identity(n: int): int requires n >= 0 ensures result == n decreases n { if n == 0 { 0 } else { 2 + identity(n - 1) } }",
        );
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let Err(FnContractError::Counterexample(values)) =
            verify_single_fn_contract(&ir.functions[0], &vctx, &defs)
        else {
            panic!("find a real recursive-step counterexample");
        };
        let n: i64 = values[0].1.parse().unwrap();
        assert!(n > 0, "base case is not a violation: {values:?}");
    }

    #[test]
    fn recursive_diagnostic_requires_complete_defined_execution() {
        let ir = super::super::tests::lower_source_file(
            "diagnostic_cutoff.ab",
            "fn forever(n: int): int ensures result == 1 decreases n { 0 * forever(n) }",
        );
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        assert!(matches!(
            validate_recursive_countermodel(
                &ir.functions[0],
                HashMap::from([("n".to_owned(), smt::int_val(0))]),
                &vctx,
                &defs,
            ),
            Ok(false)
        ));
        assert!(
            defs.recursive_functions.borrow().is_empty(),
            "diagnostics published a contract"
        );
        let ir = super::super::tests::lower_source_file(
            "diagnostic_undefined.ab",
            "fn undefined(n: int): int requires n >= 0 ensures result == 1 decreases n { if n == 0 { 1 / n } else { undefined(n - 1) } }",
        );
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        assert!(validate_recursive_countermodel(
            &ir.functions[0],
            HashMap::from([("n".to_owned(), smt::int_val(1))]),
            &vctx,
            &defs,
        )
        .is_err());
    }

    #[test]
    fn unused_actual_argument_retains_its_call_preconditions() {
        let ir = super::super::tests::lower_source_file(
            "unused_argument.ab",
            r"fn put(xs: Seq<int>, i: int): Seq<int> requires i >= 0 and i < #xs { xs[i := 1] }
fn ignore(xs: Seq<int>): int { 0 }
fn bad(xs: Seq<int>): int ensures result == 0 { ignore(put(xs, #xs)) }",
        );
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let bad = ir.functions.iter().find(|f| f.name == "bad").unwrap();
        assert!(matches!(
            verify_single_fn_contract(bad, &vctx, &defs),
            Err(FnContractError::EncodingError(_))
                | Err(FnContractError::SpannedEncodingError { .. })
        ));
    }

    #[test]
    fn eager_argument_is_checked_before_the_callee_branch() {
        let ir = super::super::tests::lower_source_file(
            "branch_argument.ab",
            r"fn select_value(n: int, flag: bool): int { if flag { n } else { 0 } }
fn bad(d: int): int requires d == 0 ensures result == 0 { select_value(1 / d, false) }",
        );
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let bad = ir.functions.iter().find(|f| f.name == "bad").unwrap();
        assert!(matches!(
            verify_single_fn_contract(bad, &vctx, &defs),
            Err(FnContractError::EncodingError(_))
                | Err(FnContractError::SpannedEncodingError { .. })
        ));
    }

    #[test]
    fn computed_constants_schedule_definedness_before_consumers() {
        let ir = super::super::tests::lower_source_file(
            "definitions.ab",
            r"const limit = base + 1; const base = 2 + 2;
const bad = 1 / 0;
fn use_limit(base: int): int ensures result == 5 { limit }",
        );
        let defs = defenv::DefEnv::from_ir(&ir);
        let mut results = Vec::new();
        verify_fn_contracts(
            &ir,
            &VerifyContext::from_ir(&ir),
            &defs,
            &VerifyConfig::default(),
            None,
            &mut |r| results.push(r),
        );
        let proved: Vec<_> = results
            .iter()
            .filter_map(|r| match r {
                VerificationResult::FnContractProved { name, .. } => Some(name.as_str()),
                _ => None,
            })
            .collect();
        assert_eq!(proved, ["::base", "::limit", "use_limit"], "{results:?}");
        assert!(results.iter().any(|r| matches!(r, VerificationResult::Unprovable{name,hint,..} if name == "fn_::bad" && hint.contains("zero"))), "{results:?}");
    }

    #[test]
    fn computed_constants_require_valid_dependencies() {
        let ir = super::super::tests::lower_source_file(
            "invalid.ab",
            r"fn wrong(n: int): int ensures result == n + 2 { n + 1 }
const invalid = wrong(1);
fn consumer(): int ensures result == 2 { invalid }",
        );
        let defs = defenv::DefEnv::from_ir(&ir);
        let mut results = Vec::new();
        verify_fn_contracts(
            &ir,
            &VerifyContext::from_ir(&ir),
            &defs,
            &VerifyConfig::default(),
            None,
            &mut |r| results.push(r),
        );
        for id in ["fn_::invalid", "fn_consumer"] {
            assert!(results.iter().any(|r| matches!(r, VerificationResult::Unprovable{name,hint,..} if name == id && hint.contains("unproved"))), "{results:?}");
        }
    }

    #[test]
    fn literal_constants_expand_without_capturing_caller_variables() {
        let mut ir = empty_ir();
        ir.constants.push(crate::ir::types::IRConst {
            name: "Library::limit".to_owned(),
            ty: IRType::Int,
            value: int_lit(1),
        });
        ir.constants.push(crate::ir::types::IRConst {
            name: "unresolved".to_owned(),
            ty: IRType::Int,
            value: IRExpr::Var {
                name: "caller_local".to_owned(),
                ty: IRType::Int,
                span: None,
            },
        });
        let defs = defenv::DefEnv::from_ir(&ir);
        assert_eq!(defs.expand_var("Library::limit"), Some(int_lit(1)));
        assert_eq!(defs.expand_var("unresolved"), None);
    }

    fn int_lit(value: i64) -> IRExpr {
        IRExpr::Lit {
            ty: IRType::Int,
            value: LitVal::Int { value },
            span: None,
        }
    }

    fn bool_lit(value: bool) -> IRExpr {
        IRExpr::Lit {
            ty: IRType::Bool,
            value: LitVal::Bool { value },
            span: None,
        }
    }

    fn int_var(name: &str) -> IRExpr {
        IRExpr::Var {
            name: name.to_owned(),
            ty: IRType::Int,
            span: None,
        }
    }

    fn assign(name: &str, right: IRExpr) -> IRExpr {
        IRExpr::BinOp {
            // Assignment uses the dedicated `OpAssign` op, distinct from
            // equality's `OpEq`, matching how the lowering encodes `=`.
            op: "OpAssign".to_owned(),
            left: Box::new(int_var(name)),
            right: Box::new(right),
            ty: IRType::Bool,
            span: None,
        }
    }

    fn add_expr(name: &str, right: IRExpr) -> IRExpr {
        IRExpr::BinOp {
            op: "OpAdd".to_owned(),
            left: Box::new(int_var(name)),
            right: Box::new(right),
            ty: IRType::Int,
            span: None,
        }
    }

    fn int_fn_var(name: &str) -> IRExpr {
        IRExpr::Var {
            name: name.to_owned(),
            ty: IRType::Fn {
                param: Box::new(IRType::Int),
                result: Box::new(IRType::Int),
            },
            span: None,
        }
    }

    fn int_app(func: IRExpr, arg: IRExpr) -> IRExpr {
        IRExpr::App {
            func: Box::new(func),
            arg: Some(Box::new(arg)),
            ty: IRType::Int,
            span: None,
        }
    }

    #[test]
    fn fn_contract_timed_solver_applies_positive_timeout_and_skips_zero() {
        FN_SOLVER_TIMEOUT_MS.with(|cell| cell.set(0));
        set_fn_solver_timeout_ms(250);
        assert_eq!(new_timed_solver().configured_timeout_ms(), Some(250));

        FN_SOLVER_TIMEOUT_MS.with(|cell| cell.set(0));
        assert_eq!(new_timed_solver().configured_timeout_ms(), None);
    }

    #[test]
    fn fn_contract_solver_timeout_uses_deadline_when_generic_timeout_is_zero() {
        let config = VerifyConfig {
            induction_timeout_ms: 0,
            ..VerifyConfig::default()
        };
        let deadline = Some(Instant::now() + std::time::Duration::from_millis(2_000));

        let timeout_ms = fn_solver_timeout_ms(&config, deadline);

        assert!(
            timeout_ms > 0,
            "generic zero timeout should use the remaining deadline budget"
        );
    }

    #[test]
    fn fn_contract_solver_timeout_clamps_generic_timeout_to_remaining_budget() {
        let config = VerifyConfig {
            induction_timeout_ms: 10_000,
            ..VerifyConfig::default()
        };
        let deadline = Some(Instant::now() + std::time::Duration::from_millis(10));

        let timeout_ms = fn_solver_timeout_ms(&config, deadline);

        assert!(timeout_ms <= config.induction_timeout_ms);
        assert!(
            timeout_ms < 10_000,
            "generic timeout should be clamped to the smaller remaining budget"
        );
    }

    #[test]
    fn fn_contract_collect_modified_vars_descends_through_structural_loop_body_nodes() {
        let body = IRExpr::Block {
            exprs: vec![
                IRExpr::VarDecl {
                    name: "tmp".to_owned(),
                    ty: IRType::Int,
                    init: Box::new(int_lit(0)),
                    rest: Box::new(assign("after_decl", int_lit(1))),
                    span: None,
                },
                IRExpr::While {
                    cond: Box::new(bool_lit(false)),
                    invariants: vec![],
                    decreases: None,
                    body: Box::new(assign("inside_loop", int_lit(2))),
                    span: None,
                },
                add_expr("not_modified", int_lit(3)),
            ],
            span: None,
        };

        let mut modified = Vec::new();
        if collect_modified_vars(&body, &mut modified).is_err() {
            panic!("structural body should collect");
        }
        modified.sort();

        assert_eq!(
            modified,
            vec!["after_decl".to_owned(), "inside_loop".to_owned()]
        );
    }

    #[test]
    fn fn_contract_collect_modified_vars_rejects_non_variable_assignment_target() {
        let body = IRExpr::BinOp {
            op: "OpAssign".to_owned(),
            left: Box::new(IRExpr::Index {
                map: Box::new(IRExpr::Var {
                    name: "mm".to_owned(),
                    ty: IRType::Map {
                        key: Box::new(IRType::Int),
                        value: Box::new(IRType::Int),
                    },
                    span: None,
                }),
                key: Box::new(int_lit(0)),
                ty: IRType::Int,
                span: None,
            }),
            right: Box::new(int_lit(5)),
            ty: IRType::Int,
            span: None,
        };
        let mut modified = Vec::new();

        let err = match collect_modified_vars(&body, &mut modified) {
            Ok(()) => panic!("index assignment must fail closed"),
            Err(err) => err,
        };

        let (message, _) = err.into_message_and_span();
        assert!(message.contains("unsupported assignment target"));
        assert!(modified.is_empty());
    }

    #[test]
    fn fn_contract_execute_loop_body_ignores_non_assignment_binary_expressions() {
        let ir = empty_ir();
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let original = make_z3_var("x", &IRType::Int).expect("int var");
        let original_repr = format!("{original:?}");
        let mut env = HashMap::from([("x".to_owned(), original)]);
        let mut constraints = Vec::new();

        let result = execute_loop_body(
            &add_expr("x", int_lit(1)),
            &mut env,
            &mut constraints,
            &[],
            &vctx,
            &defs,
        );

        assert!(
            result.is_ok(),
            "pure expression should be ignored by loop executor"
        );
        assert!(constraints.is_empty());
        assert_eq!(
            env.get("x").map(|value| format!("{value:?}")),
            Some(original_repr),
            "non-assignment binary expressions must not mutate loop state"
        );
    }

    fn unsupported_loop_assignments() -> Vec<IRExpr> {
        let map = IRExpr::Var {
            name: "mm".to_owned(),
            ty: IRType::Map {
                key: Box::new(IRType::Int),
                value: Box::new(IRType::Int),
            },
            span: None,
        };
        let record = IRExpr::Var {
            name: "cell".to_owned(),
            ty: IRType::Record {
                name: "Cell".to_owned(),
                fields: vec![crate::ir::types::IRRecordField {
                    name: "value".to_owned(),
                    ty: IRType::Int,
                }],
            },
            span: None,
        };
        [
            IRExpr::Index {
                map: Box::new(map),
                key: Box::new(int_lit(0)),
                ty: IRType::Int,
                span: None,
            },
            IRExpr::Field {
                expr: Box::new(record),
                field: "value".to_owned(),
                ty: IRType::Int,
                span: None,
            },
        ]
        .into_iter()
        .map(|left| IRExpr::BinOp {
            op: "OpAssign".to_owned(),
            left: Box::new(left),
            right: Box::new(int_lit(5)),
            ty: IRType::Bool,
            span: None,
        })
        .collect()
    }

    fn loop_body_contexts(assignment: IRExpr) -> Vec<(&'static str, IRExpr)> {
        vec![
            ("direct", assignment.clone()),
            (
                "block",
                IRExpr::Block {
                    exprs: vec![assignment.clone()],
                    span: None,
                },
            ),
            (
                "declaration",
                IRExpr::VarDecl {
                    name: "tmp".to_owned(),
                    ty: IRType::Int,
                    init: Box::new(int_lit(0)),
                    rest: Box::new(assignment.clone()),
                    span: None,
                },
            ),
            (
                "then",
                IRExpr::IfElse {
                    cond: Box::new(bool_lit(true)),
                    then_body: Box::new(assignment.clone()),
                    else_body: None,
                    span: None,
                },
            ),
            (
                "else",
                IRExpr::IfElse {
                    cond: Box::new(bool_lit(false)),
                    then_body: Box::new(bool_lit(true)),
                    else_body: Some(Box::new(assignment.clone())),
                    span: None,
                },
            ),
            (
                "nested loop",
                IRExpr::While {
                    cond: Box::new(bool_lit(false)),
                    invariants: vec![],
                    decreases: None,
                    body: Box::new(assignment),
                    span: None,
                },
            ),
        ]
    }

    #[test]
    fn fn_contract_loop_scanner_rejects_structural_assignment_targets() {
        for assignment in unsupported_loop_assignments() {
            for (context, body) in loop_body_contexts(assignment) {
                let mut modified = Vec::new();
                let Err(error) = collect_modified_vars(&body, &mut modified) else {
                    panic!("must reject unsupported target in {context}");
                };
                assert_eq!(
                    error.into_message_and_span().0,
                    "unsupported assignment target in loop body",
                    "{context}"
                );
                assert!(modified.is_empty(), "{context}");
            }
        }
    }

    #[test]
    fn fn_contract_loop_executor_rejects_structural_assignment_targets() {
        let ir = empty_ir();
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        for assignment in unsupported_loop_assignments() {
            for (context, body) in loop_body_contexts(assignment) {
                let Err(error) = execute_loop_body(
                    &body,
                    &mut HashMap::new(),
                    &mut Vec::new(),
                    &[],
                    &vctx,
                    &defs,
                ) else {
                    panic!("must reject unsupported target in {context}");
                };
                assert_eq!(
                    error.into_message_and_span().0,
                    "unsupported assignment target in loop body",
                    "{context}"
                );
            }
        }
    }

    #[test]
    fn branch_scope_preserves_outer_updates_without_exporting_locals() {
        let ir = empty_ir();
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let ctx = FnBodyCtx {
            fn_requires: &[],
            extra_assumptions: &[],
            self_fn: None,
            self_measures: None,
            vctx: &vctx,
            defs: &defs,
        };
        let branch = |n| IRExpr::VarDecl {
            name: "local".to_owned(),
            ty: IRType::Int,
            init: Box::new(int_lit(n)),
            rest: Box::new(IRExpr::Block {
                exprs: vec![assign("outer", int_var("local")), int_var("local")],
                span: None,
            }),
            span: None,
        };
        for loop_body in [false, true] {
            let mut env = HashMap::from([("outer".to_owned(), smt::int_val(0))]);
            let mut constraints = vec![];
            let expr = IRExpr::IfElse {
                cond: Box::new(bool_lit(true)),
                then_body: Box::new(branch(7)),
                else_body: Some(Box::new(branch(8))),
                span: None,
            };
            if loop_body {
                execute_loop_body(&expr, &mut env, &mut constraints, &[], &vctx, &defs)
                    .unwrap_or_else(|e| panic!("{}", e.into_message_and_span().0));
            } else {
                encode_fn_body(&expr, &mut env, &mut constraints, ctx)
                    .unwrap_or_else(|e| panic!("{}", e.into_message_and_span().0));
            }
            assert!(
                !env.contains_key("local"),
                "branch local escaped (loop={loop_body})"
            );
            let solver = AbideSolver::new();
            solver.assert(smt::bool_not(
                &smt::smt_eq(&env["outer"], &smt::int_val(7)).unwrap(),
            ));
            assert_eq!(check_with_fn_domains(&solver), SatResult::Unsat);
        }
    }

    #[test]
    fn fn_contract_encode_fn_body_peels_direct_lambda_and_binds_parameter() {
        let ir = empty_ir();
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let fn_requires = Vec::new();
        let extra_assumptions = Vec::new();
        let ctx = FnBodyCtx {
            fn_requires: &fn_requires,
            extra_assumptions: &extra_assumptions,
            self_fn: None,
            self_measures: None,
            vctx: &vctx,
            defs: &defs,
        };
        let expr = IRExpr::Lam {
            param: "x".to_owned(),
            param_type: IRType::Int,
            body: Box::new(int_var("x")),
            span: None,
        };
        let mut env = HashMap::new();
        let mut solver_constraints = Vec::new();

        let encoded = encode_fn_body(&expr, &mut env, &mut solver_constraints, ctx);

        assert!(encoded.is_ok(), "direct lambda function body should encode");
        let encoded = encoded.ok().expect("checked above");
        assert!(encoded.as_int().is_ok());
        assert!(env.contains_key("x"));
        assert!(solver_constraints.is_empty());
    }

    #[test]
    fn recursive_call_sites_keep_lexical_scope_and_current_assignment_values() {
        for body in [
            "if n == 0 { let n = 0 in 0 } else { f(n) }",
            "if n == 0 { var n = 0;\n0 } else { f(n) }",
            "var k = n - 1;\nk = n;\nf(k)",
            "var k = n - 1;\nif n > 0 { k = n; } else { k = n; }\nf(k)",
        ] {
            let ir = crate::verify::tests::lower_source_file(
                "scope.ab",
                &format!("fn f(n: int): int decreases n {{ {body} }}"),
            );
            let vctx = VerifyContext::from_ir(&ir);
            let defs = defenv::DefEnv::from_ir(&ir);
            let entry = defs.get("f").unwrap();
            let original = smt::int_var("n");
            let mut env = HashMap::from([("n".to_owned(), original.clone())]);
            let mut sites = vec![];
            let mut paths = vec![];
            let mut search = RecursiveCallSearch {
                fn_name: "f",
                params: &entry.params,
                vctx: &vctx,
                defs: &defs,
                path_conds: &mut paths,
                call_sites: &mut sites,
            };
            collect_recursive_calls(&entry.body, &mut env, &mut search).unwrap();
            assert_eq!(sites.len(), 1);
            let (_, args, call_env, _) = &sites[0];
            let actual = encode_pure_expr(&args[0], call_env, &vctx, &defs).unwrap();
            let solver = AbideSolver::new();
            solver.assert(smt::bool_not(&smt::smt_eq(&actual, &original).unwrap()));
            assert_eq!(check_with_fn_domains(&solver), SatResult::Unsat, "{body}");
        }
    }

    #[test]
    fn recursive_call_collection_rejects_unmodeled_loop_effects() {
        let ir = crate::verify::tests::lower_source_file(
            "loop.ab",
            r"fn f(n: int): int decreases n { var k = n;
while k < n invariant k >= 0 decreases n - k { k = k + 1; }
f(k) }",
        );
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let entry = defs.get("f").unwrap();
        let mut env = HashMap::from([("n".to_owned(), smt::int_var("n"))]);
        let mut sites = vec![];
        let mut paths = vec![];
        let mut search = RecursiveCallSearch {
            fn_name: "f",
            params: &entry.params,
            vctx: &vctx,
            defs: &defs,
            path_conds: &mut paths,
            call_sites: &mut sites,
        };
        assert!(collect_recursive_calls(&entry.body, &mut env, &mut search).is_err());
    }

    #[test]
    fn fn_contract_collect_recursive_calls_captures_lambda_parameter_env() {
        let ir = empty_ir();
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let expr = IRExpr::Lam {
            param: "n".to_owned(),
            param_type: IRType::Int,
            body: Box::new(int_app(int_fn_var("f"), int_var("n"))),
            span: None,
        };
        let params = vec![("n".to_owned(), IRType::Int)];
        let mut env = HashMap::new();
        let mut path_conds = Vec::new();
        let mut call_sites = Vec::new();
        let mut search = RecursiveCallSearch {
            fn_name: "f",
            params: &params,
            vctx: &vctx,
            defs: &defs,
            path_conds: &mut path_conds,
            call_sites: &mut call_sites,
        };

        collect_recursive_calls(&expr, &mut env, &mut search)
            .expect("recursive collector should walk lambda body");

        assert_eq!(search.call_sites.len(), 1);
        assert!(
            search.call_sites[0].2.contains_key("n"),
            "call-site env must include lambda parameter bindings"
        );
    }
}

#[cfg(test)]
mod exact_helper_tests {
    use super::*;

    #[test]
    fn function_contract_rejects_encoded_result_sort_mismatch() {
        for (declared, body, wrong_type) in [
            ("real", "1.5", crate::ir::types::IRType::Int),
            ("bool", "true", crate::ir::types::IRType::Int),
            (
                "Seq<real>",
                "Seq(1.5)",
                crate::ir::types::IRType::Seq {
                    element: Box::new(crate::ir::types::IRType::Int),
                },
            ),
        ] {
            let mut ir = super::super::tests::lower_source_file(
                "result_sort.ab",
                &format!("fn result_value(): {declared} ensures true {{ {body} }}"),
            );
            ir.functions[0].ty = wrong_type;
            let vctx = VerifyContext::from_ir(&ir);
            let defs = defenv::DefEnv::from_ir(&ir);
            assert!(
                verify_single_fn_contract(&ir.functions[0], &vctx, &defs).is_err(),
                "{declared}: malformed IR must never prove a contract"
            );
        }
    }

    #[test]
    fn scalar_inequality_requires_equivalence_outside_the_precondition() {
        for (guard, exact) in [("n != 0", true), ("n > 0", false)] {
            let ir = super::super::tests::lower_source_file(
                "inequality.ab",
                &format!(
                    "
                fn choose_value(n: int): int requires n >= 0
                ensures result == (if n != 0 {{ 1 }} else {{ 0 }})
                {{ var k = 0; if {guard} {{ k = 1; }} k }}"
                ),
            );
            let vctx = VerifyContext::from_ir(&ir);
            let defs = defenv::DefEnv::from_ir(&ir);
            let f = &ir.functions[0];
            assert!(verify_single_fn_contract(f, &vctx, &defs).is_ok());
            assert_eq!(
                super::super::exact_helpers::prove(f, &vctx, &defs).is_some(),
                exact,
                "{guard}"
            );
        }
    }

    #[test]
    fn proved_imperative_helper_expands_to_exact_value_in_both_environments() {
        let ir = super::super::tests::lower_source_file(
            "exact_helper.ab",
            r"fn increment(n: int): int requires n >= 0 ensures result == n + 1 {
var answer = n;
 var i = 0;
while i < 1 invariant i >= 0 and i <= 1 invariant answer == n + i
decreases 1 - i { answer = answer + 1;
 i = i + 1; }
 answer }
fn call(): int { increment(7) }",
        );
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let mut results = Vec::new();
        verify_fn_contracts(
            &ir,
            &vctx,
            &defs,
            &VerifyConfig::default(),
            None,
            &mut |r| results.push(r),
        );
        assert!(
            matches!(
                results.as_slice(),
                [VerificationResult::FnContractProved { .. }]
            ),
            "{results:?}"
        );
        let call = &defs.get("call").unwrap().body;
        for env in [&defs, &vctx.defs] {
            let expanded = env.expand_app(call).unwrap();
            assert!(
                matches!(expanded, IRExpr::BinOp { ref op, .. } if op == "OpAdd"),
                "{expanded:?}"
            );
            assert_eq!(env.get("increment").unwrap().requires.len(), 1);
        }
    }

    #[test]
    fn imperative_helper_expansion_requires_exact_body_or_total_unconditional_summary() {
        for (source, exact_body) in [
            // Neither postcondition is an unconditional exact characterization.
            // Actual complete body execution is nevertheless exact at n = 7.
            (
                r"fn increment(n: int): int ensures result > n { var answer = n + 1;
 answer }",
                true,
            ),
            (
                r"fn increment(n: int): int requires n >= 0 ensures result == n + 1 { var answer = if n >= 0 { n + 1 } else { 99 };
 answer }",
                true,
            ),
            // Postconditions currently refer to the post-body parameter environment.
            (
                r"fn increment(n: int): int ensures result == n + 1 { n = n + 1;
 n + 1 }",
                false,
            ),
            // Partial correctness does not establish that this loop returns.
            (
                r"fn increment(n: int): int ensures result == n + 1 { var answer = n;
 while true invariant answer == n { answer = answer; }
 answer }",
                false,
            ),
            // Admissions are not proof evidence, even with an exact equality.
            (
                r"fn increment(n: int): int ensures result == n + 1 { assume false;
 var answer = 99;
 answer }",
                false,
            ),
        ] {
            let ir = super::super::tests::lower_source_file(
                "unsafe_helper.ab",
                &format!(
                    r"{source}
fn call(): int {{ increment(7) }}"
                ),
            );
            let vctx = VerifyContext::from_ir(&ir);
            let defs = defenv::DefEnv::from_ir(&ir);
            verify_fn_contracts(
                &ir,
                &vctx,
                &defs,
                &VerifyConfig::default(),
                None,
                &mut |_| {},
            );
            let original = defenv::DefEnv::from_ir(&ir);
            let call = &defs.get("call").unwrap().body;
            for env in [&defs, &vctx.defs] {
                let expanded = env.expand_app(call).unwrap();
                if exact_body {
                    let actual = super::super::encode::encode_pure_expr(
                        &expanded,
                        &HashMap::new(),
                        &vctx,
                        env,
                    )
                    .unwrap();
                    let solver = smt::AbideSolver::new();
                    solver.assert(smt::bool_not(
                        &smt::smt_eq(&actual, &smt::int_val(8)).unwrap(),
                    ));
                    assert_eq!(solver.check(), smt::SatResult::Unsat, "{source}");
                } else {
                    assert_eq!(Some(expanded), original.expand_app(call), "{source}");
                }
            }
        }
    }
}

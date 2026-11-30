//! Call-domain and primitive definedness obligations at reached execution prefixes.

use super::smt::{self, AbideSolver, Bool, SatResult};
use super::transition::{TransitionSmtEncoding, TransitionSystemSpec};
use super::VerifyConfig;
use crate::ir::types::IRExpr;
use std::cell::{Cell, RefCell};

// Operator domains share the obligation mechanism with function preconditions.
// This display name cannot collide with a source function identifier.
pub(in crate::verify) const DIVISION_DOMAIN: &str = "division/modulo";

pub(super) fn needs_prefix_check(ir: &crate::ir::types::IRProgram) -> bool {
    ir.functions
        .iter()
        .any(|f| !f.requires.is_empty() || super::contains_integer_div(&f.body))
        || super::transitions_contain_integer_div(&ir.entities, &ir.systems)
        || ir
            .systems
            .iter()
            .flat_map(|s| &s.actions)
            .any(|a| locals_need_refinement_checks(&a.body))
}

fn locals_need_refinement_checks(actions: &[crate::ir::types::IRAction]) -> bool {
    use crate::ir::types::{IRAction, IRType};
    actions.iter().any(|action| match action {
        IRAction::ExprStmt {
            expr: IRExpr::VarDecl { ty, .. },
        } => matches!(ty, IRType::Refinement { .. }),
        IRAction::ExprStmt {
            expr: IRExpr::Let { bindings, .. },
        } => bindings
            .iter()
            .any(|b| matches!(b.ty, IRType::Refinement { .. })),
        IRAction::Choose { ops, .. }
        | IRAction::ForAll { ops, .. }
        | IRAction::UpdateGroup { ops } => locals_need_refinement_checks(ops),
        IRAction::Match { arms, .. } => arms.iter().any(|a| locals_need_refinement_checks(&a.body)),
        _ => false,
    })
}

thread_local! {
    static COLLECT_CANDIDATES: Cell<bool> = const { Cell::new(false) };
    static STATE_CANDIDATES: RefCell<Vec<IRExpr>> = const { RefCell::new(Vec::new()) };
    static OBLIGATIONS: RefCell<Vec<(Bool, String)>> = const { RefCell::new(Vec::new()) };
}

pub(super) fn clear_native_thread_state() {
    let _ = OBLIGATIONS.try_with(|items| items.borrow_mut().clear());
}

pub(super) fn take() -> Vec<(Bool, String)> {
    OBLIGATIONS.with(|items| std::mem::take(&mut *items.borrow_mut()))
}

pub(super) fn restore(obligations: Vec<(Bool, String)>) {
    OBLIGATIONS.with(|items| items.borrow_mut().extend(obligations));
}

pub(super) fn record(precondition: Bool, name: String) {
    let guard = super::property::current_harness_div_guard();
    OBLIGATIONS.with(|items| {
        items
            .borrow_mut()
            .push((smt::bool_implies(&guard, &precondition), name))
    });
}

/// A state-only call requirement is a candidate, never an assumption. Restrict
/// extraction to unshadowed entity fields; parameters and selected receivers
/// require relational candidates and remain on the original checking path.
pub(super) fn record_state_candidate(
    ctx: &super::harness::SlotEncodeCtx<'_>,
    requirement: &IRExpr,
) {
    if !COLLECT_CANDIDATES.with(Cell::get) {
        return;
    }
    let Some(entity) = ctx.vctx.entities.get(ctx.entity) else {
        return;
    };
    let vars = super::defenv::free_vars(requirement);
    if vars.is_empty()
        || vars.iter().any(|name| {
            ctx.params.contains_key(name)
                || ctx.bindings.contains_key(name)
                || !entity.fields.iter().any(|field| &field.name == name)
        })
    {
        return;
    }
    let mut binder = "__call_domain_receiver".to_owned();
    while vars.contains(&binder) {
        binder.push('_');
    }
    let domain = crate::ir::types::IRType::Entity {
        name: ctx.entity.to_owned(),
    };
    let mut body = requirement.clone();
    for field in &entity.fields {
        if vars.contains(&field.name) {
            let qualified = IRExpr::Field {
                expr: Box::new(IRExpr::Var {
                    name: binder.clone(),
                    ty: domain.clone(),
                    span: None,
                }),
                field: field.name.clone(),
                ty: field.ty.clone(),
                span: None,
            };
            body = super::defenv::substitute_var(body, &field.name, &qualified);
        }
    }
    let predicate = IRExpr::Forall {
        var: binder,
        domain,
        body: Box::new(body),
        span: None,
    };
    STATE_CANDIDATES.with(|items| {
        let mut items = items.borrow_mut();
        if !items
            .iter()
            .any(|item| format!("{item:?}") == format!("{predicate:?}"))
        {
            items.push(predicate);
        }
    });
}

struct CandidateCollection(bool);
impl CandidateCollection {
    fn enter() -> Self {
        Self(COLLECT_CANDIDATES.with(|collect| collect.replace(true)))
    }
}
impl Drop for CandidateCollection {
    fn drop(&mut self) {
        COLLECT_CANDIDATES.with(|collect| collect.set(self.0));
    }
}

fn take_state_candidates() -> Vec<IRExpr> {
    STATE_CANDIDATES.with(|items| std::mem::take(&mut *items.borrow_mut()))
}

pub(super) fn mark() -> usize {
    OBLIGATIONS.with(|items| items.borrow().len())
}

pub(super) fn guard_since(mark: usize, guard: &Bool) {
    OBLIGATIONS.with(|items| {
        for (condition, _) in &mut items.borrow_mut()[mark..] {
            *condition = smt::bool_implies(guard, condition);
        }
    });
}

pub(super) fn with_guard<T>(guard: Bool, f: impl FnOnce() -> T) -> T {
    struct Pop;
    impl Drop for Pop {
        fn drop(&mut self) {
            super::property::pop_harness_div_guard();
        }
    }
    super::property::push_harness_div_guard(guard);
    let _pop = Pop;
    f()
}

#[cfg(test)]
thread_local! {
    static QUERY_COUNT: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
pub(super) fn take_query_count() -> usize {
    QUERY_COUNT.with(|count| count.replace(0))
}

fn check_domain_query(solver: &AbideSolver) -> SatResult {
    #[cfg(test)]
    QUERY_COUNT.with(|count| count.set(count.get() + 1));
    solver.check()
}

/// Decide the exact conjunction without constructing an unused diagnostic.
fn batch_result(solver: &AbideSolver, obligations: &[(Bool, String)]) -> SatResult {
    if obligations.is_empty() {
        return SatResult::Unsat;
    }
    let conditions: Vec<_> = obligations.iter().map(|(condition, _)| condition).collect();
    solver.push();
    solver.assert(smt::bool_not(&smt::bool_and(&conditions)));
    let result = check_domain_query(solver);
    solver.pop();
    result
}

pub(super) fn violation(
    solver: &AbideSolver,
    obligations: &[(Bool, String)],
) -> Result<(), String> {
    // Only UNSAT establishes every domain. Failed batches retain the original
    // per-call diagnostics, in this exact solver context; no proof is cached.
    if obligations.len() > 1 && batch_result(solver, obligations) == SatResult::Unsat {
        return Ok(());
    }
    individual_violation(solver, obligations)
}

fn individual_violation(
    solver: &AbideSolver,
    obligations: &[(Bool, String)],
) -> Result<(), String> {
    for (condition, name) in obligations {
        solver.push();
        solver.assert(smt::bool_not(condition));
        let result = check_domain_query(solver);
        solver.pop();
        match result {
            SatResult::Unsat => {}
            SatResult::Sat => {
                if name == DIVISION_DOMAIN {
                    return Err(crate::messages::REACHABLE_DIVISION_BY_ZERO.to_owned());
                }
                return Err(format!(
                    "precondition of '{name}' may not hold at an executable call site"
                ));
            }
            SatResult::Error(error) => return Err(error.to_string()),
            SatResult::Unknown(reason) => {
                return Err(format!(
                    "precondition of '{name}' could not be established: {reason}"
                ))
            }
        }
    }
    Ok(())
}

fn all_hold(solver: &AbideSolver, obligations: &[(Bool, String)]) -> bool {
    match batch_result(solver, obligations) {
        SatResult::Unsat => true,
        SatResult::Sat | SatResult::Error(_) => false,
        // A large conjunction can be harder than its individual obligations.
        // Preserve the existing independent proof fallback; unknown is not proof.
        SatResult::Unknown(_) => individual_violation(solver, obligations).is_ok(),
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Scope {
    Unbounded,
    Bounded,
}

/// Check executable call domains before dispatch to any proof/backend route.
/// An arbitrary-state transition check can justify unbounded use. Otherwise
/// each finite prefix must be checked separately, and only bounded results may
/// use that evidence. Initial-state constraints are never an induction premise.
pub(super) fn check_system(
    system: &TransitionSystemSpec<'_>,
    config: &VerifyConfig,
) -> Result<Scope, String> {
    take();
    take_state_candidates();
    let encoding = TransitionSmtEncoding::for_prefix_probe(system.clone(), 1)
        .map_err(|error| format!("call precondition encoding failed: {error}"))?;
    // Discard completion-conditioned obligations and collect independent
    // attempts from the pre-state. A later disabled operation must not erase
    // an earlier fault, nor may successful transitions exclude terminal states.
    take();
    let obligations = {
        let _collection = CandidateCollection::enter();
        prefix_obligations(system, encoding.pool(), 0)?
    };
    let candidates = take_state_candidates();
    if obligations.is_empty() {
        return Ok(Scope::Unbounded);
    }
    let solver = AbideSolver::new();
    solver.set_timeout(config.bmc_timeout_ms);
    for constraint in encoding.domain_constraints() {
        solver.assert(constraint);
    }
    // Establish candidates first: searching arbitrary states outside an
    // inductive invariant can be much harder than proving the reachable domain.
    // A failed candidate still falls through to the independent arbitrary-state
    // proof; neither the candidate nor an initial-state fact is assumed here.
    if invariant_domains(system, config, &encoding, &solver, &obligations, None) == Some(true) {
        return Ok(Scope::Unbounded);
    }
    if !candidates.is_empty() {
        let mut optional_config = config.clone();
        optional_config.bmc_timeout_ms = if config.bmc_timeout_ms == 0 {
            200
        } else {
            config.bmc_timeout_ms.min(200)
        };
        solver.set_timeout(optional_config.bmc_timeout_ms);
        let established = invariant_domains(
            system,
            &optional_config,
            &encoding,
            &solver,
            &obligations,
            Some(&candidates),
        ) == Some(true);
        solver.set_timeout(config.bmc_timeout_ms);
        if established {
            return Ok(Scope::Unbounded);
        }
    }
    if all_hold(&solver, &obligations) {
        return Ok(Scope::Unbounded);
    }
    // Include prefixes that cannot be extended to the requested maximum.
    for bound in 0..system.bound() {
        take();
        let encoding = TransitionSmtEncoding::for_prefix_probe(system.clone(), bound)
            .map_err(|error| format!("call precondition encoding failed: {error}"))?;
        take();
        let obligations = prefix_obligations(system, encoding.pool(), bound)?;
        let solver = super::bmc_solver(config, &encoding);
        violation(&solver, &obligations)?;
    }
    Ok(Scope::Bounded)
}

fn prefix_obligations(
    system: &TransitionSystemSpec<'_>,
    pool: &super::harness::SlotPool,
    step: usize,
) -> Result<Vec<(Bool, String)>, String> {
    let mut obligations = Vec::new();
    for owner in system.relevant_systems() {
        if !system.selected_system_names().contains(&owner.name)
            || system.vctx.extern_systems.contains(&owner.name)
        {
            continue;
        }
        for event in &owner.actions {
            obligations.extend(super::harness::collect_step_prefix_obligations(
                pool,
                system.vctx,
                system.relevant_entities(),
                system.relevant_systems(),
                event,
                step,
                None,
            )?);
        }
    }
    Ok(obligations)
}

/// Declared invariants are candidates, not assumptions: prove the initial
/// predicate and its preservation before using it to discharge call domains.
/// The transition encoder uses exact helper bodies (or separately proved total
/// equalities), so these checks do not assume the call domains being proved.
fn invariant_domains(
    system: &TransitionSystemSpec<'_>,
    config: &VerifyConfig,
    step: &TransitionSmtEncoding<'_>,
    step_solver: &AbideSolver,
    obligations: &[(Bool, String)],
    inferred: Option<&[IRExpr]>,
) -> Option<bool> {
    let targets: Vec<_> = system
        .relevant_systems()
        .iter()
        .filter(|target| system.selected_system_names().contains(&target.name))
        .cloned()
        .collect();
    let invariants = inferred.map_or_else(
        || {
            super::collect_in_scope_invariants(
                &system.vctx.defs,
                system.relevant_entities(),
                &targets,
            )
        },
        <[IRExpr]>::to_vec,
    );
    if invariants.is_empty() {
        return None;
    }
    let predicates: Vec<_> = invariants
        .into_iter()
        .map(|expr| match expr {
            IRExpr::Always { body, .. } => *body,
            other => other,
        })
        .collect();
    // Keep the existing supported state-predicate fragment. In particular,
    // do not turn opaque user calls in candidate invariants into assumptions.
    if predicates
        .iter()
        .any(|expr| super::find_unsupported_scene_expr(expr).is_some())
    {
        return None;
    }
    let before = invariant_predicate(system, step, &predicates, 0)?;
    let after = invariant_predicate(system, step, &predicates, 1)?;
    take();
    let initial = TransitionSmtEncoding::for_prefix_probe(system.clone(), 0).ok()?;
    let initial_calls = take();
    let initial_predicate = invariant_predicate(system, &initial, &predicates, 0)?;
    let initial_solver = super::bmc_solver(config, &initial);
    if !all_hold(&initial_solver, &initial_calls) {
        return Some(false);
    }
    initial_solver.assert(smt::bool_not(&initial_predicate));
    if initial_solver.check() != SatResult::Unsat {
        return Some(false);
    }
    step_solver.push();
    step_solver.assert(before);
    let mut inductive = obligations.to_vec();
    let transition = smt::bool_and(&step.fire_tracking().constraints.iter().collect::<Vec<_>>());
    inductive.push((
        smt::bool_implies(&transition, &after),
        "invariant preservation".to_owned(),
    ));
    let proved = all_hold(step_solver, &inductive);
    step_solver.pop();
    Some(proved)
}

fn invariant_predicate(
    system: &TransitionSystemSpec<'_>,
    encoding: &TransitionSmtEncoding<'_>,
    predicates: &[IRExpr],
    step: usize,
) -> Option<Bool> {
    // Isolate this proof's well-definedness obligations from the enclosing
    // property check. Include them in the candidate, rather than assume them.
    let saved_calls = super::property::take_prop_precondition_obligations();
    let saved_divisors = super::property::take_prop_div_obligations();
    let encoded: Result<Vec<_>, _> = predicates
        .iter()
        .map(|expr| {
            super::encode_property_at_step(
                encoding.pool(),
                system.vctx,
                &system.vctx.defs,
                expr,
                step,
                system.store_ranges(),
                system.relevant_systems(),
            )
        })
        .collect();
    let calls = super::property::take_prop_precondition_obligations();
    let divisors = super::property::take_prop_div_obligations();
    for (condition, name) in saved_calls {
        super::property::record_prop_precondition_obligation(condition, name);
    }
    for (guard, divisor) in saved_divisors {
        super::property::record_prop_div_obligation(guard, divisor);
    }
    let mut conditions = encoded.ok()?;
    conditions.extend(calls.into_iter().map(|(condition, _)| condition));
    for (guard, divisor) in divisors {
        let zero = super::property::divisor_zero_condition(&divisor)?;
        conditions.push(smt::bool_implies(&guard, &smt::bool_not(&zero)));
    }
    Some(smt::bool_and(&conditions.iter().collect::<Vec<_>>()))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn operational_local_refinement_requires_prefix_check() {
        let source = include_str!("../../../abide/tests/fixtures/atomic_prefix_fault.ab")
            .replace("1 / value", "value")
            .replace(
                "c.bad(); c.blocked();",
                "let n: int { $ > 0 } = 0; c.blocked();",
            );
        let ir = crate::verify::tests::lower_source_file("refined_local.ab", &source);
        assert!(
            needs_prefix_check(&ir),
            "local refinement must not be erased"
        );
        let vctx = super::super::context::VerifyContext::from_ir(&ir);
        let system =
            TransitionSystemSpec::for_verify(&ir, &vctx, &ir.verifies[0], &vctx.defs).unwrap();
        assert!(
            check_system(&system, &VerifyConfig::default()).is_err(),
            "reached invalid local"
        );
    }

    #[test]
    fn unsupported_atomic_shape_is_rejected_before_prefix_claims() {
        let source = include_str!("../../../abide/tests/fixtures/atomic_prefix_fault.ab")
            .replace("c.bad(); c.blocked();", "c.value' = 1 / c.value; false;");
        let ir = crate::verify::tests::lower_source_file("unsupported_prefix.ab", &source);
        let vctx = super::super::context::VerifyContext::from_ir(&ir);
        let system =
            TransitionSystemSpec::for_verify(&ir, &vctx, &ir.verifies[0], &vctx.defs).unwrap();
        let reason = check_system(&system, &VerifyConfig::default())
            .err()
            .expect("unsupported body");
        assert!(reason.contains("assignment equality"), "{reason}");
    }

    #[test]
    fn command_return_definedness_is_discovered_before_dispatch() {
        let ir = crate::verify::tests::lower_source_file(
            "return_prefix.ab",
            include_str!("../../../abide/tests/fixtures/atomic_return_fault.ab"),
        );
        assert!(
            needs_prefix_check(&ir),
            "a discarded return still evaluates"
        );
        let vctx = super::super::context::VerifyContext::from_ir(&ir);
        let system =
            TransitionSystemSpec::for_verify(&ir, &vctx, &ir.verifies[0], &vctx.defs).unwrap();
        let reason = check_system(&system, &VerifyConfig::default())
            .err()
            .expect("reached return fault");
        assert!(reason.contains("division"), "{reason}");
    }

    #[test]
    fn atomic_prefixes_preserve_receiver_selection_and_update_groups() {
        for source in [
            include_str!("../../../abide/tests/fixtures/atomic_selected_receiver.ab"),
            include_str!("../../../abide/tests/fixtures/atomic_simultaneous_group.ab"),
        ] {
            let ir = crate::verify::tests::lower_source_file("prefix_scope.ab", source);
            let vctx = super::super::context::VerifyContext::from_ir(&ir);
            let system =
                TransitionSystemSpec::for_verify(&ir, &vctx, &ir.verifies[0], &vctx.defs).unwrap();
            let result = check_system(&system, &VerifyConfig::default());
            assert!(result.is_ok(), "a different receiver or a private write in the same relational group is not a reachable fault: {:?}", result.err());
        }
    }

    #[test]
    fn later_disabled_guard_cannot_discharge_an_earlier_call_domain() {
        let source = r"
fn positive(n: int): int requires n > 0 { n }
entity Counter {
  value: int = 0;
  action bad() = { value' = positive(value); }
  action blocked() when false = { value' = value; }
}
system Runner(counters: Store<Counter>) {
  command run() = { choose c: Counter where true { c.bad(); c.blocked(); } }
}
verify safe [depth: 2] {
  assume { store counters: Counter[1]; let runner = Runner { counters: counters }; stutter; }
  assert always true;
}
";
        let ir = crate::verify::tests::lower_source_file("prefix.ab", source);
        let vctx = super::super::context::VerifyContext::from_ir(&ir);
        let system =
            TransitionSystemSpec::for_verify(&ir, &vctx, &ir.verifies[0], &vctx.defs).unwrap();
        let result = check_system(&system, &VerifyConfig::default());
        let reason = result
            .err()
            .expect("a later false guard cannot prove an earlier invalid call safe");
        assert!(reason.contains("precondition of 'positive'"), "{reason}");
    }

    #[test]
    fn later_disabled_guard_cannot_hide_a_reached_division() {
        let source = r"
entity Counter {
  value: int = 0;
  action bad() = { value' = 1 / value; }
  action blocked() when false = { value' = value; }
}
system Runner(counters: Store<Counter>) {
  command run() = { choose c: Counter where true { c.bad(); c.blocked(); } }
}
verify safe [depth: 2] {
  assume { store counters: Counter[1]; let runner = Runner { counters: counters }; stutter; }
  assert always true;
}
";
        let ir = crate::verify::tests::lower_source_file("prefix_division.ab", source);
        let vctx = super::super::context::VerifyContext::from_ir(&ir);
        let safety =
            super::super::bmc_safety_spec(&ir, &vctx, &vctx.defs, &ir.verifies[0]).unwrap();
        assert!(
            matches!(
                super::super::div_by_zero_well_definedness(
                    &safety,
                    &vctx,
                    &vctx.defs,
                    &VerifyConfig::default()
                ),
                super::super::DivWellDefinedness::Reachable
            ),
            "later disabled guard must not hide the earlier division by zero"
        );
    }

    #[test]
    fn call_requirements_supply_only_checked_inductive_candidates() {
        let source = r"
fn increment(n: int): int requires n >= 0 { n + 1 }
entity Counter { value: int = 0; action tick() = { value' = increment(value); } }
system Runner(counters: Store<Counter>) { command tick() = { choose c: Counter where true { c.tick(); } } }
verify safe [depth: 3] { assume { store counters: Counter[1]; let runner = Runner { counters: counters }; stutter; } assert always true; }
";
        for (source, expected) in [
            (source.to_owned(), true),
            (source.replace("value: int = 0", "value: int = -1"), false),
            (source.replace("n + 1", "n - 1"), false),
        ] {
            let ir = crate::verify::tests::lower_source_file("domain_candidate.ab", &source);
            let vctx = super::super::context::VerifyContext::from_ir(&ir);
            let system =
                TransitionSystemSpec::for_verify(&ir, &vctx, &ir.verifies[0], &vctx.defs).unwrap();
            let result = check_system(&system, &VerifyConfig::default());
            if expected {
                assert!(
                    matches!(result, Ok(Scope::Unbounded)),
                    "valid domain must be proved inductive"
                );
            } else {
                assert!(
                    result.is_err(),
                    "invalid base or step must not acquire an assumption"
                );
            }
        }
    }

    #[test]
    fn valid_domain_batch_uses_one_query_and_preserves_failure_diagnostics() {
        use super::super::solver::{active_solver_family, set_active_solver_family, SolverFamily};
        let previous = active_solver_family();
        for family in [SolverFamily::Z3, SolverFamily::Cvc5] {
            set_active_solver_family(family).unwrap();
            let solver = AbideSolver::new();
            let x = smt::int_const("domain_batch_x");
            solver.assert(smt::int_ge(&x, &smt::int_lit(32)));
            let mut obligations: Vec<_> = (0..32)
                .map(|i| (smt::int_ge(&x, &smt::int_lit(i)), format!("helper_{i}")))
                .collect();
            take_query_count();
            assert!(violation(&solver, &obligations).is_ok());
            let valid_queries = take_query_count();
            obligations.push((smt::int_ge(&x, &smt::int_lit(33)), "bad_last".to_owned()));
            assert!(violation(&solver, &obligations)
                .unwrap_err()
                .contains("bad_last"));
            assert_eq!(
                solver.check(),
                SatResult::Sat,
                "queries must restore solver scope"
            );
            assert_eq!(
                valid_queries, 1,
                "valid distinct obligations share one proof query"
            );
        }
        set_active_solver_family(previous).unwrap();
    }

    #[test]
    fn preliminary_domain_decisions_do_not_compute_unused_diagnostics() {
        use super::super::solver::{active_solver_family, set_active_solver_family, SolverFamily};
        let previous = active_solver_family();
        for family in [SolverFamily::Z3, SolverFamily::Cvc5] {
            set_active_solver_family(family).unwrap();
            let solver = AbideSolver::new();
            let x = smt::int_const("preliminary_x");
            solver.assert(smt::int_ge(&x, &smt::int_lit(32)));
            let mut obligations: Vec<_> = (0..32)
                .map(|i| (smt::int_ge(&x, &smt::int_lit(i)), format!("valid_{i}")))
                .collect();
            obligations.push((
                smt::int_ge(&x, &smt::int_lit(33)),
                "not_established".to_owned(),
            ));
            take_query_count();
            assert!(!all_hold(&solver, &obligations));
            let queries = take_query_count();
            assert_eq!(solver.check(), SatResult::Sat);
            assert_eq!(
                queries, 1,
                "a discarded preliminary diagnostic must not trigger individual queries"
            );
        }
        set_active_solver_family(previous).unwrap();
    }

    #[test]
    fn inductive_invariants_establish_unbounded_call_domains() {
        let ir = crate::verify::tests::lower_source_file(
            "domain_invariant.ab",
            r"
fn increment(n: int): int requires n >= 0 { n + 1 }
entity Counter {
 value: int = 0;
 invariant nonnegative { value >= 0 }
 action tick() when value < 2 = { value' = increment(value); }
}
system Runner(counters: Store<Counter>) {
 command tick() = { choose c: Counter where true { c.tick(); } }
}
verify safe [depth: 3] {
 assume { store counters: Counter[1]; let runner = Runner { counters: counters }; stutter; }
 assert always all c: Counter | c.value <= 2;
}
",
        );
        let vctx = super::super::context::VerifyContext::from_ir(&ir);
        let system =
            TransitionSystemSpec::for_verify(&ir, &vctx, &ir.verifies[0], &vctx.defs).unwrap();
        take_query_count();
        assert!(
            matches!(
                check_system(&system, &VerifyConfig::default()),
                Ok(Scope::Unbounded)
            ),
            "a proved inductive invariant must justify all future call domains"
        );
        assert_eq!(
            take_query_count(),
            1,
            "an established invariant needs no arbitrary-state countermodel query"
        );
    }
    #[test]
    fn failed_invariant_candidates_preserve_other_domain_checks() {
        for (argument, expected_valid) in [("0", true), ("value", false)] {
            let source = format!(
                r"
fn increment(n: int): int requires n >= 0 {{ n + 1 }}
entity Counter {{
 value: int = -1;
 invariant nonnegative {{ value >= 0 }}
 action tick() when value < 2 = {{ value' = increment({argument}); }}
}}
system Runner(counters: Store<Counter>) {{
 command tick() = {{ choose c: Counter where true {{ c.tick(); }} }}
}}
verify safe [depth: 3] {{
 assume {{ store counters: Counter[1]; let runner = Runner {{ counters: counters }}; stutter; }}
 assert always all c: Counter | c.value <= 2;
}}
"
            );
            let ir = crate::verify::tests::lower_source_file("false_invariant.ab", &source);
            let vctx = super::super::context::VerifyContext::from_ir(&ir);
            let system =
                TransitionSystemSpec::for_verify(&ir, &vctx, &ir.verifies[0], &vctx.defs).unwrap();
            let result = check_system(&system, &VerifyConfig::default());
            if expected_valid {
                assert!(
                    matches!(result, Ok(Scope::Unbounded)),
                    "a false candidate must not prevent independent domain proof"
                );
            } else {
                assert_eq!(
                    result.err().as_deref(),
                    Some("precondition of 'increment' may not hold at an executable call site"),
                    "an unproved candidate cannot justify an invalid call"
                );
            }
        }
    }
}

//! Call-domain and primitive definedness obligations at reached execution prefixes.

pub(super) mod invariants;

use super::smt::{self, AbideSolver, Bool, SatResult};
use super::transition::{TransitionSmtEncoding, TransitionSystemSpec};
use super::VerifyConfig;
use crate::ir::types::IRExpr;
use std::cell::{Cell, RefCell};
use std::collections::HashSet;

// Operator domains share the obligation mechanism with function preconditions.
// This display name cannot collide with a source function identifier.
pub(in crate::verify) const DIVISION_DOMAIN: &str = "division/modulo";

pub(in crate::verify) const MAP_KEY_DOMAIN: &str = "map key presence could not be established";
pub(super) const ABSENT_MAP_KEY: &str = "map key can be absent for ";
pub(super) const MAP_READ_AT: &str = "map lookup ";

pub(super) fn operation_collection_reads(ir: &crate::ir::types::IRProgram) -> bool {
    let reads = super::collections::contains_partial_collection_read;
    super::temporal::transitions_contain_expr(&ir.entities, &ir.systems, reads)
        || ir.functions.iter().any(|f| reads(&f.body))
        || ir
            .entities
            .iter()
            .any(|e| e.derived_fields.iter().any(|f| reads(&f.body)))
        || ir.systems.iter().any(|s| {
            s.derived_fields.iter().any(|f| reads(&f.body))
                || s.queries.iter().any(|q| reads(&q.body))
        })
}

pub(super) const SLICE_DOMAIN: &str = "sequence slice requires 0 <= lo <= hi <= length";

pub(super) const SEQUENCE_WRITE: &str =
    "sequence update index must be provably within 0 <= index < length";

pub(super) fn operation_collection_domains(ir: &crate::ir::types::IRProgram) -> bool {
    use crate::ir::types::IRType;
    operation_collection_reads(ir)
        || ir
            .entities
            .iter()
            .flat_map(|e| &e.transitions)
            .flat_map(|a| &a.updates)
            .any(|u| {
                matches!(
                    u.value,
                    IRExpr::MapUpdate {
                        ty: IRType::Seq { .. },
                        ..
                    }
                )
            })
}

pub(super) fn needs_prefix_check(ir: &crate::ir::types::IRProgram) -> bool {
    operation_collection_domains(ir)
        || operation_contracts_present(ir)
        || super::operation_postconditions_present(ir)
        || ir
            .functions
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

/// Read the exact argument term while the failed prefix query is still in
/// scope. Never reconstruct a value from a different model or a later step.
#[derive(Clone)]
pub(crate) enum Source {
    Named(String),
    Word { width: u16, input: smt::Int },
}

pub(super) type Obligation = (Bool, Source);

pub(super) fn named((condition, name): (Bool, String)) -> Obligation {
    (condition, Source::Named(name))
}

thread_local! {
    static COLLECT_CANDIDATES: Cell<bool> = const { Cell::new(false) };
    static STATE_CANDIDATES: RefCell<Vec<IRExpr>> = const { RefCell::new(Vec::new()) };
    static OBLIGATIONS: RefCell<Vec<Obligation>> = const { RefCell::new(Vec::new()) };
}

pub(super) fn clear_native_thread_state() {
    let _ = OBLIGATIONS.try_with(|items| items.borrow_mut().clear());
}

pub(super) fn take() -> Vec<Obligation> {
    OBLIGATIONS.with(|items| std::mem::take(&mut *items.borrow_mut()))
}

pub(super) fn restore(obligations: Vec<Obligation>) {
    OBLIGATIONS.with(|items| items.borrow_mut().extend(obligations));
}

pub(super) fn record(precondition: Bool, name: String) {
    record_from(precondition, Source::Named(name));
}

pub(super) fn record_from(precondition: Bool, source: Source) {
    let guard = super::property::current_harness_div_guard();
    OBLIGATIONS.with(|items| {
        items
            .borrow_mut()
            .push((smt::bool_implies(&guard, &precondition), source))
    });
}

/// Prefix of an argument-domain obligation name; rendered without the generic
/// precondition wording.
const ARGUMENT_DOMAIN_OF: &str = "argument domain of ";

/// Record an operation's caller contract at the current reached prefix.
///
/// Order follows the scheduling annex: declared argument domains, then
/// `requires`, then (elsewhere) `when`. Nested callers must establish the
/// callee's domains; root arguments come from the environment, whose declared
/// domain restricts the candidates instead. Each `requires` clause is encoded
/// under the domains and earlier clauses, so a partial clause is never
/// evaluated outside them. The guard never weakens these obligations: a failed
/// requirement is a violation even when the operation would be disabled.
pub(super) fn record_operation_contract(
    name: &str,
    nested: bool,
    domains: &[IRExpr],
    preconditions: &[IRExpr],
    type_domain: Vec<Bool>,
    mut encode: impl FnMut(&IRExpr) -> Result<Bool, String>,
) -> Result<(), String> {
    if preconditions.is_empty() && (!nested || domains.is_empty()) {
        return Ok(());
    }
    // `with_guard` extends the current reached-prefix guard.
    let mut premise = type_domain;
    let under = |premise: &[Bool]| match premise {
        [] => smt::bool_const(true),
        [single] => single.clone(),
        parts => smt::bool_and(&parts.iter().collect::<Vec<_>>()),
    };
    for domain in domains {
        let holds = with_guard(under(&premise), || -> Result<Bool, String> {
            let holds = encode(domain)?;
            if nested {
                record(holds.clone(), format!("{ARGUMENT_DOMAIN_OF}{name}"));
            }
            Ok(holds)
        })?;
        premise.push(holds);
    }
    for requirement in preconditions {
        let holds = with_guard(under(&premise), || -> Result<Bool, String> {
            let holds = encode(requirement)?;
            record(holds.clone(), name.to_owned());
            Ok(holds)
        })?;
        premise.push(holds);
    }
    Ok(())
}

/// Prefix of a postcondition obligation name.
const POSTCONDITION_OF: &str = "postcondition of ";

/// Record an operation postcondition at a reached completion: whenever the
/// operation completes along the current prefix (`completion`), `holds` must
/// be true. The relation itself never assumes the postcondition.
pub(super) fn record_postcondition(completion: &Bool, holds: &Bool, name: &str) {
    record(
        smt::bool_implies(completion, holds),
        format!("{POSTCONDITION_OF}{name}"),
    );
}

/// Whether any operation carries a caller contract that must be discharged
/// at reached call sites: `requires` on any operation, or declared parameter
/// domains on an operation that can be invoked by another operation.
pub(super) fn operation_contracts_present(ir: &crate::ir::types::IRProgram) -> bool {
    use crate::ir::types::{IRAction, IRActionMatchScrutinee};
    fn called(actions: &[IRAction], out: &mut HashSet<(String, String)>) {
        for action in actions {
            match action {
                IRAction::CrossCall {
                    system, command, ..
                }
                | IRAction::LetCrossCall {
                    system, command, ..
                } => {
                    out.insert((system.clone(), command.clone()));
                }
                IRAction::Match { scrutinee, arms } => {
                    if let IRActionMatchScrutinee::CrossCall {
                        system, command, ..
                    } = scrutinee
                    {
                        out.insert((system.clone(), command.clone()));
                    }
                    for arm in arms {
                        called(&arm.body, out);
                    }
                }
                IRAction::Choose { ops, .. }
                | IRAction::ForAll { ops, .. }
                | IRAction::UpdateGroup { ops } => called(ops, out),
                _ => {}
            }
        }
    }
    let mut nested = HashSet::new();
    for system in &ir.systems {
        for action in &system.actions {
            called(&action.body, &mut nested);
        }
    }
    ir.entities
        .iter()
        .flat_map(|e| &e.transitions)
        .any(|t| !t.preconditions.is_empty() || !t.param_domains.is_empty())
        || ir.systems.iter().any(|system| {
            system.actions.iter().any(|action| {
                !action.preconditions.is_empty()
                    || (!action.param_domains.is_empty()
                        && nested.contains(&(system.name.clone(), action.name.clone())))
            })
        })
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
fn batch_result(solver: &AbideSolver, obligations: &[Obligation]) -> SatResult {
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

pub(super) fn violation(solver: &AbideSolver, obligations: &[Obligation]) -> Result<(), String> {
    // Only UNSAT establishes every domain. Failed batches retain the original
    // per-call diagnostics, in this exact solver context; no proof is cached.
    if obligations.len() > 1 && batch_result(solver, obligations) == SatResult::Unsat {
        return Ok(());
    }
    individual_violation(solver, obligations)
}

fn individual_violation(solver: &AbideSolver, obligations: &[Obligation]) -> Result<(), String> {
    for (condition, source) in obligations {
        solver.push();
        solver.assert(smt::bool_not(condition));
        let result = check_domain_query(solver);
        let failure = match (source, &result) {
            (Source::Word { width, input }, SatResult::Sat) => solver
                .get_model()
                .and_then(|model| model.eval(input, true))
                .and_then(|value| value.as_integer())
                .map(|n| crate::ir::word_fit_error(*width, &n)),
            _ => None,
        };
        solver.pop();
        let name = match source {
            Source::Named(name) => name,
            Source::Word { width, .. } => match result {
                SatResult::Unsat => continue,
                SatResult::Sat => {
                    return Err(failure.unwrap_or_else(|| {
                        format!(
                        "input may be outside the range of bv<{width}> at an executable call site"
                    )
                    }))
                }
                SatResult::Error(error) => return Err(error.to_string()),
                SatResult::Unknown(reason) => {
                    return Err(format!(
                        "could not establish input range of bv<{width}>: {reason}"
                    ))
                }
            },
        };
        match result {
            SatResult::Unsat => {}
            SatResult::Sat => {
                if let Some(lookup) = name.strip_prefix(MAP_READ_AT) {
                    return Err(format!("{ABSENT_MAP_KEY}{lookup}"));
                }
                if name == MAP_KEY_DOMAIN || name == SEQUENCE_WRITE || name == SLICE_DOMAIN {
                    return Err(name.clone());
                }
                if name == DIVISION_DOMAIN {
                    return Err(crate::messages::REACHABLE_DIVISION_BY_ZERO.to_owned());
                }
                if let Some(operation) = name.strip_prefix(POSTCONDITION_OF) {
                    return Err(format!(
                        "{}: {operation} may not hold at a reached completion",
                        crate::messages::OPERATION_POSTCONDITION_FAILED
                    ));
                }
                if name.starts_with(ARGUMENT_DOMAIN_OF) {
                    return Err(format!("{name} may not hold at an executable call site"));
                }
                if let Some(width) = crate::ir::word_constructor_width(name) {
                    return Err(format!(
                        "input may be outside the range of bv<{width}> at an executable call site"
                    ));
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

fn all_hold(solver: &AbideSolver, obligations: &[Obligation]) -> bool {
    match batch_result(solver, obligations) {
        SatResult::Unsat => true,
        SatResult::Sat | SatResult::Error(_) => false,
        // A large conjunction can be harder than its individual obligations.
        // Preserve the existing independent proof fallback; unknown is not proof.
        SatResult::Unknown(_) => individual_violation(solver, obligations).is_ok(),
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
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
    let mut candidates = take_state_candidates();
    if obligations
        .iter()
        .any(|(_, source)| matches!(source, Source::Named(name) if name == SEQUENCE_WRITE))
    {
        candidates.extend(invariants::initial_lengths(system));
    }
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
    if let Some(facts) =
        invariants::established(system, config, &encoding, invariants::defaults(system))
    {
        // Use a proved state conjunction only for this exact transition scope.
        if let Some(before) = invariant_predicate(system, &encoding, &facts, 0) {
            solver.push();
            solver.assert(before);
            let covered = all_hold(&solver, &obligations);
            solver.pop();
            if covered {
                return Ok(Scope::Unbounded);
            }
        }
    }
    // Include prefixes that cannot be extended to the requested maximum.
    for bound in 0..system.bound() {
        check_prefix(system, config, bound)?;
    }
    Ok(Scope::Bounded)
}

pub(super) fn check_prefix(
    system: &TransitionSystemSpec<'_>,
    config: &VerifyConfig,
    bound: usize,
) -> Result<(), String> {
    take();
    let encoding = TransitionSmtEncoding::for_prefix_probe(system.clone(), bound)
        .map_err(|error| format!("call precondition encoding failed: {error}"))?;
    take();
    let obligations = prefix_obligations(system, encoding.pool(), bound)?;
    let solver = super::bmc_solver(config, &encoding);
    violation(&solver, &obligations)
}

fn prefix_obligations(
    system: &TransitionSystemSpec<'_>,
    pool: &super::harness::SlotPool,
    step: usize,
) -> Result<Vec<Obligation>, String> {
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
    obligations: &[Obligation],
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
        Source::Named("invariant preservation".to_owned()),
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
    pool_predicate(system, encoding.pool(), predicates, step)
}

fn pool_predicate(
    system: &TransitionSystemSpec<'_>,
    pool: &super::harness::SlotPool,
    predicates: &[IRExpr],
    step: usize,
) -> Option<Bool> {
    // Isolate this proof's well-definedness obligations from the enclosing
    // property check. Include them in the candidate, rather than assume them.
    let saved_operations = take();
    let saved_calls = super::property::take_prop_precondition_obligations();
    let saved_divisors = super::property::take_prop_div_obligations();
    let encoded: Result<Vec<_>, _> = predicates
        .iter()
        .map(|expr| {
            super::encode_property_at_step(
                pool,
                system.vctx,
                &system.vctx.defs,
                expr,
                step,
                system.store_ranges(),
                system.relevant_systems(),
            )
        })
        .collect();
    let operations = take();
    restore(saved_operations);
    let calls = super::property::take_prop_precondition_obligations();
    let divisors = super::property::take_prop_div_obligations();
    for (condition, name) in saved_calls {
        super::property::record_prop_precondition_obligation(condition, name);
    }
    for (guard, divisor) in saved_divisors {
        super::property::record_prop_div_obligation(guard, divisor);
    }
    let mut conditions = encoded.ok()?;
    conditions.extend(operations.into_iter().map(|(condition, _)| condition));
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

    fn contract_check(source: &str, verify: usize) -> Result<Scope, String> {
        let ir = crate::verify::tests::lower_source_file("contracts.ab", source);
        assert!(
            needs_prefix_check(&ir),
            "caller contracts need a prefix check"
        );
        let vctx = super::super::context::VerifyContext::from_ir(&ir);
        let system =
            TransitionSystemSpec::for_verify(&ir, &vctx, &ir.verifies[verify], &vctx.defs).unwrap();
        check_system(&system, &VerifyConfig::default())
    }

    #[test]
    fn bitvector_conversion_preserves_strict_domain_through_helper_expansion() {
        let source = "fn ignore(x: int): bool = true; fn convert(n: int): int = unsigned(bv<8>(n));
            system S { command noop() = {} }
            verify future [depth: 2] { assume { let s = S {}; } assert eventually ignore(convert(256)); }";
        let ir = crate::verify::tests::lower_source_file("conversion.ab", source);
        let vctx = super::super::context::VerifyContext::from_ir(&ir);
        super::super::property::clear_prop_precondition_obligations();
        super::super::record_verify_assert_precondition_obligations(
            &ir,
            &vctx,
            &vctx.defs,
            &ir.verifies[0],
        )
        .unwrap();
        let error = super::super::property::check_prop_precondition_obligations()
            .expect("lost checked conversion");
        assert!(error.contains("bv<8>"), "{error}");
    }

    #[test]
    fn bitvector_conversion_failed_domain_names_the_computed_value() {
        let source = "system S { n: int = 255; command tick() = { n' = unsigned(bv<8>(n + 1)); } }
            verify run [depth: 1] { assume { let s = S {}; } assert always true; }";
        let reason = contract_check(source, 0).unwrap_err();
        assert!(reason.contains("value 256 "), "{reason}");
    }

    #[test]
    fn temporal_preflight_checks_the_domain_of_an_erased_argument() {
        let source = "fn ignore(x: int): bool = true;
            fn erase(): bool = ignore(Map(1, 7)[2]);
            system S { command noop() = {} }
            verify future [depth: 2] { assume { let s = S {}; } assert eventually erase(); }";
        let ir = crate::verify::tests::lower_source_file("temporal.ab", source);
        let vctx = super::super::context::VerifyContext::from_ir(&ir);
        let result = super::super::record_verify_assert_precondition_obligations(
            &ir,
            &vctx,
            &vctx.defs,
            &ir.verifies[0],
        );
        assert_eq!(result.unwrap_err(), MAP_KEY_DOMAIN);
    }

    #[test]
    fn reached_command_map_read_requires_a_present_key() {
        let source =
            "system S { n: int = 0; command read() requires true = { n' = Map(1, 0)[2]; } }
            verify run [depth: 2] { assume { let s = S {}; } assert always true; }";
        assert_eq!(contract_check(source, 0).unwrap_err(), MAP_KEY_DOMAIN);
        assert!(matches!(
            contract_check(&source.replace("[2]", "[1]"), 0),
            Ok(Scope::Unbounded)
        ));
    }

    /// abide-69cg.6: `requires` is a reached-prefix obligation, checked
    /// before (and independently of) `when`; strict roots draw any argument.
    #[test]
    fn operation_requires_are_obligations_not_guards() {
        let source = "system Vault { open: bool = false; reserve: int = 9; \
             command pay(amount: int) requires amount > 0 when open = { reserve' = reserve - amount; } } \
             system Teller { command refund() = { Vault::pay(-5); } command ok() = { Vault::pay(5); } } \
             verify t [depth: 2] { assume { let t = Teller {}; } assert always true; } \
             verify v [depth: 2] { assume { let v = Vault {}; } assert always true; }";
        let reason = contract_check(source, 0).expect_err("false guard hides no invalid call");
        assert!(reason.contains("precondition of 'Vault::pay'"), "{reason}");
        let reason = contract_check(source, 1).expect_err("strict root amount");
        assert!(reason.contains("precondition of 'Vault::pay'"), "{reason}");
        let valid = source.replace("command refund() = { Vault::pay(-5); } ", "");
        assert!(matches!(contract_check(&valid, 0), Ok(Scope::Unbounded)));
    }

    #[test]
    fn nested_domains_precede_partial_requirements() {
        let source = "type Pos = int { $ > 0 }; \
             system Gate { hits: int = 0; command accept(n: Pos) requires 10 / n > 0 = { hits' = hits + 1; } } \
             system Caller { command run(k: int) = { Gate::accept(k); } } \
             verify c [depth: 2] { assume { let c = Caller {}; } assert always true; }";
        let reason = contract_check(source, 0).expect_err("k may be outside Pos");
        assert!(
            reason.contains("argument domain of Gate::accept"),
            "{reason}"
        );
        // Within the domain, the partial requirement is evaluated (and fails
        // for n > 10) without a spurious division fault.
        let in_domain = source.replace("command run(k: int)", "command run(k: Pos)");
        let reason = contract_check(&in_domain, 0).expect_err("10 / n is 0 for n > 10");
        assert!(
            reason.contains("precondition of 'Gate::accept'"),
            "{reason}"
        );
    }

    /// Two-state postconditions are completion obligations: bare fields read
    /// the invocation's admission, primed fields its completion.
    #[test]
    fn operation_postconditions_are_completion_obligations() {
        let source = "system L { total: int = 0; \
             command add(n: int) ensures total' == total + n = { total' = total + n; } \
             command twice() ensures total' == total + 2 = { L::add(1); L::add(1); } } \
             verify l [depth: 2] { assume { let l = L {}; } assert always true; }";
        assert!(matches!(contract_check(source, 0), Ok(Scope::Unbounded)));
        let wrong = source.replace("total' == total + 2", "total' == total + 1");
        let reason = contract_check(&wrong, 0).expect_err("root completion is +2");
        assert!(
            reason.contains("postcondition") && reason.contains("L::twice"),
            "{reason}"
        );
        let entry = source.replace("ensures total' == total + n", "ensures total == total' + n");
        let reason = contract_check(&entry, 0).expect_err("bare reads admission");
        assert!(reason.contains("L::add"), "{reason}");
    }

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
        let reason = check_system(&system, &VerifyConfig::default()).expect_err("unsupported body");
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
        let reason =
            check_system(&system, &VerifyConfig::default()).expect_err("reached return fault");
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
        let reason =
            result.expect_err("a later false guard cannot prove an earlier invalid call safe");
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
                .map(|i| {
                    (
                        smt::int_ge(&x, &smt::int_lit(i)),
                        Source::Named(format!("helper_{i}")),
                    )
                })
                .collect();
            take_query_count();
            assert!(violation(&solver, &obligations).is_ok());
            let valid_queries = take_query_count();
            obligations.push((
                smt::int_ge(&x, &smt::int_lit(33)),
                Source::Named("bad_last".to_owned()),
            ));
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
                .map(|i| {
                    (
                        smt::int_ge(&x, &smt::int_lit(i)),
                        Source::Named(format!("valid_{i}")),
                    )
                })
                .collect();
            obligations.push((
                smt::int_ge(&x, &smt::int_lit(33)),
                Source::Named("not_established".to_owned()),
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

    #[test]
    fn adjacent_persistence_lemmas_require_an_arbitrary_step_proof() {
        let source = r"
            enum Status = Open | Paid;
            entity Bill { status:Status = @Open;
                action pay() = { status' = @Paid; }
                action reopen() = { status' = @Open; }
            }
            system Ledger(bs:Store<Bill>) {
                command pay() = { choose b:Bill where true { b.pay(); } }
                EXTRA
            }
            verify accounts [depth:4] {
                assume { store bills:Bill[1]; let l = Ledger {bs:bills}; }
                assert always all b:Bill | b.status == @Paid implies always (b.status == @Paid);
            }";
        for extra in [
            "",
            "command reopen() = { choose b:Bill where true { b.reopen(); } }",
        ] {
            let ir =
                crate::verify::tests::lower_source_file("bill.ab", &source.replace("EXTRA", extra));
            let vctx = crate::verify::context::VerifyContext::from_ir(&ir);
            let safety = crate::verify::transition::TransitionSafetySpec::for_verify(
                &ir,
                &vctx,
                &ir.verifies[0],
                &vctx.defs,
            )
            .unwrap();
            let encoding =
                TransitionSmtEncoding::for_prefix_probe(safety.system().clone(), 4).unwrap();
            // No initial or transition constraints here. Only a certified
            // edge lemma should be able to rule out Paid -> Open at 3..4.
            let solver = AbideSolver::new();
            invariants::strengthen(&safety, &VerifyConfig::default(), &encoding, &solver);
            let last = invariant_predicate(safety.system(), &encoding, safety.step_properties(), 3)
                .unwrap();
            solver.assert(smt::bool_not(&last));
            assert_eq!(
                solver.check(),
                if extra.is_empty() {
                    SatResult::Unsat
                } else {
                    SatResult::Sat
                }
            );
        }
    }

    #[test]
    fn accounting_candidates_establish_and_recheck_complementary_defaults() {
        let source = r"
            enum Status = Open | Paid;
            entity Bill { status:Status = @Open; spent:real = 0.0; cost:real = 0.25;
                action pay() when status == @Open = { status' = @Paid; spent' = spent + cost; }
                action leak() = { spent' = 0.5; }
            }
            system Ledger(bs:Store<Bill>) {
                command pay() = { choose b:Bill where true { b.pay(); } }
                EXTRA
            }
            verify accounts [depth:4] {
                assume { store bills:Bill[1]; let l = Ledger {bs:bills}; }
                assert always all b:Bill | b.status == @Paid implies b.spent == b.cost;
                assert always all b:Bill | b.spent >= 0.0;
            }";
        for extra in [
            "",
            "command leak() = { choose b:Bill where true { b.leak(); } }",
        ] {
            let ir =
                crate::verify::tests::lower_source_file("bill.ab", &source.replace("EXTRA", extra));
            let vctx = crate::verify::context::VerifyContext::from_ir(&ir);
            let safety = crate::verify::transition::TransitionSafetySpec::for_verify(
                &ir,
                &vctx,
                &ir.verifies[0],
                &vctx.defs,
            )
            .unwrap();
            let encoding =
                TransitionSmtEncoding::for_prefix_probe(safety.system().clone(), 4).unwrap();
            invariants::strengthen(
                &safety,
                &VerifyConfig::default(),
                &encoding,
                &AbideSolver::new(),
            );
            let candidates = vctx.invariant_candidates.borrow();
            let (_, certified) = candidates.as_ref().expect("a nonempty certified subset");
            if extra.is_empty() {
                assert!(
                    certified.contains(&safety.step_properties()[1]),
                    "an immutable positive cost keeps the payment nonnegative"
                );
            }
            assert_eq!(
                certified.contains(&safety.step_properties()[0]),
                extra.is_empty(),
                "a possible write to spent invalidates the candidate"
            );
        }
    }

    #[test]
    fn unreachable_record_update_discharges_call_domains_by_induction() {
        let source = "struct Payload { value: int, stamp: int }
        enum Phase = Ready | Done;
        entity Cell { data: Payload = Payload { value: 0, stamp: 1 }; phase: Phase = @Ready;
            action tick() = { data' = data[stamp := 2]; }
            action finish() when data.value != 0 = { phase' = @Done; }
            action demand(v: int) requires v > 0 = {} }
        system S(cells: Store<Cell>) {
            command tick() = { choose c: Cell where true { c.tick(); } }
            command finish() = { choose c: Cell where true { c.finish(); } }
            command test() = { choose c: Cell where c.phase == @Done { c.demand(0); } }
        }
        verify check_it [depth: 3] { assume { store cells: Cell[1]; let s = S { cells: cells }; } assert always true; }";
        // Keep one verifier context alive across two blocks. The candidate list
        // learned for S is identical in T, but T has an additional writer.
        let second = source[source.find("system S").unwrap()..]
            .replace("system S", "system T")
            .replace("let s = S", "let s = T")
            .replace("verify check_it", "verify reachable")
            .replace(
                "command finish()",
                "command mutate() = { choose c: Cell where true { c.mutate(); } } command finish()",
            );
        let combined = format!("{source} {second}").replace(
            "action finish()",
            "action mutate() = { data' = data[value := 1]; } action finish()",
        );
        let ir = crate::verify::tests::lower_source_file("covered.ab", &combined);
        for backend in [
            crate::verify::SolverFamily::Z3,
            crate::verify::SolverFamily::Cvc5,
        ] {
            let prior = crate::verify::solver::active_solver_family();
            crate::verify::set_active_solver_family(backend).unwrap();
            {
                let vctx = crate::verify::context::VerifyContext::from_ir(&ir);
                let system = |i: usize| {
                    TransitionSystemSpec::for_verify(&ir, &vctx, &ir.verifies[i], &vctx.defs)
                        .unwrap()
                };
                assert_eq!(
                    check_system(&system(0), &VerifyConfig::default()),
                    Ok(Scope::Unbounded)
                );
                assert!(vctx.invariant_candidates.borrow().is_some());
                assert_eq!(
                    invariants::defaults(&system(0)),
                    invariants::defaults(&system(1))
                );
                assert!(check_system(&system(1), &VerifyConfig::default())
                    .unwrap_err()
                    .contains("demand"));
            }
            crate::verify::set_active_solver_family(prior).unwrap();
        }
    }

    #[test]
    fn sequence_write_domain_requires_length_preservation() {
        let source = include_str!("../../../abide/tests/fixtures/collection-state/buffer.ab");
        let ir = crate::verify::tests::lower_source_file("buffer.ab", source);
        let vctx = crate::verify::context::VerifyContext::from_ir(&ir);
        let system =
            TransitionSystemSpec::for_verify(&ir, &vctx, &ir.verifies[0], &vctx.defs).unwrap();
        assert_eq!(
            check_system(&system, &VerifyConfig::default()),
            Ok(Scope::Unbounded)
        );
        assert!(needs_prefix_check(&ir));
        let bad = source.replace("Seq(1,1)", "Seq(1)");
        assert!(contract_check(&bad, 0)
            .unwrap_err()
            .contains("sequence update index"));
        assert_eq!(
            contract_check(&bad.replace("depth: 2", "depth: 1"), 0),
            Ok(Scope::Bounded)
        );
    }
}

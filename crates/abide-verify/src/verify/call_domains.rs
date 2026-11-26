//! Call-domain obligations from executable system expressions.

use super::smt::{self, AbideSolver, Bool, SatResult};
use super::transition::{TransitionSmtEncoding, TransitionSystemSpec};
use super::VerifyConfig;
use crate::ir::types::IRExpr;
use std::cell::RefCell;

thread_local! {
    static OBLIGATIONS: RefCell<Vec<(Bool, String)>> = const { RefCell::new(Vec::new()) };
}

pub(super) fn take() -> Vec<(Bool, String)> {
    OBLIGATIONS.with(|items| std::mem::take(&mut *items.borrow_mut()))
}

pub(super) fn record(precondition: Bool, name: String) {
    let guard = super::property::current_harness_div_guard();
    OBLIGATIONS.with(|items| {
        items
            .borrow_mut()
            .push((smt::bool_implies(&guard, &precondition), name))
    });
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

pub(super) fn violation(
    solver: &AbideSolver,
    obligations: &[(Bool, String)],
) -> Result<(), String> {
    for (condition, name) in obligations {
        solver.push();
        solver.assert(smt::bool_not(condition));
        let result = solver.check();
        solver.pop();
        match result {
            SatResult::Unsat => {}
            SatResult::Sat => {
                return Err(format!(
                    "precondition of '{name}' may not hold at an executable call site"
                ))
            }
            SatResult::Unknown(reason) => {
                return Err(format!(
                    "precondition of '{name}' could not be established: {reason}"
                ))
            }
        }
    }
    Ok(())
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
    let encoding = TransitionSmtEncoding::for_prefix_probe(system.clone(), 1)
        .map_err(|error| format!("call precondition encoding failed: {error}"))?;
    let obligations = take();
    if obligations.is_empty() {
        return Ok(Scope::Unbounded);
    }
    let solver = AbideSolver::new();
    solver.set_timeout(config.bmc_timeout_ms);
    for constraint in encoding
        .domain_constraints()
        .iter()
        .chain(&encoding.fire_tracking().constraints)
    {
        solver.assert(constraint);
    }
    if violation(&solver, &obligations).is_ok() {
        return Ok(Scope::Unbounded);
    }
    if invariant_domains(system, config, &encoding, &solver, &obligations) == Some(true) {
        return Ok(Scope::Unbounded);
    }
    // Include prefixes that cannot be extended to the requested maximum.
    for bound in 0..=system.bound() {
        take();
        let encoding = TransitionSmtEncoding::for_prefix_probe(system.clone(), bound)
            .map_err(|error| format!("call precondition encoding failed: {error}"))?;
        let obligations = take();
        let solver = super::bmc_solver(config, &encoding);
        violation(&solver, &obligations)?;
    }
    Ok(Scope::Bounded)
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
) -> Option<bool> {
    let targets: Vec<_> = system
        .relevant_systems()
        .iter()
        .filter(|target| system.selected_system_names().contains(&target.name))
        .cloned()
        .collect();
    let invariants =
        super::collect_in_scope_invariants(&system.vctx.defs, system.relevant_entities(), &targets);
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
    if violation(&initial_solver, &initial_calls).is_err() {
        return Some(false);
    }
    initial_solver.assert(smt::bool_not(&initial_predicate));
    if initial_solver.check() != SatResult::Unsat {
        return Some(false);
    }
    step_solver.push();
    step_solver.assert(before);
    let mut inductive = obligations.to_vec();
    inductive.push((after, "invariant preservation".to_owned()));
    let proved = violation(step_solver, &inductive).is_ok();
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
    fn inductive_invariants_establish_unbounded_call_domains() {
        let ir = crate::verify::tests::lower_source_file(
            "domain_invariant.ab",
            r"
fn increment(n: int): int requires n >= 0 { n + 1 }
entity Counter {
 value: int = 0
 invariant nonnegative { value >= 0 }
 action tick() requires value < 2 { value' = increment(value) }
}
system Runner(counters: Store<Counter>) {
 command tick() { choose c: Counter where true { c.tick() } }
}
verify safe [depth: 3] {
 assume { store counters: Counter[1] let runner = Runner { counters: counters } stutter }
 assert always all c: Counter | c.value <= 2
}
",
        );
        let vctx = super::super::context::VerifyContext::from_ir(&ir);
        let system =
            TransitionSystemSpec::for_verify(&ir, &vctx, &ir.verifies[0], &vctx.defs).unwrap();
        assert!(
            matches!(
                check_system(&system, &VerifyConfig::default()),
                Ok(Scope::Unbounded)
            ),
            "a proved inductive invariant must justify all future call domains"
        );
    }
}

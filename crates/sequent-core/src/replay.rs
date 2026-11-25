//! Concrete finite trace semantics, independent of symbolic engine terms.
use crate::bmc::{Step, Trace};
use crate::execution::RunError;
use crate::finite::{Expr, Item, Sort, Specification, TransitionId, Value};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Claim {
    Counterexample,
    Deadlock,
}

fn invalid(message: &str) -> RunError {
    RunError::InvalidWitness(message.into())
}

/// # Errors
/// Rejects malformed traces or witnesses that do not establish their claim.
pub fn validate<P>(
    item: &Item<P>,
    trace: &Trace,
    claim: Claim,
    bound: usize,
) -> Result<(), RunError> {
    let spec = item.specification();
    if trace.states.is_empty()
        || trace.steps.len() != trace.states.len() - 1
        || trace.steps.len() > bound
    {
        return Err(invalid("trace length does not match its bounded claim"));
    }
    for state in &trace.states {
        validate_state(spec, state)?;
    }
    if !boolean(eval(&spec.init, &trace.states[0])?)? {
        return Err(invalid("initial predicate is false"));
    }
    for (states, step) in trace.states.windows(2).zip(&trace.steps) {
        if !valid_step(spec, &states[0], &states[1], step)? {
            return Err(invalid("guard, update or frame violation"));
        }
    }
    let last = trace.states.last().ok_or_else(|| invalid("empty trace"))?;
    match claim {
        Claim::Counterexample if !boolean(eval(&spec.invariant, last)?)? => Ok(()),
        Claim::Deadlock if !spec.stutter && trace.steps.len() < bound => {
            for transition in &spec.transitions {
                if boolean(eval(&transition.guard, last)?)? {
                    return Err(invalid("deadlock has an enabled transition"));
                }
            }
            Ok(())
        }
        _ => Err(invalid(
            "final state does not establish the claimed violation",
        )),
    }
}

pub(crate) fn validate_state(spec: &Specification, state: &[Value]) -> Result<(), RunError> {
    if state.len() != spec.variables.len() {
        return Err(invalid("state has incorrect variable count"));
    }
    for (value, variable) in state.iter().zip(&spec.variables) {
        let valid = match (value, variable.sort) {
            (Value::Bool(_), Sort::Bool) => true,
            (Value::Enum { domain, variant }, Sort::Enum(expected)) => {
                *domain == expected
                    && spec
                        .enums
                        .get(domain.0)
                        .is_some_and(|e| *variant < e.variants.len())
            }
            _ => false,
        };
        if !valid {
            return Err(invalid("state value is outside its declared domain"));
        }
    }
    Ok(())
}

pub(crate) fn matching_step(
    spec: &Specification,
    before: &[Value],
    after: &[Value],
) -> Result<Step, RunError> {
    for index in 0..spec.transitions.len() {
        let step = Step::Transition(TransitionId(index));
        if valid_step(spec, before, after, &step)? {
            return Ok(step);
        }
    }
    if valid_step(spec, before, after, &Step::Stutter)? {
        return Ok(Step::Stutter);
    }
    Err(invalid("no source transition connects decoded states"))
}

fn valid_step(
    spec: &Specification,
    before: &[Value],
    after: &[Value],
    step: &Step,
) -> Result<bool, RunError> {
    match step {
        Step::Stutter => Ok(spec.stutter && before == after),
        Step::Transition(id) => {
            let transition = spec
                .transitions
                .get(id.0)
                .ok_or_else(|| invalid("unknown transition identity"))?;
            if !boolean(eval(&transition.guard, before)?)? {
                return Ok(false);
            }
            let mut expected = before.to_vec();
            for update in &transition.updates {
                expected[update.target.0] = eval(&update.value, before)?;
            }
            Ok(expected == after)
        }
    }
}

pub(crate) fn boolean(value: Value) -> Result<bool, RunError> {
    if let Value::Bool(b) = value {
        Ok(b)
    } else {
        Err(invalid("expected Boolean value"))
    }
}

pub(crate) fn eval(expr: &Expr, state: &[Value]) -> Result<Value, RunError> {
    Ok(Value::Bool(match expr {
        Expr::Literal(v) => return Ok(*v),
        Expr::Var(id) => {
            return state
                .get(id.0)
                .copied()
                .ok_or_else(|| invalid("missing variable value"))
        }
        Expr::Not(e) => !boolean(eval(e, state)?)?,
        Expr::And(es) => {
            let mut result = true;
            for e in es {
                result &= boolean(eval(e, state)?)?;
            }
            result
        }
        Expr::Or(es) => {
            let mut result = false;
            for e in es {
                result |= boolean(eval(e, state)?)?;
            }
            result
        }
        Expr::Implies(a, b) => !boolean(eval(a, state)?)? || boolean(eval(b, state)?)?,
        Expr::Eq(a, b) => eval(a, state)? == eval(b, state)?,
    }))
}

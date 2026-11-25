//! Finite bounded safety, including every prefix and independently replayed witnesses.
use crate::execution::{Backend, Budget, CancelToken, Check, Engine, RunError, Session};
use crate::finite::{Expr, Item, Sort, Specification, TransitionId, Value, VarId};
use crate::replay::{self, Claim};
use crate::{BackendId, BoundedOutcome, BoundedStatus};
use std::time::Instant;

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Step {
    Transition(TransitionId),
    Stutter,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Trace {
    pub states: Vec<Vec<Value>>,
    pub steps: Vec<Step>,
}

pub struct Bmc<E>(pub E);

struct Attempt<'a> {
    started: Instant,
    budget: Budget,
    cancel: &'a CancelToken,
}
impl Attempt<'_> {
    fn checkpoint(&self) -> Result<(), RunError> {
        self.cancel.check()?;
        if self
            .budget
            .wall_timeout
            .is_some_and(|limit| self.started.elapsed() >= limit)
        {
            return Err(RunError::Timeout);
        }
        Ok(())
    }
    fn check<S: Session>(&self, session: &mut S) -> Result<bool, RunError> {
        self.checkpoint()?;
        let result = session.check()?;
        self.checkpoint()?;
        match result {
            Check::Sat => Ok(true),
            Check::Unsat => Ok(false),
            Check::Unknown(reason) => Err(RunError::SolverUnknown(reason)),
        }
    }
}

impl<P: Clone, E: Engine> Backend<P> for Bmc<E> {
    type Evidence = Trace;
    fn id(&self) -> BackendId {
        BackendId("finite-bmc".into())
    }
    fn solve(
        &self,
        item: &Item<P>,
        budget: Budget,
        cancel: &CancelToken,
    ) -> Result<BoundedOutcome<P, Trace>, RunError> {
        let attempt = Attempt {
            started: Instant::now(),
            budget,
            cancel,
        };
        attempt.checkpoint()?;
        let spec = item.specification();
        let mut session = self.0.start(item, budget, cancel)?;
        let mut frames = vec![frame(&mut session, spec, 0)?];
        session.assert(&lower(&session, &spec.init, &frames[0])?)?;
        if !attempt.check(&mut session)? {
            return Err(RunError::InconsistentInitial);
        }
        for depth in 0..=budget.max_depth {
            attempt.checkpoint()?;
            let current = &frames[depth];
            let violation = session.not(&lower(&session, &spec.invariant, current)?)?;
            if let Some(trace) = query(
                &mut session,
                &frames,
                &violation,
                item,
                Claim::Counterexample,
                &attempt,
            )? {
                return Ok(outcome(
                    item,
                    BoundedStatus::Counterexample,
                    Some(trace),
                    depth,
                ));
            }
            if depth == budget.max_depth {
                break;
            }
            if !spec.stutter {
                let enabled = spec
                    .transitions
                    .iter()
                    .map(|t| lower(&session, &t.guard, current))
                    .collect::<Result<Vec<_>, _>>()?;
                let dead = session.not(&session.any(&enabled)?)?;
                if let Some(trace) = query(
                    &mut session,
                    &frames,
                    &dead,
                    item,
                    Claim::Deadlock,
                    &attempt,
                )? {
                    return Ok(outcome(item, BoundedStatus::Deadlock, Some(trace), depth));
                }
            }
            let next = frame(&mut session, spec, depth + 1)?;
            session.assert(&relation(&session, spec, current, &next)?)?;
            frames.push(next);
        }
        attempt.checkpoint()?;
        Ok(outcome(
            item,
            BoundedStatus::Checked,
            None,
            budget.max_depth,
        ))
    }
}

fn outcome<P: Clone>(
    item: &Item<P>,
    status: BoundedStatus,
    trace: Option<Trace>,
    depth: usize,
) -> BoundedOutcome<P, Trace> {
    BoundedOutcome::new(
        status,
        BackendId("finite-bmc".into()),
        item.provenance().clone(),
        trace,
        Some(depth),
    )
}

fn query<P, S: Session>(
    session: &mut S,
    frames: &[Vec<S::Term>],
    condition: &S::Term,
    item: &Item<P>,
    claim: Claim,
    attempt: &Attempt<'_>,
) -> Result<Option<Trace>, RunError> {
    session.push()?;
    session.assert(condition)?;
    let trace = if attempt.check(session)? {
        let states = frames
            .iter()
            .map(|frame| {
                frame
                    .iter()
                    .zip(&item.specification().variables)
                    .map(|(term, var)| session.read(term, var.sort))
                    .collect::<Result<Vec<_>, _>>()
            })
            .collect::<Result<Vec<_>, _>>()?;
        for state in &states {
            replay::validate_state(item.specification(), state)?;
        }
        let steps = states
            .windows(2)
            .map(|pair| replay::matching_step(item.specification(), &pair[0], &pair[1]))
            .collect::<Result<Vec<_>, _>>()?;
        let trace = Trace { states, steps };
        replay::validate(item, &trace, claim, attempt.budget.max_depth)?;
        Some(trace)
    } else {
        None
    };
    session.pop()?;
    attempt.checkpoint()?;
    Ok(trace)
}

fn frame<S: Session>(
    session: &mut S,
    spec: &Specification,
    step: usize,
) -> Result<Vec<S::Term>, RunError> {
    let mut frame = Vec::new();
    for (index, var) in spec.variables.iter().enumerate() {
        let term = session.variable(VarId(index), step, var.sort)?;
        if let Sort::Enum(domain) = var.sort {
            let values = (0..spec.enums[domain.0].variants.len())
                .map(|variant| {
                    session.equal(&term, &session.literal(Value::Enum { domain, variant })?)
                })
                .collect::<Result<Vec<_>, _>>()?;
            session.assert(&session.any(&values)?)?;
        }
        frame.push(term);
    }
    Ok(frame)
}

fn lower<S: Session>(session: &S, expr: &Expr, frame: &[S::Term]) -> Result<S::Term, RunError> {
    match expr {
        Expr::Literal(v) => session.literal(*v),
        Expr::Var(id) => frame
            .get(id.0)
            .cloned()
            .ok_or_else(|| RunError::Engine("validated variable missing from frame".into())),
        Expr::Not(x) => session.not(&lower(session, x, frame)?),
        Expr::And(xs) => session.all(
            &xs.iter()
                .map(|x| lower(session, x, frame))
                .collect::<Result<Vec<_>, _>>()?,
        ),
        Expr::Or(xs) => session.any(
            &xs.iter()
                .map(|x| lower(session, x, frame))
                .collect::<Result<Vec<_>, _>>()?,
        ),
        Expr::Implies(a, b) => session.any(&[
            session.not(&lower(session, a, frame)?)?,
            lower(session, b, frame)?,
        ]),
        Expr::Eq(a, b) => session.equal(&lower(session, a, frame)?, &lower(session, b, frame)?),
    }
}

fn relation<S: Session>(
    session: &S,
    spec: &Specification,
    before: &[S::Term],
    after: &[S::Term],
) -> Result<S::Term, RunError> {
    let mut alternatives = Vec::new();
    for transition in &spec.transitions {
        let mut constraints = vec![lower(session, &transition.guard, before)?];
        for (index, next) in after.iter().enumerate() {
            let value = match transition
                .updates
                .iter()
                .find(|update| update.target.0 == index)
            {
                Some(update) => lower(session, &update.value, before)?,
                None => before[index].clone(),
            };
            constraints.push(session.equal(next, &value)?);
        }
        alternatives.push(session.all(&constraints)?);
    }
    if spec.stutter {
        let frames = before
            .iter()
            .zip(after)
            .map(|(a, b)| session.equal(a, b))
            .collect::<Result<Vec<_>, _>>()?;
        alternatives.push(session.all(&frames)?);
    }
    session.any(&alternatives)
}

use super::super::{smt, solver};
use sequent_core::execution::{Budget, CancelToken, Check, Engine, RunError, Session};
use sequent_core::finite::{Item, Sort, Value, VarId};

pub(super) struct Z3Engine;
pub(super) struct Z3Session {
    solver: smt::AbideSolver,
    budget: Budget,
    started: std::time::Instant,
    cancel: CancelToken,
}
#[derive(Clone)]
pub(super) enum Term {
    Bool(smt::Bool),
    Enum(smt::Int),
}
impl Engine for Z3Engine {
    type Session = Z3Session;
    fn start<P>(
        &self,
        _item: &Item<P>,
        budget: Budget,
        cancel: &CancelToken,
    ) -> Result<Z3Session, RunError> {
        cancel.check()?;
        if solver::active_solver_family() != solver::SolverFamily::Z3 {
            return Err(RunError::Unsupported(
                "finite BMC currently requires Z3".into(),
            ));
        }
        Ok(Z3Session {
            solver: smt::AbideSolver::new(),
            budget,
            started: std::time::Instant::now(),
            cancel: cancel.clone(),
        })
    }
}
impl Session for Z3Session {
    type Term = Term;
    fn literal(&self, value: Value) -> Result<Term, RunError> {
        match value {
            Value::Bool(b) => Ok(Term::Bool(smt::bool_const(b))),
            Value::Enum { variant, .. } => {
                Ok(Term::Enum(smt::int_lit(i64::try_from(variant).map_err(
                    |_| RunError::Unsupported("enum domain exceeds engine integer range".into()),
                )?)))
            }
        }
    }
    fn variable(&self, id: VarId, step: usize, sort: Sort) -> Result<Term, RunError> {
        let name = format!("finite::{step}::{}", id.0);
        Ok(match sort {
            Sort::Bool => Term::Bool(smt::bool_named(&name)),
            Sort::Enum(_) => Term::Enum(smt::int_named(&name)),
        })
    }
    fn not(&self, value: &Term) -> Result<Term, RunError> {
        Ok(Term::Bool(smt::bool_not(boolean(value)?)))
    }
    fn all(&self, values: &[Term]) -> Result<Term, RunError> {
        Ok(Term::Bool(smt::bool_and(
            &values.iter().map(boolean).collect::<Result<Vec<_>, _>>()?,
        )))
    }
    fn any(&self, values: &[Term]) -> Result<Term, RunError> {
        Ok(Term::Bool(smt::bool_or(
            &values.iter().map(boolean).collect::<Result<Vec<_>, _>>()?,
        )))
    }
    fn equal(&self, left: &Term, right: &Term) -> Result<Term, RunError> {
        Ok(Term::Bool(match (left, right) {
            (Term::Bool(a), Term::Bool(b)) => smt::bool_eq(a, b),
            (Term::Enum(a), Term::Enum(b)) => smt::int_eq(a, b),
            _ => return Err(RunError::Engine("finite engine sort mismatch".into())),
        }))
    }
    fn assert(&mut self, value: &Term) -> Result<(), RunError> {
        self.solver.assert(boolean(value)?);
        self.solver
            .status()
            .map_err(|error| RunError::Engine(error.to_string()))
    }
    fn push(&mut self) -> Result<(), RunError> {
        self.solver.push();
        self.solver
            .status()
            .map_err(|error| RunError::Engine(error.to_string()))
    }
    fn pop(&mut self) -> Result<(), RunError> {
        self.solver.pop();
        self.solver
            .status()
            .map_err(|error| RunError::Engine(error.to_string()))
    }
    fn check(&mut self) -> Result<Check, RunError> {
        self.cancel.check()?;
        let wall = self
            .budget
            .wall_timeout
            .map(|limit| limit.saturating_sub(self.started.elapsed()));
        let limit = match (self.budget.check_timeout, wall) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (a, None) => a,
            (None, b) => b,
        };
        if limit.is_some_and(|d| d.is_zero()) {
            return Err(RunError::Timeout);
        }
        // abide-audit: allow-silent-fallback -- None explicitly means no solver timeout; zero is the solver API sentinel.
        let millis = limit.map_or(0, |d| {
            u64::try_from(d.as_millis()).unwrap_or(u64::MAX).max(1)
        });
        self.solver.set_timeout(millis);
        let result = match self.solver.check() {
            smt::SatResult::Sat => Check::Sat,
            smt::SatResult::Unsat => Check::Unsat,
            smt::SatResult::Error(error) => return Err(RunError::Engine(error.to_string())),
            smt::SatResult::Unknown(reason) => Check::Unknown(reason),
        };
        self.cancel.check()?;
        Ok(result)
    }
    fn read(&self, value: &Term, sort: Sort) -> Result<Value, RunError> {
        let model = self
            .solver
            .get_model()
            .ok_or_else(|| RunError::Engine("SAT model unavailable".into()))?;
        match (value, sort) {
            (Term::Bool(b), Sort::Bool) => model
                .eval(b, true)
                .and_then(|v| v.as_bool())
                .map(Value::Bool),
            (Term::Enum(i), Sort::Enum(domain)) => model
                .eval(i, true)
                .and_then(|v| v.as_i64())
                .and_then(|v| usize::try_from(v).ok())
                .map(|variant| Value::Enum { domain, variant }),
            _ => None,
        }
        .ok_or_else(|| RunError::InvalidWitness("missing or invalid finite model value".into()))
    }
}
fn boolean(term: &Term) -> Result<&smt::Bool, RunError> {
    if let Term::Bool(b) = term {
        Ok(b)
    } else {
        Err(RunError::Engine("expected Boolean engine term".into()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sequent_core::bmc::Bmc;
    use sequent_core::execution::Backend;
    use sequent_core::finite::*;
    use sequent_core::{Outcome, Status};
    // Independent two-state set exploration, without core expression evaluation.
    fn expected(init: u8, guard: u8, update: u8, property: u8, stutter: bool) -> (Status, usize) {
        let mut reached = init;
        for depth in 0..=2 {
            if reached & !property != 0 {
                return (Status::Counterexample, depth);
            }
            if depth < 2 && !stutter && reached & !guard != 0 {
                return (Status::Deadlock, depth);
            }
            let mut next = if stutter { reached } else { 0 };
            for state in 0..2 {
                if reached & guard & (1 << state) != 0 {
                    next |= 1 << ((update >> state) & 1);
                }
            }
            reached = next;
        }
        (Status::Checked, 2)
    }
    fn predicate(mask: u8) -> Expr {
        match mask {
            0 => Expr::Literal(Value::Bool(false)),
            1 => Expr::Not(Box::new(Expr::Var(VarId(0)))),
            2 => Expr::Var(VarId(0)),
            3 => Expr::Literal(Value::Bool(true)),
            _ => unreachable!(),
        }
    }
    #[test]
    fn z3_finite_matches_all_512_boolean_transition_models() {
        for init in 0..4 {
            for guard in 0..4 {
                for update in 0..4 {
                    for property in 0..4 {
                        for stutter in [false, true] {
                            let spec = Specification {
                                enums: vec![],
                                variables: vec![Variable {
                                    name: "x".into(),
                                    sort: Sort::Bool,
                                }],
                                init: predicate(init),
                                invariant: predicate(property),
                                stutter,
                                transitions: vec![Transition {
                                    name: "step".into(),
                                    guard: predicate(guard),
                                    updates: vec![Assignment {
                                        target: VarId(0),
                                        value: predicate(update),
                                    }],
                                }],
                            };
                            let result = Bmc(Z3Engine).solve(
                                &Item::new(spec, ()).unwrap(),
                                Budget {
                                    max_depth: 2,
                                    check_timeout: Some(std::time::Duration::from_secs(5)),
                                    wall_timeout: None,
                                },
                                &CancelToken::default(),
                            );
                            let case = (init, guard, update, property, stutter);
                            if init == 0 {
                                assert!(
                                    matches!(result, Err(RunError::InconsistentInitial)),
                                    "{case:?}"
                                );
                            } else {
                                let outcome: Outcome<_, _> = result.unwrap().into();
                                assert_eq!(
                                    (outcome.status(), outcome.depth().unwrap()),
                                    expected(init, guard, update, property, stutter),
                                    "{case:?}"
                                );
                            }
                        }
                    }
                }
            }
        }
    }
    #[test]
    fn z3_finite_session_retains_enum_domains_and_zero_depth_truth() {
        let spec = Specification {
            enums: vec![EnumDomain {
                name: "Status".into(),
                variants: vec!["A".into(), "B".into()],
            }],
            variables: vec![Variable {
                name: "status".into(),
                sort: Sort::Enum(EnumId(0)),
            }],
            init: Expr::And(vec![]),
            invariant: Expr::Eq(
                Box::new(Expr::Var(VarId(0))),
                Box::new(Expr::Literal(Value::Enum {
                    domain: EnumId(0),
                    variant: 0,
                })),
            ),
            transitions: vec![],
            stutter: true,
        };
        let budget = Budget {
            max_depth: 0,
            check_timeout: Some(std::time::Duration::from_secs(5)),
            wall_timeout: None,
        };
        let result: Outcome<_, _> = Bmc(Z3Engine)
            .solve(
                &Item::new(spec, ()).unwrap(),
                budget,
                &CancelToken::default(),
            )
            .unwrap()
            .into();
        assert_eq!(result.status(), Status::Counterexample);
        assert_eq!(
            result.evidence().unwrap().states,
            vec![vec![Value::Enum {
                domain: EnumId(0),
                variant: 1
            }]]
        );
    }
}

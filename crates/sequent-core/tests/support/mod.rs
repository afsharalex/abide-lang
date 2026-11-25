// An exhaustive tiny-domain solver, independent of the BMC encoding and trace
// evaluator. Used only as a deterministic substrate for execution contract tests.
use sequent_core::execution::{Budget, CancelToken, Check, Engine, RunError, Session};
use sequent_core::finite::{Item, Sort, Value, VarId};
use std::cell::{Cell, RefCell};
use std::rc::Rc;

#[derive(Clone)]
pub enum Term {
    Lit(Value),
    Var(usize),
    Not(Box<Term>),
    And(Vec<Term>),
    Or(Vec<Term>),
    Eq(Box<Term>, Box<Term>),
}
impl Term {
    fn eval(&self, values: &[Value]) -> Value {
        let boolean = |value| {
            if let Value::Bool(b) = value {
                b
            } else {
                panic!("nonboolean test term")
            }
        };
        Value::Bool(match self {
            Self::Lit(v) => return *v,
            Self::Var(i) => return values[*i],
            Self::Not(x) => !boolean(x.eval(values)),
            Self::And(xs) => xs.iter().all(|x| boolean(x.eval(values))),
            Self::Or(xs) => xs.iter().any(|x| boolean(x.eval(values))),
            Self::Eq(x, y) => x.eval(values) == y.eval(values),
        })
    }
}
#[derive(Default)]
pub struct TinyEngine {
    pub checks: Rc<Cell<usize>>,
    pub inject: Option<(usize, Result<Check, RunError>)>,
    pub cancel_on_check: bool,
    pub corrupt_model: bool,
}
pub struct TinySession {
    variables: RefCell<Vec<(VarId, usize, Sort)>>,
    domains: Vec<usize>,
    constraints: Vec<Term>,
    scopes: Vec<usize>,
    model: Option<Vec<Value>>,
    checks: Rc<Cell<usize>>,
    inject: Option<(usize, Result<Check, RunError>)>,
    cancel: CancelToken,
    cancel_on_check: bool,
    corrupt_model: bool,
}
impl Engine for TinyEngine {
    type Session = TinySession;
    fn start<P>(
        &self,
        item: &Item<P>,
        _: Budget,
        cancel: &CancelToken,
    ) -> Result<Self::Session, RunError> {
        Ok(TinySession {
            variables: RefCell::new(vec![]),
            domains: item
                .specification()
                .enums
                .iter()
                .map(|e| e.variants.len())
                .collect(),
            constraints: vec![],
            scopes: vec![],
            model: None,
            checks: self.checks.clone(),
            inject: self.inject.clone(),
            cancel: cancel.clone(),
            cancel_on_check: self.cancel_on_check,
            corrupt_model: self.corrupt_model,
        })
    }
}
impl Session for TinySession {
    type Term = Term;
    fn literal(&self, v: Value) -> Result<Term, RunError> {
        Ok(Term::Lit(v))
    }
    fn variable(&self, id: VarId, step: usize, sort: Sort) -> Result<Term, RunError> {
        let mut vars = self.variables.borrow_mut();
        let index = vars
            .iter()
            .position(|v| *v == (id, step, sort))
            .unwrap_or_else(|| {
                vars.push((id, step, sort));
                vars.len() - 1
            });
        Ok(Term::Var(index))
    }
    fn not(&self, x: &Term) -> Result<Term, RunError> {
        Ok(Term::Not(Box::new(x.clone())))
    }
    fn all(&self, xs: &[Term]) -> Result<Term, RunError> {
        Ok(Term::And(xs.to_vec()))
    }
    fn any(&self, xs: &[Term]) -> Result<Term, RunError> {
        Ok(Term::Or(xs.to_vec()))
    }
    fn equal(&self, x: &Term, y: &Term) -> Result<Term, RunError> {
        Ok(Term::Eq(Box::new(x.clone()), Box::new(y.clone())))
    }
    fn assert(&mut self, x: &Term) -> Result<(), RunError> {
        self.constraints.push(x.clone());
        Ok(())
    }
    fn push(&mut self) -> Result<(), RunError> {
        self.scopes.push(self.constraints.len());
        Ok(())
    }
    fn pop(&mut self) -> Result<(), RunError> {
        self.constraints.truncate(self.scopes.pop().unwrap());
        Ok(())
    }
    fn check(&mut self) -> Result<Check, RunError> {
        self.checks.set(self.checks.get() + 1);
        if self.cancel_on_check {
            self.cancel.cancel();
        }
        if let Some((at, result)) = &self.inject {
            if *at == self.checks.get() {
                return result.clone();
            }
        }
        let domains: Vec<Vec<Value>> = self
            .variables
            .borrow()
            .iter()
            .map(|(_, _, s)| match s {
                Sort::Bool => vec![Value::Bool(false), Value::Bool(true)],
                Sort::Enum(domain) => (0..self.domains[domain.0])
                    .map(|variant| Value::Enum {
                        domain: *domain,
                        variant,
                    })
                    .collect(),
            })
            .collect();

        self.model = search(&domains, &mut vec![], &self.constraints);
        Ok(if self.model.is_some() {
            Check::Sat
        } else {
            Check::Unsat
        })
    }
    fn read(&self, x: &Term, _: Sort) -> Result<Value, RunError> {
        if self.corrupt_model {
            return Ok(Value::Bool(false));
        }
        Ok(x.eval(self.model.as_ref().unwrap()))
    }
}

fn search(
    domains: &[Vec<Value>],
    values: &mut Vec<Value>,
    constraints: &[Term],
) -> Option<Vec<Value>> {
    if domains.is_empty() {
        return constraints
            .iter()
            .all(|c| c.eval(values) == Value::Bool(true))
            .then(|| values.clone());
    }
    for value in &domains[0] {
        values.push(*value);
        if let Some(model) = search(&domains[1..], values, constraints) {
            return Some(model);
        }
        values.pop();
    }
    None
}

//! Exact specialization of finite imperative computations, never a Hoare summary.
//!
//! Mutable locals become immutable expression bindings. A loop is expanded only
//! when every condition, including its final false test, is determined exactly.
//! Budgets bound compiler work, not the source domain: exhaustion returns no
//! replacement. Original function verification and call-domain checks remain
//! prerequisites at the call site.
use std::collections::{HashMap, HashSet};
use std::io::{self, Write};

use super::{defenv, property, walkers};
use crate::ir::types::{IRExpr, IRType, LetBinding, LitVal};

#[derive(Clone, Debug, PartialEq, Eq)]
enum Known {
    Int(i64),
    Bool(bool),
    SequenceLength(usize),
}

struct Budget {
    execution: bool,
    steps: usize,
    bytes: usize,
    next: usize,
    names: HashSet<String>,
}

// Counting serialization avoids allocating another copy just to enforce the
// generated-expression resource limit. This is not a semantic size bound.
struct Counter<'a>(&'a mut usize);
impl Write for Counter<'_> {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        *self.0 = self
            .0
            .checked_sub(bytes.len())
            .ok_or_else(|| io::Error::other("exact computation expansion budget"))?;
        Ok(bytes.len())
    }
    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

impl Budget {
    fn fresh(&mut self) -> String {
        loop {
            let name = format!("__abide_computation_{}", self.next);
            self.next += 1;
            if self.names.insert(name.clone()) {
                return name;
            }
        }
    }
    fn charge(&mut self, expr: &IRExpr) -> Option<()> {
        serde_json::to_writer(Counter(&mut self.bytes), expr).ok()
    }
}

#[derive(Clone, Default)]
struct Evaluation {
    locals: HashMap<String, IRExpr>,
    mutable: HashSet<String>,
    known: HashMap<String, Known>,
    bindings: Vec<LetBinding>,
}

pub(super) fn normalize(expr: &IRExpr) -> Option<IRExpr> {
    normalize_inner(expr, false)
}

/// Concrete replay uses no proof summaries: retain executable checks of call
/// domains, assertions, loop invariants and decreases on every visited prefix.
/// This produces an expression for evaluation, never a proof certificate.
pub(super) fn normalize_execution(expr: &IRExpr) -> Option<IRExpr> {
    normalize_inner(expr, true)
}

fn normalize_inner(expr: &IRExpr, execution: bool) -> Option<IRExpr> {
    if walkers::body_contains_assume(expr)
        || walkers::body_contains_sorry(expr)
        || walkers::body_contains_todo(expr)
        || (!execution && walkers::body_contains_assert(expr))
    {
        return None;
    }
    let mut names = defenv::free_vars(expr);
    collect_local_names(expr, &mut names);
    let mut budget = Budget {
        execution,
        steps: 4096,
        bytes: 1_000_000,
        next: 0,
        names,
    };
    budget.charge(expr)?;
    let mut evaluation = Evaluation::default();
    let value = evaluation.eval(expr, &mut budget)?;
    let result = wrap(evaluation.bindings, value);
    budget.charge(&result)?;
    Some(result)
}

fn collect_local_names(expr: &IRExpr, names: &mut HashSet<String>) {
    match expr {
        IRExpr::VarDecl {
            name, init, rest, ..
        } => {
            names.insert(name.clone());
            collect_local_names(init, names);
            collect_local_names(rest, names);
        }
        IRExpr::Let { bindings, body, .. } => {
            for binding in bindings {
                names.insert(binding.name.clone());
                collect_local_names(&binding.expr, names);
            }
            collect_local_names(body, names);
        }
        IRExpr::Block { exprs, .. } => {
            for expr in exprs {
                collect_local_names(expr, names);
            }
        }
        IRExpr::IfElse {
            cond,
            then_body,
            else_body,
            ..
        } => {
            collect_local_names(cond, names);
            collect_local_names(then_body, names);
            if let Some(other) = else_body {
                collect_local_names(other, names);
            }
        }
        IRExpr::While { cond, body, .. } => {
            collect_local_names(cond, names);
            collect_local_names(body, names);
        }
        _ => {}
    }
}

fn unit() -> IRExpr {
    IRExpr::Tuple {
        elements: vec![],
        ty: IRType::Tuple { elements: vec![] },
        span: None,
    }
}
fn is_unit(expr: &IRExpr) -> bool {
    matches!(expr, IRExpr::Tuple { elements, ty: IRType::Tuple { elements: types }, .. }
        if elements.is_empty() && types.is_empty())
}
fn value_type(expr: &IRExpr) -> Option<IRType> {
    match expr {
        IRExpr::IfElse { then_body, .. } => value_type(then_body),
        IRExpr::Card { .. } => Some(IRType::Int),
        IRExpr::Assert { .. } => Some(IRType::Tuple { elements: vec![] }),
        IRExpr::Forall { .. } | IRExpr::Exists { .. } => Some(IRType::Bool),
        _ => property::expr_type(expr).cloned(),
    }
}
fn wrap(bindings: Vec<LetBinding>, value: IRExpr) -> IRExpr {
    if bindings.is_empty() {
        value
    } else {
        IRExpr::Let {
            bindings,
            body: Box::new(value),
            span: None,
        }
    }
}
fn conditional(cond: IRExpr, left: IRExpr, right: IRExpr) -> IRExpr {
    IRExpr::IfElse {
        cond: Box::new(cond),
        then_body: Box::new(left),
        else_body: Some(Box::new(right)),
        span: None,
    }
}

fn assertion(expr: IRExpr) -> IRExpr {
    IRExpr::Assert {
        local_domain: None,
        expr: Box::new(expr),
        span: None,
    }
}
fn boolean(value: bool) -> IRExpr {
    IRExpr::Lit {
        ty: IRType::Bool,
        value: LitVal::Bool { value },
        span: None,
    }
}
fn comparison(op: &str, left: IRExpr, right: IRExpr) -> IRExpr {
    IRExpr::BinOp {
        ty: IRType::Bool,
        op: op.into(),
        left: Box::new(left),
        right: Box::new(right),
        span: None,
    }
}
fn decrease_condition(before: &[IRExpr], after: &[IRExpr]) -> IRExpr {
    let mut equal_prefix = boolean(true);
    let mut cases = boolean(false);
    for (old, new) in before.iter().zip(after) {
        let zero = IRExpr::Lit {
            ty: IRType::Int,
            value: LitVal::Int { value: 0 },
            span: None,
        };
        let smaller = comparison(
            "OpAnd",
            comparison("OpGe", old.clone(), zero),
            comparison("OpLt", new.clone(), old.clone()),
        );
        cases = comparison(
            "OpOr",
            cases,
            comparison("OpAnd", equal_prefix.clone(), smaller),
        );
        equal_prefix = comparison(
            "OpAnd",
            equal_prefix,
            comparison("OpEq", old.clone(), new.clone()),
        );
    }
    cases
}

impl Evaluation {
    fn bind(&mut self, value: IRExpr, budget: &mut Budget) -> Option<IRExpr> {
        if is_unit(&value) {
            return Some(value);
        }
        let ty = value_type(&value)?;
        budget.charge(&value)?;
        let name = budget.fresh();
        if let Some(known) = self.constant(&value) {
            self.known.insert(name.clone(), known);
        }
        self.bindings.push(LetBinding {
            name: name.clone(),
            ty: ty.clone(),
            expr: value,
        });
        Some(IRExpr::Var {
            name,
            ty,
            span: None,
        })
    }

    fn pure(&self, expr: &IRExpr) -> Option<IRExpr> {
        if walkers::contains_imperative(expr) {
            return None;
        }
        let mut value = expr.clone();
        // Generated names cannot coincide with any source local or free name,
        // so these substitutions cannot rewrite each other's replacements.
        for (name, replacement) in &self.locals {
            value = defenv::substitute_var(value, name, replacement);
        }
        Some(value)
    }

    fn eval(&mut self, expr: &IRExpr, budget: &mut Budget) -> Option<IRExpr> {
        budget.steps = budget.steps.checked_sub(1)?;
        match expr {
            IRExpr::Assert {
                expr,
                local_domain,
                span,
            } if budget.execution => Some(IRExpr::Assert {
                local_domain: local_domain.clone(),
                expr: Box::new(self.eval(expr, budget)?),
                span: *span,
            }),
            IRExpr::VarDecl {
                name, init, rest, ..
            } => {
                let value = self.eval(init, budget)?;
                let value = self.bind(value, budget)?;
                let old = self.locals.insert(name.clone(), value);
                let was_mutable = self.mutable.insert(name.clone());
                let result = self.eval(rest, budget)?;
                self.restore(name, old, !was_mutable);
                Some(result)
            }
            IRExpr::Let { bindings, body, .. } => {
                let mut saved = Vec::new();
                for binding in bindings {
                    let value = self.eval(&binding.expr, budget)?;
                    let value = self.bind(value, budget)?;
                    saved.push((
                        binding.name.clone(),
                        self.locals.insert(binding.name.clone(), value),
                        self.mutable.remove(&binding.name),
                    ));
                }
                let value = self.eval(body, budget)?;
                for (name, old, mutable) in saved.into_iter().rev() {
                    self.restore(&name, old, mutable);
                }
                Some(value)
            }
            IRExpr::BinOp {
                op, left, right, ..
            } if op == "OpAssign" => {
                let IRExpr::Var { name, .. } = left.as_ref() else {
                    return None;
                };
                if !self.mutable.contains(name) {
                    return None;
                }
                let value = self.eval(right, budget)?;
                let value = self.bind(value, budget)?;
                self.locals.insert(name.clone(), value);
                Some(unit())
            }
            IRExpr::Block { exprs, .. } => {
                let mut value = unit();
                for (index, expr) in exprs.iter().enumerate() {
                    value = self.eval(expr, budget)?;
                    if index + 1 < exprs.len() {
                        value = self.bind(value, budget)?;
                    }
                }
                Some(value)
            }
            IRExpr::While {
                cond,
                body,
                decreases,
                invariants,
                ..
            } => {
                if !decreases
                    .as_ref()
                    .is_some_and(|d| !d.star && !d.measures.is_empty())
                {
                    return None;
                }
                loop {
                    if budget.execution {
                        for invariant in invariants {
                            let check = self.eval(invariant, budget)?;
                            self.bind(assertion(check), budget)?;
                        }
                    }
                    let condition = self.eval(cond, budget)?;
                    let condition = self.bind(condition, budget)?;
                    match self.constant(&condition)? {
                        Known::Bool(false) => return Some(unit()),
                        Known::Bool(true) => {
                            let mut before = Vec::new();
                            if budget.execution {
                                for measure in &decreases.as_ref()?.measures {
                                    let value = self.eval(measure, budget)?;
                                    before.push(self.bind(value, budget)?);
                                }
                            }
                            let value = self.eval(body, budget)?;
                            self.bind(value, budget)?;
                            if budget.execution {
                                let mut after = Vec::new();
                                for measure in &decreases.as_ref()?.measures {
                                    let value = self.eval(measure, budget)?;
                                    after.push(self.bind(value, budget)?);
                                }
                                self.bind(assertion(decrease_condition(&before, &after)), budget)?;
                            }
                        }
                        _ => return None,
                    }
                }
            }
            IRExpr::IfElse {
                cond,
                then_body,
                else_body,
                ..
            } => {
                let condition = self.eval(cond, budget)?;
                let condition = self.bind(condition, budget)?;
                if let Some(Known::Bool(value)) = self.constant(&condition) {
                    return if value {
                        self.eval(then_body, budget)
                    } else {
                        else_body
                            .as_ref()
                            .map_or(Some(unit()), |other| self.eval(other, budget))
                    };
                }
                let mut left = self.clone();
                left.bindings.clear();
                let mut right = self.clone();
                right.bindings.clear();
                let left_value = left.eval(then_body, budget)?;
                let right_value = if let Some(other) = else_body {
                    right.eval(other, budget)?
                } else {
                    unit()
                };
                // Preserve branch computation even if every assigned variable
                // is later overwritten. It may contain a call-domain fault.
                let truth = IRExpr::Lit {
                    ty: IRType::Bool,
                    value: LitVal::Bool { value: true },
                    span: None,
                };
                self.bind(
                    conditional(
                        condition.clone(),
                        wrap(left.bindings.clone(), truth.clone()),
                        wrap(right.bindings.clone(), truth),
                    ),
                    budget,
                )?;
                let mut names: Vec<_> = self.mutable.iter().cloned().collect();
                names.sort();
                for name in names {
                    let a = left.locals.get(&name)?;
                    let b = right.locals.get(&name)?;
                    if a == b {
                        continue;
                    }
                    let value = conditional(
                        condition.clone(),
                        wrap(left.bindings.clone(), a.clone()),
                        wrap(right.bindings.clone(), b.clone()),
                    );
                    let value = self.bind(value, budget)?;
                    self.locals.insert(name, value);
                }
                if is_unit(&left_value) && is_unit(&right_value) {
                    return Some(unit());
                }
                if is_unit(&left_value) || is_unit(&right_value) {
                    return None;
                }
                Some(conditional(
                    condition,
                    wrap(left.bindings, left_value),
                    wrap(right.bindings, right_value),
                ))
            }
            _ => self.pure(expr),
        }
    }

    fn restore(&mut self, name: &str, old: Option<IRExpr>, mutable: bool) {
        if let Some(value) = old {
            self.locals.insert(name.to_owned(), value);
        } else {
            self.locals.remove(name);
        }
        if mutable {
            self.mutable.insert(name.to_owned());
        } else {
            self.mutable.remove(name);
        }
    }

    fn constant(&self, expr: &IRExpr) -> Option<Known> {
        match expr {
            IRExpr::Lit {
                value: LitVal::Int { value },
                ..
            } => Some(Known::Int(*value)),
            IRExpr::Lit {
                value: LitVal::Bool { value },
                ..
            } => Some(Known::Bool(*value)),
            IRExpr::Var { name, .. } => self.known.get(name).cloned(),
            IRExpr::SeqLit { elements, .. } => Some(Known::SequenceLength(elements.len())),
            IRExpr::Card { expr, .. } => match self.constant(expr)? {
                Known::SequenceLength(len) => Some(Known::Int(i64::try_from(len).ok()?)),
                _ => None,
            },
            IRExpr::UnOp { op, operand, .. } => match (op.as_str(), self.constant(operand)?) {
                ("OpNeg", Known::Int(n)) => n.checked_neg().map(Known::Int),
                ("OpNot", Known::Bool(b)) => Some(Known::Bool(!b)),
                _ => None,
            },
            IRExpr::BinOp {
                op, left, right, ..
            } => {
                let a = self.constant(left)?;
                let b = self.constant(right)?;
                match (a, b) {
                    (Known::Int(a), Known::Int(b)) => match op.as_str() {
                        "OpAdd" => a.checked_add(b).map(Known::Int),
                        "OpSub" => a.checked_sub(b).map(Known::Int),
                        "OpMul" => a.checked_mul(b).map(Known::Int),
                        "OpLt" => Some(Known::Bool(a < b)),
                        "OpLe" => Some(Known::Bool(a <= b)),
                        "OpGt" => Some(Known::Bool(a > b)),
                        "OpGe" => Some(Known::Bool(a >= b)),
                        "OpEq" => Some(Known::Bool(a == b)),
                        "OpNe" => Some(Known::Bool(a != b)),
                        _ => None,
                    },
                    (Known::Bool(a), Known::Bool(b)) => match op.as_str() {
                        "OpAnd" => Some(Known::Bool(a && b)),
                        "OpOr" => Some(Known::Bool(a || b)),
                        "OpImplies" => Some(Known::Bool(!a || b)),
                        "OpEq" | "OpIff" => Some(Known::Bool(a == b)),
                        "OpNe" => Some(Known::Bool(a != b)),
                        _ => None,
                    },
                    _ => None,
                }
            }
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::verify::{defenv::DefEnv, walkers};

    fn body(source: &str) -> IRExpr {
        let ir = crate::verify::tests::lower_source_file("computation_controls.ab", source);
        DefEnv::from_ir(&ir).get("compute").unwrap().body.clone()
    }

    #[test]
    fn unknown_or_nonterminating_loops_never_publish_a_partial_value() {
        for source in [
            "fn compute(n: int): int { var i = 0; while i < n invariant i >= 0 decreases n - i { i = i + 1; } i }",
            "fn compute(): int { var i = 0; while true invariant true decreases 0 { i = i + 1; } i }",
            "fn compute(): int { var i = 0; while i < 2 invariant true { i = i + 1; } i }",
            "fn compute(): int { assume false; var i = 7; i }",
        ] {
            assert!(normalize(&body(source)).is_none(), "{source}");
        }
    }

    #[test]
    fn branch_mutation_and_shadowing_retain_exact_values() {
        use crate::verify::{context::VerifyContext, encode, smt, solver};
        let source = r"
            fn compute(flag: bool): int {
                var value = 1;
                var i = 0;
                while i < 3 invariant i >= 0 and i <= 3 decreases 3 - i {
                    if flag { value = value + i; } else { value = value + 2; }
                    i = i + 1;
                }
                if flag { var value = 99; value = value + 1; }
                value
            }
        ";
        let exact = normalize(&body(source)).unwrap();
        for family in [solver::SolverFamily::Z3, solver::SolverFamily::Cvc5] {
            solver::set_active_solver_family(family).unwrap();
            let context = VerifyContext::from_ir(&crate::verify::tests::lower_source_file(
                "branch.ab",
                source,
            ));
            for (flag, expected) in [(true, 4), (false, 7)] {
                let env = HashMap::from([("flag".to_owned(), smt::bool_val(flag))]);
                let actual =
                    encode::encode_pure_expr(&exact, &env, &context, &DefEnv::empty()).unwrap();
                let solver = smt::AbideSolver::new();
                solver.assert(smt::bool_not(
                    &smt::smt_eq(&actual, &smt::int_val(expected)).unwrap(),
                ));
                assert_eq!(solver.check(), solver::SatResult::Unsat);
            }
        }
        solver::set_active_solver_family(solver::SolverFamily::Z3).unwrap();
    }

    #[test]
    fn discarded_computations_are_not_erased_by_exact_specialization() {
        let exact = normalize(&body("fn compute(n: int): int { var unused = 1 / n; 7 }")).unwrap();
        assert!(defenv::free_vars(&exact).contains("n"), "{exact:?}");
        assert!(matches!(exact, IRExpr::Let { ref bindings, .. } if !bindings.is_empty()));
    }

    #[test]
    fn exact_specialization_executes_the_actual_finite_loop() {
        let ir = crate::verify::tests::lower_source_file(
            "finite_computation",
            r"
            fn scan(): int {
                var total = 0;
                var i = 0;
                while i < 3 invariant i >= 0 and i <= 3 decreases 3 - i {
                    total = total + i;
                    i = i + 1;
                }
                total
            }
        ",
        );
        let defs = DefEnv::from_ir(&ir);
        let body = &defs.get("scan").unwrap().body;
        assert!(walkers::contains_imperative(body));
        let exact = normalize(body).expect("finite actual computation must specialize exactly");
        assert!(!walkers::contains_imperative(&exact), "{exact:?}");
        for family in [
            crate::verify::solver::SolverFamily::Z3,
            crate::verify::solver::SolverFamily::Cvc5,
        ] {
            crate::verify::solver::set_active_solver_family(family).unwrap();
            let context = crate::verify::context::VerifyContext::from_ir(&ir);
            let value =
                crate::verify::encode::encode_pure_expr(&exact, &HashMap::new(), &context, &defs)
                    .unwrap();
            let solver = crate::verify::smt::AbideSolver::new();
            let equal =
                crate::verify::smt::smt_eq(&value, &crate::verify::smt::int_val(3)).unwrap();
            solver.assert(crate::verify::smt::bool_not(&equal));
            assert_eq!(solver.check(), crate::verify::solver::SatResult::Unsat);
        }
        crate::verify::solver::set_active_solver_family(crate::verify::solver::SolverFamily::Z3)
            .unwrap();
    }
}

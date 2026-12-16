//! Give operational locals lexical identities before name resolution. The
//! executor may retain private values across nested effects; source shadowing
//! must therefore never overwrite the storage of an outer declaration.
use crate::elab::error::{ElabError, ErrorKind};
use std::collections::{HashMap, HashSet};

use crate::elab::types::{EEventAction, EExpr, EMatchScrutinee, EPattern, ESystemAction, Ty};

type Names = HashMap<String, String>;

fn expression(expr: &mut EExpr, names: &Names) {
    if let EExpr::Assign(_, lhs, rhs, _) = expr {
        if let EExpr::Prime(_, target, _) = lhs.as_mut() {
            // A bare primed target denotes a shared field even when a local
            // shadows its spelling. Qualified targets still bind their receiver.
            if !matches!(target.as_ref(), EExpr::Var(..)) {
                expression(target, names);
            }
            expression(rhs, names);
            return;
        }
    }
    for (from, to) in names {
        super::rename_var_in_expr(expr, from, to);
    }
}

fn name(value: &mut String, names: &Names) {
    if let Some(resolved) = names.get(value) {
        value.clone_from(resolved);
    }
}

struct Scope {
    process: bool,
    next: usize,
    mutable: HashSet<String>,
    errors: Vec<ElabError>,
}

impl Scope {
    fn pure_value(&mut self, expr: &EExpr) {
        let mut impure = None;
        crate::elab::resolve::validate::walk_expr(expr, &mut |value| {
            if matches!(
                value,
                EExpr::Assign(..)
                    | EExpr::Prime(..)
                    | EExpr::While(..)
                    | EExpr::Assert(..)
                    | EExpr::Assume(..)
            ) {
                impure = value.span().or(expr.span());
            }
        });
        if let Some(span) = impure {
            self.errors.push(ElabError::with_span(ErrorKind::InvalidScope,
                "operational value expressions cannot hide mutations, loops or proof statements; use a checked pure helper for imperative computation",
                String::new(), span));
        }
    }

    fn value(&mut self, expr: &mut EExpr, names: &Names) {
        expression(expr, names);
        self.pure_value(expr);
    }

    fn annotation(&mut self, ty: &mut Ty, names: &Names) {
        if let Ty::Refinement(base, predicate) = ty {
            self.annotation(base, names);
            self.value(predicate, names);
        }
    }

    fn bind(&mut self, spelling: &mut String, names: &mut Names) {
        let fresh = format!("$operation_local_{}", self.next);
        self.next += 1;
        names.insert(spelling.clone(), fresh.clone());
        *spelling = fresh;
    }

    fn pattern_scope(pattern: &EPattern, names: &mut Names) {
        match pattern {
            EPattern::Var(name) => {
                names.remove(name);
            }
            EPattern::Ctor(_, fields) => {
                for (_, pattern) in fields {
                    Self::pattern_scope(pattern, names);
                }
            }
            EPattern::Or(left, right) => {
                Self::pattern_scope(left, names);
                Self::pattern_scope(right, names);
            }
            EPattern::Wild => {}
        }
    }

    fn process_statement(&mut self, expr: &mut EExpr, names: &mut Names) {
        match expr {
            EExpr::Block(items, _) => {
                let mut nested = names.clone();
                for item in items {
                    self.process_statement(item, &mut nested);
                }
            }
            EExpr::VarDecl(local, ty, init, rest, _) => {
                self.value(init, names);
                self.bind(local, names);
                self.mutable.insert(local.clone());
                if let Some(ty) = ty {
                    self.annotation(ty, names);
                }
                self.process_statement(rest, &mut names.clone());
            }
            EExpr::Let(bindings, body, _) => {
                for (local, ty, init) in bindings {
                    self.value(init, names);
                    self.bind(local, names);
                    if let Some(ty) = ty {
                        self.annotation(ty, names);
                    }
                }
                self.process_statement(body, &mut names.clone());
            }
            EExpr::While(cond, contracts, body, _) => {
                self.value(cond, names);
                for contract in contracts {
                    use crate::elab::types::EContract;
                    match contract {
                        EContract::Requires(e)
                        | EContract::Ensures(e)
                        | EContract::Invariant(e) => self.value(e, names),
                        EContract::Decreases { measures, .. } => {
                            for e in measures {
                                self.value(e, names);
                            }
                        }
                    }
                }
                self.process_statement(body, &mut names.clone());
            }
            EExpr::IfElse(cond, yes, no, _) => {
                self.value(cond, names);
                self.process_statement(yes, &mut names.clone());
                if let Some(no) = no {
                    self.process_statement(no, &mut names.clone());
                }
            }
            EExpr::Assert(_, inner, _, _) => self.value(inner, names),
            _ => {
                // Reuse the immutable-binding and pure-value checks for a
                // simple statement; only enclosing control creates boundaries.
                let mut action = [EEventAction::Expr(expr.clone())];
                self.process = false;
                self.actions(&mut action, names);
                self.process = true;
                if let [EEventAction::Expr(checked)] = action {
                    *expr = checked;
                }
            }
        }
    }

    fn actions(&mut self, actions: &mut [EEventAction], names: &mut Names) {
        for action in actions {
            if self.process {
                if let EEventAction::Expr(expr) = action {
                    self.process_statement(expr, names);
                    continue;
                }
            }
            match action {
                EEventAction::Expr(EExpr::VarDecl(local, ty, init, _, _)) => {
                    self.value(init, names);
                    self.bind(local, names);
                    self.mutable.insert(local.clone());
                    if let Some(ty) = ty {
                        self.annotation(ty, names);
                    }
                }
                EEventAction::Expr(EExpr::Let(bindings, body, _)) if matches!(body.as_ref(), EExpr::TupleLit(_, values, _) if values.is_empty()) => {
                    for (local, ty, init) in bindings {
                        self.value(init, names);
                        self.bind(local, names);
                        if let Some(ty) = ty {
                            self.annotation(ty, names);
                        }
                    }
                }
                EEventAction::Expr(expr) => {
                    expression(expr, names);
                    if let EExpr::Assign(_, target, value, span) = expr {
                        self.pure_value(value);
                        if let EExpr::Var(_, local, _) = target.as_ref() {
                            if !self.mutable.contains(local) {
                                self.errors.push(ElabError::with_span(ErrorKind::InvalidPrime,
                                    "assignment requires a mutable local; immutable bindings and shared fields cannot be assigned", String::new(), span.unwrap_or(crate::span::Span { start: 0, end: 0 })));
                            }
                        }
                    } else {
                        self.pure_value(expr);
                    }
                }
                EEventAction::Choose(var, _, filter, body) => {
                    let mut nested = names.clone();
                    self.bind(var, &mut nested);
                    self.value(filter, &nested);
                    self.actions(body, &mut nested);
                }
                EEventAction::ForAll(var, _, body) => {
                    let mut nested = names.clone();
                    self.bind(var, &mut nested);
                    self.actions(body, &mut nested);
                }
                EEventAction::Create(_, store, fields) => {
                    if let Some(store) = store {
                        name(store, names);
                    }
                    for (_, value) in fields {
                        self.value(value, names);
                    }
                }
                EEventAction::LetCrossCall(local, system, _, args, separator) => {
                    if *separator == crate::ast::PathSeparator::Member {
                        name(system, names);
                    }
                    for arg in args {
                        self.value(arg, names);
                    }
                    self.bind(local, names);
                }
                EEventAction::CrossCall(system, _, args) => {
                    name(system, names);
                    for arg in args {
                        self.value(arg, names);
                    }
                }
                EEventAction::Apply(receiver, _, refs, args) => {
                    expression(receiver, names);
                    for arg in refs.iter_mut().chain(args) {
                        self.value(arg, names);
                    }
                }
                EEventAction::Match(scrutinee, arms) => {
                    match scrutinee {
                        EMatchScrutinee::Var(var) => name(var, names),
                        EMatchScrutinee::CrossCall(system, _, args) => {
                            name(system, names);
                            for arg in args {
                                self.value(arg, names);
                            }
                        }
                    }
                    for arm in arms {
                        let mut nested = names.clone();
                        Self::pattern_scope(&arm.pattern, &mut nested);
                        if let Some(guard) = &mut arm.guard {
                            self.value(guard, &nested);
                        }
                        self.actions(&mut arm.body, &mut nested);
                    }
                }
            }
        }
    }
}

pub(super) fn has_local(body: &[EEventAction]) -> bool {
    body.iter().any(|action| match action {
        EEventAction::Expr(EExpr::VarDecl(..) | EExpr::Let(..)) => true,
        EEventAction::Choose(_, _, _, body) | EEventAction::ForAll(_, _, body) => has_local(body),
        EEventAction::Match(_, arms) => arms.iter().any(|arm| has_local(&arm.body)),
        _ => false,
    })
}

pub(super) fn resolve(action: &mut ESystemAction) -> Vec<ElabError> {
    if !has_local(&action.body)
        && action.body_kind != abide_core::operation::OperationBodyKind::Process
    {
        return Vec::new();
    }
    let mut names = Names::new();
    let mut scope = Scope {
        process: action.body_kind == abide_core::operation::OperationBodyKind::Process,
        next: 0,
        mutable: HashSet::new(),
        errors: Vec::new(),
    };
    scope.actions(&mut action.body, &mut names);
    if let Some(result) = &mut action.return_expr {
        scope.value(result, &names);
    }
    scope.errors
}

/// Entity process statements use the same lexical storage identities as system
/// processes; field reads remain live unless captured by an explicit binding.
pub(super) fn resolve_entity(action: &mut crate::elab::types::EAction) -> Vec<ElabError> {
    for expr in &mut action.body {
        if let EExpr::VarDecl(_, _, _, rest, span) = expr {
            **rest = EExpr::TupleLit(Ty::Tuple(vec![]), vec![], *span);
        }
    }
    let mut wrapped = ESystemAction {
        body_kind: action.body_kind,
        preconditions: action.preconditions.clone(),
        name: action.name.clone(),
        params: action.params.clone(),
        ensures: action.ensures.clone(),
        guards: action.guards.clone(),
        body: action
            .body
            .iter()
            .cloned()
            .map(EEventAction::Expr)
            .collect(),
        return_expr: None,
        span: action.span,
    };
    let errors = resolve(&mut wrapped);
    action.body = wrapped
        .body
        .into_iter()
        .map(|action| match action {
            EEventAction::Expr(expr) => expr,
            _ => unreachable!("entity statement normalization does not manufacture event actions"),
        })
        .collect();
    errors
}

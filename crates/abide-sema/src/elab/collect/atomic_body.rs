//! Compile deterministic direct atomic computation through the checked pure-body
//! machinery. Every update group first captures all RHS values, then changes the
//! private field locals. Calls from the original action read one entry snapshot;
//! only the final field values are published. No postcondition substitutes for
//! the executable body.
use std::collections::{BTreeSet, HashSet};

use super::expr::collect_expr;
use crate::ast::{self, Expr, ExprKind};
use crate::elab::env::{DeclKind, Env};
use crate::elab::types::{EAction, EContract, EExpr, EField, EFn, Ty};
use crate::span::Span;

fn var(name: &str, span: Span) -> Expr {
    Expr {
        kind: ExprKind::Var(name.into()),
        span,
    }
}
fn block(items: Vec<Expr>, span: Span) -> Expr {
    Expr {
        kind: ExprKind::Block(items),
        span,
    }
}
fn local(name: &str, init: Expr, span: Span) -> Expr {
    Expr {
        kind: ExprKind::VarDecl {
            name: name.into(),
            ty: None,
            init: Box::new(init),
        },
        span,
    }
}
fn update(expr: &Expr) -> Option<(&str, &Expr)> {
    let ExprKind::Assign(lhs, rhs) = &expr.kind else {
        return None;
    };
    let ExprKind::Prime(inner) = &lhs.kind else {
        return None;
    };
    let ExprKind::Var(name) = &inner.kind else {
        return None;
    };
    Some((name, rhs))
}

struct Compiler<'a> {
    fields: &'a [EField],
    changed: BTreeSet<String>,
    immutable: HashSet<String>,
    next: usize,
}
impl Compiler<'_> {
    fn pure(&self, expr: &Expr) -> Result<(), &'static str> {
        let collected = collect_expr(expr);
        let mut error = None;
        crate::elab::resolve::validate::walk_expr(&collected, &mut |expr| match expr {
            EExpr::Prime(..) => {
                error = Some("primed expressions are only supported as atomic update targets")
            }
            EExpr::Assign(_, lhs, _, _) => {
                let mut target = lhs.as_ref();
                while let EExpr::Field(_, parent, _, _) = target {
                    target = parent;
                }
                if matches!(target, EExpr::Var(_, name, _) if self.fields.iter().any(|f| f.name == *name))
                {
                    error = Some("shared fields require a primed atomic update");
                }
                if matches!(target, EExpr::Var(_, name, _) if self.immutable.contains(name)) {
                    error = Some("cannot assign to an immutable atomic local");
                }
            }
            EExpr::VarDecl(name, ..) if self.fields.iter().any(|f| f.name == *name) => {
                error = Some("local shadowing of atomic fields is not yet supported");
            }
            EExpr::Let(bindings, ..)
                if bindings
                    .iter()
                    .any(|(name, _, _)| self.fields.iter().any(|f| f.name == *name)) =>
            {
                error = Some("local shadowing of atomic fields is not yet supported");
            }
            EExpr::Choose(..) => {
                error =
                    Some("nondeterministic choices in computed atomic bodies are not yet supported")
            }
            _ => {}
        });
        error.map_or(Ok(()), Err)
    }
    fn body(&mut self, source: &[Expr]) -> Result<Vec<Expr>, &'static str> {
        let mut out = Vec::new();
        let mut at = 0;
        while at < source.len() {
            if update(&source[at]).is_none() {
                out.push(self.statement(&source[at])?);
                at += 1;
                continue;
            }
            let mut writes = Vec::new();
            let mut targets = HashSet::new();
            while at < source.len() {
                let Some((field, rhs)) = update(&source[at]) else {
                    break;
                };
                let Some(decl) = self.fields.iter().find(|f| f.name == field) else {
                    return Err("atomic update target is not an entity field");
                };
                if decl.is_identity {
                    return Err("intrinsic identity is immutable");
                }
                if !targets.insert(field.to_owned()) {
                    return Err("repeated writes in a computed atomic group are not yet supported");
                }
                self.pure(rhs)?;
                let span = source[at].span;
                // '$' cannot occur in a source declaration name. These locals
                // cannot capture user variables or be mutated by source code.
                let name = format!("$atomic_snapshot_{}", self.next);
                self.next += 1;
                out.push(local(&name, rhs.clone(), span));
                writes.push(Expr {
                    kind: ExprKind::Assign(Box::new(var(field, span)), Box::new(var(&name, span))),
                    span,
                });
                self.changed.insert(field.to_owned());
                at += 1;
            }
            out.extend(writes);
        }
        Ok(out)
    }
    fn statement(&mut self, source: &Expr) -> Result<Expr, &'static str> {
        let mut result = source.clone();
        match &mut result.kind {
            ExprKind::Block(items) => {
                let outer = self.immutable.clone();
                *items = self.body(items)?;
                self.immutable = outer;
            }
            ExprKind::IfElse {
                cond,
                then_body,
                else_body,
            } => {
                self.pure(cond)?;
                **then_body = self.statement(then_body)?;
                if let Some(other) = else_body {
                    **other = self.statement(other)?;
                }
            }
            ExprKind::While {
                cond,
                contracts,
                body,
            } => {
                self.pure(cond)?;
                for contract in contracts {
                    match contract {
                        ast::Contract::Invariant { expr, .. } => self.pure(expr)?,
                        ast::Contract::Decreases { measures, star, .. } => {
                            if *star {
                                return Err("atomic loops must have a checked termination measure");
                            }
                            for m in measures {
                                self.pure(m)?;
                            }
                        }
                        _ => return Err("unsupported atomic loop annotation"),
                    }
                }
                **body = self.statement(body)?;
            }
            // Statement lets use a unit placeholder, unlike let-in expressions.
            // Check writes against the source binding here. The private helper
            // uses the existing scoped local representation so the initializer
            // executes once and retains its type and domain obligations.
            ExprKind::Let(bindings, unit) if matches!(&unit.kind, ExprKind::TupleLit(items) if items.is_empty()) =>
            {
                let [binding] = bindings.as_slice() else {
                    return Err("expected one atomic local binding");
                };
                self.pure(source)?;
                self.immutable.insert(binding.name.clone());
                result.kind = ExprKind::VarDecl {
                    name: binding.name.clone(),
                    ty: binding.ty.clone(),
                    init: Box::new(binding.value.clone()),
                };
            }
            ExprKind::VarDecl { name, init, .. } => {
                if self.fields.iter().any(|f| f.name == *name) {
                    return Err("local shadowing of atomic fields is not yet supported");
                }
                self.pure(init)?;
                self.immutable.remove(name);
            }
            ExprKind::Assign(lhs, rhs) => {
                if let ExprKind::Var(name) = &lhs.kind {
                    if self.immutable.contains(name) {
                        return Err("cannot assign to an immutable atomic local");
                    }
                    if self.fields.iter().any(|f| f.name == *name) {
                        return Err("shared fields require a primed atomic update");
                    }
                    self.pure(rhs)?;
                } else if update(source).is_some() {
                    return Ok(block(self.body(std::slice::from_ref(source))?, source.span));
                } else {
                    return Err("unsupported atomic assignment target");
                }
            }
            ExprKind::Call(..) | ExprKind::AssertExpr(_) => self.pure(source)?,
            // The parser inserts unit after a terminated block. Bare Boolean
            // relations are not executable statements: never erase a relation
            // or reinterpret it as an assertion while compiling a body.
            ExprKind::TupleLit(items) if items.is_empty() => {}
            _ => return Err("unsupported atomic statement; bare relations cannot be discarded"),
        }
        Ok(result)
    }
}

/// Returns false for the existing relational fragment, which retains exactly
/// its existing update representation. A new direct body is converted only as
/// a whole: a failure never yields a partial action or loses a statement.
pub(super) fn compile(
    env: &mut Env,
    entity: &ast::EntityDecl,
    source: &ast::EntityAction,
    fields: &[EField],
    action: &mut EAction,
) -> Result<bool, &'static str> {
    if source.body.iter().all(|expr| update(expr).is_some()) {
        return Ok(false);
    }
    if source.body_kind != abide_core::operation::OperationBodyKind::Atomic {
        return Ok(false);
    }
    if !source.ref_params.is_empty() || !source.contracts.is_empty() {
        return Err("computed entity bodies with operation contracts or reference parameters are not yet supported");
    }
    if entity
        .items
        .iter()
        .any(|item| matches!(item, ast::EntityItem::Fsm(_)))
    {
        // Retain the established nested-effect rejection and its source
        // diagnostic until per-group FSM checking is represented explicitly.
        return Ok(false);
    }
    compile_body(
        env,
        Body {
            owner: &entity.name,
            role: "entity",
            clause: source.span.start,
            items: &source.body,
            span: source.span,
        },
        fields,
        action,
    )
}

struct Body<'a> {
    owner: &'a str,
    role: &'a str,
    clause: usize,
    items: &'a [Expr],
    span: Span,
}

fn compile_body(
    env: &mut Env,
    source: Body<'_>,
    fields: &[EField],
    action: &mut EAction,
) -> Result<bool, &'static str> {
    if action
        .params
        .iter()
        .any(|(name, _)| fields.iter().any(|f| f.name == *name))
    {
        return Err("atomic parameters shadowing fields are not yet supported");
    }
    let mut compiler = Compiler {
        fields,
        changed: BTreeSet::new(),
        immutable: HashSet::new(),
        next: 0,
    };
    let computation = compiler.body(source.items)?;
    if compiler.changed.is_empty() {
        return Err("computed atomic bodies without field updates are not yet supported");
    }
    let params: Vec<_> = fields
        .iter()
        .map(|f| (f.name.clone(), f.ty.clone()))
        .chain(action.params.clone())
        .collect();
    let args: Vec<_> = params
        .iter()
        .map(|(name, ty)| EExpr::Var(ty.clone(), name.clone(), Some(source.span)))
        .collect();
    let mut updates = Vec::new();
    for field in &compiler.changed {
        let decl = fields
            .iter()
            .find(|f| f.name == *field)
            .ok_or("unknown atomic field")?;
        // Length prefixes prevent ambiguity between owner/action/field names.
        // The source clause distinguishes repeated command clauses.
        let name = format!(
            "$atomic_{}_{}_{}_{}_{}_{}_{}_{}",
            source.role,
            source.clause,
            source.owner.len(),
            source.owner,
            action.name.len(),
            action.name,
            field.len(),
            field
        );
        let mut body: Vec<_> = fields
            .iter()
            .map(|f| local(&f.name, var(&f.name, source.span), source.span))
            .collect();
        body.extend(computation.clone());
        body.push(var(field, source.span));
        let function = EFn {
            is_newtype_constructor: false,
            is_atomic_computation: true,
            name: name.clone(),
            module: env.module_name.clone(),
            params: params.clone(),
            ret_ty: decl.ty.clone(),
            contracts: action
                .guards
                .iter()
                .cloned()
                .map(EContract::Requires)
                .collect(),
            body: collect_expr(&block(body, source.span)),
            span: Some(source.span),
            file: env.current_file.clone(),
        };
        let info = env.make_decl_info(
            DeclKind::Fn,
            name.clone(),
            None,
            ast::Visibility::Private,
            source.span,
        );
        env.add_decl(&name, info);
        env.insert_fn(&name, function);
        updates.push(EExpr::Assign(
            Ty::Error,
            Box::new(EExpr::Prime(
                decl.ty.clone(),
                Box::new(EExpr::Var(
                    decl.ty.clone(),
                    field.clone(),
                    Some(source.span),
                )),
                Some(source.span),
            )),
            Box::new(EExpr::Call(
                decl.ty.clone(),
                Box::new(EExpr::Var(Ty::Error, name, Some(source.span))),
                args.clone(),
                Some(source.span),
            )),
            Some(source.span),
        ));
    }
    action.body = updates;
    Ok(true)
}

/// Compile the field-only system route; existing selection/call/match routes
/// remain operational. Mixed locals and effects use the staged action executor
/// so captures and private update boundaries remain explicit.
pub(super) fn compile_system(
    env: &mut Env,
    system: &ast::SystemDecl,
    fields: &[EField],
    action: &mut crate::elab::types::ESystemAction,
    items: &[ast::EventItem],
    span: Span,
) -> Result<bool, &'static str> {
    let is_computation = items.iter().any(|item| {
        matches!(
            item,
            ast::EventItem::Expr(Expr {
                kind: ExprKind::VarDecl { .. }
                    | ExprKind::While { .. }
                    | ExprKind::IfElse { .. }
                    | ExprKind::Block(_),
                ..
            })
        )
    });
    if !is_computation || action.body_kind != abide_core::operation::OperationBodyKind::Atomic {
        return Ok(false);
    }
    if !action.preconditions.is_empty() {
        return Err("computed system bodies with operation contracts are not yet supported");
    }
    // Operational locals need the staged action executor: values captured
    // around calls and the final return cannot be replaced by field projections.
    if action.return_expr.is_some()
        || items
            .iter()
            .any(|item| !matches!(item, ast::EventItem::Expr(_)))
    {
        return Ok(false);
    }
    if system
        .items
        .iter()
        .any(|item| matches!(item, ast::SystemItem::Fsm(_)))
    {
        // Keep each FSM-checked group visible to the staged executor.
        return Ok(false);
    }
    let mut expressions = Vec::new();
    for item in items {
        let ast::EventItem::Expr(expr) = item else {
            return Err("mixing local computation with selection, creation or stateful calls is not yet supported");
        };
        expressions.push(expr.clone());
    }
    let mut computed = EAction {
        body_kind: action.body_kind,
        preconditions: Vec::new(),
        name: action.name.clone(),
        refs: Vec::new(),
        params: action.params.clone(),
        guards: action.guards.clone(),
        ensures: Vec::new(),
        body: Vec::new(),
        span: action.span,
    };
    compile_body(
        env,
        Body {
            owner: &system.name,
            role: "system",
            clause: span.start,
            items: &expressions,
            span,
        },
        fields,
        &mut computed,
    )?;
    action.body = computed
        .body
        .into_iter()
        .map(crate::elab::types::EEventAction::Expr)
        .collect();
    Ok(true)
}

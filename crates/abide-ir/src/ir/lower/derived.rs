//! Lower computed system reads at their use sites. The resulting expression
//! runs on the command's current snapshot, under the original branch guards.
//! No extra stored state, initialization, or assumed equations are introduced.

use std::cell::Cell;
use std::collections::{HashMap, HashSet};

use super::qualify::{qualify_action_query_vars, qualify_query_vars_scoped, ScopedNames};
use super::LowerCtx;
use crate::ir::types::{IRExpr, IRSystem};

struct Reads<'a> {
    bodies: &'a HashMap<&'a str, &'a IRExpr>,
    ctx: &'a LowerCtx<'a>,
    outer: HashSet<String>,
    depth: usize,
    remaining: &'a Cell<usize>,
}

impl ScopedNames for Reads<'_> {
    fn value(&self, expr: &IRExpr, name: &str, bound: &HashSet<String>) -> IRExpr {
        let IRExpr::Var { span, .. } = expr else {
            return expr.clone();
        };
        let Some(body) = self.bodies.get(name) else {
            if self.outer.contains(name) {
                self.ctx.push_error(
                    format!(
                        "derived value would capture local binding `{name}`; rename the binding"
                    ),
                    *span,
                );
            }
            return expr.clone();
        };
        // Cycle diagnostics normally come from elaboration. Also cap expansion
        // of acyclic diamonds and fail closed on malformed input.
        if self.depth >= 64 || self.remaining.get() == 0 {
            self.ctx.push_error(
                format!("system derived expression `{name}` exceeds the expansion limit"),
                *span,
            );
            return expr.clone();
        }
        self.remaining.set(self.remaining.get() - 1);
        let nested = Reads {
            outer: self.outer.union(bound).cloned().collect(),
            depth: self.depth + 1,
            ..*self
        };
        qualify_query_vars_scoped(body, &nested, &HashSet::new())
    }

    fn call_head(&self, expr: &IRExpr, bound: &HashSet<String>) -> IRExpr {
        // A direct call selects the function, even when a field shares its name.
        if matches!(expr, IRExpr::Var { .. }) {
            expr.clone()
        } else {
            qualify_query_vars_scoped(expr, self, bound)
        }
    }

    fn prime(&self, expr: &IRExpr, bound: &HashSet<String>) -> IRExpr {
        // Never turn an attempted write to an alias into a write to its source.
        let mut root = expr;
        while let IRExpr::Field { expr, .. } = root {
            root = expr;
        }
        if let IRExpr::Var { name, span, .. } = root {
            if !bound.contains(name) && self.bodies.contains_key(name.as_str()) {
                self.ctx.push_error(
                    format!("cannot prime derived field `{name}`; use its stored fields"),
                    *span,
                );
            }
        }
        expr.clone()
    }
}

pub(super) fn expand_reads(system: &mut IRSystem, ctx: &LowerCtx<'_>) {
    if system.derived_fields.is_empty() {
        return;
    }
    let bodies = system
        .derived_fields
        .iter()
        .map(|d| (d.name.as_str(), &d.body))
        .collect();
    let reads = Reads {
        bodies: &bodies,
        ctx,
        outer: HashSet::new(),
        depth: 0,
        remaining: &Cell::new(4096),
    };
    for step in &mut system.actions {
        let bound = step.params.iter().map(|p| p.name.clone()).collect();
        for expr in step
            .preconditions
            .iter_mut()
            .chain(&mut step.param_domains)
            .chain(std::iter::once(&mut step.guard))
            .chain(&mut step.postcondition)
            .chain(&mut step.return_expr)
        {
            *expr = qualify_query_vars_scoped(expr, &reads, &bound);
        }
        for op in &mut step.body {
            *op = qualify_action_query_vars(op, &reads, &bound);
        }
    }
    for command in &mut system.commands {
        let bound = command.params.iter().map(|p| p.name.clone()).collect();
        for expr in command.guards.iter_mut().chain(&mut command.preconditions) {
            *expr = qualify_query_vars_scoped(expr, &reads, &bound);
        }
    }
    for query in &mut system.queries {
        let bound = query.params.iter().map(|p| p.name.clone()).collect();
        for expr in query
            .requires
            .iter_mut()
            .chain(std::iter::once(&mut query.body))
        {
            *expr = qualify_query_vars_scoped(expr, &reads, &bound);
        }
    }
    for pred in &mut system.preds {
        pred.body = qualify_query_vars_scoped(&pred.body, &reads, &HashSet::new());
    }
}

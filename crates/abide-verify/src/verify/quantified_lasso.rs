//! Exact future-time semantics on a fixed lasso for formulas whose temporal
//! entity quantifiers cannot be represented as propositional Buchi atoms.
//!
//! Quantifiers range over slots active at their evaluation position. Moving a
//! quantifier across G/F, or guarding it by activity anywhere, changes its meaning.
use super::*;

pub(super) fn violation(
    pool: &SlotPool,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    expression: &IRExpr,
    loop_indicators: &[Bool],
    bound: usize,
    ctx: &PropertyCtx,
) -> Result<Bool, String> {
    if temporal::contains_past_time(expression) {
        return Err("past-time operators inside temporal entity quantification are unsupported in the lasso encoder".to_owned());
    }
    let mut alternatives = Vec::new();
    for (loop_start, indicator) in loop_indicators.iter().enumerate() {
        if loop_start > bound {
            return Err("lasso loop start exceeds its bound".to_owned());
        }
        let evaluator = Evaluator {
            pool,
            vctx,
            defs,
            bound,
            loop_start,
        };
        let holds = evaluator.eval(expression, 0, ctx)?;
        alternatives.push(smt::bool_and(&[indicator, &smt::bool_not(&holds)]));
    }
    Ok(smt::bool_or(&alternatives.iter().collect::<Vec<_>>()))
}

struct Evaluator<'a> {
    pool: &'a SlotPool,
    vctx: &'a VerifyContext,
    defs: &'a defenv::DefEnv,
    bound: usize,
    loop_start: usize,
}

impl Evaluator<'_> {
    // Visit every distinct position in its future order. One traversal of the
    // cycle suffices for future LTL: if an until witness exists, its first
    // occurrence is in this prefix plus cycle.
    fn future(&self, step: usize) -> Vec<usize> {
        (step..=self.bound).chain(self.loop_start..step).collect()
    }

    fn eval(&self, expr: &IRExpr, step: usize, ctx: &PropertyCtx) -> Result<Bool, String> {
        if !contains_temporal(expr) {
            return encode_prop_expr(self.pool, self.vctx, self.defs, ctx, expr, step);
        }
        match expr {
            IRExpr::Always { body, .. } | IRExpr::Eventually { body, .. } => {
                let values = self
                    .future(step)
                    .into_iter()
                    .map(|position| self.eval(body, position, ctx))
                    .collect::<Result<Vec<_>, _>>()?;
                let refs = values.iter().collect::<Vec<_>>();
                Ok(if matches!(expr, IRExpr::Always { .. }) {
                    smt::bool_and(&refs)
                } else {
                    smt::bool_or(&refs)
                })
            }
            IRExpr::Until { left, right, .. } => {
                let mut prefix = smt::bool_const(true);
                let mut witnesses = Vec::new();
                for position in self.future(step) {
                    let rhs = self.eval(right, position, ctx)?;
                    witnesses.push(smt::bool_and(&[&prefix, &rhs]));
                    prefix = smt::bool_and(&[&prefix, &self.eval(left, position, ctx)?]);
                }
                Ok(smt::bool_or(&witnesses.iter().collect::<Vec<_>>()))
            }
            IRExpr::Forall {
                var,
                domain: crate::ir::types::IRType::Entity { name },
                body,
                ..
            }
            | IRExpr::Exists {
                var,
                domain: crate::ir::types::IRType::Entity { name },
                body,
                ..
            } => {
                let universal = matches!(expr, IRExpr::Forall { .. });
                let mut instances = Vec::new();
                for slot in 0..self.pool.slots_for(name) {
                    let active = self
                        .pool
                        .active_at(name, slot, step)
                        .ok_or_else(|| format!("missing active flag for {name}[{slot}] at {step}"))?
                        .as_bool()?;
                    let body = self.eval(body, step, &ctx.with_binding(var, name, slot))?;
                    instances.push(if universal {
                        smt::bool_implies(active, &body)
                    } else {
                        smt::bool_and(&[active, &body])
                    });
                }
                let refs = instances.iter().collect::<Vec<_>>();
                Ok(if universal {
                    smt::bool_and(&refs)
                } else {
                    smt::bool_or(&refs)
                })
            }
            IRExpr::UnOp { op, operand, .. } if op == "OpNot" => {
                Ok(smt::bool_not(&self.eval(operand, step, ctx)?))
            }
            IRExpr::BinOp {
                op, left, right, ..
            } if matches!(
                op.as_str(),
                "OpAnd" | "OpOr" | "OpImplies" | "implies" | "=>"
            ) =>
            {
                let lhs = self.eval(left, step, ctx)?;
                let rhs = self.eval(right, step, ctx)?;
                Ok(match op.as_str() {
                    "OpAnd" => smt::bool_and(&[&lhs, &rhs]),
                    "OpOr" => smt::bool_or(&[&lhs, &rhs]),
                    _ => smt::bool_implies(&lhs, &rhs),
                })
            }
            _ => Err(format!(
                "unsupported temporal expression in quantified lasso: {expr:?}"
            )),
        }
    }
}

//! Exact integer quantifier domains for concrete collections. We cannot infer
//! an integer bound from the size of the store or sample likely byte values.
use super::*;

pub(super) enum Domain<'a> {
    Indices(&'a IRExpr),
    Support(Vec<&'a IRExpr>),
}

fn variable(expr: &IRExpr, var: &str) -> bool {
    matches!(expr,IRExpr::Var{name,..} if name==var)
}

fn independent(expr: &IRExpr, var: &str) -> bool {
    matches!(expr, IRExpr::Var { .. } | IRExpr::Field { .. })
        && !defenv::free_vars(expr).contains(var)
}

pub(super) fn domain<'a>(var: &str, body: &'a IRExpr) -> Option<Domain<'a>> {
    if let Some(seq) = index_guard(var, body) {
        return Some(Domain::Indices(seq));
    }
    let mut sources = Vec::new();
    if collect(body, var, &mut sources) && !sources.is_empty() {
        Some(Domain::Support(sources))
    } else {
        None
    }
}

fn index_guard<'a>(var: &str, body: &'a IRExpr) -> Option<&'a IRExpr> {
    let IRExpr::BinOp { op, left, .. } = body else {
        return None;
    };
    if op != "OpImplies" {
        return None;
    }
    let IRExpr::BinOp {
        op, left, right, ..
    } = left.as_ref()
    else {
        return None;
    };
    if op != "OpAnd" {
        return None;
    }
    let IRExpr::BinOp {
        op,
        left: i,
        right: zero,
        ..
    } = left.as_ref()
    else {
        return None;
    };
    if op != "OpGe" || !variable(i, var) || int_literal(zero) != Some(0) {
        return None;
    }
    let IRExpr::BinOp {
        op,
        left: i,
        right: len,
        ..
    } = right.as_ref()
    else {
        return None;
    };
    if op != "OpLt" || !variable(i, var) {
        return None;
    }
    let IRExpr::Card { expr, .. } = len.as_ref() else {
        return None;
    };
    (is_sequence_expr(expr) && independent(expr, var)).then_some(expr)
}

// Outside the union of these finite supports every observed membership and
// equality is false and every lookup is absent. No other use of the bound
// integer is permitted, including arithmetic, ordering and nested binders.
fn collect<'a>(expr: &'a IRExpr, var: &str, sources: &mut Vec<&'a IRExpr>) -> bool {
    let map = match expr {
        IRExpr::Index { map, key, .. } if variable(key, var) => Some(map),
        IRExpr::BinOp {
            op, left, right, ..
        } if op == "OpMapHas" && variable(right, var) => Some(left),
        _ => None,
    };
    if let Some(map) = map {
        if independent(map, var)
            && matches!(explicit_expr_type(map),Some(IRType::Map{key,..}) if **key==IRType::Int)
        {
            sources.push(map);
            return true;
        }
        return false;
    }
    if let IRExpr::BinOp {
        op, left, right, ..
    } = expr
    {
        if matches!(op.as_str(), "OpEq" | "OpNEq") && (variable(right, var) || variable(left, var))
        {
            let other = if variable(right, var) { left } else { right };
            if let IRExpr::Index { map, key, .. } = other.as_ref() {
                if independent(map, var) && is_sequence_expr(map) && int_literal(key).is_some() {
                    sources.push(map);
                    return true;
                }
            }
            return false;
        }
    }
    match expr {
        IRExpr::Var { .. } => !variable(expr, var),
        IRExpr::Lit { .. } => true,
        IRExpr::BinOp { .. }
        | IRExpr::UnOp { .. }
        | IRExpr::Card { .. }
        | IRExpr::Index { .. }
        | IRExpr::Field { .. }
        | IRExpr::IfElse { .. } => {
            let mut ok = true;
            expr.for_each_child(&mut |child| ok = ok && collect(child, var, sources));
            ok
        }
        _ => false,
    }
}

impl Domain<'_> {
    pub(super) fn values(self, ctx: ExplicitEvalCtx<'_, '_>) -> Result<Vec<ExplicitValue>, String> {
        let limit = "integer quantifier exceeds explicit collection budget";
        let mut points = BTreeSet::new();
        match self {
            Self::Indices(seq) => {
                let ExplicitValue::Seq(xs) = eval_expr_with_store_ranges(ctx, seq)? else {
                    return Err("expected sequence".into());
                };
                if xs.len() > 256 {
                    return Err(limit.into());
                }
                let len = i64::try_from(xs.len()).map_err(|_| limit)?;
                Ok((0..len).map(ExplicitValue::Int).collect())
            }
            Self::Support(sources) => {
                for expr in sources {
                    match eval_expr_with_store_ranges(ctx, expr)? {
                        ExplicitValue::Seq(xs) => points.extend(xs),
                        ExplicitValue::Map(m) => points.extend(m.into_keys()),
                        _ => return Err("expected concrete integer collection".into()),
                    }
                    if points.len() > 256 {
                        return Err(limit.into());
                    }
                }
                if !points
                    .iter()
                    .all(|v| matches!(v, ExplicitValue::Int(_) | ExplicitValue::BigInt(_)))
                {
                    return Err("expected concrete integer support".into());
                }
                let mut fresh = 0;
                while points.contains(&ExplicitValue::Int(fresh)) {
                    fresh += 1
                }
                points.insert(ExplicitValue::Int(fresh));
                Ok(points.into_iter().collect())
            }
        }
    }
}

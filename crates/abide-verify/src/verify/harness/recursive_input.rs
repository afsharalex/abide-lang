//! Exact domain certificates for directly recursive operation inputs.
//! A finite value is valid iff it belongs to some set closed under active
//! child edges whose members meet their local payload restrictions. Take
//! its subtrees for the forward direction and use induction for the reverse.
//! The set is existentially bound inside membership, including under negation.

use super::*;
use crate::ir::types::IRVariant;

struct Domain<'a> {
    ctx: &'a VerifyContext,
    name: &'a str,
    variants: &'a [IRVariant],
    refinements: bool,
}

pub(super) fn membership(
    ctx: &VerifyContext,
    name: &str,
    root: &smt::Dynamic,
    refinements: bool,
) -> Result<Bool, String> {
    let Some(IRType::Enum { variants, .. }) = ctx.enum_types.get(name) else {
        return Err(format!("missing recursive type {name}"));
    };
    let dt = ctx.adt_sorts.get(name).ok_or("missing recursive sort")?;
    if dt.sort() != smt::dynamic_sort(root) {
        return Err("recursive domain input sort mismatch".into());
    }
    let domain = Domain {
        ctx,
        name,
        variants,
        refinements,
    };
    // Expose a small prefix to avoid quantifier search for short witnesses.
    // The residual at every frontier is the full unbounded certificate.
    // A quantified suffix can be hard for CVC5 to instantiate for SAT.
    // Expose the path read by patterns (plus one terminating constructor).
    // Limit only the size of this optimization, never the recursive value.
    let mut budget = ctx.match_depth.saturating_add(1).clamp(8, 64);
    domain.expand(root, &mut budget)
}

impl Domain<'_> {
    fn expand(&self, root: &smt::Dynamic, budget: &mut usize) -> Result<Bool, String> {
        if *budget > 0 {
            *budget -= 1;
            return self.node(root, |child| self.expand(child, budget));
        }
        let sort = smt::dynamic_sort(root);
        let template = smt::const_array(&sort, &smt::bool_val(false).to_dynamic());
        let set = smt::dynamic_fresh(
            "valid_subtrees",
            &smt::dynamic_sort(&smt::array_to_dynamic(&template)),
        );
        let array = smt::dynamic_as_array(&set).ok_or("expected a subtree certificate")?;
        let member = |x: &smt::Dynamic| {
            smt::dynamic_as_bool(&array.select(x))
                .ok_or_else(|| "expected Boolean membership".to_owned())
        };
        let node = smt::dynamic_fresh("subtree", &sort);
        let valid = self.node(&node, member)?;
        let closed = smt::forall(&[&node], &smt::bool_implies(&member(&node)?, &valid));
        Ok(smt::exists(
            &[&set],
            &smt::bool_and(&[&member(root)?, &closed]),
        ))
    }

    fn node(
        &self,
        subject: &smt::Dynamic,
        mut descend: impl FnMut(&smt::Dynamic) -> Result<Bool, String>,
    ) -> Result<Bool, String> {
        let mut clauses = Vec::new();
        for (variant, native) in self
            .variants
            .iter()
            .zip(&self.ctx.adt_sorts[self.name].variants)
        {
            let mut facts = Vec::new();
            for (field, accessor) in variant.fields.iter().zip(&native.accessors) {
                let projection = smt::func_decl_apply(accessor, &[subject]);
                match &field.ty {
                    IRType::Enum { name, .. } if name == self.name => {
                        facts.push(descend(&projection)?)
                    }
                    IRType::Enum { name, .. } if !self.ctx.adt_sorts.contains_key(name) => {
                        if !self.refinements {
                            let value = smt::dynamic_to_typed_value(projection, &field.ty);
                            append_value_enum_domains(self.ctx, &field.ty, &value, &mut facts)?;
                        }
                    }
                    IRType::Refinement { base, predicate }
                        if matches!(&**base, IRType::Int) && scalar(predicate) =>
                    {
                        if self.refinements {
                            let env = HashMap::from([(
                                "$".to_owned(),
                                smt::dynamic_to_typed_value(projection, base),
                            )]);
                            facts.push(
                                crate::verify::encode::encode_pure_expr(
                                    predicate,
                                    &env,
                                    self.ctx,
                                    &self.ctx.defs,
                                )?
                                .to_bool()?,
                            );
                        }
                    }
                    IRType::Int
                    | IRType::Bool
                    | IRType::Real
                    | IRType::Float
                    | IRType::String
                    | IRType::Identity => {}
                    _ => {
                        return Err(format!(
                            "unsupported recursive input domain for {}.{}",
                            self.name, field.name
                        ))
                    }
                }
            }
            if !facts.is_empty() {
                let test = smt::func_decl_apply(&native.tester, &[subject]);
                let active =
                    smt::dynamic_as_bool(&test).ok_or("invalid recursive constructor tester")?;
                clauses.push(smt::bool_implies(
                    &active,
                    &smt::bool_and(&facts.iter().collect::<Vec<_>>()),
                ));
            }
        }
        Ok(smt::bool_and(&clauses.iter().collect::<Vec<_>>()))
    }
}

// Only total, closed arithmetic predicates. Other predicates need their
// own definedness obligations before they can appear in a certificate.
fn scalar(expr: &IRExpr) -> bool {
    match expr {
        IRExpr::Lit { .. } => true,
        IRExpr::Var { name, .. } => name == "$",
        IRExpr::BinOp {
            left, right, op, ..
        } => {
            matches!(
                op.as_str(),
                "OpAnd"
                    | "OpOr"
                    | "OpEq"
                    | "OpNe"
                    | "OpGe"
                    | "OpLe"
                    | "OpGt"
                    | "OpLt"
                    | "OpAdd"
                    | "OpSub"
                    | "OpMul"
            ) && scalar(left)
                && scalar(right)
        }
        _ => false,
    }
}

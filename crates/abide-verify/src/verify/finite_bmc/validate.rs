//! Declaration-based validation must precede finite expansion, including empty stores.
use super::lower::unsupported;
use crate::ir::types::*;
use sequent_core::execution::RunError;
use std::collections::HashMap;

type Bindings<'a> = HashMap<String, &'a IREntity>;
struct Validator<'a> {
    ir: &'a IRProgram,
    system: &'a IRSystem,
    block: &'a IRVerify,
}
pub(super) fn validate(
    ir: &IRProgram,
    system: &IRSystem,
    block: &IRVerify,
) -> Result<(), RunError> {
    let v = Validator { ir, system, block };
    let bindings = HashMap::new();
    v.defaults(&system.fields)?;
    for store in &block.stores {
        let entity = v.entity(&store.name)?;
        v.defaults(&entity.fields)?;
        for action in &entity.transitions {
            v.boolean(&action.guard, &bindings, &entity.fields)?;
            let mut writes = std::collections::HashSet::new();
            for update in &action.updates {
                if !writes.insert(&update.field) {
                    return Err(unsupported("duplicate entity update"));
                }
                let field = field(&entity.fields, &update.field)?;
                same(
                    &field.ty,
                    &v.expr(&update.value, &bindings, &entity.fields)?,
                )?;
            }
        }
    }
    for expr in &block.initial_constraints {
        v.boolean(expr, &bindings, &[])?;
    }
    for assertion in &block.asserts {
        let mut expr = assertion;
        while let IRExpr::Always { body, .. } = expr {
            expr = body;
        }
        v.boolean(expr, &bindings, &[])?;
    }
    for action in &system.actions {
        v.boolean(&action.guard, &bindings, &[])?;
        v.actions(&action.body, &bindings)?;
    }
    Ok(())
}
fn field<'a>(fields: &'a [IRField], name: &str) -> Result<&'a IRField, RunError> {
    fields
        .iter()
        .find(|f| f.name == name)
        .ok_or_else(|| unsupported(format!("unknown finite field {name}")))
}
fn same(a: &IRType, b: &IRType) -> Result<(), RunError> {
    if a == b {
        Ok(())
    } else {
        Err(unsupported("ill-sorted finite expression"))
    }
}
impl<'a> Validator<'a> {
    fn entity(&self, name: &str) -> Result<&'a IREntity, RunError> {
        let store = self
            .block
            .stores
            .iter()
            .find(|s| s.name == name || s.entity_type == name)
            .ok_or_else(|| unsupported("finite binding needs an explicitly scoped store"))?;
        self.ir
            .entities
            .iter()
            .find(|e| e.name == store.entity_type)
            .ok_or_else(|| unsupported("unknown finite entity"))
    }
    fn defaults(&self, fields: &[IRField]) -> Result<(), RunError> {
        for field in fields {
            if let Some(default) = &field.default {
                same(&field.ty, &self.expr(default, &HashMap::new(), fields)?)?;
            }
        }
        Ok(())
    }
    fn boolean(
        &self,
        expr: &IRExpr,
        bindings: &Bindings<'a>,
        locals: &[IRField],
    ) -> Result<(), RunError> {
        same(&IRType::Bool, &self.expr(expr, bindings, locals)?)
    }
    fn expr(
        &self,
        expr: &IRExpr,
        bindings: &Bindings<'a>,
        locals: &[IRField],
    ) -> Result<IRType, RunError> {
        match expr {
            IRExpr::Lit {
                value: LitVal::Bool { .. },
                ..
            } => Ok(IRType::Bool),
            IRExpr::Var { name, .. } => {
                let f = locals
                    .iter()
                    .chain(&self.system.fields)
                    .find(|f| f.name == *name)
                    .ok_or_else(|| unsupported(format!("unbound finite variable {name}")))?;
                Ok(f.ty.clone())
            }
            IRExpr::Field {
                expr, field: name, ..
            } => {
                let IRExpr::Var { name: receiver, .. } = expr.as_ref() else {
                    return Err(unsupported("finite field access needs a bound entity"));
                };
                let entity = bindings
                    .get(receiver)
                    .ok_or_else(|| unsupported(format!("unbound finite receiver {receiver}")))?;
                Ok(field(&entity.fields, name)?.ty.clone())
            }
            IRExpr::Ctor {
                enum_name,
                ctor,
                args,
                ..
            } if args.is_empty() => {
                let ty = &self
                    .ir
                    .types
                    .iter()
                    .find(|t| t.name == *enum_name)
                    .ok_or_else(|| unsupported("unknown finite enum"))?
                    .ty;
                match ty {
                    IRType::Enum { name, variants }
                        if name == enum_name
                            && variants
                                .iter()
                                .any(|v| v.name == *ctor && v.fields.is_empty()) =>
                    {
                        Ok(ty.clone())
                    }
                    _ => Err(unsupported("invalid finite constructor")),
                }
            }
            IRExpr::UnOp { op, operand, .. } if op == "OpNot" => {
                self.boolean(operand, bindings, locals)?;
                Ok(IRType::Bool)
            }
            IRExpr::BinOp {
                op, left, right, ..
            } => {
                let a = self.expr(left, bindings, locals)?;
                let b = self.expr(right, bindings, locals)?;
                match op.as_str() {
                    "OpEq" | "OpNe" => same(&a, &b)?,
                    "OpAnd" | "OpOr" | "OpImplies" => {
                        same(&IRType::Bool, &a)?;
                        same(&IRType::Bool, &b)?;
                    }
                    _ => return Err(unsupported("finite operator is unsupported")),
                }
                Ok(IRType::Bool)
            }
            IRExpr::Forall {
                var,
                domain: IRType::Entity { name },
                body,
                ..
            }
            | IRExpr::Exists {
                var,
                domain: IRType::Entity { name },
                body,
                ..
            } => {
                let mut bindings = bindings.clone();
                bindings.insert(var.clone(), self.entity(name)?);
                self.boolean(body, &bindings, locals)?;
                Ok(IRType::Bool)
            }
            _ => Err(unsupported(
                "expression is outside the finite bounded fragment",
            )),
        }
    }
    fn actions(&self, actions: &[IRAction], bindings: &Bindings<'a>) -> Result<(), RunError> {
        for action in actions {
            match action {
                IRAction::ExprStmt {
                    expr:
                        IRExpr::BinOp {
                            op, left, right, ..
                        },
                } if op == "OpEq" => {
                    let IRExpr::Prime { expr, .. } = left.as_ref() else {
                        return Err(unsupported("expected primed assignment"));
                    };
                    let IRExpr::Var { name, .. } = expr.as_ref() else {
                        return Err(unsupported("expected system assignment"));
                    };
                    same(
                        &field(&self.system.fields, name)?.ty,
                        &self.expr(right, bindings, &[])?,
                    )?;
                }
                IRAction::Choose {
                    var,
                    entity,
                    filter,
                    ops,
                } => {
                    let mut bindings = bindings.clone();
                    if bindings.insert(var.clone(), self.entity(entity)?).is_some() {
                        return Err(unsupported("finite choose binder shadowing is unsupported"));
                    }
                    self.boolean(filter, &bindings, &[])?;
                    self.actions(ops, &bindings)?;
                }
                IRAction::Apply {
                    target,
                    transition,
                    refs,
                    args,
                } if refs.is_empty() && args.is_empty() => {
                    let entity = bindings
                        .get(target)
                        .ok_or_else(|| unsupported("finite apply needs a chosen entity"))?;
                    if !entity.transitions.iter().any(|a| a.name == *transition) {
                        return Err(unsupported("unknown chosen action"));
                    }
                }
                _ => {
                    return Err(unsupported(
                        "command action is outside the finite bounded fragment",
                    ))
                }
            }
        }
        Ok(())
    }
}

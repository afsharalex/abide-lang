use super::super::{compute_verify_scope, VerificationObligationId};
use crate::ir::types::*;
use sequent_core::execution::RunError;
use sequent_core::finite::*;
use std::collections::{BTreeMap, BTreeSet, HashMap};

#[derive(Clone)]
pub(super) struct Provenance {
    pub obligation: VerificationObligationId,
    pub fields: Vec<FieldOrigin>,
    pub events: Vec<EventOrigin>,
    pub stores: Vec<IRStoreDecl>,
}
#[derive(Clone)]
pub(super) enum FieldOrigin {
    System {
        system: String,
        field: String,
    },
    Active {
        entity: String,
        slot: usize,
    },
    Entity {
        entity: String,
        slot: usize,
        field: String,
    },
}
#[derive(Clone)]
pub(super) struct EventOrigin {
    pub system: String,
    pub command: String,
    pub choices: Vec<(String, String, usize)>,
}
struct Slot {
    entity: String,
    index: usize,
    active: VarId,
    fields: HashMap<String, VarId>,
}
struct Lowering<'a> {
    ir: &'a IRProgram,
    spec: Specification,
    provenance: Provenance,
    fields: HashMap<String, VarId>,
    slots: Vec<Slot>,
}
#[derive(Clone)]
struct Path {
    guards: Vec<Expr>,
    values: Vec<Expr>,
    changed: BTreeSet<VarId>,
    bindings: HashMap<String, usize>,
    choices: Vec<(String, String, usize)>,
}
pub(super) fn unsupported(message: impl Into<String>) -> RunError {
    RunError::Unsupported(message.into())
}
fn lit(value: bool) -> Expr {
    Expr::Literal(Value::Bool(value))
}
fn eq(a: Expr, b: Expr) -> Expr {
    Expr::Eq(Box::new(a), Box::new(b))
}

pub(super) fn lower(ir: &IRProgram, block: &IRVerify) -> Result<Item<Provenance>, RunError> {
    ir.require_atomic_operations().map_err(unsupported)?;
    if block.systems.len() != 1 {
        return Err(unsupported("finite BMC requires one concrete system"));
    }
    if !block.assumption_set.weak_fair.is_empty()
        || !block.assumption_set.strong_fair.is_empty()
        || !block.assumption_set.per_tuple.is_empty()
    {
        return Err(unsupported(
            "finite BMC does not support fairness assumptions",
        ));
    }
    if !ir.axioms.is_empty() || !block.activations.is_empty() {
        return Err(unsupported(
            "finite BMC does not support axioms or named activations",
        ));
    }
    let system = ir
        .systems
        .iter()
        .find(|s| s.name == block.systems[0].name)
        .ok_or_else(|| unsupported("unknown finite system"))?;
    if !system.procs.is_empty()
        || !system.let_bindings.is_empty()
        || !system.fsm_decls.is_empty()
        || !system.derived_fields.is_empty()
    {
        return Err(unsupported(
            "finite BMC does not support programs, FSM constraints or derived fields",
        ));
    }
    for field in &system.fields {
        check_field(field)?;
    }
    for action in &system.actions {
        if !action.params.is_empty() || action.return_expr.is_some() {
            return Err(unsupported(
                "finite BMC commands must have no parameters or returns",
            ));
        }
        check_expr(&action.guard)?;
        check_actions(&action.body)?;
    }
    for assertion in &block.asserts {
        let mut expr = assertion;
        while let IRExpr::Always { body, .. } = expr {
            expr = body;
        }
        check_expr(expr)?;
    }
    for expr in &block.initial_constraints {
        check_expr(expr)?;
    }
    super::validate::validate(ir, system, block)?;
    let (_, _, _, ranges) = compute_verify_scope(ir, block);
    let mut seen = BTreeSet::new();
    for store in &block.stores {
        if store.lo < 0 || store.hi < store.lo || !seen.insert(store.entity_type.clone()) {
            return Err(unsupported(
                "finite BMC requires valid bounds and one store per entity type",
            ));
        }
        if store.lo > 1 && store.lo != store.hi {
            return Err(unsupported(
                "finite BMC currently supports store minimum 0, 1 or the full capacity",
            ));
        }
    }
    for entity in &system.entities {
        if !seen.contains(entity) {
            return Err(unsupported("finite BMC requires explicit store capacities"));
        }
    }
    for param in &system.store_params {
        if !block
            .stores
            .iter()
            .any(|s| s.name == param.name && s.entity_type == param.entity_type)
        {
            return Err(unsupported(
                "finite BMC requires store bindings to retain their parameter names",
            ));
        }
    }
    let mut lower = Lowering {
        ir,
        spec: Specification {
            enums: vec![],
            variables: vec![],
            init: lit(true),
            transitions: vec![],
            invariant: lit(true),
            stutter: block.assumption_set.stutter,
        },
        provenance: Provenance {
            obligation: VerificationObligationId::from_parts("verify", &block.name),
            fields: vec![],
            events: vec![],
            stores: block.stores.clone(),
        },
        fields: HashMap::new(),
        slots: vec![],
    };
    for field in &system.fields {
        let id = lower.add_variable(
            &field.name,
            &field.ty,
            FieldOrigin::System {
                system: system.name.clone(),
                field: field.name.clone(),
            },
        )?;
        lower.fields.insert(field.name.clone(), id);
    }
    for store in &block.stores {
        let entity = ir
            .entities
            .iter()
            .find(|e| e.name == store.entity_type)
            .ok_or_else(|| unsupported("unknown store entity"))?;
        if !entity.fsm_decls.is_empty() || !entity.derived_fields.is_empty() {
            return Err(unsupported(
                "finite BMC entity FSM and derived fields are unsupported",
            ));
        }
        for field in &entity.fields {
            check_field(field)?;
            lower.sort(&field.ty)?;
        }
        for action in &entity.transitions {
            if !action.params.is_empty()
                || !action.refs.is_empty()
                || action.postcondition.is_some()
            {
                return Err(unsupported(
                    "finite BMC entity actions require no parameters, references or postconditions",
                ));
            }
            check_expr(&action.guard)?;
            for update in &action.updates {
                check_expr(&update.value)?;
            }
        }
        let range = ranges
            .get(&store.name)
            .ok_or_else(|| unsupported("missing canonical store range"))?;
        for index in range.start_slot..range.start_slot + range.slot_count {
            let active = lower.add_variable(
                &format!("{}[{index}].active", entity.name),
                &IRType::Bool,
                FieldOrigin::Active {
                    entity: entity.name.clone(),
                    slot: index,
                },
            )?;
            let mut fields = HashMap::new();
            for field in &entity.fields {
                let id = lower.add_variable(
                    &format!("{}[{index}].{}", entity.name, field.name),
                    &field.ty,
                    FieldOrigin::Entity {
                        entity: entity.name.clone(),
                        slot: index,
                        field: field.name.clone(),
                    },
                )?;
                fields.insert(field.name.clone(), id);
            }
            lower.slots.push(Slot {
                entity: entity.name.clone(),
                index,
                active,
                fields,
            });
        }
    }
    let values: Vec<_> = (0..lower.spec.variables.len())
        .map(|i| Expr::Var(VarId(i)))
        .collect();
    let bindings = HashMap::new();
    let mut init = Vec::new();
    for field in &system.fields {
        if let Some(default) = &field.default {
            init.push(eq(
                Expr::Var(lower.fields[&field.name]),
                lower.expr(default, &values, &bindings, None)?,
            ));
        }
    }
    for slot in &lower.slots {
        let entity = ir
            .entities
            .iter()
            .find(|e| e.name == slot.entity)
            .ok_or_else(|| unsupported("missing entity declaration"))?;
        for field in &entity.fields {
            if let Some(default) = &field.default {
                let constraint = eq(
                    Expr::Var(slot.fields[&field.name]),
                    lower.expr(default, &values, &bindings, Some(&slot.fields))?,
                );
                init.push(constraint);
            }
        }
    }
    for store in &block.stores {
        let active: Vec<_> = lower
            .slots
            .iter()
            .filter(|s| s.entity == store.entity_type)
            .map(|s| Expr::Var(s.active))
            .collect();
        init.push(if store.lo == 0 {
            lit(true)
        } else if store.lo == store.hi {
            Expr::And(active)
        } else {
            Expr::Or(active)
        });
    }
    for expr in &block.initial_constraints {
        init.push(lower.expr(expr, &values, &bindings, None)?);
    }
    lower.spec.init = Expr::And(init);
    let mut assertions = Vec::new();
    for assertion in &block.asserts {
        let mut expr = assertion;
        while let IRExpr::Always { body, .. } = expr {
            expr = body;
        }
        assertions.push(lower.expr(expr, &values, &bindings, None)?);
    }
    lower.spec.invariant = Expr::And(assertions);
    for action in &system.actions {
        let path = Path {
            guards: vec![lower.expr(&action.guard, &values, &bindings, None)?],
            values: values.clone(),
            changed: BTreeSet::new(),
            bindings: bindings.clone(),
            choices: vec![],
        };
        for path in lower.actions(&action.body, path)? {
            lower.spec.transitions.push(Transition {
                name: action.name.clone(),
                guard: Expr::And(path.guards),
                updates: path
                    .changed
                    .iter()
                    .map(|id| Assignment {
                        target: *id,
                        value: path.values[id.0].clone(),
                    })
                    .collect(),
            });
            lower.provenance.events.push(EventOrigin {
                system: system.name.clone(),
                command: action.name.clone(),
                choices: path.choices,
            });
        }
    }
    Item::new(lower.spec, lower.provenance).map_err(|e| RunError::Engine(e.to_string()))
}

impl Lowering<'_> {
    fn sort(&mut self, ty: &IRType) -> Result<Sort, RunError> {
        match ty {
            IRType::Bool => Ok(Sort::Bool),
            IRType::Enum { name, variants }
                if !variants.is_empty() && variants.iter().all(|v| v.fields.is_empty()) =>
            {
                if let Some(index) = self.spec.enums.iter().position(|e| e.name == *name) {
                    return Ok(Sort::Enum(EnumId(index)));
                }
                let id = EnumId(self.spec.enums.len());
                self.spec.enums.push(EnumDomain {
                    name: name.clone(),
                    variants: variants.iter().map(|v| v.name.clone()).collect(),
                });
                Ok(Sort::Enum(id))
            }
            _ => Err(unsupported(
                "finite BMC supports only Boolean and fieldless-enum state",
            )),
        }
    }
    fn add_variable(
        &mut self,
        name: &str,
        ty: &IRType,
        origin: FieldOrigin,
    ) -> Result<VarId, RunError> {
        let sort = self.sort(ty)?;
        let id = VarId(self.spec.variables.len());
        self.spec.variables.push(Variable {
            name: name.into(),
            sort,
        });
        self.provenance.fields.push(origin);
        Ok(id)
    }
    fn slots_for(&self, name: &str) -> Vec<usize> {
        let entity = self
            .provenance
            .stores
            .iter()
            .find(|s| s.name == name)
            .map_or(name, |s| s.entity_type.as_str());
        self.slots
            .iter()
            .enumerate()
            .filter(|(_, s)| s.entity == entity)
            .map(|(i, _)| i)
            .collect()
    }
    fn expr(
        &self,
        e: &IRExpr,
        values: &[Expr],
        bindings: &HashMap<String, usize>,
        locals: Option<&HashMap<String, VarId>>,
    ) -> Result<Expr, RunError> {
        match e {
            IRExpr::Lit {
                value: LitVal::Bool { value },
                ..
            } => Ok(lit(*value)),
            IRExpr::Var { name, .. } => {
                let id = locals
                    .and_then(|l| l.get(name))
                    .or_else(|| self.fields.get(name))
                    .ok_or_else(|| unsupported(format!("unbound finite variable {name}")))?;
                Ok(values[id.0].clone())
            }
            IRExpr::Field { expr, field, .. } => {
                let IRExpr::Var { name, .. } = expr.as_ref() else {
                    return Err(unsupported("finite field access needs a bound entity"));
                };
                let slot = bindings
                    .get(name)
                    .and_then(|i| self.slots.get(*i))
                    .ok_or_else(|| unsupported(format!("unbound finite receiver {name}")))?;
                let id = slot
                    .fields
                    .get(field)
                    .ok_or_else(|| unsupported(format!("unknown finite field {field}")))?;
                Ok(values[id.0].clone())
            }
            IRExpr::Ctor {
                enum_name,
                ctor,
                args,
                ..
            } if args.is_empty() => {
                let (index, domain) = self
                    .spec
                    .enums
                    .iter()
                    .enumerate()
                    .find(|(_, d)| d.name == *enum_name)
                    .ok_or_else(|| unsupported(format!("undeclared finite enum {enum_name}")))?;
                let variant = domain
                    .variants
                    .iter()
                    .position(|v| v == ctor)
                    .ok_or_else(|| unsupported("unknown finite enum variant"))?;
                Ok(Expr::Literal(Value::Enum {
                    domain: EnumId(index),
                    variant,
                }))
            }
            IRExpr::UnOp { op, operand, .. } if op == "OpNot" => Ok(Expr::Not(Box::new(
                self.expr(operand, values, bindings, locals)?,
            ))),
            IRExpr::BinOp {
                op, left, right, ..
            } => {
                let a = self.expr(left, values, bindings, locals)?;
                let b = self.expr(right, values, bindings, locals)?;
                match op.as_str() {
                    "OpAnd" => Ok(Expr::And(vec![a, b])),
                    "OpOr" => Ok(Expr::Or(vec![a, b])),
                    "OpImplies" => Ok(Expr::Implies(Box::new(a), Box::new(b))),
                    "OpEq" => Ok(eq(a, b)),
                    "OpNe" => Ok(Expr::Not(Box::new(eq(a, b)))),
                    _ => Err(unsupported(format!("finite operator {op} is unsupported"))),
                }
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
                if !self
                    .provenance
                    .stores
                    .iter()
                    .any(|s| s.entity_type == *name || s.name == *name)
                {
                    return Err(unsupported(
                        "finite quantifier needs an explicitly scoped store",
                    ));
                }
                let universal = matches!(e, IRExpr::Forall { .. });
                let mut terms = Vec::new();
                for index in self.slots_for(name) {
                    let mut bound = bindings.clone();
                    bound.insert(var.clone(), index);
                    let active = values[self.slots[index].active.0].clone();
                    let body = self.expr(body, values, &bound, locals)?;
                    terms.push(if universal {
                        Expr::Implies(Box::new(active), Box::new(body))
                    } else {
                        Expr::And(vec![active, body])
                    });
                }
                Ok(if universal {
                    Expr::And(terms)
                } else {
                    Expr::Or(terms)
                })
            }
            _ => Err(unsupported(
                "expression is outside the finite bounded fragment",
            )),
        }
    }
    fn actions(&self, actions: &[IRAction], path: Path) -> Result<Vec<Path>, RunError> {
        let Some((action, rest)) = actions.split_first() else {
            return Ok(vec![path]);
        };
        let mut next = Vec::new();
        match action {
            IRAction::ExprStmt {
                expr: IRExpr::BinOp {
                    op, left, right, ..
                },
            } if op == "OpEq" => {
                let IRExpr::Prime { expr, .. } = left.as_ref() else {
                    return Err(unsupported("finite statement must assign a primed field"));
                };
                let IRExpr::Var { name, .. } = expr.as_ref() else {
                    return Err(unsupported(
                        "finite direct assignments currently target system fields",
                    ));
                };
                let id = *self
                    .fields
                    .get(name)
                    .ok_or_else(|| unsupported("unknown system assignment field"))?;
                let value = self.expr(right, &path.values, &path.bindings, None)?;
                let mut path = path;
                path.values[id.0] = value;
                path.changed.insert(id);
                next.push(path);
            }
            IRAction::Choose {
                var,
                entity,
                filter,
                ops,
            } => {
                if !self
                    .provenance
                    .stores
                    .iter()
                    .any(|s| s.entity_type == *entity || s.name == *entity)
                {
                    return Err(unsupported("finite choose requires an explicit store"));
                }
                for index in self.slots_for(entity) {
                    let mut branch = path.clone();
                    branch.bindings.insert(var.clone(), index);
                    let slot = &self.slots[index];
                    branch.guards.push(branch.values[slot.active.0].clone());
                    branch.guards.push(self.expr(
                        filter,
                        &branch.values,
                        &branch.bindings,
                        None,
                    )?);
                    branch
                        .choices
                        .push((var.clone(), slot.entity.clone(), slot.index));
                    next.extend(self.actions(ops, branch)?);
                }
            }
            IRAction::Apply {
                target,
                transition,
                refs,
                args,
            } if refs.is_empty() && args.is_empty() => {
                let index = *path
                    .bindings
                    .get(target)
                    .ok_or_else(|| unsupported("finite apply needs a chosen entity"))?;
                let slot = &self.slots[index];
                let entity = self
                    .ir
                    .entities
                    .iter()
                    .find(|e| e.name == slot.entity)
                    .ok_or_else(|| unsupported("missing chosen entity"))?;
                let action = entity
                    .transitions
                    .iter()
                    .find(|t| t.name == *transition)
                    .ok_or_else(|| unsupported("unknown chosen action"))?;
                let mut path = path;
                path.guards.push(self.expr(
                    &action.guard,
                    &path.values,
                    &path.bindings,
                    Some(&slot.fields),
                )?);
                let mut updates = BTreeMap::new();
                for update in &action.updates {
                    let id = *slot
                        .fields
                        .get(&update.field)
                        .ok_or_else(|| unsupported("unknown entity update field"))?;
                    if updates
                        .insert(
                            id,
                            self.expr(
                                &update.value,
                                &path.values,
                                &path.bindings,
                                Some(&slot.fields),
                            )?,
                        )
                        .is_some()
                    {
                        return Err(unsupported("duplicate entity update"));
                    }
                }
                for (id, value) in updates {
                    path.values[id.0] = value;
                    path.changed.insert(id);
                }
                next.push(path);
            }
            _ => {
                return Err(unsupported(
                    "command action is outside the finite bounded fragment",
                ))
            }
        }
        let mut out = Vec::new();
        for path in next {
            out.extend(self.actions(rest, path)?);
        }
        Ok(out)
    }
}

fn check_field(field: &IRField) -> Result<(), RunError> {
    if field.is_identity || field.initial_constraint.is_some() {
        return Err(unsupported(
            "finite BMC does not support identity or constrained field defaults",
        ));
    }
    if let Some(expr) = &field.default {
        check_expr(expr)?;
    }
    Ok(())
}
fn check_expr(expr: &IRExpr) -> Result<(), RunError> {
    match expr {
        IRExpr::Lit {
            value: LitVal::Bool { .. },
            ..
        }
        | IRExpr::Var { .. } => Ok(()),
        IRExpr::Ctor { args, .. } if args.is_empty() => Ok(()),
        IRExpr::Field { expr, .. } if matches!(expr.as_ref(), IRExpr::Var { .. }) => Ok(()),
        IRExpr::UnOp { op, operand, .. } if op == "OpNot" => check_expr(operand),
        IRExpr::BinOp {
            op, left, right, ..
        } if matches!(
            op.as_str(),
            "OpAnd" | "OpOr" | "OpImplies" | "OpEq" | "OpNe"
        ) =>
        {
            check_expr(left)?;
            check_expr(right)
        }
        IRExpr::Forall {
            domain: IRType::Entity { .. },
            body,
            ..
        }
        | IRExpr::Exists {
            domain: IRType::Entity { .. },
            body,
            ..
        } => check_expr(body),
        _ => Err(unsupported(
            "expression is outside the finite bounded fragment",
        )),
    }
}
fn check_actions(actions: &[IRAction]) -> Result<(), RunError> {
    for action in actions {
        match action {
            IRAction::ExprStmt {
                expr: IRExpr::BinOp {
                    op, left, right, ..
                },
            } if op == "OpEq" && matches!(left.as_ref(), IRExpr::Prime { .. }) => {
                check_expr(right)?
            }
            IRAction::Choose { filter, ops, .. } => {
                check_expr(filter)?;
                check_actions(ops)?;
            }
            IRAction::Apply { refs, args, .. } if refs.is_empty() && args.is_empty() => {}
            _ => {
                return Err(unsupported(
                    "command action is outside the finite bounded fragment",
                ))
            }
        }
    }
    Ok(())
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn empty_store_validates_quantified_receiver_before_expansion() {
        let source = include_str!("../../../../abide/tests/fixtures/finite/payment.ab")
            .replace("Order[1]", "Order[0]")
            .replace("o.status == @Paid implies o.approved", "not missing.bad");
        let ir = crate::verify::tests::lower_source_file("finite.ab", &source);
        assert!(matches!(
            lower(&ir, &ir.verifies[0]),
            Err(RunError::Unsupported(_))
        ));
    }
    #[test]
    fn finite_lowering_preserves_initial_bad_state_and_assignment_guard() {
        let ir = crate::verify::tests::lower_source_file(
            "finite.ab",
            r"
system S { bad: bool = true; command reset() when bad = { bad' = false; } }
verify v [depth: 1] { assume { let s = S {}; stutter; } assert not bad; }
",
        );
        let item = lower(&ir, &ir.verifies[0]).unwrap();
        assert_eq!(item.specification().variables.len(), 1);
        assert_eq!(item.specification().transitions.len(), 1);
        assert_ne!(
            item.specification().init,
            sequent_core::finite::Expr::And(vec![])
        );
        assert_ne!(
            item.specification().invariant,
            sequent_core::finite::Expr::And(vec![])
        );
        assert_eq!(item.specification().transitions[0].updates.len(), 1);
    }
    #[test]
    fn finite_route_rejects_process_and_caller_contract_ir_instead_of_proving_it() {
        let ir = crate::verify::tests::lower_source_file(
            "operation.ab",
            r"
            system S { value: bool = false; command flip() = { value' = not value; } }
            verify safe [depth: 1] { assume { let s = S {}; stutter; } assert always (value or not value); }
        ",
        );
        assert!(lower(&ir, &ir.verifies[0]).is_ok());
        for process in [true, false] {
            let mut mutant = ir.clone();
            let action = &mut mutant.systems[0].actions[0];
            if process {
                action.body_kind = OperationBodyKind::Process;
            } else {
                action.preconditions.push(IRExpr::Lit {
                    ty: IRType::Bool,
                    value: LitVal::Bool { value: false },
                    span: None,
                });
            }
            let result = super::super::check(
                &mutant,
                &mutant.verifies[0],
                &crate::verify::VerifyConfig::default(),
            );
            assert!(
                matches!(
                    result,
                    crate::verify::VerificationResult::VerificationError {
                        category: crate::verify::VerificationErrorCategory::Unsupported,
                        ..
                    }
                ),
                "unsupported operation was treated atomically: {result:?}"
            );
        }
    }
}

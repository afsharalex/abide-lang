//! Proof-only path splitting for short, single-slot collection checks.
//! Every command must dispatch exactly one local action. Forget the caller's
//! argument expressions and filters, and explore every action with fresh
//! arbitrary inputs. This covers a superset of the real prefixes. Stutters
//! repeat an already checked state. Never extract a witness from this model.

use super::*;
use crate::verify::{
    call_domains::invariants::SavedObligations,
    property,
    smt::{AbideSolver, SatResult},
    transition::TransitionSystemSpec,
    VerifyConfig,
};
use std::time::{Duration, Instant};

/// None means outside the supported fragment. Some(false) requests
/// ordinary BMC with model-based quantifier instantiation for witnesses.
pub(in crate::verify) fn proves(
    system: &TransitionSystemSpec<'_>,
    pool: &SlotPool,
    properties: &[IRExpr],
    config: &VerifyConfig,
) -> Option<bool> {
    let [entity] = system.relevant_entities() else {
        return None;
    };
    let [owner] = system.relevant_systems() else {
        return None;
    };
    // Evaluate the body at each prefix, never the temporal suffix in
    // the original (still symbolic) future slots of the pool.
    let properties: Vec<_> = properties
        .iter()
        .map(|p| match p {
            IRExpr::Always { body, .. } => body.as_ref(),
            _ => p,
        })
        .collect();

    if system.bound() > 4
        || entity.transitions.len() > 4
        || owner.actions.is_empty()
        || !owner.fields.is_empty()
        || !entity.derived_fields.is_empty()
        || !entity.fields.iter().all(|f| match &f.ty {
            IRType::Int | IRType::Identity => true,
            IRType::Seq { element } => **element == IRType::Int,
            IRType::Map { key, value } => **key == IRType::Int && **value == IRType::Int,
            _ => false,
        })
        || !system.activations().is_empty()
        || pool.slots_for(&entity.name) != 1
        || system.store_ranges().len() != 1
        || !system.store_ranges().values().all(|r| {
            r.entity_type == entity.name
                && r.start_slot == 0
                && r.min_active == 1
                && r.slot_count == 1
        })
        || !entity
            .fields
            .iter()
            .any(|f| matches!(f.ty, IRType::Seq { .. }))
        || !owner
            .actions
            .iter()
            .all(|command| dispatches(command, entity))
        || !entity.transitions.iter().all(|a| {
            a.refs.is_empty()
                && state_only(&a.guard)
                && a.updates.iter().all(|u| state_only(&u.value))
                && a.params.iter().all(|p| p.ty == IRType::Int)
                && a.body_kind.require_atomic_body().is_ok()
        })
        || !properties.iter().all(|p| state_only(p))
        || !properties.iter().any(|p| matches!(p, IRExpr::Forall{domain:IRType::Entity{..},body,..} if matches!(body.as_ref(), IRExpr::Forall{domain:IRType::Int,..})))
    {
        return None;
    }
    let _saved = SavedObligations::take();
    let solver = AbideSolver::new();
    let budget = if config.bmc_timeout_ms == 0 {
        5000
    } else {
        config.bmc_timeout_ms.min(5000)
    };
    solver.set_timeout(budget.min(500));
    let search = Search {
        system,
        entity,
        properties,
        solver,
        deadline: Instant::now() + Duration::from_millis(budget),
    };
    let result = search
        .initial(pool.clone())
        .and_then(|state| search.check(&state, system.bound()));
    Some(result == Some(true))
}

fn dispatches(command: &IRSystemAction, entity: &IREntity) -> bool {
    let [IRAction::Choose {
        var,
        entity: name,
        ops,
        ..
    }] = command.body.as_slice()
    else {
        return false;
    };
    let [IRAction::Apply {
        target,
        transition,
        refs,
        ..
    }] = ops.as_slice()
    else {
        return false;
    };
    name == &entity.name
        && target == var
        && refs.is_empty()
        && entity.transitions.iter().any(|a| a.name == *transition)
}

fn state_only(expr: &IRExpr) -> bool {
    match expr {
        IRExpr::Forall {
            domain: IRType::Int,
            ..
        }
        | IRExpr::Forall {
            domain: IRType::Entity { .. },
            ..
        }
        | IRExpr::Var { .. }
        | IRExpr::Lit { .. }
        | IRExpr::Field { .. }
        | IRExpr::Index { .. }
        | IRExpr::BinOp { .. }
        | IRExpr::Card { .. }
        | IRExpr::UnOp { .. }
        | IRExpr::IfElse { .. }
        | IRExpr::SeqLit { .. }
        | IRExpr::MapUpdate { .. }
        | IRExpr::App { .. } => (),
        _ => {
            return false;
        }
    }
    let mut valid = true;
    expr.for_each_child(&mut |c| valid &= state_only(c));
    valid
}

struct Search<'a> {
    system: &'a TransitionSystemSpec<'a>,
    entity: &'a IREntity,
    properties: Vec<&'a IRExpr>,
    solver: AbideSolver,
    deadline: Instant,
}

impl Search<'_> {
    fn context<'a>(
        &'a self,
        pool: &'a SlotPool,
        empty: &'a HashMap<String, String>,
    ) -> SlotEncodeCtx<'a> {
        SlotEncodeCtx {
            pool,
            vctx: self.system.vctx,
            entity: &self.entity.name,
            slot: 0,
            params: HashMap::new(),
            bindings: HashMap::new(),
            system_name: "",
            entity_param_types: empty,
            store_param_types: empty,
        }
    }

    fn initial(&self, mut pool: SlotPool) -> Option<SlotPool> {
        let name = &self.entity.name;
        *pool.active_vars.get_mut(&(name.clone(), 0))?.first_mut()? = smt::bool_val(true);
        for f in &self.entity.fields {
            // An unconstrained field keeps its original symbolic value.
            let Some(value) = &f.default else { continue };
            if f.initial_constraint.is_some() || !crate::verify::encode::is_closed_value(value) {
                return None;
            }
            let initial = try_encode_field_default_expr(
                &self.context(&pool, &HashMap::new()),
                value,
                &f.ty,
                0,
            )
            .ok()?;
            *pool
                .field_vars
                .get_mut(&(name.clone(), 0, f.name.clone()))?
                .first_mut()? = initial;
        }
        Some(pool)
    }

    fn check(&self, pool: &SlotPool, remaining: usize) -> Option<bool> {
        if Instant::now() >= self.deadline {
            return None;
        }
        let vctx = self.system.vctx;
        let predicates = self
            .properties
            .iter()
            .map(|p| {
                property::encode_property_at_step(
                    pool,
                    vctx,
                    &vctx.defs,
                    p,
                    0,
                    self.system.store_ranges(),
                    self.system.relevant_systems(),
                )
            })
            .collect::<Result<Vec<_>, _>>()
            .ok()?;
        self.solver.push();
        self.solver.assert(smt::bool_not(&smt::bool_and(
            &predicates.iter().collect::<Vec<_>>(),
        )));
        let result = self.solver.check();
        self.solver.pop();
        if result != SatResult::Unsat {
            return Some(false);
        }
        if remaining == 0 {
            return Some(true);
        }
        for action in &self.entity.transitions {
            let empty = HashMap::new();
            let mut ctx = self.context(pool, &empty);
            for param in &action.params {
                let x = smt::dynamic_fresh("path_arg", &smt::sort_int());
                ctx.params
                    .insert(param.name.clone(), SmtValue::Int(smt::dynamic_as_int(&x)?));
            }
            let effects = action_effects(&ctx, self.entity, action, 0).ok()?;
            self.solver.push();
            for condition in effects.conjuncts {
                self.solver.assert(condition);
            }
            if self.solver.check() != SatResult::Unsat {
                let mut next = pool.clone();
                for (field, value) in effects.values {
                    *next
                        .field_vars
                        .get_mut(&(self.entity.name.clone(), 0, field))?
                        .first_mut()? = value;
                }
                if !self.check(&next, remaining - 1)? {
                    return Some(false);
                }
            }
            self.solver.pop();
        }
        Some(true)
    }
}

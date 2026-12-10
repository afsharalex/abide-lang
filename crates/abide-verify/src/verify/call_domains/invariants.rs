//! Candidate elimination for a conjunction of state predicates. Candidates
//! become usable only after both initiation and joint consecution are UNSAT.
use super::*;
use crate::ir::types::IRType;

// Auxiliary queries share native term construction with the enclosing proof.
// Keep all of its pending definedness obligations across every early return.
struct SavedObligations {
    operations: Vec<(Bool, String)>,
    calls: Vec<(Bool, String)>,
    divisors: Vec<(Bool, smt::SmtValue)>,
}

impl SavedObligations {
    fn take() -> Self {
        Self {
            operations: take(),
            calls: super::super::property::take_prop_precondition_obligations(),
            divisors: super::super::property::take_prop_div_obligations(),
        }
    }
}

impl Drop for SavedObligations {
    fn drop(&mut self) {
        use super::super::property;
        take();
        property::take_prop_precondition_obligations();
        property::take_prop_div_obligations();
        restore(std::mem::take(&mut self.operations));
        for (condition, name) in self.calls.drain(..) {
            property::record_prop_precondition_obligation(condition, name);
        }
        for (guard, divisor) in self.divisors.drain(..) {
            property::record_prop_div_obligation(guard, divisor);
        }
    }
}

fn state_expression(expr: &IRExpr) -> bool {
    if !matches!(
        expr,
        IRExpr::Lit { .. }
            | IRExpr::Var { .. }
            | IRExpr::Ctor { .. }
            | IRExpr::BinOp { .. }
            | IRExpr::UnOp { .. }
            | IRExpr::Forall { .. }
            | IRExpr::Exists { .. }
            | IRExpr::Field { .. }
    ) {
        return false;
    }
    let mut valid = true;
    expr.for_each_child(&mut |child| valid &= state_expression(child));
    valid
}

fn field(base: &IRExpr, name: &str, ty: &IRType) -> IRExpr {
    IRExpr::Field {
        expr: Box::new(base.clone()),
        field: name.to_owned(),
        ty: ty.clone(),
        span: None,
    }
}

fn propose(value: IRExpr, default: IRExpr, ty: &IRType, out: &mut Vec<IRExpr>) {
    let comparison = |op: &str, right: IRExpr| IRExpr::BinOp {
        op: op.into(),
        left: Box::new(value.clone()),
        right: Box::new(right),
        ty: IRType::Bool,
        span: None,
    };
    match ty {
        IRType::Record { fields, .. } => {
            for member in fields {
                propose(
                    field(&value, &member.name, &member.ty),
                    field(&default, &member.name, &member.ty),
                    &member.ty,
                    out,
                );
            }
        }
        IRType::Enum { name, variants } if !smt::enum_has_payload(ty) => {
            for variant in variants {
                out.push(comparison(
                    "OpNEq",
                    IRExpr::Ctor {
                        enum_name: name.clone(),
                        ctor: variant.name.clone(),
                        args: vec![],
                        span: None,
                    },
                ));
            }
        }
        _ => out.push(comparison("OpEq", default)),
    }
}

pub(super) fn defaults(system: &TransitionSystemSpec<'_>) -> Vec<IRExpr> {
    // This accelerator targets compound stores. Existing scalar-domain proofs
    // avoid an additional discovery query.
    if !system.relevant_entities().iter().any(|entity| {
        entity
            .fields
            .iter()
            .any(|field| field.default.is_some() && matches!(field.ty, IRType::Record { .. }))
    }) {
        return Vec::new();
    }
    let mut candidates = Vec::new();
    for entity in system.relevant_entities() {
        let var = "__abide_candidate_receiver";
        let domain = IRType::Entity {
            name: entity.name.clone(),
        };
        let receiver = IRExpr::Var {
            name: var.into(),
            ty: domain.clone(),
            span: None,
        };
        if system
            .store_ranges()
            .values()
            .any(|range| range.entity_type == entity.name && range.min_active > 0)
        {
            candidates.push(IRExpr::Exists {
                var: var.into(),
                domain: domain.clone(),
                body: Box::new(IRExpr::Lit {
                    ty: IRType::Bool,
                    value: crate::ir::types::LitVal::Bool { value: true },
                    span: None,
                }),
                span: None,
            });
        }
        for member in &entity.fields {
            let boolean = IRExpr::Lit {
                ty: IRType::Bool,
                value: crate::ir::types::LitVal::Bool { value: false },
                span: None,
            };
            let default = match (&member.ty, &member.default) {
                (IRType::Bool, default) => default.as_ref().unwrap_or(&boolean),
                (IRType::Record { .. } | IRType::Enum { .. }, Some(default)) => default,
                _ => continue,
            };
            // Only closed data participates in field comparisons. A partial or
            // state-dependent initializer must never stand in for a constant.
            let resolved;
            let default = if super::super::encode::is_closed_value(default) {
                default
            } else if let IRExpr::Var { name, .. } = default {
                let Some(value) = system.vctx.defs.nullary_data_value(name) else {
                    continue;
                };
                resolved = value;
                &resolved
            } else {
                continue;
            };
            let mut parts = Vec::new();
            propose(
                field(&receiver, &member.name, &member.ty),
                default.clone(),
                &member.ty,
                &mut parts,
            );
            candidates.extend(parts.into_iter().map(|body| IRExpr::Forall {
                var: var.into(),
                domain: domain.clone(),
                body: Box::new(body),
                span: None,
            }));
        }
    }
    candidates
}

pub(in crate::verify) fn established(
    system: &TransitionSystemSpec<'_>,
    config: &VerifyConfig,
    step: &TransitionSmtEncoding<'_>,
    candidates: Vec<IRExpr>,
) -> Option<Vec<IRExpr>> {
    if candidates.is_empty() || !system.assumptions().extern_assume_exprs().is_empty() {
        return None;
    }
    // A previously successful list is only a proposal. Repeat initiation and
    // consecution against this exact scope, even on an identical source block.
    let seed = system.vctx.invariant_candidates.borrow();
    let proposed = seed
        .as_ref()
        .filter(|(previous, _)| previous == &candidates)
        .map_or(candidates.as_slice(), |(_, survivors)| survivors.as_slice())
        .to_vec();
    drop(seed);
    let _saved = SavedObligations::take();
    let initial = TransitionSmtEncoding::for_prefix_probe(system.clone(), 0).ok()?;
    let initial_domains = take();
    if !super::super::property::take_prop_precondition_obligations().is_empty()
        || !super::super::property::take_prop_div_obligations().is_empty()
    {
        return None;
    }
    let mut facts = Vec::new();
    for expr in proposed {
        let predicate = std::slice::from_ref(&expr);
        let (Some(base), Some(before), Some(after)) = (
            invariant_predicate(system, &initial, predicate, 0),
            invariant_predicate(system, step, predicate, 0),
            invariant_predicate(system, step, predicate, 1),
        ) else {
            continue;
        };
        facts.push((expr, base, before, after));
    }
    let budget = if config.bmc_timeout_ms == 0 {
        1000
    } else {
        config.bmc_timeout_ms.min(1000)
    };
    let initial_solver = super::super::bmc_solver(config, &initial);
    initial_solver.set_timeout(budget);
    if !matches!(
        batch_result(&initial_solver, &initial_domains),
        SatResult::Unsat
    ) {
        return None;
    }
    let transition = AbideSolver::new();
    transition.set_timeout(budget);
    for c in step
        .domain_constraints()
        .iter()
        .chain(&step.fire_tracking().constraints)
    {
        transition.assert(c);
    }
    for inductive in [false, true] {
        let solver = if inductive {
            &transition
        } else {
            &initial_solver
        };
        loop {
            if facts.is_empty() {
                return None;
            }
            solver.push();
            if inductive {
                for (_, _, before, _) in &facts {
                    solver.assert(before);
                }
            }
            let conclusions = facts
                .iter()
                .map(|(_, base, _, after)| if inductive { after } else { base })
                .collect::<Vec<_>>();
            let keep = retained_conclusions(solver, &conclusions);
            solver.pop();
            let keep = keep?;
            if keep.iter().all(|value| *value) {
                break;
            }
            let mut retained = keep.into_iter();
            facts.retain(|_| retained.next() == Some(true));
        }
    }
    let survivors: Vec<_> = facts.into_iter().map(|(expr, _, _, _)| expr).collect();
    *system.vctx.invariant_candidates.borrow_mut() = Some((candidates, survivors.clone()));
    Some(survivors)
}

// A mixed array/datatype query may be incomplete even when the solver can
// establish its conjuncts separately. A single undecidable candidate is
// removed; preservation is then rechecked without it as a premise.
fn retained_conclusions(solver: &AbideSolver, conclusions: &[&Bool]) -> Option<Vec<bool>> {
    solver.push();
    solver.assert(smt::bool_not(&smt::bool_and(conclusions)));
    let verdict = solver.check();
    let countermodel = if verdict == SatResult::Sat {
        solver.get_model().map(|model| {
            conclusions
                .iter()
                .map(|value| model.eval(*value, true).and_then(|v| v.as_bool()) == Some(true))
                .collect::<Vec<_>>()
        })
    } else {
        None
    };
    solver.pop();
    match verdict {
        SatResult::Unsat => Some(vec![true; conclusions.len()]),
        SatResult::Sat => countermodel.filter(|keep| keep.contains(&false)),
        SatResult::Error(_) => None,
        SatResult::Unknown(reason)
            if reason.eq_ignore_ascii_case("INCOMPLETE") && conclusions.len() > 1 =>
        {
            let (first, second) = conclusions.split_at(conclusions.len() / 2);
            let mut keep = retained_conclusions(solver, first)?;
            keep.extend(retained_conclusions(solver, second)?);
            Some(keep)
        }
        SatResult::Unknown(_) => Some(vec![false; conclusions.len()]),
    }
}

/// Strengthen the bounded query only with predicates certified for this exact
/// initialized state space and transition relation. The original query (all
/// assertions, including nested temporal ones) still decides the verdict.
pub(in crate::verify) fn strengthen(
    safety: &super::super::transition::TransitionSafetySpec<'_>,
    config: &VerifyConfig,
    encoding: &TransitionSmtEncoding<'_>,
    solver: &AbideSolver,
) {
    let _saved = SavedObligations::take();
    let system = safety.system();
    if system.bound() < 3 {
        return;
    }
    let mut candidates = Vec::new();
    if safety.step_properties().len() > 1 {
        candidates.extend(
            safety
                .step_properties()
                .iter()
                .filter(|expr| {
                    state_expression(expr)
                        && super::super::find_unsupported_scene_expr(expr).is_none()
                })
                .cloned(),
        );
    }
    if operation_map_reads(system.ir) {
        candidates.extend(defaults(system));
    }
    if candidates.is_empty() {
        return;
    }
    let Ok(step) = TransitionSmtEncoding::for_prefix_probe(system.clone(), 1) else {
        return;
    };
    let Some(facts) = established(system, config, &step, candidates) else {
        return;
    };
    for pos in 0..=system.bound() {
        if let Some(predicate) = invariant_predicate(system, encoding, &facts, pos) {
            solver.assert(predicate);
        }
    }
}

//! Receiver-preserving entity adapters for the shared exact evaluator.
use super::*;

pub(super) const RECEIVER: &str = "$process_receiver";

pub(super) fn scope_name(entity: &str) -> String {
    format!("$entity::{entity}")
}

pub(super) fn install<'a>(
    ir: &'a IRProgram,
    defs: &defenv::DefEnv,
    model: &mut ExplicitModel<'a>,
    state: &mut ExplicitState,
    slots_per_entity: usize,
    capacities: &HashMap<String, usize>,
) -> Result<(), String> {
    for entity in &ir.entities {
        let slots = capacities
            .get(&entity.name)
            .copied()
            .unwrap_or(slots_per_entity);
        let mut spec = build_entity_spec(entity, slots, None, defs, false)?;
        // Atomic applications check entity `requires` with the same sound
        // helper expansion as system `requires`.
        for transition in spec.transitions.values_mut() {
            for requirement in &mut transition.to_mut().preconditions {
                expand_entity_state_expr(requirement, defs)?;
            }
        }
        let slots = (0..spec.slot_count)
            .map(|slot| {
                Ok(ExplicitEntitySlotState {
                    active: false,
                    values: inactive_slot_placeholder_values(&spec, slot)?,
                })
            })
            .collect::<Result<Vec<_>, String>>()?;
        model
            .entity_indices
            .insert(entity.name.clone(), model.entity_specs.len());
        model.entity_specs.push(spec);
        state.entity_slots.push(slots);
        for transition in &entity.transitions {
            if transition
                .params
                .iter()
                .any(|p| entity.fields.iter().any(|f| f.name == p.name))
                || transition
                    .refs
                    .iter()
                    .any(|p| entity.fields.iter().any(|f| f.name == p.name))
            {
                return Err(
                    "entity process parameters shadowing shared fields are not supported yet"
                        .into(),
                );
            }
            let receiver_type = IRType::Entity {
                name: entity.name.clone(),
            };
            let receiver = IRExpr::Var {
                name: RECEIVER.into(),
                ty: receiver_type.clone(),
                span: None,
            };
            let bind = |mut expr: IRExpr| -> Result<IRExpr, String> {
                for field in &entity.fields {
                    expr = defenv::substitute_var(
                        expr,
                        &field.name,
                        &IRExpr::Field {
                            expr: Box::new(receiver.clone()),
                            field: field.name.clone(),
                            ty: field.ty.clone(),
                            span: None,
                        },
                    );
                }
                expand_entity_state_expr(&mut expr, defs)?;
                Ok(expr)
            };
            let body = match transition.body_kind {
                OperationBodyKind::Process => transition
                    .process_body
                    .as_ref()
                    .ok_or("entity process has no preserved implementation")?
                    .iter()
                    .cloned()
                    .map(&bind)
                    .map(|expr| expr.map(|expr| IRAction::ExprStmt { expr }))
                    .collect::<Result<Vec<_>, _>>()?,
                OperationBodyKind::Atomic => {
                    if transition.process_body.is_some() {
                        return Err("atomic entity carries an invalid process body".into());
                    }
                    transition
                        .updates
                        .iter()
                        .map(|update| {
                            let target = IRExpr::Prime {
                                expr: Box::new(IRExpr::Var {
                                    name: update.field.clone(),
                                    ty: IRType::Int,
                                    span: None,
                                }),
                                span: None,
                            };
                            bind(IRExpr::BinOp {
                                op: "OpEq".into(),
                                left: Box::new(target),
                                right: Box::new(update.value.clone()),
                                ty: IRType::Bool,
                                span: None,
                            })
                            .map(|expr| IRAction::ExprStmt { expr })
                        })
                        .collect::<Result<Vec<_>, _>>()?
                }
            };
            validate_straight_line(&process_boundaries(&body))?;
            let mut params = vec![IRTransParam {
                name: RECEIVER.into(),
                ty: receiver_type,
            }];
            params.extend(transition.refs.iter().map(|r| IRTransParam {
                name: r.name.clone(),
                ty: IRType::Entity {
                    name: r.entity.clone(),
                },
            }));
            params.extend(transition.params.clone());
            let system = scope_name(&entity.name);
            model
                .step_indices
                .insert((system.clone(), transition.name.clone()), model.steps.len());
            model.steps.push(ExplicitStepRef {
                system,
                external: false,
                store_param_count: 0,
                return_type: None,
                step: Cow::Owned(IRSystemAction {
                    body_kind: transition.body_kind,
                    preconditions: transition
                        .preconditions
                        .iter()
                        .cloned()
                        .map(&bind)
                        .collect::<Result<Vec<_>, _>>()?,
                    param_domains: transition
                        .param_domains
                        .iter()
                        .cloned()
                        .map(&bind)
                        .collect::<Result<Vec<_>, _>>()?,
                    name: transition.name.clone(),
                    params,
                    guard: bind(transition.guard.clone())?,
                    body,
                    // Split primed fields into completion locals before
                    // binding the remaining (admission) fields to the receiver.
                    postcondition: transition
                        .postcondition
                        .as_ref()
                        .map(|post| {
                            crate::verify::postconditions::split_states(post)
                                .and_then(|(post, _)| bind(post))
                        })
                        .transpose()?,
                    return_expr: None,
                }),
            });
        }
    }
    Ok(())
}

//! Explicit finite bounded route. Legacy dispatch never runs after selection.
mod engine;
mod lower;
mod validate;
use super::{
    op, BackendDiagnostic, TrustedAssumption, VerificationErrorCategory, VerificationPhase,
    VerificationResult, VerifyConfig,
};
use crate::ir::types::{IRProgram, IRVerify};
use lower::{FieldOrigin, Provenance};
use sequent_core::bmc::{Bmc, Step, Trace};
use sequent_core::execution::{Backend, Budget, CancelToken, RunError};
use sequent_core::finite::{Item, Value};
use sequent_core::{Outcome, Status};
use std::collections::BTreeMap;
use std::time::{Duration, Instant};

pub(super) fn check(ir: &IRProgram, block: &IRVerify, config: &VerifyConfig) -> VerificationResult {
    let start = Instant::now();
    match run(ir, block, config, start) {
        Ok(result) => result,
        Err(error) => {
            let category = match &error {
                RunError::Unsupported(_) => VerificationErrorCategory::Unsupported,
                RunError::Timeout => VerificationErrorCategory::Timeout,
                RunError::InconsistentInitial => {
                    return super::inconsistent_initial_state(block, "finite BMC / Z3")
                }
                RunError::SolverUnknown(_) => VerificationErrorCategory::SolverUnknown,
                RunError::Engine(_) | RunError::InvalidWitness(_) => {
                    VerificationErrorCategory::Internal
                }
                RunError::Cancelled => {
                    return VerificationResult::Unprovable {
                        assumptions: Vec::new(),
                        name: block.name.clone(),
                        hint: "finite BMC was cancelled".into(),
                        span: block.span,
                        file: block.file.clone(),
                    }
                }
            };
            VerificationResult::VerificationError {
                name: block.name.clone(),
                category,
                phase: VerificationPhase::Verification,
                backend: "finite BMC / Z3".into(),
                reason: format!("{error:?}"),
                completed_results: vec![],
                span: block.span,
                file: block.file.clone(),
            }
        }
    }
}
fn run(
    ir: &IRProgram,
    block: &IRVerify,
    config: &VerifyConfig,
    start: Instant,
) -> Result<VerificationResult, RunError> {
    if config.unbounded_only {
        return Err(RunError::Unsupported(
            "finite BMC cannot produce an unbounded proof".into(),
        ));
    }
    if config.witness_semantics != super::WitnessSemantics::Operational {
        return Err(RunError::Unsupported(
            "finite BMC requires operational witnesses".into(),
        ));
    }
    let item = lower::lower(ir, block)?;
    let (_, _, bound, _) = super::compute_verify_scope(ir, block);
    let timeout = |ms| {
        if ms == 0 {
            None
        } else {
            Some(Duration::from_millis(ms))
        }
    };
    let budget = Budget {
        max_depth: bound,
        check_timeout: timeout(config.bmc_timeout_ms),
        wall_timeout: timeout(config.overall_timeout_ms)
            .map(|limit| limit.saturating_sub(start.elapsed())),
    };
    let outcome: Outcome<_, _> = Bmc(engine::Z3Engine)
        .solve(&item, budget, &CancelToken::default())?
        .into();
    let mut assumptions = super::verify_assumptions(ir, block);
    for store in &item.provenance().stores {
        assumptions.push(TrustedAssumption::FiniteStoreScope {
            store: store.name.clone(),
            entity: store.entity_type.clone(),
            min_active: usize::try_from(store.lo)
                .map_err(|_| RunError::Engine("invalid store minimum".into()))?,
            capacity: usize::try_from(store.hi)
                .map_err(|_| RunError::Engine("invalid store capacity".into()))?,
        });
    }
    let depth = outcome
        .depth()
        .ok_or_else(|| RunError::Engine("bounded result missing depth".into()))?;
    let time_ms = super::elapsed_ms(&start);
    match outcome.status() {
        Status::Checked => Ok(VerificationResult::Checked {
            name: block.name.clone(),
            depth,
            method: Some("finite BMC / Z3".into()),
            time_ms,
            assumptions,
            backend_diagnostics: vec![BackendDiagnostic {
                backend: "finite BMC / Z3".into(),
                phase: "bounded_safety".into(),
                severity: "info".into(),
                message: format!(
                    "{}: checked every prefix through depth {depth}",
                    item.provenance().obligation.as_str()
                ),
            }],
            span: block.span,
            file: block.file.clone(),
        }),
        Status::Counterexample | Status::Deadlock => {
            let trace = outcome
                .evidence()
                .ok_or_else(|| RunError::InvalidWitness("missing finite witness".into()))?;
            let behavior = behavior(&item, trace)?;
            let deadlock = outcome.status() == Status::Deadlock;
            let witness = if deadlock {
                op::OperationalWitness::deadlock(behavior)
            } else {
                op::OperationalWitness::counterexample(behavior)
            }
            .map_err(|e| RunError::InvalidWitness(e.to_string()))?;
            let replay = if deadlock {
                None
            } else {
                let replay = super::replay_counterexample_witness(ir, block, &witness);
                if !replay.checked || !replay.property_violated {
                    return Err(RunError::InvalidWitness(format!(
                        "source replay did not confirm the violation: {replay:?}"
                    )));
                }
                Some(replay)
            };
            let evidence =
                Some(super::operational_evidence(witness).map_err(RunError::InvalidWitness)?);
            if deadlock {
                Ok(VerificationResult::Deadlock{name:block.name.clone(),evidence,evidence_extraction_error:None,step:depth,reason:"finite BMC found a reachable state with no enabled transition; concrete replay validated the deadlock".into(),event_diagnostics:vec![],assumptions,span:block.span,file:block.file.clone()})
            } else {
                Ok(VerificationResult::Counterexample {
                    name: block.name.clone(),
                    evidence,
                    replay,
                    evidence_extraction_error: None,
                    assumptions,
                    span: block.span,
                    file: block.file.clone(),
                })
            }
        }
        other => Err(RunError::Engine(format!(
            "unexpected finite outcome {other:?}"
        ))),
    }
}
fn witness_value(item: &Item<Provenance>, value: Value) -> Result<op::WitnessValue, RunError> {
    match value {
        Value::Bool(b) => Ok(op::WitnessValue::Bool(b)),
        Value::Enum { domain, variant } => {
            let declaration = item
                .specification()
                .enums
                .get(domain.0)
                .ok_or_else(|| RunError::InvalidWitness("unknown enum domain".into()))?;
            let name = declaration
                .variants
                .get(variant)
                .ok_or_else(|| RunError::InvalidWitness("unknown enum variant".into()))?;
            Ok(op::WitnessValue::EnumVariant {
                enum_name: declaration.name.clone(),
                variant: name.clone(),
                fields: BTreeMap::new(),
            })
        }
    }
}
fn behavior(item: &Item<Provenance>, trace: &Trace) -> Result<op::Behavior, RunError> {
    let invalid = |e: abide_witness::op::ValidationError| RunError::InvalidWitness(e.to_string());
    let mut behavior = op::Behavior::builder();
    for state in &trace.states {
        let mut out = op::State::builder();
        let mut entities: BTreeMap<(String, usize), (bool, BTreeMap<String, op::WitnessValue>)> =
            BTreeMap::new();
        for (value, origin) in state.iter().zip(&item.provenance().fields) {
            match origin {
                FieldOrigin::System { system, field } => {
                    out = out.system_field(
                        system.clone(),
                        field.clone(),
                        witness_value(item, *value)?,
                    )
                }
                FieldOrigin::Active { entity, slot } => {
                    let Value::Bool(active) = value else {
                        return Err(RunError::InvalidWitness("nonboolean active flag".into()));
                    };
                    entities.entry((entity.clone(), *slot)).or_default().0 = *active;
                }
                FieldOrigin::Entity {
                    entity,
                    slot,
                    field,
                } => {
                    entities
                        .entry((entity.clone(), *slot))
                        .or_default()
                        .1
                        .insert(field.clone(), witness_value(item, *value)?);
                }
            }
        }
        for ((entity, slot), (active, fields)) in entities {
            let mut builder = op::EntityState::builder(active);
            for (name, value) in fields {
                builder = builder.field(name, value);
            }
            out = out.entity_slot(op::EntitySlotRef::new(entity, slot), builder.build());
        }
        behavior = behavior.state(out.build());
    }
    for (index, step) in trace.steps.iter().enumerate() {
        let mut transition = op::Transition::builder();
        match step {
            Step::Stutter => {
                transition = transition.observation(
                    op::TransitionObservation::new("stutter", op::WitnessValue::Bool(true))
                        .map_err(invalid)?,
                )
            }
            Step::Transition(id) => {
                let event =
                    item.provenance().events.get(id.0).ok_or_else(|| {
                        RunError::InvalidWitness("unknown source transition".into())
                    })?;
                let mut atomic = op::AtomicStep::builder(
                    op::AtomicStepId::new(format!("{}::{}#{index}", event.system, event.command))
                        .map_err(invalid)?,
                    event.system.clone(),
                    event.command.clone(),
                )
                .step_name(event.command.clone());
                for (binder, entity, slot) in &event.choices {
                    atomic = atomic.choice(op::Choice::Choose {
                        binder: binder.clone(),
                        selected: op::EntitySlotRef::new(entity.clone(), *slot),
                    });
                }
                transition = transition.atomic_step(atomic.build().map_err(invalid)?);
            }
        }
        behavior = behavior.transition(transition.build().map_err(invalid)?);
    }
    behavior.build().map_err(invalid)
}

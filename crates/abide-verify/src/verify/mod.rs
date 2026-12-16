//! Verification backend — connects Abide IR to SMT and CHC backends.
//!
//! Architecture:
//! - `smt`: Z3 value types, sort mapping, collection array support
//! - `context`: `VerifyContext` (variant IDs, field metadata, entity pool info)
//! - `harness`: Multi-slot entity pools, action/event/collection encoding
//! - `chc`: CHC backend routing (separate from ordinary SMT selection)
//! - `ic3`: IC3/PDR via CHC backends (Spacer is the current reference path)
//! - `transition`: backend-neutral transition obligations routed to the current CHC backend
//! - `defenv`: Definition environment for pred/prop/fn expansion
//! - `mod`: Tiered dispatch (`verify_all`), property encoding, counterexample extraction

mod call_domains;
pub mod chc;
mod collections;
pub mod context;
pub mod defenv;
mod explicit;
mod finite_bmc;
mod float_route;
pub use float_route::program_uses_float;
pub mod harness;
pub mod ic3;
#[cfg_attr(not(test), allow(dead_code))]
mod ltl;
mod quantified_lasso;
pub mod smt;
mod sygus;
mod temporal;
// Experimental Alloy/Pardinus-style temporal relational core.
//
// This module is compiled but not currently routed by production verification.
// It appears to have been built as a future relation-native temporal solver
// lane; wiring it into dispatch needs a dedicated semantics/parity bead.
#[cfg_attr(not(test), allow(dead_code))]
mod temporal_relational;
pub mod transition;
pub use explicit::process::{
    check_process_contracts, execute_process_schedule, execute_process_schedule_in_scene,
    execute_process_schedule_with_config, operation_footprints, replay_process_schedule, FieldRef,
    Footprint, NoTransition, ProcessContractOutcome, ProcessContractScope, ProcessErrorKind,
    ProcessEvent, ProcessEventKind, ProcessExecutionConfig, ProcessExecutionError,
    ProcessInstances, ProcessInvocation, ProcessRoot, ProcessScheduleStep, ProcessScopeLimit,
    ProcessTrace,
};
pub use explicit::{
    explore_verify_state_space, ContractFault, ExplicitStateSpace, ExplicitStateSpaceStoreBound,
    ExplicitStateSpaceTransition,
};
#[allow(clippy::wildcard_imports)]
use temporal::*;
pub use temporal::{export_verify_temporal_formulas, TemporalFormulaExport, VerifyTemporalExport};
pub mod postconditions;
mod preflight;
mod recursive;
pub use recursive::required_function_names;
mod summaries;
mod walkers;
#[allow(clippy::wildcard_imports)]
use walkers::*;
mod scope;
pub use scope::VerifyStoreLayout;
#[allow(clippy::wildcard_imports)]
use scope::*;
mod encode;
#[allow(clippy::wildcard_imports)]
use encode::*;
mod computation;
mod exact_helpers;
mod fn_verify;
#[allow(clippy::wildcard_imports)]
use fn_verify::*;
mod literal;
mod property;
#[allow(clippy::wildcard_imports)]
use property::*;
#[cfg_attr(not(test), allow(dead_code))]
mod relation_sat;
mod theorem;
#[allow(clippy::wildcard_imports)]
use theorem::*;
mod scene;
#[allow(clippy::wildcard_imports)]
use scene::*;
mod obligation;
mod relational;
pub mod solver;
#[cfg_attr(not(test), allow(dead_code))]
mod support;
mod unused_reference;

#[cfg(test)]
mod unsupported_corpus;

pub use obligation::{
    analyze_verification_dependency_graph, classify_verification_parallel_lanes,
    collect_verification_obligations, execute_verification_lane_plan,
    execute_verification_lane_plan_with_events, schedule_verification_obligations,
    VerificationConcurrencyBlocker, VerificationDependencyEdge, VerificationDependencyGraph,
    VerificationDependencyKind, VerificationExecutionMode, VerificationExecutionOutcome,
    VerificationExecutionResult, VerificationLaneConcurrency, VerificationObligation,
    VerificationObligationDependency, VerificationObligationId, VerificationObligationKind,
    VerificationObligationResultKind, VerificationParallelLane, VerificationParallelLanePlan,
    VerificationSchedule, VerificationScheduleStep, VerificationSchedulerEvent,
    VerificationSchedulerPolicy, VerificationSchedulingMode, VerificationTrustPolicy,
};

use std::collections::{HashMap, HashSet};
use std::fmt;
use std::panic::{self, AssertUnwindSafe};
use std::path::Path;
use std::str::FromStr;
use std::thread;
use std::time::{Duration, Instant};

use abide_core::diagnostic::Diagnostic;
use abide_witness::{op, rel, Countermodel, EvidenceEnvelope, ProofArtifactRef, WitnessEnvelope};
use serde::{Deserialize, Serialize};

use self::smt::{AbideSolver, Bool, SatResult};

use crate::ir::types::{
    IRAction, IRAssumptionSet, IRExpr, IRFunction, IRProgram, IRStutterProvenance, IRSystem,
    IRTheorem, IRType, IRVerify, IRVerifySystem,
};

pub use self::chc::ChcSelection;
use self::context::VerifyContext;
use self::harness::{
    create_slot_pool_with_systems, domain_constraints, initial_active_slots_with_store_ranges,
    initial_state_constraints_with_store_ranges, store_active_cardinality_constraints,
    try_initial_field_constraints, SlotPool,
};
use self::smt::SmtValue;
use self::solver::{
    active_solver_family, is_solver_family_available, set_active_solver_family, SolverFamily,
};
// ── Verification results ────────────────────────────────────────────

/// Per-event fairness analysis for lasso counterexamples.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum FairnessStatus {
    /// Event was enabled in the loop AND fired at some loop step.
    EnabledAndFired,
    /// Event was enabled in the loop but NEVER fired — starved.
    EnabledButStarved,
    /// Event was never enabled at any loop step.
    NeverEnabled,
}

/// Weak or strong fairness annotation on a fair event.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum FairnessKind {
    /// `assume { fair Sys::cmd }`.
    Weak,
    /// `assume { strong fair Sys::cmd }`.
    Strong,
}

/// Fairness analysis for a single event in a lasso counterexample.
///
/// The invocation a return-claim counterexample keeps pending: its id in the
/// counterexample's invocation records, and its operation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PendingInvocation {
    pub invocation: usize,
    pub system: String,
    pub command: String,
}

/// Attached to liveness counterexamples so users can see *why* a
/// fairness assumption did or did not save the verdict.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FairnessEventAnalysis {
    pub system: String,
    pub event: String,
    pub kind: FairnessKind,
    pub status: FairnessStatus,
}

/// Per-event diagnostic for a deadlocked state.
///
/// One entry per command on the system at the deadlocked state,
/// recording why that command was not enabled (`reason`).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DeadlockEventDiag {
    pub system: String,
    pub event: String,
    pub reason: String,
}

/// An assumption that a verification verdict depends on.
///
/// Emitted as part of every verification result so users (and Invaria)
/// can audit exactly what trust the verdict relies on. This is a
/// disclosure list, not a minimization: every assumption in scope is
/// listed, including ones the solver did not strictly need. The
/// distinction matters for review.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum TrustedAssumption {
    /// Materialized entity capacity used by this proof, not an all-instance claim.
    FiniteEntityScope { entity: String, slots: usize },
    /// Explicit store population range for bounded checking.
    FiniteStoreScope {
        store: String,
        entity: String,
        min_active: usize,
        capacity: usize,
    },
    /// Default stuttering assumption.
    DefaultStutter,
    /// Stuttering assumption (`assume { stutter }`).
    Stutter,
    /// No-stutter assumption (`assume { no stutter }`).
    NoStutter,
    /// Weak fairness (`assume { fair Sys::cmd }`).
    WeakFairness { system: String, command: String },
    /// Per-tuple weak fairness for a parameterized command.
    PerTupleWeakFairness { system: String, command: String },
    /// Strong fairness (`assume { strong fair Sys::cmd }`).
    StrongFairness { system: String, command: String },
    /// Per-tuple strong fairness for a parameterized command.
    PerTupleStrongFairness { system: String, command: String },
    /// Lemma conclusion injected via `by L`.
    Lemma { name: String },
    /// Axiom taken as a trusted fact (`axiom name = expr` or `axiom name by "file"`).
    Axiom {
        name: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        proof_artifact: Option<ProofArtifactRef>,
    },
    /// Trusted assumption declared on a reachable extern boundary.
    ExternAssume { external: String, detail: String },
    /// Fairness of one scheduling target of an interleavable operation:
    /// start (from `[strong] fair Sys::op` or `[strong] fair* Sys::op`) or
    /// step (the per-invocation component of `[strong] fair* Sys::op`).
    ProcessFairness {
        system: String,
        command: String,
        target: abide_core::operation::FairTarget,
        strong: bool,
    },
    /// Scope of a process-interleaving search: transition depth (admission,
    /// every statement boundary and completion count), concurrently live
    /// root invocations, live frames per root, entity slots, the root
    /// operations the environment invokes and their argument domain.
    ProcessScope {
        transition_depth: usize,
        live_roots: usize,
        call_depth: usize,
        entity_slots: usize,
        roots: Vec<String>,
        root_arguments: String,
    },
}

/// Build the comprehensive list of assumptions in scope for a verification site.
/// This is disclosure of all assumptions that COULD affect the verdict, not a
/// solver-level trace of which ones were strictly needed. The distinction matters
/// for auditability: the user sees everything they trusted, even if some
/// assumptions were redundant for this particular proof.
pub fn build_assumptions(
    set: &crate::ir::types::IRAssumptionSet,
    by_lemmas: &[String],
) -> Vec<TrustedAssumption> {
    build_assumptions_with_axioms(set, by_lemmas, &[])
}

/// Build assumptions including trusted extern-boundary assumptions reachable
/// from the provided system roots.
pub fn build_assumptions_for_system_scope(
    ir: &crate::ir::types::IRProgram,
    roots: &[String],
    set: &crate::ir::types::IRAssumptionSet,
    by_lemmas: &[String],
) -> Vec<TrustedAssumption> {
    let mut out = build_assumptions(set, by_lemmas);
    // On an interleavable operation, `fair X` and the start component of
    // `fair* X` are start fairness: disclose the target explicitly beside
    // the step component of `fair* X`.
    let interleavable = |system: &str, command: &str| {
        ir.systems.iter().any(|s| {
            s.name == system
                && s.actions.iter().any(|a| {
                    a.name == command
                        && a.body_kind == abide_core::operation::OperationBodyKind::Process
                })
        })
    };
    for assumption in &mut out {
        let (system, command, strong) = match assumption {
            TrustedAssumption::WeakFairness { system, command } => (system, command, false),
            TrustedAssumption::StrongFairness { system, command } => (system, command, true),
            _ => continue,
        };
        if interleavable(system, command) {
            *assumption = TrustedAssumption::ProcessFairness {
                system: system.clone(),
                command: command.clone(),
                target: abide_core::operation::FairTarget::Start,
                strong,
            };
        }
    }
    out.extend(collect_extern_assumptions(ir, roots));
    out
}

/// Build assumptions including axiom names from the IR program.
pub fn build_assumptions_with_axioms(
    set: &crate::ir::types::IRAssumptionSet,
    by_lemmas: &[String],
    axioms: &[crate::ir::types::IRAxiom],
) -> Vec<TrustedAssumption> {
    let mut out = Vec::new();
    out.push(match (set.stutter, set.stutter_provenance) {
        (true, IRStutterProvenance::Default) => TrustedAssumption::DefaultStutter,
        (true, IRStutterProvenance::ExplicitStutter) => TrustedAssumption::Stutter,
        (false, IRStutterProvenance::ExplicitNoStutter) => TrustedAssumption::NoStutter,
        (true, IRStutterProvenance::ExplicitNoStutter) => TrustedAssumption::Stutter,
        (false, IRStutterProvenance::Default | IRStutterProvenance::ExplicitStutter) => {
            TrustedAssumption::NoStutter
        }
    });
    for wf in &set.weak_fair {
        let is_per_tuple = set.per_tuple.iter().any(|pt| pt == wf);
        out.push(if is_per_tuple {
            TrustedAssumption::PerTupleWeakFairness {
                system: wf.system.clone(),
                command: wf.command.clone(),
            }
        } else {
            TrustedAssumption::WeakFairness {
                system: wf.system.clone(),
                command: wf.command.clone(),
            }
        });
    }
    for sf in &set.strong_fair {
        let is_per_tuple = set.per_tuple.iter().any(|pt| pt == sf);
        out.push(if is_per_tuple {
            TrustedAssumption::PerTupleStrongFairness {
                system: sf.system.clone(),
                command: sf.command.clone(),
            }
        } else {
            TrustedAssumption::StrongFairness {
                system: sf.system.clone(),
                command: sf.command.clone(),
            }
        });
    }
    for per_tuple in &set.per_tuple {
        let already_reported = set.weak_fair.iter().any(|wf| wf == per_tuple)
            || set.strong_fair.iter().any(|sf| sf == per_tuple);
        if !already_reported {
            out.push(TrustedAssumption::PerTupleWeakFairness {
                system: per_tuple.system.clone(),
                command: per_tuple.command.clone(),
            });
        }
    }
    for fair in &set.process_fair {
        out.push(TrustedAssumption::ProcessFairness {
            system: fair.system.clone(),
            command: fair.command.clone(),
            target: fair.target,
            strong: fair.strong,
        });
    }
    for lemma in by_lemmas {
        out.push(TrustedAssumption::Lemma {
            name: lemma.clone(),
        });
    }
    out.extend(build_axiom_assumptions(axioms));
    out
}

fn build_axiom_assumptions(axioms: &[crate::ir::types::IRAxiom]) -> Vec<TrustedAssumption> {
    axioms
        .iter()
        .map(|axiom| TrustedAssumption::Axiom {
            name: axiom.name.clone(),
            proof_artifact: axiom.by_file.as_deref().and_then(|locator| {
                proof_artifact_ref_for_locator(locator, Some(&axiom.name)).ok()
            }),
        })
        .collect()
}

fn collect_extern_assumptions(
    ir: &crate::ir::types::IRProgram,
    roots: &[String],
) -> Vec<TrustedAssumption> {
    let mut out = Vec::new();
    let mut to_scan = roots.to_vec();
    let mut scanned = HashSet::new();

    while let Some(sys_name) = to_scan.pop() {
        if !scanned.insert(sys_name.clone()) {
            continue;
        }
        let Some(system) = ir.systems.iter().find(|s| s.name == sys_name) else {
            continue;
        };

        if system
            .preds
            .iter()
            .any(|pred| pred.name == "__abide_extern__marker")
        {
            for pred in &system.preds {
                if let Some(command) = pred.name.strip_prefix("__abide_extern_assume_wf__") {
                    out.push(TrustedAssumption::ExternAssume {
                        external: system.name.clone(),
                        detail: format!("WF {command}"),
                    });
                } else if let Some(command) = pred.name.strip_prefix("__abide_extern_assume_sf__") {
                    out.push(TrustedAssumption::ExternAssume {
                        external: system.name.clone(),
                        detail: format!("SF {command}"),
                    });
                } else if let Some(idx) = pred.name.strip_prefix("__abide_extern_assume_expr__") {
                    out.push(TrustedAssumption::ExternAssume {
                        external: system.name.clone(),
                        detail: format!("assume #{idx}"),
                    });
                }
            }
        }

        for step in &system.actions {
            collect_crosscall_systems(&step.body, &mut to_scan);
        }
        for lb in &system.let_bindings {
            if !to_scan.contains(&lb.system_type) {
                to_scan.push(lb.system_type.clone());
            }
        }
    }

    out
}

fn operational_evidence(witness: op::OperationalWitness) -> Result<EvidenceEnvelope, String> {
    let witness = WitnessEnvelope::operational(witness)
        .map_err(|err| format!("operational witness envelope validation failed: {err}"))?;
    EvidenceEnvelope::witness(witness)
        .map_err(|err| format!("operational witness evidence validation failed: {err}"))
}

pub fn replay_counterexample_witness(
    ir: &IRProgram,
    verify_block: &IRVerify,
    witness: &op::OperationalWitness,
) -> CounterexampleReplayReport {
    explicit::replay_counterexample_witness(ir, verify_block, witness)
}

fn relational_evidence(witness: rel::RelationalWitness) -> Result<EvidenceEnvelope, String> {
    let witness = WitnessEnvelope::relational(witness)
        .map_err(|err| format!("relational witness envelope validation failed: {err}"))?;
    EvidenceEnvelope::witness(witness)
        .map_err(|err| format!("relational witness evidence validation failed: {err}"))
}

fn materialize_relational_verify_outcome(
    ir: &IRProgram,
    verify_block: &IRVerify,
    bound: usize,
    outcome: relational::RelationalVerifyOutcome,
) -> VerificationResult {
    match outcome {
        relational::RelationalVerifyOutcome::Checked { time_ms } => VerificationResult::Checked {
            name: verify_block.name.clone(),
            depth: bound,
            method: Some("relational RustSAT".to_owned()),
            time_ms,
            assumptions: build_assumptions_for_system_scope(
                ir,
                &verify_block
                    .systems
                    .iter()
                    .map(|s| s.name.clone())
                    .collect::<Vec<_>>(),
                &verify_block.assumption_set,
                &[],
            ),
            backend_diagnostics: vec![],
            span: None,
            file: None,
        },
        relational::RelationalVerifyOutcome::Unknown { hint } => VerificationResult::Unprovable {
            assumptions: Vec::new(),
            name: verify_block.name.clone(),
            hint,
            span: if verify_block.asserts.len() == 1 {
                expr_span(&verify_block.asserts[0])
            } else {
                None
            },
            file: None,
        },
        relational::RelationalVerifyOutcome::Counterexample {
            witness,
            witness_error,
        } => {
            let (evidence, evidence_extraction_error) = match witness {
                Some(witness) => match relational_evidence(witness) {
                    Ok(evidence) => (Some(evidence), witness_error),
                    Err(err) => (None, Some(err)),
                },
                None => (None, witness_error),
            };
            VerificationResult::Counterexample {
                name: verify_block.name.clone(),
                evidence,
                replay: None,
                evidence_extraction_error,
                assumptions: build_assumptions_for_system_scope(
                    ir,
                    &verify_block
                        .systems
                        .iter()
                        .map(|s| s.name.clone())
                        .collect::<Vec<_>>(),
                    &verify_block.assumption_set,
                    &[],
                ),
                span: if verify_block.asserts.len() == 1 {
                    expr_span(&verify_block.asserts[0])
                } else {
                    None
                },
                file: None,
            }
        }
    }
}

fn countermodel_evidence(countermodel: Countermodel) -> Result<EvidenceEnvelope, String> {
    EvidenceEnvelope::countermodel(countermodel)
        .map_err(|err| format!("countermodel evidence validation failed: {err}"))
}

/// Result of re-executing a counterexample trace independently to
/// confirm the verifier's verdict.
///
/// The replay protocol is part of DDR-042 Phase 3: every reported
/// counterexample is replayed through the operational simulator (or an
/// equivalent independent engine) and the property is rechecked. A
/// `checked: true, property_violated: true` report is the strongest
/// signal — the violation is observable, not just inferred from a
/// solver model.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CounterexampleReplayReport {
    pub checked: bool,
    pub steps: usize,
    pub property_violated: bool,
    pub engine: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub error: Option<String>,
}

impl CounterexampleReplayReport {
    fn checked(steps: usize, property_violated: bool, engine: impl Into<String>) -> Self {
        Self {
            checked: true,
            steps,
            property_violated,
            engine: engine.into(),
            error: None,
        }
    }

    fn failed(steps: usize, engine: impl Into<String>, error: impl Into<String>) -> Self {
        Self {
            checked: false,
            steps,
            property_violated: false,
            engine: engine.into(),
            error: Some(error.into()),
        }
    }
}

/// Informational diagnostic attached to a [`VerificationResult`]
/// reporting a backend's outcome at one pipeline phase.
///
/// Carries the verifier phase (`bounded_safety`, `unbounded_safety`,
/// `proof_mode`, …), backend label (`Z3`, `IC3/PDR`, …), severity
/// (`info`/`warn`/`error`), and a human-readable message.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct BackendDiagnostic {
    pub phase: String,
    pub backend: String,
    pub severity: String,
    pub message: String,
}

impl BackendDiagnostic {
    fn ic3_unknown(message: String) -> Self {
        Self {
            phase: "unbounded_safety".to_owned(),
            backend: "IC3/PDR".to_owned(),
            severity: "info".to_owned(),
            message,
        }
    }

    fn proof_mode_hint() -> Self {
        Self {
            phase: "proof_mode".to_owned(),
            backend: "verify".to_owned(),
            severity: "info".to_owned(),
            message: "ordinary verify ran bounded/exploration checking; rerun with --ic3 or --unbounded-only to attempt an unbounded proof".to_owned(),
        }
    }

    /// Emitted when a fairness-based liveness property falls back to bounded
    /// checking because the unbounded IC3 liveness-to-safety proof is
    /// withheld for soundness (its weak-fairness monitor is incomplete).
    fn liveness_proof_withheld() -> Self {
        Self {
            phase: "unbounded_liveness".to_owned(),
            backend: "IC3/PDR".to_owned(),
            severity: "info".to_owned(),
            message: crate::messages::LIVENESS_IC3_PROOF_WITHHELD.to_owned(),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum VerificationErrorCategory {
    Unsupported,
    InvalidInput,
    Internal,
    Timeout,
    #[default]
    SolverUnknown,
    BackendFailure,
    /// A legal execution violates a caller obligation (`requires`, a
    /// declared parameter domain) or an `ensures`: a fault, never a
    /// disabled call and never a capability gap.
    ContractViolation,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum VerificationPhase {
    Verification,
    InitialState,
    SceneEncoding,
    SceneTransitionEncoding,
    Worker,
    #[default]
    Solver,
}

fn unknown_backend() -> String {
    "unknown".to_owned()
}

/// A completed backend verdict retained when another backend fails.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CompletedBackendResult {
    pub backend: String,
    pub result: Box<VerificationResult>,
}

/// One verifier verdict.
///
/// This is the top-level result type emitted per verification target
/// (verify/theorem/lemma/scene). Variant selection encodes both the
/// outcome and which pipeline phase produced it.
///
/// Reading the result kind alone is insufficient — the assumptions
/// list inside each variant declares the trust surface, and a
/// `Counterexample` with `replay.property_violated` is stronger than
/// one without (see [`CounterexampleReplayReport`]).
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum VerificationResult {
    /// Property proved within the disclosed assumptions and entity capacities.
    /// Behavioral induction/IC3 proofs are unbounded in time, not in entity count;
    /// explicit exhaustion covers the finite model identified by the method.
    Proved {
        name: String,
        method: String,
        time_ms: u64,
        assumptions: Vec<TrustedAssumption>,
        span: Option<crate::span::Span>,
        file: Option<String>,
    },
    /// Property accepted via a trusted proof-side mechanism rather than an
    /// internal automatic proof.
    Admitted {
        name: String,
        reason: String,
        time_ms: u64,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        evidence: Option<EvidenceEnvelope>,
        assumptions: Vec<TrustedAssumption>,
        span: Option<crate::span::Span>,
        file: Option<String>,
    },
    /// Property checked to a bounded depth (no counterexample found).
    Checked {
        name: String,
        depth: usize,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        method: Option<String>,
        time_ms: u64,
        assumptions: Vec<TrustedAssumption>,
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        backend_diagnostics: Vec<BackendDiagnostic>,
        span: Option<crate::span::Span>,
        file: Option<String>,
    },
    /// Counterexample found.
    ///
    /// For behavioral checks this remains a violating trace, with native
    /// behavioral evidence carried in `evidence`.
    ///
    /// For proof-oriented failures (for example failed lemmas), this may carry
    /// proof-side evidence such as a countermodel instead of a behavior trace.
    Counterexample {
        name: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        evidence: Option<EvidenceEnvelope>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        replay: Option<CounterexampleReplayReport>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        evidence_extraction_error: Option<String>,
        assumptions: Vec<TrustedAssumption>,
        span: Option<crate::span::Span>,
        file: Option<String>,
    },
    /// Scene passed — the scenario is satisfiable and assertions hold.
    ScenePass {
        name: String,
        time_ms: u64,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        evidence: Option<EvidenceEnvelope>,
        span: Option<crate::span::Span>,
        file: Option<String>,
    },
    /// Scene failed — the scenario is unsatisfiable or assertions violated.
    SceneFail {
        name: String,
        reason: String,
        span: Option<crate::span::Span>,
        file: Option<String>,
    },
    /// Scene could not be decided because the solver returned unknown.
    SceneUnknown {
        name: String,
        #[serde(default)]
        category: VerificationErrorCategory,
        #[serde(default)]
        phase: VerificationPhase,
        #[serde(default = "unknown_backend")]
        backend: String,
        reason: String,
        span: Option<crate::span::Span>,
        file: Option<String>,
    },
    /// Verification could not run correctly. This is not a counterexample or
    /// an unsatisfiability claim; category/phase/backend are machine-readable.
    VerificationError {
        name: String,
        category: VerificationErrorCategory,
        phase: VerificationPhase,
        backend: String,
        reason: String,
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        completed_results: Vec<CompletedBackendResult>,
        span: Option<crate::span::Span>,
        file: Option<String>,
    },
    /// Could not prove automatically — needs manual proof.
    Unprovable {
        name: String,
        hint: String,
        /// The scope and assumptions of the check that failed, when the
        /// route states them (empty otherwise).
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        assumptions: Vec<TrustedAssumption>,
        span: Option<crate::span::Span>,
        file: Option<String>,
    },
    /// Function contract (ensures) proved — body satisfies postcondition.
    FnContractProved {
        name: String,
        time_ms: u64,
        span: Option<crate::span::Span>,
        file: Option<String>,
    },
    /// Function contract admitted — body contains `assume` or `sorry`.
    /// Not a failure (exit code 0), but visually distinct from PROVED.
    FnContractAdmitted {
        name: String,
        reason: String,
        time_ms: u64,
        span: Option<crate::span::Span>,
        file: Option<String>,
    },
    /// Function contract (ensures) violated — counterexample found.
    FnContractFailed {
        name: String,
        counterexample: Vec<(String, String)>, // (param_name, value)
        span: Option<crate::span::Span>,
        file: Option<String>,
    },
    /// Liveness violation — lasso-shaped counterexample (infinite execution).
    /// Native witness evidence carries the behavior; `loop_start` is kept as a
    /// summary field for quick inspection and machine-readable summaries.
    LivenessViolation {
        name: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        evidence: Option<EvidenceEnvelope>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        evidence_extraction_error: Option<String>,
        loop_start: usize,
        fairness_analysis: Vec<FairnessEventAnalysis>,
        /// For `assert returns X;`: the invocation of `X` admitted in the
        /// stem that stays live, never completing, throughout the cycle.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        pending_invocation: Option<PendingInvocation>,
        assumptions: Vec<TrustedAssumption>,
        span: Option<crate::span::Span>,
        file: Option<String>,
    },
    /// Deadlock — the system reached a state where no events are
    /// enabled and stutter is opted out (per /  /// revised). Reported by direct deadlock detection in BMC paths
    /// where `assumption_set.stutter` is false and the trace can no
    /// longer be extended.
    ///
    /// Native witness evidence carries the behavior up to the deadlocked state.
    /// `step` is the index of the deadlocked state. `reason` is a short
    /// human-readable summary; per-entity diagnostics per are deferred to a
    /// follow-up polish pass.
    Deadlock {
        name: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        evidence: Option<EvidenceEnvelope>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        evidence_extraction_error: Option<String>,
        step: usize,
        reason: String,
        event_diagnostics: Vec<DeadlockEventDiag>,
        assumptions: Vec<TrustedAssumption>,
        span: Option<crate::span::Span>,
        file: Option<String>,
    },
}

impl VerificationResult {
    pub fn name(&self) -> &str {
        result_name(self)
    }

    /// Attach source location to this result (called by `verify_all` after dispatch).
    ///
    /// Only fills in span/file when the result doesn't already carry a more specific
    /// location (e.g., a per-assertion span set by the internal verification function).
    fn with_source(
        self,
        block_span: Option<crate::span::Span>,
        block_file: Option<String>,
    ) -> Self {
        match self {
            Self::Proved {
                name,
                method,
                time_ms,
                assumptions,
                span,
                file,
            } => Self::Proved {
                name,
                method,
                time_ms,
                assumptions,
                span: span.or(block_span),
                file: file.or(block_file),
            },
            Self::Checked {
                name,
                depth,
                method,
                time_ms,
                assumptions,
                backend_diagnostics,
                span,
                file,
            } => Self::Checked {
                name,
                depth,
                method,
                time_ms,
                assumptions,
                backend_diagnostics,
                span: span.or(block_span),
                file: file.or(block_file),
            },
            Self::Admitted {
                name,
                reason,
                time_ms,
                evidence,
                assumptions,
                span,
                file,
            } => Self::Admitted {
                name,
                reason,
                time_ms,
                evidence,
                assumptions,
                span: span.or(block_span),
                file: file.or(block_file),
            },
            Self::Counterexample {
                name,
                evidence,
                replay,
                evidence_extraction_error,
                assumptions,
                span,
                file,
            } => Self::Counterexample {
                name,
                evidence,
                replay,
                evidence_extraction_error,
                assumptions,
                span: span.or(block_span),
                file: file.or(block_file),
            },
            Self::ScenePass {
                name,
                time_ms,
                evidence,
                span,
                file,
            } => Self::ScenePass {
                name,
                time_ms,
                evidence,
                span: span.or(block_span),
                file: file.or(block_file),
            },
            Self::SceneFail {
                name,
                reason,
                span,
                file,
            } => Self::SceneFail {
                name,
                reason,
                span: span.or(block_span),
                file: file.or(block_file),
            },
            Self::SceneUnknown {
                name,
                category,
                phase,
                backend,
                reason,
                span,
                file,
            } => Self::SceneUnknown {
                name,
                category,
                phase,
                backend,
                reason,
                span: span.or(block_span),
                file: file.or(block_file),
            },
            Self::VerificationError {
                name,
                category,
                phase,
                backend,
                reason,
                completed_results,
                span,
                file,
            } => Self::VerificationError {
                name,
                category,
                phase,
                backend,
                reason,
                completed_results,
                span: span.or(block_span),
                file: file.or(block_file),
            },
            Self::Unprovable {
                name,
                hint,
                assumptions,
                span,
                file,
            } => Self::Unprovable {
                name,
                hint,
                assumptions,
                span: span.or(block_span),
                file: file.or(block_file),
            },
            Self::FnContractProved {
                name,
                time_ms,
                span,
                file,
            } => Self::FnContractProved {
                name,
                time_ms,
                span: span.or(block_span),
                file: file.or(block_file),
            },
            Self::FnContractAdmitted {
                name,
                reason,
                time_ms,
                span,
                file,
            } => Self::FnContractAdmitted {
                name,
                reason,
                time_ms,
                span: span.or(block_span),
                file: file.or(block_file),
            },
            Self::FnContractFailed {
                name,
                counterexample,
                span,
                file,
            } => Self::FnContractFailed {
                name,
                counterexample,
                span: span.or(block_span),
                file: file.or(block_file),
            },
            Self::LivenessViolation {
                name,
                evidence,
                evidence_extraction_error,
                loop_start,
                fairness_analysis,
                pending_invocation,
                assumptions,
                span,
                file,
            } => Self::LivenessViolation {
                name,
                evidence,
                evidence_extraction_error,
                loop_start,
                fairness_analysis,
                pending_invocation,
                assumptions,
                span: span.or(block_span),
                file: file.or(block_file),
            },
            Self::Deadlock {
                name,
                evidence,
                evidence_extraction_error,
                step,
                reason,
                event_diagnostics,
                assumptions,
                span,
                file,
            } => Self::Deadlock {
                name,
                evidence,
                evidence_extraction_error,
                step,
                reason,
                event_diagnostics,
                assumptions,
                span: span.or(block_span),
                file: file.or(block_file),
            },
        }
    }

    /// Disclose the actual pool used by a successful behavioral proof. Sorting
    /// keeps JSON and human reports deterministic across HashMap iteration orders.
    fn with_finite_entity_scope(mut self, scope: &HashMap<String, usize>) -> Self {
        if let Self::Proved {
            method,
            assumptions,
            ..
        } = &mut self
        {
            let mut entries: Vec<_> = scope.iter().collect();
            entries.sort_by_key(|(entity, _)| *entity);
            if !entries.is_empty() {
                let labels: Vec<_> = entries
                    .iter()
                    .map(|(entity, slots)| format!("{entity}={slots}"))
                    .collect();
                method.push_str(&format!(" (finite entity scope: {})", labels.join(", ")));
                assumptions.extend(entries.into_iter().map(|(entity, slots)| {
                    TrustedAssumption::FiniteEntityScope {
                        entity: entity.clone(),
                        slots: *slots,
                    }
                }));
            }
        }
        self
    }

    /// Add axiom assumptions to any result variant that carries assumptions.
    fn with_axioms(mut self, axioms: &[TrustedAssumption]) -> Self {
        if axioms.is_empty() {
            return self;
        }
        match &mut self {
            Self::Proved { assumptions, .. }
            | Self::Admitted { assumptions, .. }
            | Self::Checked { assumptions, .. }
            | Self::Counterexample { assumptions, .. }
            | Self::LivenessViolation { assumptions, .. }
            | Self::Deadlock { assumptions, .. } => {
                assumptions.extend_from_slice(axioms);
            }
            _ => {}
        }
        self
    }

    /// Replace the displayed elapsed time for result variants that carry one.
    fn with_time_ms(mut self, elapsed: u64) -> Self {
        match &mut self {
            Self::Proved { time_ms, .. }
            | Self::Admitted { time_ms, .. }
            | Self::Checked { time_ms, .. }
            | Self::ScenePass { time_ms, .. }
            | Self::FnContractProved { time_ms, .. }
            | Self::FnContractAdmitted { time_ms, .. } => {
                *time_ms = elapsed;
            }
            Self::Counterexample { .. }
            | Self::SceneFail { .. }
            | Self::SceneUnknown { .. }
            | Self::VerificationError { .. }
            | Self::Unprovable { .. }
            | Self::FnContractFailed { .. }
            | Self::LivenessViolation { .. }
            | Self::Deadlock { .. } => {}
        }
        self
    }

    /// Is this a failure (counterexample, scene fail, fn contract fail, liveness violation, deadlock, or unprovable)?
    pub fn is_failure(&self) -> bool {
        matches!(
            self,
            Self::Counterexample { .. }
                | Self::SceneFail { .. }
                | Self::SceneUnknown { .. }
                | Self::VerificationError { .. }
                | Self::Unprovable { .. }
                | Self::FnContractFailed { .. }
                | Self::LivenessViolation { .. }
                | Self::Deadlock { .. }
        )
    }

    /// Source span for diagnostic rendering.
    pub fn span(&self) -> Option<crate::span::Span> {
        match self {
            Self::Proved { span, .. }
            | Self::Admitted { span, .. }
            | Self::Checked { span, .. }
            | Self::Counterexample { span, .. }
            | Self::ScenePass { span, .. }
            | Self::SceneFail { span, .. }
            | Self::SceneUnknown { span, .. }
            | Self::VerificationError { span, .. }
            | Self::Unprovable { span, .. }
            | Self::FnContractProved { span, .. }
            | Self::FnContractAdmitted { span, .. }
            | Self::FnContractFailed { span, .. }
            | Self::LivenessViolation { span, .. }
            | Self::Deadlock { span, .. } => *span,
        }
    }

    /// Source file for diagnostic rendering.
    pub fn file(&self) -> Option<&str> {
        match self {
            Self::Proved { file, .. }
            | Self::Admitted { file, .. }
            | Self::Checked { file, .. }
            | Self::Counterexample { file, .. }
            | Self::ScenePass { file, .. }
            | Self::SceneFail { file, .. }
            | Self::SceneUnknown { file, .. }
            | Self::VerificationError { file, .. }
            | Self::Unprovable { file, .. }
            | Self::FnContractProved { file, .. }
            | Self::FnContractAdmitted { file, .. }
            | Self::LivenessViolation { file, .. }
            | Self::FnContractFailed { file, .. }
            | Self::Deadlock { file, .. } => file.as_deref(),
        }
    }

    /// Convert function verification outcomes into transport-friendly diagnostics.
    ///
    /// Successful proof/check results intentionally return `None`; callers can
    /// render those as ordinary verification results. This adapter is the shared
    /// surface for CLI/report/LSP diagnostics that need stable codes, severity,
    /// source location, and user-facing messages for failed or admitted function
    /// obligations.
    #[must_use]
    pub fn to_diagnostic(&self) -> Option<Diagnostic> {
        match self {
            Self::FnContractFailed {
                name,
                counterexample,
                span,
                file,
            } => Some(attach_diagnostic_source(
                Diagnostic::error(format!("function `{name}` violates its ensures contract"))
                    .with_code("abide::verify::fn_ensures_failed")
                    .with_help(fn_counterexample_help(counterexample)),
                *span,
                file.as_deref(),
            )),
            Self::FnContractAdmitted {
                name,
                reason,
                span,
                file,
                ..
            } => {
                let code = if reason.contains("sorry") {
                    "abide::verify::fn_admitted_sorry"
                } else if reason.contains("todo") {
                    "abide::verify::fn_admitted_todo"
                } else if reason.contains("assume") {
                    "abide::verify::fn_admitted_assume"
                } else {
                    "abide::verify::fn_admitted"
                };
                Some(attach_diagnostic_source(
                    Diagnostic::warning(format!(
                        "function `{name}` verification is admitted: {reason}"
                    ))
                    .with_code(code)
                    .with_help(
                        "admitted function obligations are trusted locally; other functions are still verified",
                    ),
                    *span,
                    file.as_deref(),
                ))
            }
            Self::Admitted {
                name,
                reason,
                span,
                file,
                ..
            } => Some(attach_diagnostic_source(
                Diagnostic::warning(format!("verification `{name}` is admitted: {reason}"))
                    .with_code("abide::verify::proof_admitted")
                    .with_help(
                        "admitted proof obligations are trusted; run full CLI or REPL verification before relying on them",
                    ),
                *span,
                file.as_deref(),
            )),
            Self::Unprovable {
                name,
                hint,
                span,
                file,
                ..
            } if name.starts_with("fn_") => {
                let function_name = name.strip_prefix("fn_").unwrap_or(name);
                let (code, message) = classify_function_unprovable(function_name, hint);
                Some(attach_diagnostic_source(
                    Diagnostic::error(message)
                        .with_code(code)
                        .with_help(hint.clone()),
                    *span,
                    file.as_deref(),
                ))
            }
            _ => None,
        }
    }

    /// Result-level evidence payload, when available.
    pub fn evidence(&self) -> Option<&EvidenceEnvelope> {
        match self {
            Self::Admitted { evidence, .. }
            | Self::Counterexample { evidence, .. }
            | Self::ScenePass { evidence, .. }
            | Self::LivenessViolation { evidence, .. }
            | Self::Deadlock { evidence, .. } => evidence.as_ref(),
            _ => None,
        }
    }

    /// Native witness payload, when available.
    pub fn witness(&self) -> Option<&WitnessEnvelope> {
        self.evidence().and_then(EvidenceEnvelope::as_witness)
    }

    /// Operational witness payload, when this result carries one.
    pub fn operational_witness(&self) -> Option<&op::OperationalWitness> {
        self.witness().and_then(WitnessEnvelope::as_operational)
    }

    /// Relational witness payload, when this result carries one.
    pub fn relational_witness(&self) -> Option<&rel::RelationalWitness> {
        self.witness().and_then(WitnessEnvelope::as_relational)
    }

    /// Countermodel evidence, when this result carries proof-side model data.
    pub fn countermodel(&self) -> Option<&Countermodel> {
        self.evidence().and_then(EvidenceEnvelope::as_countermodel)
    }

    /// External proof-artifact reference, when present.
    pub fn proof_artifact_ref(&self) -> Option<&ProofArtifactRef> {
        self.evidence()
            .and_then(EvidenceEnvelope::as_proof_artifact_ref)
    }

    /// Evidence extraction error, when the result kind was determined but
    /// witness/evidence construction degraded.
    pub fn evidence_extraction_error(&self) -> Option<&str> {
        match self {
            Self::Counterexample {
                evidence_extraction_error,
                ..
            }
            | Self::LivenessViolation {
                evidence_extraction_error,
                ..
            }
            | Self::Deadlock {
                evidence_extraction_error,
                ..
            } => evidence_extraction_error.as_deref(),
            _ => None,
        }
    }

    pub fn counterexample_replay(&self) -> Option<&CounterexampleReplayReport> {
        match self {
            Self::Counterexample { replay, .. } => replay.as_ref(),
            _ => None,
        }
    }

    /// Trusted assumptions disclosed on this result.
    pub fn assumptions(&self) -> &[TrustedAssumption] {
        match self {
            Self::Proved { assumptions, .. }
            | Self::Admitted { assumptions, .. }
            | Self::Checked { assumptions, .. }
            | Self::Counterexample { assumptions, .. }
            | Self::LivenessViolation { assumptions, .. }
            | Self::Deadlock { assumptions, .. }
            | Self::Unprovable { assumptions, .. } => assumptions,
            Self::ScenePass { .. }
            | Self::SceneFail { .. }
            | Self::SceneUnknown { .. }
            | Self::VerificationError { .. }
            | Self::FnContractProved { .. }
            | Self::FnContractAdmitted { .. }
            | Self::FnContractFailed { .. } => &[],
        }
    }

    pub fn backend_diagnostics(&self) -> &[BackendDiagnostic] {
        match self {
            Self::Checked {
                backend_diagnostics,
                ..
            } => backend_diagnostics,
            _ => &[],
        }
    }
}

fn attach_diagnostic_source(
    mut diagnostic: Diagnostic,
    span: Option<crate::span::Span>,
    file: Option<&str>,
) -> Diagnostic {
    if let Some(span) = span {
        diagnostic = diagnostic.with_span(span);
    }
    if let Some(file) = file {
        diagnostic = diagnostic.in_file(file.to_owned());
    }
    diagnostic
}

fn fn_counterexample_help(counterexample: &[(String, String)]) -> String {
    if counterexample.is_empty() {
        "the solver found inputs that violate the ensures clause".to_owned()
    } else {
        format!(
            "counterexample: {}",
            counterexample
                .iter()
                .map(|(name, value)| format!("{name} = {value}"))
                .collect::<Vec<_>>()
                .join(", ")
        )
    }
}

fn classify_function_unprovable(function_name: &str, hint: &str) -> (&'static str, String) {
    if hint.starts_with(crate::messages::FN_LOCAL_DOMAIN_PREFIX) {
        (
            "abide::verify::fn_local_domain_unproved",
            format!("function `{function_name}` {hint}"),
        )
    } else if hint.contains(crate::messages::FN_CALL_PRECONDITION_FAILED)
        || hint.contains("precondition")
    {
        (
            "abide::verify::fn_precondition_failed",
            format!("function `{function_name}` may call another function without satisfying its requires clause"),
        )
    } else if hint.contains(crate::messages::FN_TERMINATION_FAILED)
        || hint.contains(crate::messages::FN_LOOP_TERMINATION_FAILED)
        || hint.contains("termination")
        || hint.contains("decreases")
    {
        (
            "abide::verify::fn_decreases_failed",
            format!(
                "function `{function_name}` has an unproved decreases or termination obligation"
            ),
        )
    } else if hint.contains(crate::messages::FN_LOOP_NO_INVARIANT)
        || hint.contains(crate::messages::FN_LOOP_INIT_FAILED)
        || hint.contains(crate::messages::FN_LOOP_PRESERVATION_FAILED)
        || hint.contains("loop invariant")
    {
        (
            "abide::verify::fn_loop_invariant_failed",
            format!("function `{function_name}` has an unproved loop invariant obligation"),
        )
    } else if hint.contains(crate::messages::FN_ASSERT_FAILED) || hint.contains("assertion") {
        (
            "abide::verify::fn_assertion_failed",
            format!("function `{function_name}` has an assertion that may not hold"),
        )
    } else {
        (
            "abide::verify::fn_unprovable",
            format!("function `{function_name}` has an unproved verification obligation"),
        )
    }
}

/// Collect transport-friendly diagnostics from verifier results.
///
/// This is intentionally lossy for successful proof/check results: successes
/// remain ordinary [`VerificationResult`] values, while failed or admitted
/// function obligations become diagnostics that editor and report surfaces can
/// display with stable codes and source locations.
#[must_use]
pub fn verification_diagnostics(results: &[VerificationResult]) -> Vec<Diagnostic> {
    results
        .iter()
        .filter_map(VerificationResult::to_diagnostic)
        .collect()
}

fn attach_backend_diagnostics(
    result: VerificationResult,
    diagnostics: &[BackendDiagnostic],
) -> VerificationResult {
    if diagnostics.is_empty() {
        return result;
    }
    match result {
        VerificationResult::Checked {
            name,
            depth,
            method,
            time_ms,
            assumptions,
            mut backend_diagnostics,
            span,
            file,
        } => {
            backend_diagnostics.extend_from_slice(diagnostics);
            VerificationResult::Checked {
                name,
                depth,
                method,
                time_ms,
                assumptions,
                backend_diagnostics,
                span,
                file,
            }
        }
        other => other,
    }
}

fn attach_proof_mode_hint(result: VerificationResult, config: &VerifyConfig) -> VerificationResult {
    if config.bounded_only
        || config.unbounded_only
        || !config.no_ic3
        || config.cvc5_sygus
        || !matches!(result, VerificationResult::Checked { .. })
    {
        return result;
    }
    attach_backend_diagnostics(result, &[BackendDiagnostic::proof_mode_hint()])
}

/// Internal presentation helper for trace-shaped witness rendering.
#[derive(Debug, Clone)]
pub(super) struct TraceStep {
    pub step: usize,
    pub event: Option<String>,
    pub assignments: Vec<(String, String, String)>, // (entity, field, value)
}

type DeadlockProbeOutcome = (
    usize,
    Option<EvidenceEnvelope>,
    Option<String>,
    Vec<DeadlockEventDiag>,
);

struct DeadlockProbeCtx<'a> {
    ir: &'a IRProgram,
    relevant_entities: &'a [crate::ir::types::IREntity],
    relevant_systems: &'a [IRSystem],
    vctx: &'a VerifyContext,
    scope: &'a HashMap<String, usize>,
    store_ranges: &'a HashMap<String, VerifyStoreRange>,
    verify_block: &'a IRVerify,
    bound: usize,
    config: &'a VerifyConfig,
    witness_semantics: WitnessSemantics,
}

// ── Configuration ───────────────────────────────────────────────────

/// Which SMT backend ordinary (non-CHC) verification goes to. `Auto`
/// picks Z3 by default and falls back per-routing rule; `Both` runs
/// every check on both and warns on disagreement.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum SolverSelection {
    /// Force Z3.
    Z3,
    /// Force CVC5 (selected obligations only — most paths fall back to Z3).
    Cvc5,
    /// Per-obligation routing (Z3 unless a rule routes elsewhere).
    Auto,
    /// Run every obligation on both solvers.
    Both,
}

/// Which native witness family the verifier prefers when both
/// extraction paths apply (e.g. relational and operational checks
/// converge on the same target).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum WitnessSemantics {
    /// Default. Behavioral traces.
    Operational,
    /// SAT relational snapshots/lassos.
    Relational,
}

/// Verification-target kind selector. Used by
/// [`VerifyTargetSelector`] to narrow `--target` matching when a name
/// is ambiguous across declaration kinds.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum VerifyTargetKind {
    /// `verify` block.
    Verify,
    /// `scene` block.
    Scene,
    /// `theorem` declaration.
    Theorem,
    /// `lemma` declaration.
    Lemma,
    /// `prop` (temporal property) declaration.
    Prop,
    /// `fn` contract verification.
    Fn,
}

impl VerifyTargetKind {
    #[must_use]
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Verify => "verify",
            Self::Scene => "scene",
            Self::Theorem => "theorem",
            Self::Lemma => "lemma",
            Self::Prop => "prop",
            Self::Fn => "fn",
        }
    }

    fn parse(input: &str) -> Option<Self> {
        match input {
            "verify" => Some(Self::Verify),
            "scene" => Some(Self::Scene),
            "theorem" => Some(Self::Theorem),
            "lemma" => Some(Self::Lemma),
            "prop" => Some(Self::Prop),
            "fn" => Some(Self::Fn),
            _ => None,
        }
    }
}

/// Streaming notification emitted by verifier runs that opt into
/// observation. `ResultReady` carries the same finalized result value
/// that is appended to the complete result vector returned by the run.
#[derive(Debug, Clone)]
pub enum VerificationStreamEvent {
    TargetStarted {
        kind: VerifyTargetKind,
        name: String,
    },
    ResultReady {
        result: Box<VerificationResult>,
    },
    TargetSkipped {
        kind: VerifyTargetKind,
        name: String,
        reason: String,
    },
    RunCompleted {
        result_count: usize,
    },
}

/// Optional `--target` filter. Parsed from the CLI as `[kind:]name`;
/// when `kind` is `None` the name must resolve unambiguously across
/// every declaration kind in scope.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct VerifyTargetSelector {
    pub kind: Option<VerifyTargetKind>,
    pub name: String,
    /// Additional canonical candidate for a function or proposition imported
    /// into the current module. Keep the spelling for cross-kind ambiguity.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub imported_name: Option<String>,
}

impl VerifyTargetSelector {
    /// Returns `true` if the selector matches a target with the given
    /// `kind` and `name`. A `kind`-less selector matches any kind with
    /// the same name; ambiguity is resolved at dispatch time.
    #[must_use]
    pub fn matches(&self, kind: VerifyTargetKind, name: &str) -> bool {
        self.kind.is_none_or(|selected| selected == kind)
            && (self.name == name
                || (matches!(kind, VerifyTargetKind::Fn | VerifyTargetKind::Prop)
                    && self.imported_name.as_deref() == Some(name)))
    }
}

impl fmt::Display for VerifyTargetSelector {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(kind) = self.kind {
            write!(f, "{}:{}", kind.as_str(), self.name)
        } else {
            f.write_str(&self.name)
        }
    }
}

impl FromStr for VerifyTargetSelector {
    type Err = String;

    fn from_str(input: &str) -> Result<Self, Self::Err> {
        let input = input.trim();
        if input.is_empty() {
            return Err("verification target must not be empty".to_owned());
        }
        if let Some((kind, name)) = input
            .split_once(':')
            .filter(|(_, name)| !name.starts_with(':'))
        {
            let kind = VerifyTargetKind::parse(kind).ok_or_else(|| {
                format!(
                    "unknown verification target kind `{kind}`; expected one of verify, scene, theorem, lemma, prop, fn"
                )
            })?;
            let name = name.trim();
            if name.is_empty() {
                return Err(format!("{} target must include a name", kind.as_str()));
            }
            Ok(Self {
                kind: Some(kind),
                name: name.to_owned(),
                imported_name: None,
            })
        } else {
            Ok(Self {
                kind: None,
                name: input.to_owned(),
                imported_name: None,
            })
        }
    }
}

/// Configuration for the verification pipeline.
///
/// The defaults (see [`Self::default`]) are tuned for the validation
/// gate in `make check-lang`: Z3 backends, conservative 20-minute
/// timeouts, IC3 disabled for ordinary verifies, all property and
/// function verification on. Tooling (the CLI, the LSP, QA's
/// `verify`) clone-and-tweak this default rather than constructing
/// the struct directly.
#[allow(clippy::struct_excessive_bools)]
#[derive(Clone, Serialize, Deserialize)]
pub struct VerifyConfig {
    /// Solver selection mode for ordinary SAT/BMC/property/theorem/scene paths.
    pub solver_selection: SolverSelection,
    /// Backend selection mode for CHC/IC3 paths.
    pub chc_selection: ChcSelection,
    /// Skip Tier 1 (induction), only run bounded model checking.
    pub bounded_only: bool,
    /// Explicit experimental finite bounded route for verify blocks.
    #[serde(default)]
    pub finite_bmc: bool,
    /// Skip Tier 2 (BMC), only try induction.
    pub unbounded_only: bool,
    /// Timeout for Tier 1 induction attempts, in milliseconds.
    pub induction_timeout_ms: u64,
    /// Timeout for Tier 2 BMC attempts, in milliseconds.
    pub bmc_timeout_ms: u64,
    /// Search bounded safety depths incrementally and stop at the first counterexample.
    /// No-stutter safety always covers shorter prefixes, even when this is false.
    pub bmc_iterative_deepening: bool,
    /// End-to-end timeout for the full verification command, in milliseconds.
    pub overall_timeout_ms: u64,
    /// Default BMC depth for auto-verified props (which lack explicit `[0..N]`).
    pub prop_bmc_depth: usize,
    /// Opt cvc5 solver runs into in-process SyGuS invariant synthesis.
    pub cvc5_sygus: bool,
    /// Timeout for IC3/PDR attempts, in milliseconds.
    pub ic3_timeout_ms: u64,
    /// Skip IC3/PDR for ordinary verify blocks and theorem proof attempts.
    pub no_ic3: bool,
    /// Skip automatic prop verification.
    pub no_prop_verify: bool,
    /// Skip function contract verification.
    pub no_fn_verify: bool,
    /// Native witness family to prefer when multiple extraction paths exist.
    pub witness_semantics: WitnessSemantics,
    /// Add semantics-preserving symmetry breaking to relational SAT encodings.
    pub relational_symmetry_breaking: bool,
    /// Optional target selector. Untyped selectors must resolve unambiguously.
    pub target: Option<VerifyTargetSelector>,
}

impl VerifyConfig {
    fn proof_search_enabled(&self) -> bool {
        !self.bounded_only && (self.unbounded_only || !self.no_ic3 || self.cvc5_sygus)
    }
}

impl Default for VerifyConfig {
    fn default() -> Self {
        Self {
            solver_selection: SolverSelection::Z3,
            chc_selection: ChcSelection::Z3,
            bounded_only: false,
            finite_bmc: false,
            unbounded_only: false,
            induction_timeout_ms: 1_200_000,
            bmc_timeout_ms: 1_200_000,
            bmc_iterative_deepening: true,
            overall_timeout_ms: 1_200_000,
            prop_bmc_depth: 10,
            cvc5_sygus: false,
            ic3_timeout_ms: 1_200_000,
            no_ic3: true,
            no_prop_verify: false,
            no_fn_verify: false,
            witness_semantics: WitnessSemantics::Operational,
            relational_symmetry_breaking: true,
            target: None,
        }
    }
}

pub(super) fn timeout_display_ms(ms: u64) -> String {
    if ms >= 1000 {
        format!("{}s", ms / 1000)
    } else {
        format!("{ms}ms")
    }
}

pub(super) fn verification_deadline(config: &VerifyConfig) -> Option<Instant> {
    (config.overall_timeout_ms > 0)
        .then(|| Instant::now() + Duration::from_millis(config.overall_timeout_ms))
}

pub(super) fn remaining_budget_ms(deadline: Option<Instant>) -> Option<u64> {
    deadline.map(|deadline| {
        let now = Instant::now();
        if now >= deadline {
            0
        } else {
            deadline
                .duration_since(now)
                .as_millis()
                .min(u128::from(u64::MAX)) as u64
        }
    })
}

pub(super) fn clamp_timeout_to_deadline(timeout_ms: u64, deadline: Option<Instant>) -> Option<u64> {
    match remaining_budget_ms(deadline) {
        Some(0) => None,
        Some(remaining_ms) => Some(if timeout_ms == 0 {
            remaining_ms
        } else {
            timeout_ms.min(remaining_ms)
        }),
        None => Some(timeout_ms),
    }
}

pub(super) fn clamp_config_to_deadline(
    config: &VerifyConfig,
    deadline: Option<Instant>,
) -> Option<VerifyConfig> {
    let induction_timeout_ms = clamp_timeout_to_deadline(config.induction_timeout_ms, deadline)?;
    let bmc_timeout_ms = clamp_timeout_to_deadline(config.bmc_timeout_ms, deadline)?;
    let ic3_timeout_ms = clamp_timeout_to_deadline(config.ic3_timeout_ms, deadline)?;
    let mut adjusted = config.clone();
    adjusted.induction_timeout_ms = induction_timeout_ms;
    adjusted.bmc_timeout_ms = bmc_timeout_ms;
    adjusted.ic3_timeout_ms = ic3_timeout_ms;
    adjusted.overall_timeout_ms =
        remaining_budget_ms(deadline).unwrap_or(config.overall_timeout_ms);
    Some(adjusted)
}

pub(super) fn verification_timeout_hint(config: &VerifyConfig) -> String {
    format!(
        "verification timed out after {} — increase --timeout or simplify the target",
        timeout_display_ms(config.overall_timeout_ms)
    )
}

/// One verifiable target found in an IR program: a (kind, name) pair.
/// Returned by [`available_verify_targets`] for CLI listing and
/// `--target` resolution.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifyTargetEntry {
    pub kind: VerifyTargetKind,
    pub name: String,
}

impl fmt::Display for VerifyTargetEntry {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}", self.kind.as_str(), self.name)
    }
}

/// Enumerates every verifiable target in `ir` — every `verify`,
/// `scene`, `theorem`, `lemma`, `prop`, and contracted `fn`.
#[must_use]
pub fn available_verify_targets(ir: &IRProgram) -> Vec<VerifyTargetEntry> {
    let mut targets = Vec::new();
    visit_verify_targets(ir, |kind, name, _, _| {
        targets.push(VerifyTargetEntry {
            kind,
            name: name.to_owned(),
        });
    });
    targets.sort_by(|left, right| {
        left.name
            .cmp(&right.name)
            .then_with(|| left.kind.as_str().cmp(right.kind.as_str()))
    });
    targets
}

/// Discovery and preflight failures must account for exactly the same targets.
fn visit_verify_targets(
    ir: &IRProgram,
    mut visit: impl FnMut(VerifyTargetKind, &str, Option<crate::span::Span>, Option<&str>),
) {
    for block in &ir.verifies {
        visit(
            VerifyTargetKind::Verify,
            &block.name,
            block.span,
            block.file.as_deref(),
        );
    }
    for block in &ir.scenes {
        visit(
            VerifyTargetKind::Scene,
            &block.name,
            block.span,
            block.file.as_deref(),
        );
    }
    for block in &ir.theorems {
        visit(
            VerifyTargetKind::Theorem,
            &block.name,
            block.span,
            block.file.as_deref(),
        );
    }
    for block in &ir.lemmas {
        visit(
            VerifyTargetKind::Lemma,
            &block.name,
            block.span,
            block.file.as_deref(),
        );
    }
    for func in &ir.functions {
        let kind = if func.prop_target.is_some() {
            VerifyTargetKind::Prop
        } else if !func.ensures.is_empty()
            || ir.computed_constant_names().any(|n| n == func.name)
            || func.decreases.is_some()
            || body_contains_assert(&func.body)
            || body_contains_sorry(&func.body)
            || body_contains_todo(&func.body)
        {
            VerifyTargetKind::Fn
        } else {
            continue;
        };
        visit(kind, &func.name, func.span, func.file.as_deref());
    }
}

fn selected_target_error(ir: &IRProgram, config: &VerifyConfig) -> Option<VerificationResult> {
    let selector = config.target.as_ref()?;
    let available = available_verify_targets(ir);
    let matches: Vec<_> = available
        .iter()
        .filter(|entry| selector.matches(entry.kind, &entry.name))
        .collect();
    match matches.as_slice() {
        [entry] if entry.kind == VerifyTargetKind::Prop && config.no_prop_verify => {
            Some(VerificationResult::Unprovable {
                assumptions: Vec::new(),
                name: selector.to_string(),
                hint: "selected target is disabled by --no-prop-verify".to_owned(),
                span: None,
                file: None,
            })
        }
        [entry] if entry.kind == VerifyTargetKind::Fn && config.no_fn_verify => {
            Some(VerificationResult::Unprovable {
                assumptions: Vec::new(),
                name: selector.to_string(),
                hint: "selected target is disabled by --no-fn-verify".to_owned(),
                span: None,
                file: None,
            })
        }
        [_] => None,
        [] => Some(VerificationResult::Unprovable {
            assumptions: Vec::new(),
            name: selector.to_string(),
            hint: format!(
                "unknown verification target `{selector}`; available targets: {}",
                format_available_targets(&available)
            ),
            span: None,
            file: None,
        }),
        _ if selector.kind.is_none() => Some(VerificationResult::Unprovable {
            assumptions: Vec::new(),
            name: selector.to_string(),
            hint: format!(
                "verification target `{}` is ambiguous; use one of: {}",
                selector.name,
                matches
                    .iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            span: None,
            file: None,
        }),
        _ => None,
    }
}

fn format_available_targets(targets: &[VerifyTargetEntry]) -> String {
    if targets.is_empty() {
        "none".to_owned()
    } else {
        targets
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join(", ")
    }
}

pub(super) fn should_run_target(config: &VerifyConfig, kind: VerifyTargetKind, name: &str) -> bool {
    config
        .target
        .as_ref()
        .is_none_or(|selector| selector.matches(kind, name))
}

fn should_prepare_lemma_dependency(config: &VerifyConfig) -> bool {
    config
        .target
        .as_ref()
        .is_some_and(|selector| selector.kind != Some(VerifyTargetKind::Lemma))
}

fn solver_label(family: SolverFamily) -> &'static str {
    match family {
        SolverFamily::Z3 => "z3",
        SolverFamily::Cvc5 => "cvc5",
    }
}

fn result_name(result: &VerificationResult) -> &str {
    match result {
        VerificationResult::Proved { name, .. }
        | VerificationResult::Admitted { name, .. }
        | VerificationResult::Checked { name, .. }
        | VerificationResult::Counterexample { name, .. }
        | VerificationResult::ScenePass { name, .. }
        | VerificationResult::SceneFail { name, .. }
        | VerificationResult::SceneUnknown { name, .. }
        | VerificationResult::VerificationError { name, .. }
        | VerificationResult::Unprovable { name, .. }
        | VerificationResult::FnContractProved { name, .. }
        | VerificationResult::FnContractAdmitted { name, .. }
        | VerificationResult::FnContractFailed { name, .. }
        | VerificationResult::LivenessViolation { name, .. }
        | VerificationResult::Deadlock { name, .. } => name,
    }
}

fn result_signature(result: &VerificationResult) -> String {
    match result {
        VerificationResult::Proved { name, method, .. } => format!("proved:{name}:{method}"),
        VerificationResult::Admitted { name, .. } => format!("admitted:{name}"),
        VerificationResult::Checked { name, depth, .. } => format!("checked:{name}:{depth}"),
        VerificationResult::Counterexample { name, .. } => format!("counterexample:{name}"),
        VerificationResult::ScenePass { name, .. } => format!("scene-pass:{name}"),
        VerificationResult::VerificationError {
            name,
            category,
            phase,
            ..
        } => format!("verification-error:{category:?}:{phase:?}:{name}"),
        VerificationResult::SceneFail { name, .. } => format!("scene-fail:{name}"),
        VerificationResult::SceneUnknown { name, .. } => format!("scene-unknown:{name}"),
        VerificationResult::Unprovable { name, .. } => format!("unprovable:{name}"),
        VerificationResult::FnContractProved { name, .. } => format!("fn-proved:{name}"),
        VerificationResult::FnContractAdmitted { name, .. } => format!("fn-admitted:{name}"),
        VerificationResult::FnContractFailed { name, .. } => format!("fn-failed:{name}"),
        VerificationResult::LivenessViolation { name, .. } => format!("liveness:{name}"),
        VerificationResult::Deadlock { name, .. } => format!("deadlock:{name}"),
    }
}

pub fn reconcile_solver_results(
    left_family: SolverFamily,
    left: Vec<VerificationResult>,
    right_family: SolverFamily,
    right: Vec<VerificationResult>,
) -> Vec<VerificationResult> {
    if left.len() != right.len() {
        return vec![VerificationResult::Unprovable {
            assumptions: Vec::new(),
            name: "solver_backend_comparison".to_owned(),
            hint: format!(
                "solver result count mismatch: {} produced {}, {} produced {}",
                solver_label(left_family),
                left.len(),
                solver_label(right_family),
                right.len()
            ),
            span: None,
            file: None,
        }];
    }

    left.into_iter()
        .zip(right)
        .map(|(lhs, rhs)| {
            if result_signature(&lhs) == result_signature(&rhs) {
                lhs
            } else {
                VerificationResult::Unprovable {
                    assumptions: Vec::new(),
                    name: result_name(&lhs).to_owned(),
                    hint: format!(
                        "solver disagreement: {} reported `{}`, {} reported `{}`",
                        solver_label(left_family),
                        result_signature(&lhs),
                        solver_label(right_family),
                        result_signature(&rhs)
                    ),
                    span: lhs.span(),
                    file: lhs.file().map(str::to_owned),
                }
            }
        })
        .collect()
}

fn auto_solver_for_scene() -> SolverFamily {
    if is_solver_family_available(SolverFamily::Cvc5) {
        SolverFamily::Cvc5
    } else {
        SolverFamily::Z3
    }
}

fn unavailable_solver_result(name: &str, hint: String) -> VerificationResult {
    VerificationResult::Unprovable {
        assumptions: Vec::new(),
        name: name.to_owned(),
        hint,
        span: None,
        file: None,
    }
}

/// Focused diagnostic for the case where the user forced (or requested a
/// comparison against) the cvc5 backend on a program that uses IEEE-754
/// `float` (DDR-059). cvc5 has no floating-point arithmetic, so rather than
/// reaching the solver's hard floating-point stop we surface an actionable
/// unsupported-backend result and point the user at Z3.
fn float_requires_z3_result(name: &str) -> VerificationResult {
    unavailable_solver_result(
        name,
        "this program uses IEEE-754 `float`, which the cvc5 backend cannot \
         solve (it has no floating-point arithmetic); re-run with the default \
         Z3 backend or `--solver auto`"
            .to_owned(),
    )
}

pub(super) fn panic_message(payload: Box<dyn std::any::Any + Send>) -> String {
    if let Some(msg) = payload.downcast_ref::<String>() {
        msg.clone()
    } else if let Some(msg) = payload.downcast_ref::<&'static str>() {
        (*msg).to_owned()
    } else {
        // `panic!` payloads are almost always `String` or `&'static str`.
        // Keep this fallback explicit so `panic_any(...)` callers still
        // degrade honestly without forcing a debug-format dependency here.
        "non-string panic payload".to_owned()
    }
}

pub(super) fn internal_verifier_hint(context: &str, detail: &str) -> String {
    format!("internal verifier error while {context}: {detail}")
}

fn catch_verification_panic<F>(
    name: &str,
    span: Option<crate::span::Span>,
    file: Option<String>,
    context: &str,
    f: F,
) -> VerificationResult
where
    F: FnOnce() -> VerificationResult,
{
    match panic::catch_unwind(AssertUnwindSafe(f)) {
        Ok(result) => match solver::pending_error() {
            Some(error) => backend_failure_result(name, &error).with_source(span, file),
            None => result,
        },
        Err(payload) => VerificationResult::VerificationError {
            name: name.to_owned(),
            category: VerificationErrorCategory::Internal,
            phase: VerificationPhase::Verification,
            backend: solver_label(active_solver_family()).to_owned(),
            reason: internal_verifier_hint(context, &panic_message(payload)),
            completed_results: Vec::new(),
            span,
            file,
        },
    }
}

fn inconsistent_initial_state(block: &IRVerify, backend: &str) -> VerificationResult {
    VerificationResult::VerificationError {
        name: block.name.clone(),
        category: VerificationErrorCategory::InvalidInput,
        phase: VerificationPhase::InitialState,
        backend: backend.to_owned(),
        reason: "no initial state satisfies the assumptions and declared initial values in this scope. Check the initial predicates, field defaults and store bounds.".into(),
        completed_results: vec![],
        span: block.span,
        file: block.file.clone(),
    }
}

fn encoding_failure_result(name: &str, reason: String) -> VerificationResult {
    if let Some(error) = solver::pending_error() {
        return backend_failure_result(name, &error);
    }
    VerificationResult::VerificationError {
        name: name.into(),
        category: VerificationErrorCategory::Internal,
        phase: VerificationPhase::Verification,
        backend: solver_label(active_solver_family()).into(),
        reason,
        completed_results: vec![],
        span: None,
        file: None,
    }
}

fn backend_failure_result(name: &str, error: &solver::BackendError) -> VerificationResult {
    VerificationResult::VerificationError {
        name: name.to_owned(),
        category: VerificationErrorCategory::BackendFailure,
        phase: VerificationPhase::Solver,
        backend: solver_label(error.backend).to_owned(),
        reason: error.to_string(),
        completed_results: Vec::new(),
        span: None,
        file: None,
    }
}

fn synthetic_prop_name(func: &IRFunction) -> String {
    format!("prop_{}", func.name)
}

fn synthetic_prop_theorem(func: &IRFunction, target_system: &str) -> IRTheorem {
    IRTheorem {
        stores: vec![],
        name: synthetic_prop_name(func),
        systems: target_system.split(',').map(str::to_owned).collect(),
        // Synthetic theorem for a top-level prop. Props verified through the
        // theorem path keep theorem/lemma defaults (stutter on).
        assumption_set: IRAssumptionSet::default_for_theorem_or_lemma(),
        invariants: vec![],
        shows: vec![IRExpr::Always {
            body: Box::new(func.body.clone()),
            span: None,
        }],
        by_file: None,
        by_lemmas: vec![],
        span: func.span,
        file: func.file.clone(),
    }
}

fn synthetic_prop_verify(
    func: &IRFunction,
    target_system: &str,
    prop_bmc_depth: usize,
) -> IRVerify {
    let depth = prop_bmc_depth.max(1);
    let bound = depth.min(i64::MAX as usize) as i64;
    IRVerify {
        name: synthetic_prop_name(func),
        depth: Some(depth),
        systems: target_system
            .split(',')
            .map(|name| IRVerifySystem {
                instance: None,
                name: name.to_owned(),
                lo: 0,
                hi: bound,
            })
            .collect(),
        stores: vec![],
        // Props verified through the bounded verify fallback still represent
        // top-level proof obligations, so keep theorem/lemma defaults.
        assumption_set: IRAssumptionSet::default_for_theorem_or_lemma(),
        activations: vec![],
        initial_constraints: vec![],
        asserts: vec![IRExpr::Always {
            body: Box::new(func.body.clone()),
            span: None,
        }],
        span: func.span,
        file: func.file.clone(),
        returns: Vec::new(),
    }
}

fn check_prop_bmc_fallback(
    ir: &IRProgram,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    func: &IRFunction,
    target_system: &str,
    config: &VerifyConfig,
    deadline: Option<Instant>,
) -> VerificationResult {
    let synthetic_verify = synthetic_prop_verify(func, target_system, config.prop_bmc_depth);
    let mut prop_bmc_config = config.clone();
    prop_bmc_config.bounded_only = true;
    prop_bmc_config.unbounded_only = false;
    check_verify_block_tiered(
        ir,
        vctx,
        defs,
        &synthetic_verify,
        &prop_bmc_config,
        deadline,
    )
    .with_source(func.span, func.file.clone())
}

// ── Top-level verification entry point ──────────────────────────────

/// Verify all targets in an IR program.
///
/// Processes function-contract preflight first, then verify blocks
/// (tiered: induction → IC3 → BMC), scene blocks (SAT), and theorem blocks
/// (IC3 → induction). Hard function preflight failures gate later targets;
/// admitted obligations remain visible but allow later verification to run.
/// Returns one result per target, each carrying source location for diagnostic rendering.
/// Stack size for the verification worker thread. Verification encoders recurse
/// on expression structure; the parser caps a single expression at
/// `MAX_EXPR_DEPTH` (~1000) levels, but each level can use a fat encoder frame,
/// so the default thread stack is far too small. A generous worker stack keeps
/// the depth-guarded worst case (≈1000 nested levels) comfortably within
/// bounds, so an oversized-but-accepted spec yields a verdict and an
/// over-the-limit one was already rejected at parse time — never a stack
/// overflow / SIGABRT.
const VERIFY_WORKER_STACK_SIZE: usize = 256 * 1024 * 1024;

pub fn verify_all(ir: &IRProgram, config: &VerifyConfig) -> Vec<VerificationResult> {
    verify_all_on_worker(ir, config, ignore_verification_stream_event, false)
}

/// Verify all targets and notify a caller-provided sink as each finalized
/// result becomes available.
///
/// The returned vector is identical to [`verify_all`]. Streaming events are
/// observational: they do not change target selection, solver semantics,
/// report generation, or trace artifact inputs.
pub fn verify_all_with_events<F>(
    ir: &IRProgram,
    config: &VerifyConfig,
    mut event_sink: F,
) -> Vec<VerificationResult>
where
    F: FnMut(&VerificationStreamEvent),
{
    let results = verify_all_on_worker(ir, config, &mut event_sink, true);
    event_sink(&VerificationStreamEvent::RunCompleted {
        result_count: results.len(),
    });
    results
}

/// Run [`verify_all_inner`] on a dedicated worker thread with a large stack
/// ([`VERIFY_WORKER_STACK_SIZE`]), so deeply nested (but depth-guarded)
/// expressions cannot overflow the default thread stack during encoding.
///
/// Stream events are forwarded from the worker to the caller-thread
/// `event_sink` over a channel, so the sink itself need not be `Send` — only
/// the (owned, `Send`) event values cross the thread boundary.
fn verify_all_on_worker<F>(
    ir: &IRProgram,
    config: &VerifyConfig,
    mut event_sink: F,
    streaming: bool,
) -> Vec<VerificationResult>
where
    F: FnMut(&VerificationStreamEvent),
{
    let (tx, rx) = std::sync::mpsc::channel::<AcknowledgedEvent>();
    std::thread::scope(|scope| {
        let worker = std::thread::Builder::new()
            .stack_size(VERIFY_WORKER_STACK_SIZE)
            .spawn_scoped(scope, move || {
                let mut sink = |event: &VerificationStreamEvent| {
                    forward_worker_event(&tx, event);
                };
                verify_all_inner(ir, config, &mut sink, streaming)
            })
            .expect("spawn verification worker thread");
        // Forward events on the caller thread while the worker runs; `rx`
        // closes when the worker drops its `tx`, ending the loop.
        for (event, delivered) in &rx {
            event_sink(&event);
            let _ = delivered.send(());
        }
        worker.join().expect("verification worker thread panicked")
    })
}

/// A system-level route without process semantics declines a program with
/// interleavable bodies instead of reading them as atomic.
fn process_route_rejects(
    name: &str,
    kind: &str,
    span: Option<crate::span::Span>,
    file: Option<String>,
) -> VerificationResult {
    VerificationResult::VerificationError {
        name: name.to_owned(),
        category: VerificationErrorCategory::Unsupported,
        phase: VerificationPhase::Verification,
        backend: explicit::process::verify::ENGINE.to_owned(),
        reason: format!(
            "{kind} over programs with interleavable process bodies are not yet supported; only bounded `verify` safety checks and scenes use the process route"
        ),
        completed_results: vec![],
        span,
        file,
    }
}

type AcknowledgedEvent = (VerificationStreamEvent, std::sync::mpsc::Sender<()>);

fn forward_worker_event(
    tx: &std::sync::mpsc::Sender<AcknowledgedEvent>,
    event: &VerificationStreamEvent,
) {
    let (delivered, acknowledgement) = std::sync::mpsc::channel();
    if tx.send((event.clone(), delivered)).is_ok() {
        // The next native solver call may terminate the process. Do not advance
        // until the caller has persisted this result, not merely queued it.
        // A dropped sink unblocks the verifier rather than deadlocking it.
        let _ = acknowledgement.recv();
    }
}

fn verify_all_inner(
    ir: &IRProgram,
    config: &VerifyConfig,
    event_sink: &mut dyn FnMut(&VerificationStreamEvent),
    streaming: bool,
) -> Vec<VerificationResult> {
    // Defined operations' caller contracts are reached-prefix obligations;
    // each route below either records them or rejects them itself.
    // Programs with interleavable bodies are dispatched to the process route
    // below; every other route still admits only atomic operation bodies.
    if let Some(result) = selected_target_error(ir, config) {
        emit_stream_result(event_sink, &result);
        return vec![result];
    }

    if let Err(hint) = ir
        .require_checked_operation_bodies()
        .and_then(|()| postconditions::validate(ir))
    {
        let mut blocked = Vec::new();
        visit_verify_targets(ir, |kind, name, span, file| {
            if should_run_target(config, kind, name) {
                blocked.push(VerificationResult::Unprovable {
                    name: name.to_owned(),
                    hint: format!("not checked: {hint}"),
                    assumptions: Vec::new(),
                    span,
                    file: file.map(str::to_owned),
                });
            }
        });
        if blocked.is_empty() {
            blocked.push(VerificationResult::Unprovable {
                name: "operation capabilities".to_owned(),
                hint,
                assumptions: Vec::new(),
                span: None,
                file: None,
            });
        }
        for result in &blocked {
            emit_stream_result(event_sink, result);
        }
        return blocked;
    }

    let resolved_chc_family = match chc::resolve_chc_family(config.chc_selection) {
        Ok(family) => family,
        Err(hint) => {
            let result = unavailable_solver_result("chc_backend", hint);
            emit_stream_result(event_sink, &result);
            return vec![result];
        }
    };

    // IEEE-754 `float` obligations can only be solved with Z3 (DDR-059). Detect
    // float use once so cvc5-bound selections route to Z3 when allowed, or
    // surface a focused diagnostic when cvc5 is forced — never the solver's
    // hard floating-point stop.
    let uses_float = float_route::program_uses_float(ir);

    match config.solver_selection {
        SolverSelection::Z3 => verify_all_single(
            ir,
            config,
            SolverFamily::Z3,
            SolverFamily::Z3,
            resolved_chc_family,
            event_sink,
        ),
        SolverSelection::Cvc5 => {
            if uses_float {
                let result = float_requires_z3_result("verification");
                emit_stream_result(event_sink, &result);
                return vec![result];
            }
            if !is_solver_family_available(SolverFamily::Cvc5) {
                let result = unavailable_solver_result(
                    "verification",
                    "requested solver `cvc5` is not available in this build".to_owned(),
                );
                emit_stream_result(event_sink, &result);
                return vec![result];
            }
            verify_all_single(
                ir,
                config,
                SolverFamily::Cvc5,
                SolverFamily::Cvc5,
                resolved_chc_family,
                event_sink,
            )
        }
        SolverSelection::Auto => {
            // Z3 is permitted under `auto`, so route float-bearing scenes there
            // too rather than to the cvc5 scene default.
            let scene_family = if uses_float {
                SolverFamily::Z3
            } else {
                auto_solver_for_scene()
            };
            verify_all_single(
                ir,
                config,
                SolverFamily::Z3,
                scene_family,
                resolved_chc_family,
                event_sink,
            )
        }
        SolverSelection::Both => {
            if uses_float {
                // The `both` comparison strictly requires both backends; cvc5
                // cannot participate on a float program, so surface that rather
                // than crash the cvc5 half.
                let result = float_requires_z3_result("solver_backend_comparison");
                emit_stream_result(event_sink, &result);
                return vec![result];
            }
            if !is_solver_family_available(SolverFamily::Cvc5) {
                let result = unavailable_solver_result(
                    "solver_backend_comparison",
                    "requested solver `both` requires the cvc5 backend to be available in this build"
                        .to_owned(),
                );
                emit_stream_result(event_sink, &result);
                return vec![result];
            }
            if streaming {
                let mut z3_config = config.clone();
                z3_config.solver_selection = SolverSelection::Z3;
                let mut cvc5_config = config.clone();
                cvc5_config.solver_selection = SolverSelection::Cvc5;
                let z3_results = verify_all_single(
                    ir,
                    &z3_config,
                    SolverFamily::Z3,
                    SolverFamily::Z3,
                    resolved_chc_family,
                    event_sink,
                );
                let cvc5_results = verify_all_single(
                    ir,
                    &cvc5_config,
                    SolverFamily::Cvc5,
                    SolverFamily::Cvc5,
                    resolved_chc_family,
                    event_sink,
                );
                return reconcile_solver_results(
                    SolverFamily::Z3,
                    z3_results,
                    SolverFamily::Cvc5,
                    cvc5_results,
                );
            }
            let ir_z3 = ir.clone();
            let ir_cvc5 = ir.clone();
            let mut z3_config = config.clone();
            z3_config.solver_selection = SolverSelection::Z3;
            let mut cvc5_config = config.clone();
            cvc5_config.solver_selection = SolverSelection::Cvc5;

            let z3 = thread::spawn(move || {
                let mut event_sink = ignore_verification_stream_event;
                verify_all_single(
                    &ir_z3,
                    &z3_config,
                    SolverFamily::Z3,
                    SolverFamily::Z3,
                    resolved_chc_family,
                    &mut event_sink,
                )
            });
            let cvc5 = thread::spawn(move || {
                let mut event_sink = ignore_verification_stream_event;
                verify_all_single(
                    &ir_cvc5,
                    &cvc5_config,
                    SolverFamily::Cvc5,
                    SolverFamily::Cvc5,
                    resolved_chc_family,
                    &mut event_sink,
                )
            });

            let z3_results = match z3.join() {
                Ok(results) => results,
                Err(payload) => {
                    return vec![VerificationResult::Unprovable {
                        assumptions: Vec::new(),
                        name: "verification".to_owned(),
                        hint: internal_verifier_hint(
                            "running z3 verification thread",
                            &panic_message(payload),
                        ),
                        span: None,
                        file: None,
                    }];
                }
            };
            let cvc5_results = match cvc5.join() {
                Ok(results) => results,
                Err(payload) => {
                    return vec![VerificationResult::Unprovable {
                        assumptions: Vec::new(),
                        name: "verification".to_owned(),
                        hint: internal_verifier_hint(
                            "running cvc5 verification thread",
                            &panic_message(payload),
                        ),
                        span: None,
                        file: None,
                    }];
                }
            };
            reconcile_solver_results(
                SolverFamily::Z3,
                z3_results,
                SolverFamily::Cvc5,
                cvc5_results,
            )
        }
    }
}

fn emit_stream_result(
    event_sink: &mut dyn FnMut(&VerificationStreamEvent),
    result: &VerificationResult,
) {
    event_sink(&VerificationStreamEvent::ResultReady {
        result: Box::new(result.clone()),
    });
}

fn ignore_verification_stream_event(_: &VerificationStreamEvent) {}

/// Verify only function contracts in an IR program.
///
/// This is intended for latency-sensitive editor feedback. It runs the same
/// function preflight used by [`verify_all`] but does not dispatch verify
/// blocks, scenes, lemmas, theorems, or props.
pub fn verify_function_contracts_only(
    ir: &IRProgram,
    config: &VerifyConfig,
) -> Vec<VerificationResult> {
    let solver_family = match config.solver_selection {
        SolverSelection::Cvc5 => {
            if float_route::program_uses_float(ir) {
                return vec![float_requires_z3_result("verification")];
            }
            if !is_solver_family_available(SolverFamily::Cvc5) {
                return vec![unavailable_solver_result(
                    "verification",
                    "requested solver `cvc5` is not available in this build".to_owned(),
                )];
            }
            SolverFamily::Cvc5
        }
        SolverSelection::Z3 | SolverSelection::Auto | SolverSelection::Both => SolverFamily::Z3,
    };

    match panic::catch_unwind(AssertUnwindSafe(|| {
        let mut event_sink = ignore_verification_stream_event;
        let _failures = solver::FailureScope::enter();
        let mut run =
            match VerifyAllRun::new(ir, config, solver_family, solver_family, &mut event_sink) {
                Ok(run) => run,
                Err(reason) => {
                    return vec![match solver::pending_error() {
                        Some(error) => backend_failure_result("verification_context", &error),
                        None => VerificationResult::Unprovable {
                            assumptions: Vec::new(),
                            name: "verification_context".into(),
                            hint: reason,
                            span: None,
                            file: None,
                        },
                    }]
                }
            };
        run.verify_function_contracts();
        run.finish()
    })) {
        Ok(results) => results,
        Err(payload) => vec![VerificationResult::Unprovable {
            assumptions: Vec::new(),
            name: "fn_verification".to_owned(),
            hint: internal_verifier_hint(
                &format!(
                    "running {} function verification",
                    solver_label(solver_family)
                ),
                &panic_message(payload),
            ),
            span: None,
            file: None,
        }],
    }
}

/// Verify only theorem and lemma proof obligations in an IR program.
///
/// This focused entry point is intended for explicit editor or REPL preflight
/// commands. It does not dispatch verify blocks, scenes, props, or function
/// contract checks. Expensive proof search follows the supplied
/// [`VerifyConfig`], so IC3/PDR remains disabled unless `no_ic3` is false.
pub fn verify_proof_obligations_only(
    ir: &IRProgram,
    config: &VerifyConfig,
) -> Vec<VerificationResult> {
    let solver_family = match config.solver_selection {
        SolverSelection::Cvc5 => {
            if float_route::program_uses_float(ir) {
                return vec![float_requires_z3_result("proof_verification")];
            }
            if !is_solver_family_available(SolverFamily::Cvc5) {
                return vec![unavailable_solver_result(
                    "proof_verification",
                    "requested solver `cvc5` is not available in this build".to_owned(),
                )];
            }
            SolverFamily::Cvc5
        }
        SolverSelection::Z3 | SolverSelection::Auto | SolverSelection::Both => SolverFamily::Z3,
    };

    match panic::catch_unwind(AssertUnwindSafe(|| {
        let mut event_sink = ignore_verification_stream_event;
        let _failures = solver::FailureScope::enter();
        let mut run =
            match VerifyAllRun::new(ir, config, solver_family, solver_family, &mut event_sink) {
                Ok(run) => run,
                Err(reason) => {
                    return vec![match solver::pending_error() {
                        Some(error) => backend_failure_result("verification_context", &error),
                        None => VerificationResult::Unprovable {
                            assumptions: Vec::new(),
                            name: "verification_context".into(),
                            hint: reason,
                            span: None,
                            file: None,
                        },
                    }]
                }
            };
        run.verify_lemmas();
        run.verify_theorems();
        run.finish()
    })) {
        Ok(results) => results,
        Err(payload) => vec![VerificationResult::Unprovable {
            assumptions: Vec::new(),
            name: "proof_verification".to_owned(),
            hint: internal_verifier_hint(
                &format!(
                    "running {} proof obligation verification",
                    solver_label(solver_family)
                ),
                &panic_message(payload),
            ),
            span: None,
            file: None,
        }],
    }
}

fn verify_all_single(
    ir: &IRProgram,
    config: &VerifyConfig,
    solver_family: SolverFamily,
    scene_solver_family: SolverFamily,
    chc_family: SolverFamily,
    event_sink: &mut dyn FnMut(&VerificationStreamEvent),
) -> Vec<VerificationResult> {
    match panic::catch_unwind(AssertUnwindSafe(|| {
        verify_all_single_impl(
            ir,
            config,
            solver_family,
            scene_solver_family,
            chc_family,
            event_sink,
        )
    })) {
        Ok(results) => results,
        Err(payload) => {
            let result = VerificationResult::Unprovable {
                assumptions: Vec::new(),
                name: "verification".to_owned(),
                hint: internal_verifier_hint(
                    &format!("running {} backend", solver_label(solver_family)),
                    &panic_message(payload),
                ),
                span: None,
                file: None,
            };
            emit_stream_result(event_sink, &result);
            vec![result]
        }
    }
}

fn verify_all_single_impl(
    ir: &IRProgram,
    config: &VerifyConfig,
    solver_family: SolverFamily,
    scene_solver_family: SolverFamily,
    chc_family: SolverFamily,
    event_sink: &mut dyn FnMut(&VerificationStreamEvent),
) -> Vec<VerificationResult> {
    if let Err(hint) = set_active_solver_family(solver_family) {
        let result = unavailable_solver_result("verification", hint);
        emit_stream_result(event_sink, &result);
        return vec![result];
    }
    if let Err(hint) = chc::set_active_chc_family(chc_family) {
        let result = unavailable_solver_result("chc_backend", hint);
        emit_stream_result(event_sink, &result);
        return vec![result];
    }
    let _failures = solver::FailureScope::enter();
    match VerifyAllRun::new(ir, config, solver_family, scene_solver_family, event_sink) {
        Ok(run) => run.run(),
        Err(reason) => {
            let result = match solver::pending_error() {
                Some(error) => backend_failure_result("verification_context", &error),
                None => VerificationResult::VerificationError {
                    name: "verification_context".into(),
                    category: VerificationErrorCategory::Internal,
                    phase: VerificationPhase::Verification,
                    backend: solver_label(solver_family).into(),
                    reason,
                    completed_results: vec![],
                    span: None,
                    file: None,
                },
            };
            emit_stream_result(event_sink, &result);
            vec![result]
        }
    }
}

struct VerifyAllRun<'a, 'e> {
    ir: &'a IRProgram,
    config: &'a VerifyConfig,
    solver_family: SolverFamily,
    scene_solver_family: SolverFamily,
    vctx: VerifyContext,
    defs: defenv::DefEnv,
    deadline: Option<Instant>,
    results: Vec<VerificationResult>,
    axiom_assumptions: Vec<TrustedAssumption>,
    /// The program has interleavable bodies: `verify` blocks and scenes use
    /// the process route; system-level proofs and props reject them.
    processes: bool,
    event_sink: &'e mut dyn FnMut(&VerificationStreamEvent),
}

impl<'a, 'e> VerifyAllRun<'a, 'e> {
    fn new(
        ir: &'a IRProgram,
        config: &'a VerifyConfig,
        solver_family: SolverFamily,
        scene_solver_family: SolverFamily,
        event_sink: &'e mut dyn FnMut(&VerificationStreamEvent),
    ) -> Result<Self, String> {
        Ok(Self {
            ir,
            config,
            solver_family,
            scene_solver_family,
            vctx: context::VerifyContext::try_from_ir(ir)?,
            defs: defenv::DefEnv::from_ir(ir),
            deadline: verification_deadline(config),
            results: Vec::new(),
            axiom_assumptions: build_axiom_assumptions(&ir.axioms),
            processes: ir.has_process_bodies(),
            event_sink,
        })
    }

    fn run(mut self) -> Vec<VerificationResult> {
        self.verify_function_contracts();
        if self.has_blocking_function_preflight_failure() {
            // Nothing that may rely on an unproved function is checked, but
            // every selected target is still reported, and lemmas that do not
            // reach an unproved function run as usual.
            let unproved = self.unproved_function_names();
            self.verify_lemmas_blocked_by(&unproved);
            self.report_blocked_system_targets(&unproved);
            return self.finish();
        }
        self.verify_lemmas();
        self.verify_blocks();
        self.verify_scenes();
        self.verify_theorems();
        self.verify_props();
        self.finish()
    }

    fn finish(mut self) -> Vec<VerificationResult> {
        if let Some(error) = solver::pending_error() {
            if !self.results.iter().any(|result| {
                matches!(
                    result,
                    VerificationResult::VerificationError {
                        category: VerificationErrorCategory::BackendFailure,
                        ..
                    }
                )
            }) {
                self.push_result(backend_failure_result("verification", &error));
            }
        }
        self.results
    }

    fn push_result(&mut self, result: VerificationResult) {
        let result = match solver::pending_error() {
            Some(error) => backend_failure_result(result.name(), &error)
                .with_source(result.span(), result.file().map(str::to_owned)),
            None => result,
        };
        let result = result.with_axioms(&self.axiom_assumptions);
        emit_stream_result(self.event_sink, &result);
        self.results.push(result);
    }

    fn effective_config_for_target(
        &mut self,
        name: &str,
        span: Option<crate::span::Span>,
        file: Option<String>,
    ) -> Option<VerifyConfig> {
        if solver::pending_error().is_some() {
            return None;
        }
        let Some(effective_config) = clamp_config_to_deadline(self.config, self.deadline) else {
            self.push_result(VerificationResult::Unprovable {
                assumptions: Vec::new(),
                name: name.to_owned(),
                hint: verification_timeout_hint(self.config),
                span,
                file,
            });
            return None;
        };
        Some(effective_config)
    }

    /// Functions whose contract verification did not end in a proof.
    fn unproved_function_names(&self) -> Vec<String> {
        let mut names: Vec<String> = self
            .results
            .iter()
            .filter(|result| {
                matches!(
                    result,
                    VerificationResult::FnContractFailed { .. }
                        | VerificationResult::Unprovable { .. }
                        | VerificationResult::VerificationError { .. }
                )
            })
            .map(|result| {
                let name = result_name(result);
                let function = name.strip_prefix("fn_").unwrap_or(name);
                if self.ir.functions.iter().any(|f| f.name == function) {
                    function.to_owned()
                } else {
                    name.to_owned()
                }
            })
            .collect();
        names.sort();
        names.dedup();
        names
    }

    /// The unproved functions reachable from `exprs` through definitions.
    fn unproved_functions_reached_by(&self, exprs: &[IRExpr], unproved: &[String]) -> Vec<String> {
        let mut reached = HashSet::new();
        collect_def_refs_in_exprs(exprs, &mut reached);
        let mut pending: Vec<String> = reached.iter().cloned().collect();
        while let Some(name) = pending.pop() {
            let Some(function) = self.ir.functions.iter().find(|f| f.name == name) else {
                continue;
            };
            let mut inner = HashSet::new();
            collect_def_refs_in_exprs(std::slice::from_ref(&function.body), &mut inner);
            collect_def_refs_in_exprs(&function.requires, &mut inner);
            collect_def_refs_in_exprs(&function.ensures, &mut inner);
            for callee in inner {
                if reached.insert(callee.clone()) {
                    pending.push(callee);
                }
            }
        }
        unproved
            .iter()
            .filter(|name| reached.contains(*name))
            .cloned()
            .collect()
    }

    fn push_blocked(
        &mut self,
        name: &str,
        functions: &[String],
        span: Option<crate::span::Span>,
        file: Option<String>,
    ) {
        let listed = functions
            .iter()
            .map(|function| format!("`{function}`"))
            .collect::<Vec<_>>()
            .join(", ");
        self.push_result(VerificationResult::Unprovable {
            name: name.to_owned(),
            hint: crate::messages::blocked_by_unproved_functions(&listed),
            assumptions: Vec::new(),
            span,
            file,
        });
    }

    /// Run the lemmas that reach no unproved function; report the others.
    fn verify_lemmas_blocked_by(&mut self, unproved: &[String]) {
        let blocked: HashMap<String, Vec<String>> = self
            .ir
            .lemmas
            .iter()
            .filter_map(|lemma| {
                let reached = self.unproved_functions_reached_by(&lemma.body, unproved);
                (!reached.is_empty()).then(|| (lemma.name.clone(), reached))
            })
            .collect();
        self.verify_lemmas_except(&blocked);
        for lemma in &self.ir.lemmas {
            if !should_run_target(self.config, VerifyTargetKind::Lemma, &lemma.name) {
                continue;
            }
            if let Some(functions) = blocked.get(&lemma.name) {
                self.push_blocked(&lemma.name, functions, lemma.span, lemma.file.clone());
            }
        }
    }

    /// System-level targets may call any function through commands, actions
    /// and queries, so each selected one is reported as blocked.
    fn report_blocked_system_targets(&mut self, unproved: &[String]) {
        let config = self.config;
        let mut blocked = Vec::new();
        for block in &self.ir.verifies {
            if should_run_target(config, VerifyTargetKind::Verify, &block.name) {
                blocked.push((block.name.clone(), block.span, block.file.clone()));
            }
        }
        for block in &self.ir.scenes {
            if should_run_target(config, VerifyTargetKind::Scene, &block.name) {
                blocked.push((block.name.clone(), block.span, block.file.clone()));
            }
        }
        for block in &self.ir.theorems {
            if should_run_target(config, VerifyTargetKind::Theorem, &block.name) {
                blocked.push((block.name.clone(), block.span, block.file.clone()));
            }
        }
        for (name, span, file) in blocked {
            self.push_blocked(&name, unproved, span, file);
        }
    }

    fn verify_lemmas(&mut self) {
        self.verify_lemmas_except(&HashMap::new());
    }

    fn verify_lemmas_except(&mut self, blocked: &HashMap<String, Vec<String>>) {
        let dependencies = preflight::selected_verify_dependencies(self.ir, self.config);
        for lemma_block in &self.ir.lemmas {
            if blocked.contains_key(&lemma_block.name) {
                continue;
            }
            let selected =
                should_run_target(self.config, VerifyTargetKind::Lemma, &lemma_block.name);
            if !selected
                && (!should_prepare_lemma_dependency(self.config)
                    || dependencies
                        .as_ref()
                        .is_some_and(|deps| !deps.contains(&lemma_block.name)))
            {
                continue;
            }
            let Some(effective_config) = self.effective_config_for_selected(
                selected,
                &lemma_block.name,
                lemma_block.span,
                lemma_block.file.clone(),
            ) else {
                continue;
            };
            if let Err(hint) = set_active_solver_family(self.solver_family) {
                if selected {
                    self.push_result(
                        unavailable_solver_result(&lemma_block.name, hint)
                            .with_source(lemma_block.span, lemma_block.file.clone()),
                    );
                }
                continue;
            }
            let start = Instant::now();
            let result = catch_verification_panic(
                &lemma_block.name,
                lemma_block.span,
                lemma_block.file.clone(),
                "proving lemma",
                || {
                    check_lemma_block(&self.vctx, &self.defs, lemma_block, &effective_config)
                        .with_source(lemma_block.span, lemma_block.file.clone())
                },
            );
            let result = result.with_time_ms(elapsed_ms(&start));
            if matches!(&result, VerificationResult::Proved { .. }) {
                self.defs
                    .add_lemma_fact(&lemma_block.name, &lemma_block.body);
            }
            if selected {
                self.push_result(result);
            }
        }
    }

    fn effective_config_for_selected(
        &mut self,
        selected: bool,
        name: &str,
        span: Option<crate::span::Span>,
        file: Option<String>,
    ) -> Option<VerifyConfig> {
        if solver::pending_error().is_some() {
            return None;
        }
        let Some(effective_config) = clamp_config_to_deadline(self.config, self.deadline) else {
            if selected {
                self.push_result(VerificationResult::Unprovable {
                    assumptions: Vec::new(),
                    name: name.to_owned(),
                    hint: verification_timeout_hint(self.config),
                    span,
                    file,
                });
            }
            return None;
        };
        Some(effective_config)
    }

    fn verify_blocks(&mut self) {
        for verify_block in &self.ir.verifies {
            if !should_run_target(self.config, VerifyTargetKind::Verify, &verify_block.name) {
                continue;
            }
            let Some(effective_config) = self.effective_config_for_target(
                &verify_block.name,
                verify_block.span,
                verify_block.file.clone(),
            ) else {
                continue;
            };
            if let Err(hint) = set_active_solver_family(self.solver_family) {
                self.push_result(
                    unavailable_solver_result(&verify_block.name, hint)
                        .with_source(verify_block.span, verify_block.file.clone()),
                );
                continue;
            }
            clear_prop_precondition_obligations();
            clear_path_guard_stack();
            let start = Instant::now();
            let result = catch_verification_panic(
                &verify_block.name,
                verify_block.span,
                verify_block.file.clone(),
                "checking verify block",
                || {
                    // Return claims follow invocations, which only the process
                    // route records, also when every operation is atomic.
                    if self.processes
                        || ProcessInstances::needs_verify_machine(self.ir, verify_block)
                    {
                        return explicit::process::verify::check_verify_block(
                            self.ir,
                            &self.vctx,
                            &self.defs,
                            verify_block,
                            &effective_config,
                        )
                        .with_source(verify_block.span, verify_block.file.clone());
                    }
                    check_verify_block_tiered(
                        self.ir,
                        &self.vctx,
                        &self.defs,
                        verify_block,
                        &effective_config,
                        self.deadline,
                    )
                    .with_source(verify_block.span, verify_block.file.clone())
                },
            );
            let result = result.with_time_ms(elapsed_ms(&start));
            self.push_result_or_precondition_violation(
                &verify_block.name,
                verify_block.span,
                verify_block.file.clone(),
                result,
            );
        }
    }

    fn verify_scenes(&mut self) {
        for scene_block in &self.ir.scenes {
            if !should_run_target(self.config, VerifyTargetKind::Scene, &scene_block.name) {
                continue;
            }
            let Some(effective_config) = self.effective_config_for_target(
                &scene_block.name,
                scene_block.span,
                scene_block.file.clone(),
            ) else {
                continue;
            };
            let start = Instant::now();
            let result = catch_verification_panic(
                &scene_block.name,
                scene_block.span,
                scene_block.file.clone(),
                "checking scene block",
                || self.check_scene(scene_block, &effective_config),
            );
            let result = result.with_time_ms(elapsed_ms(&start));
            self.push_result(result);
        }
    }

    fn check_scene(
        &self,
        scene_block: &crate::ir::types::IRScene,
        config: &VerifyConfig,
    ) -> VerificationResult {
        // The symbolic scene encoding neither checks nor assumes operation
        // contracts. The process interpreter executes every operation exactly
        // (an atomic body is one transition) and checks `requires` and
        // `ensures` at their own boundaries, so it distinguishes a disabled
        // call from an invalid call and a broken postcondition.
        if self.processes
            || scene_reaches_operation_contracts(self.ir, scene_block)
            || ProcessInstances::requires_private_state(
                self.ir,
                scene_block.systems.iter().map(String::as_str),
            )
        {
            return explicit::process::verify::check_scene(self.ir, scene_block)
                .with_source(scene_block.span, scene_block.file.clone());
        }
        if scene_block.query_bindings.is_empty()
            && !scene::calls_workflow(self.ir, scene_block)
            && !call_domains::needs_prefix_check(self.ir)
        {
            if let Some(result) = relational::try_check_scene_block_relational(self.ir, scene_block)
            {
                return result.with_source(scene_block.span, scene_block.file.clone());
            }
        }
        if let Err(hint) = set_active_solver_family(self.scene_solver_family) {
            return unavailable_solver_result(&scene_block.name, hint)
                .with_source(scene_block.span, scene_block.file.clone());
        }
        check_scene_block(
            self.ir,
            &self.vctx,
            &self.defs,
            scene_block,
            config,
            self.deadline,
        )
        .with_source(scene_block.span, scene_block.file.clone())
    }

    fn verify_theorems(&mut self) {
        for theorem_block in &self.ir.theorems {
            if !should_run_target(self.config, VerifyTargetKind::Theorem, &theorem_block.name) {
                continue;
            }
            let Some(effective_config) = self.effective_config_for_target(
                &theorem_block.name,
                theorem_block.span,
                theorem_block.file.clone(),
            ) else {
                continue;
            };
            if let Err(hint) = set_active_solver_family(self.solver_family) {
                self.push_result(
                    unavailable_solver_result(&theorem_block.name, hint)
                        .with_source(theorem_block.span, theorem_block.file.clone()),
                );
                continue;
            }
            clear_prop_precondition_obligations();
            clear_path_guard_stack();
            let start = Instant::now();
            let result = catch_verification_panic(
                &theorem_block.name,
                theorem_block.span,
                theorem_block.file.clone(),
                "proving theorem",
                || {
                    if self.processes {
                        return process_route_rejects(
                            &theorem_block.name,
                            "theorems",
                            theorem_block.span,
                            theorem_block.file.clone(),
                        );
                    }
                    check_theorem_block(
                        self.ir,
                        &self.vctx,
                        &self.defs,
                        theorem_block,
                        &effective_config,
                        self.deadline,
                    )
                    .with_source(theorem_block.span, theorem_block.file.clone())
                },
            );
            let result = result.with_time_ms(elapsed_ms(&start));
            self.push_result_or_precondition_violation(
                &theorem_block.name,
                theorem_block.span,
                theorem_block.file.clone(),
                result,
            );
        }
    }

    fn verify_function_contracts(&mut self) {
        if self.config.no_fn_verify {
            if self.ir.computed_constant_names().next().is_some() {
                let required = recursive::reachable_function_names(self.ir, self.config);
                for name in self
                    .ir
                    .computed_constant_names()
                    .filter(|n| required.contains(*n))
                {
                    self.push_result(VerificationResult::Unprovable {
                        name: format!("fn_{name}"),
                        hint: "computed constant requires initializer verification, disabled by --no-fn-verify".into(),
                        assumptions: Vec::new(), span: None, file: None,
                    });
                }
            }
            if !self.ir.functions.iter().any(|f| f.is_atomic_computation) {
                return;
            }
        }
        if let Err(hint) = set_active_solver_family(self.solver_family) {
            self.push_result(unavailable_solver_result("fn_verification", hint));
        } else {
            let event_sink = &mut self.event_sink;
            let results = &mut self.results;
            verify_fn_contracts(
                self.ir,
                &self.vctx,
                &self.defs,
                self.config,
                self.deadline,
                &mut |result| {
                    let result = match solver::pending_error() {
                        Some(_) if matches!(&result, VerificationResult::Unprovable{hint,..} if hint==fn_verify::BACKEND_BLOCKED) => {
                            result
                        }
                        Some(error) => backend_failure_result(result.name(), &error)
                            .with_source(result.span(), result.file().map(str::to_owned)),
                        None => result,
                    };
                    emit_stream_result(event_sink, &result);
                    results.push(result);
                },
            );
        }
    }

    fn has_blocking_function_preflight_failure(&self) -> bool {
        self.results.iter().any(|result| {
            matches!(
                result,
                VerificationResult::FnContractFailed { .. }
                    | VerificationResult::Unprovable { .. }
                    | VerificationResult::VerificationError { .. }
            )
        })
    }

    fn verify_props(&mut self) {
        if self.config.no_prop_verify || !target_kind_matches(self.config, VerifyTargetKind::Prop) {
            return;
        }
        let covered = self.covered_prop_names();
        for func in &self.ir.functions {
            self.verify_prop_function(func, &covered);
        }
    }

    fn covered_prop_names(&self) -> HashSet<String> {
        let mut covered = HashSet::new();
        for theorem in &self.ir.theorems {
            collect_def_refs_in_exprs(&theorem.shows, &mut covered);
            collect_def_refs_in_exprs(&theorem.invariants, &mut covered);
            let expanded: Vec<IRExpr> = theorem
                .shows
                .iter()
                .chain(theorem.invariants.iter())
                .map(|expr| expand_through_defs(expr, &self.defs))
                .collect();
            collect_def_refs_in_exprs(&expanded, &mut covered);
        }
        for verify in &self.ir.verifies {
            collect_def_refs_in_exprs(&verify.asserts, &mut covered);
            let expanded: Vec<IRExpr> = verify
                .asserts
                .iter()
                .map(|expr| expand_through_defs(expr, &self.defs))
                .collect();
            collect_def_refs_in_exprs(&expanded, &mut covered);
        }
        covered
    }

    fn verify_prop_function(&mut self, func: &IRFunction, covered: &HashSet<String>) {
        if !should_run_target(self.config, VerifyTargetKind::Prop, &func.name) {
            return;
        }
        let Some(target_system) = func.prop_target.as_ref() else {
            return;
        };
        if self.config.target.is_none() && covered.contains(&func.name) {
            return;
        }
        let result_name = format!("prop_{}", func.name);
        let Some(effective_config) =
            self.effective_config_for_target(&result_name, func.span, func.file.clone())
        else {
            return;
        };
        if self.processes {
            self.push_result(process_route_rejects(
                &result_name,
                "props",
                func.span,
                func.file.clone(),
            ));
            return;
        }
        if let Some(result) = self.prop_preflight_result(func, &result_name) {
            self.push_result(result);
            return;
        }
        let start = Instant::now();
        let result = catch_verification_panic(
            &result_name,
            func.span,
            func.file.clone(),
            "verifying prop",
            || self.check_prop_function(func, target_system, &effective_config),
        );
        let result = result.with_time_ms(elapsed_ms(&start));
        self.push_result(result);
    }

    fn prop_preflight_result(
        &self,
        func: &IRFunction,
        result_name: &str,
    ) -> Option<VerificationResult> {
        if let Err(hint) = set_active_solver_family(self.solver_family) {
            return Some(
                unavailable_solver_result(result_name, hint)
                    .with_source(func.span, func.file.clone()),
            );
        }
        if func.ty != IRType::Bool {
            return Some(
                VerificationResult::Unprovable {
                    assumptions: Vec::new(),
                    name: result_name.to_owned(),
                    hint: format!(
                        "internal error: prop `{}` has non-Bool return type {:?}",
                        func.name, func.ty
                    ),
                    span: None,
                    file: None,
                }
                .with_source(func.span, func.file.clone()),
            );
        }
        None
    }

    fn check_prop_function(
        &self,
        func: &IRFunction,
        target_system: &str,
        config: &VerifyConfig,
    ) -> VerificationResult {
        if let Some(missing) = target_system
            .split(',')
            .find(|name| !self.ir.systems.iter().any(|system| system.name == *name))
        {
            return VerificationResult::Unprovable {
                name: synthetic_prop_name(func),
                hint: format!("unknown proposition target system `{missing}`"),
                assumptions: Vec::new(),
                span: func.span,
                file: func.file.clone(),
            };
        }
        if config.bounded_only {
            return check_prop_bmc_fallback(
                self.ir,
                &self.vctx,
                &self.defs,
                func,
                target_system,
                config,
                self.deadline,
            );
        }
        let synthetic_theorem = synthetic_prop_theorem(func, target_system);
        let theorem_result = check_theorem_block(
            self.ir,
            &self.vctx,
            &self.defs,
            &synthetic_theorem,
            config,
            self.deadline,
        )
        .with_source(func.span, func.file.clone());
        if config.unbounded_only {
            theorem_result
        } else if matches!(theorem_result, VerificationResult::Unprovable { .. }) {
            check_prop_bmc_fallback(
                self.ir,
                &self.vctx,
                &self.defs,
                func,
                target_system,
                config,
                self.deadline,
            )
        } else if matches!(theorem_result, VerificationResult::Proved { .. }) {
            let bounded_result = check_prop_bmc_fallback(
                self.ir,
                &self.vctx,
                &self.defs,
                func,
                target_system,
                config,
                self.deadline,
            );
            if matches!(
                bounded_result,
                VerificationResult::Counterexample { .. } | VerificationResult::Deadlock { .. }
            ) {
                bounded_result
            } else {
                theorem_result
            }
        } else {
            theorem_result
        }
    }

    fn push_result_or_precondition_violation(
        &mut self,
        name: &str,
        span: Option<crate::span::Span>,
        file: Option<String>,
        result: VerificationResult,
    ) {
        if let Some(violation) = check_prop_precondition_obligations() {
            self.push_result(VerificationResult::Unprovable {
                assumptions: Vec::new(),
                name: name.to_owned(),
                hint: violation,
                span,
                file,
            });
        } else {
            self.push_result(result);
        }
    }
}

fn target_kind_matches(config: &VerifyConfig, kind: VerifyTargetKind) -> bool {
    config
        .target
        .as_ref()
        .is_none_or(|selector| selector.kind.is_none_or(|selected| selected == kind))
}

/// Extract the source span from an `IRExpr` (top-level only).
pub(super) fn expr_span(e: &IRExpr) -> Option<crate::span::Span> {
    match e {
        IRExpr::Lit { span, .. }
        | IRExpr::Var { span, .. }
        | IRExpr::Ctor { span, .. }
        | IRExpr::BinOp { span, .. }
        | IRExpr::UnOp { span, .. }
        | IRExpr::App { span, .. }
        | IRExpr::Lam { span, .. }
        | IRExpr::Let { span, .. }
        | IRExpr::Forall { span, .. }
        | IRExpr::Exists { span, .. }
        | IRExpr::One { span, .. }
        | IRExpr::Lone { span, .. }
        | IRExpr::Field { span, .. }
        | IRExpr::Prime { span, .. }
        | IRExpr::Always { span, .. }
        | IRExpr::Eventually { span, .. }
        | IRExpr::Until { span, .. }
        | IRExpr::Historically { span, .. }
        | IRExpr::Once { span, .. }
        | IRExpr::Previously { span, .. }
        | IRExpr::Since { span, .. }
        | IRExpr::Match { span, .. }
        | IRExpr::Choose { span, .. }
        | IRExpr::MapUpdate { span, .. }
        | IRExpr::Index { span, .. }
        | IRExpr::SetLit { span, .. }
        | IRExpr::SeqLit { span, .. }
        | IRExpr::Tuple { span, .. }
        | IRExpr::MapLit { span, .. }
        | IRExpr::SetComp { span, .. }
        | IRExpr::RelComp { span, .. }
        | IRExpr::Card { span, .. }
        | IRExpr::Assert { span, .. }
        | IRExpr::Assume { span, .. }
        | IRExpr::Sorry { span, .. }
        | IRExpr::Todo { span, .. }
        | IRExpr::Block { span, .. }
        | IRExpr::VarDecl { span, .. }
        | IRExpr::While { span, .. }
        | IRExpr::IfElse { span, .. }
        | IRExpr::Saw { span, .. }
        | IRExpr::Aggregate { span, .. } => *span,
    }
}

// ── Direct deadlock detection ( / revised) ──────────

/// Check for a global deadlock at the verification site.
///
/// Returns `Some(Deadlock)` when the verification site has stutter
/// opted out AND the BMC's transition relation is unsatisfiable from
/// the initial state for at least one step. Returns `None` otherwise.
///
/// The check is intentionally minimal: it builds a small (1-step)
/// pool, asserts the initial state, asserts a single transition, and
/// asks the SMT whether any valid event sequence exists from step 0
/// to step 1. Per (revised) and (revised), under
/// stutter-off the only legal trace step is a real event firing; if
/// every event is disabled at the initial state, that single
/// transition constraint is `false`, the solver returns UNSAT, and
/// we report a deadlock instead of letting downstream proof
/// techniques (1-induction, IC3, BMC) vacuously "prove" the property
/// from a contradictory transition relation.
///
/// **Limitation:** the current check only catches deadlock at the
/// initial state. Reaching-state deadlocks (system runs for a few
/// steps then deadlocks) are handled by the reachable-prefix successor probe
/// in `detect_bmc_deadlock`.
fn check_for_deadlock(
    ir: &IRProgram,
    vctx: &VerifyContext,
    verify_block: &IRVerify,
    config: &VerifyConfig,
    deadline: Option<Instant>,
    witness_semantics: WitnessSemantics,
) -> Option<VerificationResult> {
    let system = transition::TransitionSystemSpec::for_verify_shallow(ir, vctx, verify_block)?;
    if system.bound() == 0 && !config.proof_search_enabled() {
        // The initial state is the frontier of a zero-transition check.
        // Unbounded proof search still needs the deadlock pre-check.
        return None;
    }
    let encoding = match transition::TransitionSmtEncoding::from_plan(
        transition::TransitionExecutionPlan::for_deadlock_probe(system),
    ) {
        Ok(encoding) => encoding,
        Err(_) => return None,
    };
    let pool = encoding.pool();
    let solver = AbideSolver::new();
    if let Some(timeout_ms) = clamp_timeout_to_deadline(config.bmc_timeout_ms, deadline) {
        if timeout_ms > 0 {
            solver.set_timeout(timeout_ms);
        }
    } else {
        return Some(VerificationResult::Unprovable {
            assumptions: Vec::new(),
            name: verify_block.name.clone(),
            hint: verification_timeout_hint(config),
            span: verify_block.span,
            file: verify_block.file.clone(),
        });
    }

    for c in encoding.initial_constraints() {
        solver.assert(c);
    }
    for c in encoding.domain_constraints() {
        solver.assert(c);
    }
    for c in &encoding.fire_tracking().constraints {
        solver.assert(c);
    }

    match solver.check() {
        SatResult::Unsat => {
            let assert_span = if verify_block.asserts.len() == 1 {
                expr_span(&verify_block.asserts[0])
            } else {
                None
            };
            // Extract per-event diagnostics from the initial state.
            // Build a solver with just initial+domain (no transitions)
            // to get a model of the initial state.
            let diag_solver = AbideSolver::new();
            if let Some(timeout_ms) = clamp_timeout_to_deadline(config.bmc_timeout_ms, deadline) {
                if timeout_ms > 0 {
                    diag_solver.set_timeout(timeout_ms);
                }
            }
            for c in encoding.initial_constraints() {
                diag_solver.assert(c);
            }
            for c in encoding.domain_constraints() {
                diag_solver.assert(c);
            }
            let (event_diagnostics, evidence, evidence_extraction_error) =
                if let SatResult::Sat = diag_solver.check() {
                    let diagnostics = extract_deadlock_diagnostics(
                        &diag_solver,
                        pool,
                        vctx,
                        encoding.system().relevant_entities(),
                        encoding.system().relevant_systems(),
                        0,
                    );
                    let evidence = match witness_semantics {
                        WitnessSemantics::Operational => extract_initial_operational_deadlock(
                            &diag_solver,
                            pool,
                            vctx,
                            encoding.system().relevant_entities(),
                            encoding.system().relevant_systems(),
                        )
                        .and_then(operational_evidence),
                        WitnessSemantics::Relational => extract_initial_relational_deadlock(
                            &diag_solver,
                            pool,
                            vctx,
                            encoding.system().relevant_entities(),
                            encoding.system().relevant_systems(),
                        )
                        .and_then(relational_evidence),
                    };
                    match evidence {
                        Ok(evidence) => (diagnostics, Some(evidence), None),
                        Err(err) => (diagnostics, None, Some(err)),
                    }
                } else {
                    (vec![], None, None)
                };

            Some(VerificationResult::Deadlock {
                name: verify_block.name.clone(),
                evidence,
                evidence_extraction_error,
                step: 0,
                reason: "no events are enabled at the initial state and stutter is opted out"
                    .to_owned(),
                event_diagnostics,
                assumptions: build_assumptions_for_system_scope(
                    ir,
                    &verify_block
                        .systems
                        .iter()
                        .map(|s| s.name.clone())
                        .collect::<Vec<_>>(),
                    &verify_block.assumption_set,
                    &[],
                ),
                span: assert_span,
                file: None,
            })
        }
        SatResult::Error(error) => Some(backend_failure_result("initial_state", &error)),
        SatResult::Sat | SatResult::Unknown(_) => None,
    }
}

/// Search for a reachable state with no legal successor before the frontier.
/// Each query fixes the entire reachable prefix and existentially closes the
/// successor relation over its remaining state and transition-choice symbols.
fn find_deadlock_step(ctx: DeadlockProbeCtx<'_>) -> Result<Option<DeadlockProbeOutcome>, String> {
    let selected_parts_for_bound = |bound| transition::TransitionSelectedParts {
        selected_system_names: ctx
            .relevant_systems
            .iter()
            .map(|sys| sys.name.clone())
            .collect(),
        relevant_entities: ctx.relevant_entities.to_vec(),
        relevant_systems: ctx.relevant_systems.to_vec(),
        slots_per_entity: ctx.scope.clone(),
        bound,
        store_ranges: ctx.store_ranges.clone(),
        activations: ctx.verify_block.activations.clone(),
        initial_constraints: ctx.verify_block.initial_constraints.clone(),
    };
    let encode = |bound| {
        let system = transition::TransitionSystemSpec::from_selected(
            ctx.ir,
            ctx.vctx,
            selected_parts_for_bound(bound),
            &ctx.verify_block.assumption_set,
        )
        .ok_or_else(|| "could not construct symbolic deadlock obligation".to_owned())?;
        transition::TransitionSmtEncoding::from_plan(
            transition::TransitionExecutionPlan::for_prefix_probe(system, bound),
        )
    };

    for depth in 0..ctx.bound {
        let prefix = encode(depth)?;
        let extension = encode(depth + 1)?;
        let pool = prefix.pool();
        let inputs: Vec<_> = pool
            .field_vars
            .values()
            .chain(pool.active_vars.values())
            .chain(pool.system_field_vars.values())
            .flat_map(|steps| steps.iter().map(SmtValue::to_dynamic))
            .collect();
        let successor_constraints: Vec<_> = extension
            .initial_constraints()
            .iter()
            .chain(extension.system_initial_constraints())
            .chain(extension.domain_constraints())
            .chain(&extension.fire_tracking().constraints)
            .collect();
        let has_successor = smt::bool_and(&successor_constraints).exists_except(&inputs)?;
        let solver = bmc_solver(ctx.config, &prefix);
        solver.assert(smt::bool_not(&has_successor));
        match solver.check() {
            SatResult::Unsat => continue,
            SatResult::Error(error) => return Err(error.to_string()),
            SatResult::Unknown(reason) => {
                return Err(format!(
                    "symbolic deadlock probe was inconclusive: {reason}"
                ))
            }
            SatResult::Sat => {}
        }
        let evidence = match ctx.witness_semantics {
            WitnessSemantics::Operational => extract_operational_deadlock_with_fire(
                &solver,
                pool,
                ctx.vctx,
                ctx.relevant_entities,
                ctx.relevant_systems,
                prefix.fire_tracking(),
                depth,
            )
            .and_then(operational_evidence),
            WitnessSemantics::Relational => extract_relational_deadlock(
                &solver,
                pool,
                ctx.vctx,
                ctx.relevant_entities,
                ctx.relevant_systems,
                depth,
            )
            .and_then(relational_evidence),
        };
        let (evidence, evidence_extraction_error) = match evidence {
            Ok(evidence) => (Some(evidence), None),
            Err(err) => (None, Some(err)),
        };
        let diagnostics = extract_deadlock_diagnostics(
            &solver,
            pool,
            ctx.vctx,
            ctx.relevant_entities,
            ctx.relevant_systems,
            depth,
        );
        return Ok(Some((
            depth,
            evidence,
            evidence_extraction_error,
            diagnostics,
        )));
    }
    Ok(None)
}

// ── Tiered dispatch for verify blocks ───────────────────────────────

fn record_verify_assert_precondition_obligations(
    ir: &IRProgram,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    verify_block: &IRVerify,
) -> Result<(), String> {
    let (scope, system_names, bound, store_ranges) = compute_verify_scope(ir, verify_block);
    let (relevant_entities, relevant_systems) = select_verify_relevant(ir, &scope, &system_names);
    let pool_bound = bound.max(1);
    let pool =
        create_slot_pool_with_systems(&relevant_entities, &scope, pool_bound, &relevant_systems)?;

    let ctx = PropertyCtx::for_verify(&store_ranges, &relevant_systems, &verify_block.activations)?;
    let encode = |expr: &IRExpr| {
        property::encode_prop_expr_with_ctx(&pool, vctx, defs, &ctx, expr, 0).map(|_| ())
    };
    for expr in &verify_block.asserts {
        if bound == 0 && expr.contains_prime() {
            continue;
        }
        if defs.needs_strict_evaluation(expr) {
            check_source_expression_domains(expr, defs, &encode)?;
        } else {
            // Record other call and division obligations where the state encoder applies.
            let _ = encode(expr);
        }
    }
    Ok(())
}

/// A liveness reduction may inline and discard strict helper arguments. Check
/// its state predicates before reduction. A future state's presence cannot
/// be inferred from the trigger in an earlier state.
fn check_source_expression_domains(
    expr: &IRExpr,
    defs: &defenv::DefEnv,
    encode: &impl Fn(&IRExpr) -> Result<(), String>,
) -> Result<(), String> {
    if temporal::contains_liveness(expr) {
        let mut result = Ok(());
        expr.for_each_child(&mut |child| {
            if result.is_ok() && defs.needs_strict_evaluation(child) {
                result = check_source_expression_domains(child, defs, encode);
            }
        });
        result
    } else {
        encode(expr).map_err(|err| {
            if err.contains(call_domains::MAP_KEY_DOMAIN)
                || err.contains(call_domains::SLICE_DOMAIN)
            {
                err
            } else {
                format!("{}: {err}", call_domains::MAP_KEY_DOMAIN)
            }
        })
    }
}

/// Check a verify block using tiered dispatch ():
///
/// 1. If asserts contain `eventually`, skip Tier 1 (liveness can't be proved by induction)
/// 2. **Tier 1a:** Try 1-induction with timeout — if PROVED, done
/// 3. **Tier 1b:** Try IC3/PDR — discovers strengthening invariants automatically
/// 4. **Tier 2:** Fall back to bounded model checking with `[0..N]` depth
///
/// The user writes the same `verify` block regardless of which tier succeeds.
/// Whether any operation declares a postcondition. Postconditions are
/// reached-completion obligations discharged before any verify/theorem route
/// runs; routes without that check (scenes, SyGuS) must fail closed.
/// Whether an operation the scene can reach (its events and their callees,
/// transitively) states `requires` or `ensures`.
pub(super) fn scene_reaches_operation_contracts(
    ir: &IRProgram,
    scene: &crate::ir::types::IRScene,
) -> bool {
    scene_operations(ir, scene)
        .iter()
        .any(|operation| ir.operation_has_contract(operation))
}

/// The operations a scene can run: its events and their callees.
pub(super) fn scene_operations(
    ir: &IRProgram,
    scene: &crate::ir::types::IRScene,
) -> std::collections::BTreeSet<crate::ir::types::OperationKey> {
    ir.reachable_operations(scene.events.iter().map(|event| {
        let system = scene
            .system_aliases
            .get(&event.system)
            .cloned()
            .unwrap_or_else(|| event.system.clone());
        (system, event.event.clone())
    }))
}

pub(super) fn operation_postconditions_present(ir: &IRProgram) -> bool {
    ir.entities
        .iter()
        .flat_map(|entity| &entity.transitions)
        .any(|transition| transition.postcondition.is_some())
        || ir
            .systems
            .iter()
            .flat_map(|system| &system.actions)
            .any(|action| action.postcondition.is_some())
}

/// The verify block with the declared invariants in its scope merged into
/// its asserts, as `Always`-wrapped properties: every claim, on every route,
/// is checked together with them, and the user never restates one.
///
/// Entity invariants travel with the entity type: each becomes
/// `Always { Forall { __inv_self: E | rewritten_body } }`. System invariants
/// stay scoped to the LITERAL target systems, not the crosscall-expanded
/// set, so a callee system's invariant does not leak into the caller's
/// claim. A return claim keeps its target.
pub(crate) fn with_scope_invariants<'a>(
    ir: &IRProgram,
    defs: &defenv::DefEnv,
    verify_block: &'a IRVerify,
    collect: impl FnOnce(&defenv::DefEnv, &[crate::ir::types::IREntity], &[IRSystem]) -> Vec<IRExpr>,
) -> std::borrow::Cow<'a, IRVerify> {
    let (scope, system_names, _bound, _store_ranges) = compute_verify_scope(ir, verify_block);
    let (relevant_entities, _) = select_verify_relevant(ir, &scope, &system_names);
    let target_system_names: HashSet<&str> = verify_block
        .systems
        .iter()
        .map(|vs| vs.name.as_str())
        .collect();
    let target_systems: Vec<IRSystem> = ir
        .systems
        .iter()
        .filter(|s| target_system_names.contains(s.name.as_str()))
        .cloned()
        .collect();
    let invariant_asserts = collect(defs, &relevant_entities, &target_systems);
    if invariant_asserts.is_empty() {
        return std::borrow::Cow::Borrowed(verify_block);
    }
    let mut merged = verify_block.clone();
    merged.asserts.extend(invariant_asserts);
    std::borrow::Cow::Owned(merged)
}

fn unsupported_edge_formula(assertion: &IRExpr) -> bool {
    fn nested_prime(expr: &IRExpr) -> bool {
        if let IRExpr::Prime { expr, .. } = expr {
            return expr.contains_prime();
        }
        let mut nested = false;
        expr.for_each_child(&mut |child| nested |= nested_prime(child));
        nested
    }
    let body = match assertion {
        IRExpr::Always { body, .. } => body.as_ref(),
        other => other,
    };
    temporal::contains_temporal(body) || nested_prime(body)
}

fn check_verify_block_tiered(
    ir: &IRProgram,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    verify_block: &IRVerify,
    config: &VerifyConfig,
    deadline: Option<Instant>,
) -> VerificationResult {
    // A return claim is decided on the process route only.
    if ProcessInstances::needs_verify_machine(ir, verify_block) {
        return explicit::process::verify::check_verify_block(ir, vctx, defs, verify_block, config);
    }
    let (scope, system_names, _bound, _store_ranges) = compute_verify_scope(ir, verify_block);
    // store_ranges captured above but unused in tiered dispatch — the
    // downstream proof paths (induction, IC3, BMC, lasso) each call
    // compute_verify_scope independently and thread store_ranges to
    // PropertyCtx when applicable.
    let (relevant_entities, relevant_systems) = select_verify_relevant(ir, &scope, &system_names);
    let with_invariants =
        with_scope_invariants(ir, defs, verify_block, collect_in_scope_invariants);
    let effective_block: &IRVerify = &with_invariants;

    let mut domain_config;
    let config = if call_domains::needs_prefix_check(ir) {
        let system = transition::TransitionSystemSpec::for_verify(ir, vctx, effective_block, defs);
        if system.is_none()
            && (call_domains::operation_collection_domains(ir)
                || call_domains::operation_contracts_present(ir)
                || operation_postconditions_present(ir))
        {
            // Caller contracts cannot be skipped merely because no transition
            // system could be built for their prefix check.
            return verify_unprovable(
                effective_block,
                "operation caller contracts could not be checked for this verification scope"
                    .to_owned(),
                effective_block.span,
            );
        }
        if let Some(system) = system {
            match call_domains::check_system(&system, config) {
                Err(hint) => return verify_unprovable(effective_block, hint, effective_block.span),
                Ok(call_domains::Scope::Bounded) => {
                    if config.unbounded_only {
                        return verify_unprovable(effective_block, "call preconditions were established only within the bounded scope; unbounded call-domain proof is required".to_owned(), effective_block.span);
                    }
                    domain_config = config.clone();
                    domain_config.bounded_only = true;
                    &domain_config
                }
                Ok(call_domains::Scope::Unbounded) => config,
            }
        } else {
            config
        }
    } else {
        config
    };

    let edge_claim = effective_block.asserts.iter().any(IRExpr::contains_prime);
    if edge_claim
        && (config.unbounded_only
            || config.finite_bmc
            || relevant_systems.is_empty()
            || effective_block.asserts.iter().any(unsupported_edge_formula))
    {
        return verify_unprovable(effective_block, "primed assertions require bounded atomic system safety checks with a single successor and no nested temporal operators".into(), effective_block.span);
    }
    if config.finite_bmc {
        return finite_bmc::check(ir, effective_block, config);
    }

    // Every route, including induction and deadlock detection, presupposes
    // a feasible initial scope. Check explicit initial predicates once before
    // dispatch. A missing transition at depth zero says nothing about this.
    if !effective_block.initial_constraints.is_empty() {
        let system =
            transition::TransitionSystemSpec::for_initial_scope(ir, vctx, effective_block, defs);
        let Some(timeout) = clamp_timeout_to_deadline(config.bmc_timeout_ms, deadline) else {
            return verify_unprovable(
                effective_block,
                verification_timeout_hint(config),
                effective_block.span,
            );
        };
        match transition::TransitionSmtEncoding::initial_feasibility(system, timeout) {
            Ok(SatResult::Sat) => {}
            Ok(SatResult::Unsat) => {
                return inconsistent_initial_state(
                    effective_block,
                    solver_label(active_solver_family()),
                )
            }
            Ok(SatResult::Error(error)) => {
                return backend_failure_result(&effective_block.name, &error)
            }
            Ok(SatResult::Unknown(reason)) | Err(reason) => {
                return verify_unprovable(
                    effective_block,
                    format!("could not establish initial state feasibility: {reason}"),
                    effective_block.span,
                )
            }
        }
    }

    let verify_spec =
        transition::TransitionVerifyObligation::for_verify(ir, vctx, effective_block, defs);
    let has_liveness = verify_spec
        .as_ref()
        .is_some_and(transition::TransitionVerifyObligation::has_liveness);

    clear_prop_div_obligations();
    let collection_domain_failure =
        match record_verify_assert_precondition_obligations(ir, vctx, defs, effective_block) {
            Ok(()) => None,
            Err(reason)
                if reason.contains(call_domains::MAP_KEY_DOMAIN)
                    || reason.contains(call_domains::SLICE_DOMAIN) =>
            {
                Some(reason)
            }
            Err(reason) => return encoding_failure_result(&effective_block.name, reason),
        };

    // Well-definedness: surface a reachable integer div-by-zero before any proof
    // technique runs, so it cannot be silently absorbed or proved around. Only
    // run the (more expensive, all-steps) discharge when integer div/mod is
    // actually present, so a div-free block never pays for — or risks a backend
    // quirk in — the extra bounded encoding. The single-step encoding above
    // detects div in non-temporal positions (including expanded derived fields);
    // the structural scan additionally catches div inside temporal bodies
    // (`eventually`/`until`/…) that the single-step encoder does not descend.
    if prop_div_obligations_present()
        || effective_block.asserts.iter().any(contains_integer_div)
        || transitions_contain_integer_div(&relevant_entities, &relevant_systems)
    {
        if let Some(result) = check_div_by_zero_reachable(ir, vctx, defs, effective_block, config) {
            return result;
        }
    }

    if edge_claim {
        // State-only proof rules and liveness reductions do not establish an
        // edge obligation. BMC also checks strict reads at each reached edge.
        return check_verify_block_with_depth_search(ir, vctx, defs, effective_block, config);
    }
    if let Some(reason) = collection_domain_failure {
        // A static assertion has no transition prefix to refine its domain.
        let standalone = effective_block.systems.is_empty() && effective_block.stores.is_empty();
        if config.unbounded_only || has_liveness || standalone {
            return verify_unprovable(effective_block, reason, effective_block.span);
        }
        return check_verify_block_with_depth_search(ir, vctx, defs, effective_block, config);
    }

    if !config.unbounded_only
        && effective_block.systems.is_empty()
        && effective_block.stores.is_empty()
    {
        if let Some(result) =
            relation_sat::try_check_static_relation_assertions(&effective_block.asserts)
        {
            return match result {
                Ok(relation_sat::StaticRelationOutcome::Checked) => VerificationResult::Checked {
                    name: effective_block.name.clone(),
                    depth: 0,
                    method: Some("relational RustSAT".to_owned()),
                    time_ms: 0,
                    assumptions: build_assumptions_for_system_scope(
                        ir,
                        &system_names,
                        &effective_block.assumption_set,
                        &[],
                    ),
                    backend_diagnostics: vec![],
                    span: effective_block.span,
                    file: effective_block.file.clone(),
                },
                Ok(relation_sat::StaticRelationOutcome::Counterexample {
                    witness,
                    witness_error,
                }) => {
                    let (evidence, evidence_extraction_error) = match witness {
                        Some(witness) => match relational_evidence(witness) {
                            Ok(evidence) => (Some(evidence), witness_error),
                            Err(err) => (None, Some(err)),
                        },
                        None => (None, witness_error),
                    };
                    VerificationResult::Counterexample {
                        name: effective_block.name.clone(),
                        evidence,
                        replay: None,
                        evidence_extraction_error,
                        assumptions: build_assumptions_for_system_scope(
                            ir,
                            &system_names,
                            &effective_block.assumption_set,
                            &[],
                        ),
                        span: effective_block.span,
                        file: effective_block.file.clone(),
                    }
                }
                Err(hint) => VerificationResult::Unprovable {
                    assumptions: Vec::new(),
                    name: effective_block.name.clone(),
                    hint,
                    span: effective_block.span,
                    file: effective_block.file.clone(),
                },
            };
        }

        return check_static_verify_assertions(ir, vctx, defs, effective_block, config);
    }

    // When stutter is explicitly opted out, deadlock is part of the observable
    // result surface. Check it before optimized backends that can prove/check
    // "no property violation" but do not return deadlock as a distinct outcome.
    if !verify_block.assumption_set.stutter {
        if let Some(deadlock) = check_for_deadlock(
            ir,
            vctx,
            effective_block,
            config,
            deadline,
            config.witness_semantics,
        ) {
            return deadlock;
        }
    }

    let scoped_system_has_actions = effective_block.systems.iter().any(|scope| {
        ir.systems
            .iter()
            .any(|system| system.name == scope.name && !system.actions.is_empty())
    });
    let mut bounded_checked_result: Option<VerificationResult> = None;
    let mut backend_diagnostics: Vec<BackendDiagnostic> = Vec::new();

    // In the opt-in cvc5-SyGuS-only proof mode, the caller is deliberately
    // exercising SyGuS. Finite explicit-state proof is sound, but if it runs
    // first it masks whether the selected SyGuS backend can prove the block.
    let cvc5_sygus_exclusive_proof_search = config.cvc5_sygus
        && config.unbounded_only
        && config.no_ic3
        && !config.bounded_only
        && !has_liveness
        && effective_block.assumption_set.stutter
        && config.chc_selection != ChcSelection::Cvc5;
    if cvc5_sygus_exclusive_proof_search {
        let Some(sygus_config) = clamp_config_to_deadline(config, deadline) else {
            return VerificationResult::Unprovable {
                assumptions: Vec::new(),
                name: effective_block.name.clone(),
                hint: verification_timeout_hint(config),
                span: effective_block.span,
                file: effective_block.file.clone(),
            };
        };
        if let Some(result) =
            try_cvc5_sygus_on_verify(ir, vctx, defs, effective_block, &sygus_config)
        {
            return result;
        }
    }

    if let Some(result) =
        explicit::try_check_verify_block_explicit(ir, vctx, defs, effective_block, config, deadline)
    {
        let explicit_result_has_witness = matches!(
            result,
            VerificationResult::Counterexample { .. }
                | VerificationResult::Deadlock { .. }
                | VerificationResult::LivenessViolation { .. }
        );
        let explicit_hit_temporal_fallback = matches!(
            &result,
            VerificationResult::Unprovable { hint, .. }
                if has_liveness && hint.contains("future-time temporal")
        );
        if !(config.witness_semantics == WitnessSemantics::Relational
            && explicit_result_has_witness)
        {
            if !explicit_hit_temporal_fallback
                && (config.bounded_only
                    || has_liveness
                    || !matches!(result, VerificationResult::Checked { .. }))
            {
                return result;
            }
            bounded_checked_result = Some(result);
        }
    }

    // The symbolic liveness engines consume expanded formulas. Only fall
    // through to them when doing so preserves every response call domain.
    if let Some(spec) = &verify_spec {
        for formula in spec.verify().compiled_asserts() {
            let reason = match formula.response_domains() {
                Err(reason) => reason.to_owned(),
                Ok([(helper, _), ..]) => format!(
                    "this liveness route cannot establish the response precondition of '{helper}'"
                ),
                Ok([]) => continue,
            };
            return VerificationResult::VerificationError {
                name: effective_block.name.clone(),
                category: VerificationErrorCategory::Unsupported,
                phase: VerificationPhase::Verification,
                backend: "temporal verification".into(),
                reason,
                completed_results: vec![],
                span: effective_block.span,
                file: effective_block.file.clone(),
            };
        }
    }

    if effective_block.assumption_set.stutter && !has_liveness && !config.unbounded_only {
        let Some(relational_config) = clamp_config_to_deadline(config, deadline) else {
            return VerificationResult::Unprovable {
                assumptions: Vec::new(),
                name: effective_block.name.clone(),
                hint: verification_timeout_hint(config),
                span: effective_block.span,
                file: effective_block.file.clone(),
            };
        };
        let (_scope, _system_names, bound, _store_ranges) =
            compute_verify_scope(ir, effective_block);
        if let Some(result) = relational::try_check_verify_block_relational(
            ir,
            effective_block,
            bound,
            relational_config.witness_semantics,
            relational_config.relational_symmetry_breaking,
        ) {
            match result {
                relational::RelationalVerifyOutcome::Checked { .. } if !config.bounded_only => {
                    // Keep the relational SAT backend as a bounded safety
                    // screen. If it only establishes the current bound, still
                    // allow stronger proof tiers to discharge the verify block
                    // as PROVED before falling back to CHECKED.
                    bounded_checked_result = Some(materialize_relational_verify_outcome(
                        ir,
                        effective_block,
                        bound,
                        result,
                    ));
                }
                result => {
                    return materialize_relational_verify_outcome(
                        ir,
                        effective_block,
                        bound,
                        result,
                    );
                }
            }
        }
    }

    let proof_search_enabled = config.proof_search_enabled();
    if !effective_block.assumption_set.stutter && (proof_search_enabled || has_liveness) {
        let Some(probe_config) = clamp_config_to_deadline(config, deadline) else {
            return verify_unprovable(
                effective_block,
                verification_timeout_hint(config),
                effective_block.span,
            );
        };
        if let Some(safety) = bmc_safety_spec(ir, vctx, defs, effective_block) {
            if let Some(result) = detect_bmc_deadlock(DeadlockBmcCtx {
                ir,
                vctx,
                system: safety.system(),
                verify_block: effective_block,
                bound: safety
                    .system()
                    .bound()
                    .max(usize::from(proof_search_enabled)),
                config: &probe_config,
            }) {
                return result;
            }
        }
    }

    // Ordinary SMT induction works on either solver. Do not mask a
    // specifically requested CVC5 synthesis or CHC backend with it.
    if proof_search_enabled
        && !config.bounded_only
        && !has_liveness
        && (active_solver_family() == SolverFamily::Z3
            || (config.no_ic3 && !config.cvc5_sygus && config.chc_selection != ChcSelection::Cvc5))
    {
        let Some(induction_config) = clamp_config_to_deadline(config, deadline) else {
            return VerificationResult::Unprovable {
                assumptions: Vec::new(),
                name: effective_block.name.clone(),
                hint: verification_timeout_hint(config),
                span: effective_block.span,
                file: effective_block.file.clone(),
            };
        };
        if let Some(result) =
            try_induction_on_verify(ir, vctx, defs, effective_block, &induction_config)
        {
            return result;
        }
        // Induction failed or timed out — try IC3
    }

    // Tier 1b: Try IC3/PDR for ordinary verify blocks only when explicitly
    // enabled (unless bounded-only or liveness).
    if !config.bounded_only && !config.no_ic3 && !has_liveness {
        let Some(ic3_config) = clamp_config_to_deadline(config, deadline) else {
            return VerificationResult::Unprovable {
                assumptions: Vec::new(),
                name: effective_block.name.clone(),
                hint: verification_timeout_hint(config),
                span: effective_block.span,
                file: effective_block.file.clone(),
            };
        };
        let attempt =
            try_ic3_on_verify_with_diagnostics(ir, vctx, defs, effective_block, &ic3_config);
        if let Some(result) = attempt.result {
            return result;
        }
        backend_diagnostics.extend(attempt.diagnostics);
        // IC3 failed — fall through to Tier 2
    }

    if config.cvc5_sygus
        && !config.bounded_only
        && !has_liveness
        && config.chc_selection != ChcSelection::Cvc5
        && !cvc5_sygus_exclusive_proof_search
    {
        let Some(sygus_config) = clamp_config_to_deadline(config, deadline) else {
            return VerificationResult::Unprovable {
                assumptions: Vec::new(),
                name: effective_block.name.clone(),
                hint: verification_timeout_hint(config),
                span: effective_block.span,
                file: effective_block.file.clone(),
            };
        };
        if let Some(result) =
            try_cvc5_sygus_on_verify(ir, vctx, defs, effective_block, &sygus_config)
        {
            return result;
        }
    }

    if scoped_system_has_actions {
        if let Some(result) = bounded_checked_result {
            return attach_proof_mode_hint(
                attach_backend_diagnostics(result, &backend_diagnostics),
                config,
            );
        }
    }

    // Tier 2: Bounded model checking (unless unbounded-only)
    if config.unbounded_only {
        let techniques = if has_liveness {
            crate::messages::TIERED_LIVENESS_SKIP.to_owned()
        } else if config.no_ic3 {
            crate::messages::TIERED_NO_IC3.to_owned()
        } else {
            crate::messages::TIERED_BOTH_FAILED.to_owned()
        };
        return VerificationResult::Unprovable {
            assumptions: Vec::new(),
            name: effective_block.name.clone(),
            hint: format!("{techniques}, and --unbounded-only was specified"),
            span: None,
            file: None,
        };
    }

    // Liveness properties: lasso BMC first (finds violations), then reduction (proves)
    if has_liveness {
        // read fairness from the verification site's normalized
        // assumption set. The resolve pass in elab already restricted
        // each fair event reference to the verify block's scope, so the
        // assumption set entries are already trusted to lie inside
        // `verify_block.systems`.
        let has_fair_events = effective_block.assumption_set.has_fair_events();

        // Tier 2a: Try lasso BMC first — future-time temporal operators must
        // not fall through to the single-step safety encoder, even when no
        // fairness assumptions are present.
        let Some(bmc_config) = clamp_config_to_deadline(config, deadline) else {
            return VerificationResult::Unprovable {
                assumptions: Vec::new(),
                name: effective_block.name.clone(),
                hint: verification_timeout_hint(config),
                span: effective_block.span,
                file: effective_block.file.clone(),
            };
        };
        let lasso_result = check_verify_block_lasso(ir, vctx, defs, effective_block, &bmc_config);
        match &lasso_result {
            VerificationResult::LivenessViolation { .. } => return lasso_result,
            VerificationResult::Checked { .. } => {
                // No violation found at this depth. Try reduction for PROVED
                // only when fairness assumptions provide a reduction target.
                if has_fair_events && !config.bounded_only {
                    let Some(reduction_config) = clamp_config_to_deadline(config, deadline) else {
                        return VerificationResult::Unprovable {
                            assumptions: Vec::new(),
                            name: effective_block.name.clone(),
                            hint: verification_timeout_hint(config),
                            span: effective_block.span,
                            file: effective_block.file.clone(),
                        };
                    };
                    if let Some(proved) =
                        try_liveness_reduction(ir, vctx, defs, effective_block, &reduction_config)
                    {
                        return proved;
                    }
                    // No sound unbounded liveness proof was obtained: the
                    // IC3 liveness-to-safety reduction is withheld for
                    // soundness (incomplete weak-fairness monitor) and
                    // 1-induction did not suffice. Explain the conservative
                    // downgrade on the bounded CHECKED result.
                    return attach_backend_diagnostics(
                        lasso_result,
                        &[BackendDiagnostic::liveness_proof_withheld()],
                    );
                }
                // Reduction failed or is not applicable — return CHECKED from lasso.
                return attach_proof_mode_hint(lasso_result, config);
            }
            _ => return lasso_result,
        }
    }

    let Some(bmc_config) = clamp_config_to_deadline(config, deadline) else {
        return VerificationResult::Unprovable {
            assumptions: Vec::new(),
            name: effective_block.name.clone(),
            hint: verification_timeout_hint(config),
            span: effective_block.span,
            file: effective_block.file.clone(),
        };
    };
    attach_proof_mode_hint(
        attach_backend_diagnostics(
            check_verify_block_with_depth_search(ir, vctx, defs, effective_block, &bmc_config),
            &backend_diagnostics,
        ),
        config,
    )
}

fn check_static_verify_assertions(
    ir: &IRProgram,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    verify_block: &IRVerify,
    config: &VerifyConfig,
) -> VerificationResult {
    let assumptions =
        build_assumptions_for_system_scope(ir, &[], &verify_block.assumption_set, &[]);
    if verify_block.asserts.is_empty() {
        return VerificationResult::Checked {
            name: verify_block.name.clone(),
            depth: 0,
            method: None,
            time_ms: 0,
            assumptions,
            backend_diagnostics: vec![],
            span: verify_block.span,
            file: verify_block.file.clone(),
        };
    }

    let solver = AbideSolver::new();
    if config.bmc_timeout_ms > 0 {
        solver.set_timeout(config.bmc_timeout_ms);
    }

    let env = HashMap::new();
    let mut negated = Vec::with_capacity(verify_block.asserts.len());
    for assertion in &verify_block.asserts {
        let encoded = match encode_pure_expr(assertion, &env, vctx, defs) {
            Ok(value) => value,
            Err(reason) => return verify_unprovable(verify_block, reason, expr_span(assertion)),
        };
        let Ok(prop) = encoded.to_bool() else {
            return VerificationResult::Unprovable {
                assumptions: Vec::new(),
                name: verify_block.name.clone(),
                hint: "static verify assertion did not encode as a boolean".to_owned(),
                span: expr_span(assertion),
                file: verify_block.file.clone(),
            };
        };
        negated.push(smt::bool_not(&prop));
    }

    let refs: Vec<&Bool> = negated.iter().collect();
    solver.assert(smt::bool_or(&refs));
    match solver.check() {
        SatResult::Sat => VerificationResult::Counterexample {
            name: verify_block.name.clone(),
            evidence: None,
            replay: None,
            evidence_extraction_error: None,
            assumptions,
            span: verify_block.span,
            file: verify_block.file.clone(),
        },
        SatResult::Unsat => VerificationResult::Checked {
            name: verify_block.name.clone(),
            depth: 0,
            method: None,
            time_ms: 0,
            assumptions,
            backend_diagnostics: vec![],
            span: verify_block.span,
            file: verify_block.file.clone(),
        },
        SatResult::Error(error) => backend_failure_result(&verify_block.name, &error),
        SatResult::Unknown(reason) => VerificationResult::Unprovable {
            assumptions: Vec::new(),
            name: verify_block.name.clone(),
            hint: format!("static verify assertion check was inconclusive: {reason}"),
            span: verify_block.span,
            file: verify_block.file.clone(),
        },
    }
}

fn try_cvc5_sygus_on_verify(
    ir: &IRProgram,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    verify_block: &IRVerify,
    config: &VerifyConfig,
) -> Option<VerificationResult> {
    if active_solver_family() != SolverFamily::Cvc5 {
        return None;
    }
    if !config.cvc5_sygus {
        return None;
    }
    if verify_block.asserts.is_empty() {
        return None;
    }

    let safety = transition::TransitionSafetySpec::for_verify(ir, vctx, verify_block, defs)?;
    let system = safety.system();
    if verify_block.systems.len() != 1 || system.relevant_systems().is_empty() {
        return None;
    }

    let combined_property = safety.combined_step_property()?;
    let root_name = &verify_block.systems[0].name;
    let mut root_system = system
        .relevant_systems()
        .iter()
        .find(|system| system.name == *root_name)
        .cloned()?;
    let mut sygus_systems = system.relevant_systems().to_vec();
    for system in &mut sygus_systems {
        system.invariants.clear();
    }
    root_system.invariants.clear();
    let sygus_result: transition::TransitionResult = if system.relevant_entities().is_empty() {
        // System-safety: cvc5 synthesizes + plain-SMT pre-filters, then
        // returns the invariant translated to IRExpr. Re-validate it through
        // the independent Z3/IR encoding path (different encoder than cvc5)
        // before reporting PROVED; any failure or an untranslatable invariant
        // downgrades conservatively.
        match sygus::try_cvc5_sygus_system_safety_opted_in(
            &root_system,
            &combined_property,
            config.induction_timeout_ms,
        ) {
            Err(reason) => transition::TransitionResult::Unknown(reason),
            Ok(None) => transition::TransitionResult::Unknown(
                "synthesized invariant could not be translated for independent \
                 Z3/IR re-validation; downgrading conservatively"
                    .to_owned(),
            ),
            Ok(Some(inv_ir)) => match revalidate_sygus_invariant_via_z3(
                system,
                &inv_ir,
                &combined_property,
                vctx,
                defs,
                config,
            ) {
                Ok(()) => transition::TransitionResult::Proved,
                Err(reason) => transition::TransitionResult::Unknown(format!(
                    "independent Z3/IR re-validation of the synthesized invariant \
                     did not pass: {reason}"
                )),
            },
        }
    } else if !system.relevant_entities().is_empty() {
        // Pooled multi-system safety: cvc5 synthesizes + plain-SMT pre-filters,
        // then returns the invariant translated to IRExpr over the flat,
        // slot-qualified state names. Re-validate it through the independent
        // slot-aware Z3/IR encoding path before reporting PROVED; any failure
        // or an untranslatable invariant downgrades conservatively.
        let mut entities = system.relevant_entities().to_vec();
        for entity in &mut entities {
            entity.invariants.clear();
        }
        match sygus::try_cvc5_sygus_multi_system_pooled_safety_opted_in(
            &root_system,
            &sygus_systems,
            &entities,
            system.slots_per_entity(),
            &combined_property,
            config.induction_timeout_ms,
        ) {
            Err(reason) => transition::TransitionResult::Unknown(reason),
            Ok(None) => transition::TransitionResult::Unknown(
                "synthesized pooled invariant could not be translated for independent \
                 Z3/IR re-validation; downgrading conservatively"
                    .to_owned(),
            ),
            Ok(Some(inv_ir)) => match revalidate_pooled_sygus_invariant_via_z3(
                system,
                &inv_ir,
                &combined_property,
                vctx,
                defs,
                config,
            ) {
                Ok(()) => transition::TransitionResult::Proved,
                Err(reason) => transition::TransitionResult::Unknown(format!(
                    "independent Z3/IR re-validation of the synthesized pooled invariant \
                     did not pass: {reason}"
                )),
            },
        }
    } else {
        return None;
    };
    match sygus_result {
        transition::TransitionResult::Proved => Some(
            VerificationResult::Proved {
                name: verify_block.name.clone(),
                method: "CVC5 SyGuS invariant synthesis".to_owned(),
                time_ms: 0,
                assumptions: build_assumptions_for_system_scope(
                    ir,
                    &verify_block
                        .systems
                        .iter()
                        .map(|s| s.name.clone())
                        .collect::<Vec<_>>(),
                    &verify_block.assumption_set,
                    &[],
                ),
                span: None,
                file: None,
            }
            .with_finite_entity_scope(system.slots_per_entity()),
        ),
        transition::TransitionResult::Violated(_) => None,
        transition::TransitionResult::Unknown(hint) if config.unbounded_only => {
            Some(VerificationResult::Unprovable {
                assumptions: Vec::new(),
                name: verify_block.name.clone(),
                hint: format!("cvc5 SyGuS opt-in could not prove this verify block: {hint}"),
                span: verify_block.span,
                file: verify_block.file.clone(),
            })
        }
        transition::TransitionResult::Unknown(_) => None,
    }
}

/// Attempt to prove a verify block's asserts by 1-induction.
///
/// Returns `Some(Proved)` if all asserts are inductive.
/// Returns `None` if induction fails, times out, or can't be applied.
fn try_induction_on_verify(
    ir: &IRProgram,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    verify_block: &IRVerify,
    config: &VerifyConfig,
) -> Option<VerificationResult> {
    let start = Instant::now();

    let obligation =
        transition::TransitionVerifyObligation::for_verify(ir, vctx, verify_block, defs)?;
    let safety = obligation.safety();
    let system = safety.system();

    // No-stutter verify treats deadlock as an observable failure. The current
    // 1-induction obligation proves only assertion preservation over existing
    // transitions; it does not prove that every reachable state has a next
    // transition. Let the bounded path, which is deadlock-aware, own this
    // semantic surface until induction carries an explicit enabledness
    // obligation.
    if !system.assumptions().stutter() {
        return None;
    }

    if !induction_inputs_supported(safety, defs) {
        return None;
    }

    let base = match prove_induction_base(safety, vctx, defs, config) {
        Ok(result) => result?,
        Err(reason) => return Some(encoding_failure_result("induction_base", reason)),
    };
    if !base {
        return None;
    }
    if !prove_induction_step(safety, vctx, defs, config)? {
        return None;
    }

    Some(
        induction_proved_result(ir, verify_block, elapsed_ms(&start))
            .with_finite_entity_scope(system.slots_per_entity()),
    )
}

fn induction_inputs_supported(
    safety: &transition::TransitionSafetySpec<'_>,
    defs: &defenv::DefEnv,
) -> bool {
    let system = safety.system();
    for expr in safety.step_properties() {
        if find_unsupported_scene_expr(expr).is_some() {
            return false;
        }
    }
    for entity in system.relevant_entities() {
        for trans in &entity.transitions {
            if find_unsupported_transition_expr(&trans.guard, defs).is_some() {
                return false;
            }
            if trans
                .updates
                .iter()
                .any(|update| find_unsupported_transition_expr(&update.value, defs).is_some())
            {
                return false;
            }
        }
    }
    system.relevant_systems().iter().all(|system| {
        system.actions.iter().all(|event| {
            find_unsupported_transition_expr(&event.guard, defs).is_none()
                && find_unsupported_in_actions_with_defs(&event.body, defs).is_none()
        })
    })
}

fn prove_induction_base(
    safety: &transition::TransitionSafetySpec<'_>,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    config: &VerifyConfig,
) -> Result<Option<bool>, String> {
    let system = safety.system();
    let pool = create_slot_pool_with_systems(
        system.relevant_entities(),
        system.slots_per_entity(),
        0,
        system.relevant_systems(),
    )?;
    let domains = domain_constraints(&pool, vctx, system.relevant_entities())?;
    let solver = induction_solver(config);
    let initial_bindings =
        allocate_initial_activations(system.store_ranges(), system.activations())?;
    let initial_active_slots = initial_active_slots_with_store_ranges(
        &initial_bindings.active_slots,
        system.store_ranges(),
    );
    for fact in try_initial_field_constraints(
        &pool,
        vctx,
        system.relevant_entities(),
        system.relevant_systems(),
        &initial_active_slots,
    )? {
        solver.assert(&fact);
    }
    Ok((|| {
        for c in initial_state_constraints_with_store_ranges(
            &pool,
            &initial_bindings.active_slots,
            system.store_ranges(),
        ) {
            solver.assert(&c);
        }
        for c in store_active_cardinality_constraints(&pool, system.store_ranges()) {
            solver.assert(&c);
        }
        for c in domains {
            solver.assert(&c);
        }
        assert_negated_induction_properties(&solver, &pool, safety, vctx, defs, 0)?;
        Some(matches!(solver.check(), SatResult::Unsat))
    })())
}

fn prove_induction_step(
    safety: &transition::TransitionSafetySpec<'_>,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    config: &VerifyConfig,
) -> Option<bool> {
    let system = safety.system();
    let encoding = transition::TransitionSmtEncoding::from_plan(
        transition::TransitionExecutionPlan::for_inductive_step(system.clone()),
    )
    .ok()?;
    let pool = encoding.pool();
    let solver = induction_solver(config);
    for c in encoding.domain_constraints() {
        solver.assert(c);
    }
    assert_induction_properties(&solver, pool, safety, vctx, defs, 0)?;
    for c in &encoding.fire_tracking().constraints {
        solver.assert(c);
    }
    assert_negated_induction_properties(&solver, pool, safety, vctx, defs, 1)?;
    Some(matches!(solver.check(), SatResult::Unsat))
}

fn induction_solver(config: &VerifyConfig) -> AbideSolver {
    let solver = AbideSolver::new();
    solver.set_timeout(config.induction_timeout_ms);
    solver
}

fn assert_induction_properties(
    solver: &AbideSolver,
    pool: &SlotPool,
    safety: &transition::TransitionSafetySpec<'_>,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    step: usize,
) -> Option<()> {
    let system = safety.system();
    for expr in safety.step_properties() {
        let prop = encode_property_at_step(
            pool,
            vctx,
            defs,
            expr,
            step,
            system.store_ranges(),
            system.relevant_systems(),
        )
        .ok()?;
        solver.assert(&prop);
    }
    Some(())
}

fn assert_negated_induction_properties(
    solver: &AbideSolver,
    pool: &SlotPool,
    safety: &transition::TransitionSafetySpec<'_>,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    step: usize,
) -> Option<()> {
    let system = safety.system();
    let mut negated = Vec::new();
    for expr in safety.step_properties() {
        let prop = encode_property_at_step(
            pool,
            vctx,
            defs,
            expr,
            step,
            system.store_ranges(),
            system.relevant_systems(),
        )
        .ok()?;
        negated.push(smt::bool_not(&prop));
    }
    if !negated.is_empty() {
        solver.assert(smt::bool_or(&negated.iter().collect::<Vec<_>>()));
    }
    Some(())
}

fn induction_proved_result(
    ir: &IRProgram,
    verify_block: &IRVerify,
    elapsed: u64,
) -> VerificationResult {
    VerificationResult::Proved {
        name: verify_block.name.clone(),
        method: "1-induction".to_owned(),
        time_ms: elapsed,
        assumptions: build_assumptions_for_system_scope(
            ir,
            &verify_block
                .systems
                .iter()
                .map(|s| s.name.clone())
                .collect::<Vec<_>>(),
            &verify_block.assumption_set,
            &[],
        ),
        span: None,
        file: None,
    }
}

// ── Liveness-to-Safety Reduction () ──────────────────────────

/// Try symmetry reduction for quantified liveness patterns.
///
/// Validates entity symmetry for each quantified pattern. Currently cannot
/// PROVE properties unboundedly — returns None to fall back to lasso BMC
/// (CHECKED) or UNPROVABLE.
///
/// IC3's BAS monitor encoding uses coarse justice tracking that is fundamentally
/// unsound for liveness: it under-approximates the accepting condition by
/// requiring all fair events to have fired, but doesn't account for events that
/// are never enabled (where fairness is vacuously satisfied). This causes false
/// PROVED results on systems with reachable dead states. No fixed-depth lasso
/// sanity check can compensate — the dead state may be arbitrarily deep.
///
/// Sound unbounded liveness proofs require either:
/// - A BAS encoding with per-event enabled tracking (IC3/Spacer struggles with
///   the additional CHC columns)
/// - k-liveness (Claessen & Sörensson) which sidesteps BAS entirely
/// - Manual proof via `axiom... by "file"`
fn quantified_liveness_symmetry_holds(
    ir: &IRProgram,
    patterns: &[(usize, LivenessPattern)],
    relevant_systems: &[IRSystem],
) -> bool {
    // Validate symmetry for each quantified entity type.
    // Even though we can't PROVE properties here, symmetry validation
    // is still useful for diagnostics and future k-liveness integration.
    for (_assert_idx, pattern) in patterns {
        let entity_name = match pattern {
            LivenessPattern::QuantifiedResponse { entity, .. }
            | LivenessPattern::QuantifiedRecurrence { entity, .. }
            | LivenessPattern::QuantifiedEventuality { entity, .. }
            | LivenessPattern::QuantifiedPersistence { entity, .. } => entity.as_str(),
            _ => continue,
        };

        if !validate_symmetry(entity_name, relevant_systems, &ir.systems, pattern) {
            return false;
        }
    }

    // Cannot prove quantified liveness unboundedly with current IC3 encoding.
    // Fall through to lasso BMC (CHECKED) or UNPROVABLE.
    true
}

/// Try to prove liveness properties in a verify block via
/// liveness-to-safety reduction (Biere-Artho-Schuppan 2002).
///
/// Reduces `always (P implies eventually Q)` to a safety property
/// `always (not accepting)` with monitor state, then proves the
/// safety property via 1-induction.
///
/// Returns `Some(Proved)` if the safety property holds unboundedly,
/// or `None` if the proof fails (caller falls back to lasso BMC).
pub(super) fn try_liveness_reduction(
    ir: &IRProgram,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    verify_block: &IRVerify,
    config: &VerifyConfig,
) -> Option<VerificationResult> {
    let start = Instant::now();
    if !liveness_reduction_applicable(verify_block) {
        return None;
    }

    let obligation =
        transition::TransitionVerifyObligation::for_verify(ir, vctx, verify_block, defs)?;
    let liveness = obligation.liveness()?;
    // The symbolic reduction uses a response/recurrence monitor. It cannot
    // certify F G by silently treating it as G F; the finite checker handles
    // persistence with a distinct accepting-cycle condition.
    if liveness
        .recipes()
        .iter()
        .any(transition::TransitionLivenessMonitorRecipe::is_persistence)
    {
        return None;
    }
    let system = obligation.system();
    let safety_obligations = liveness.safety_obligations().to_vec();
    if !liveness_transition_inputs_supported(system) {
        return None;
    }

    let safety_proved = |obligations: &[IRExpr]| {
        prove_liveness_safety_obligations(ir, vctx, defs, verify_block, config, obligations)
    };
    if prove_liveness_by_monitor_induction(
        vctx,
        defs,
        liveness,
        obligation.fair_event_keys(),
        config,
    )? && safety_proved(&safety_obligations)
    {
        return Some(
            liveness_reduction_result(
                ir,
                verify_block,
                crate::messages::LIVENESS_REDUCTION_METHOD,
                elapsed_ms(&start),
            )
            .with_finite_entity_scope(system.slots_per_entity()),
        );
    }

    if prove_liveness_by_ic3(ir, system, liveness, config)? && safety_proved(&safety_obligations) {
        return Some(
            liveness_reduction_result(
                ir,
                verify_block,
                "liveness-to-safety (IC3/PDR)",
                elapsed_ms(&start),
            )
            .with_finite_entity_scope(system.slots_per_entity()),
        );
    }

    None
}

fn liveness_reduction_applicable(verify_block: &IRVerify) -> bool {
    verify_block.assumption_set.has_fair_events()
        && verify_block.assumption_set.per_tuple.is_empty()
}

fn liveness_transition_inputs_supported(system: &transition::TransitionSystemSpec<'_>) -> bool {
    let entities_supported = system.relevant_entities().iter().all(|entity| {
        entity.transitions.iter().all(|transition| {
            find_unsupported_scene_expr(&transition.guard).is_none()
                && transition
                    .updates
                    .iter()
                    .all(|update| find_unsupported_scene_expr(&update.value).is_none())
        })
    });
    let systems_supported = system.relevant_systems().iter().all(|system| {
        system.actions.iter().all(|event| {
            find_unsupported_scene_expr(&event.guard).is_none()
                && find_unsupported_in_actions(&event.body).is_none()
        })
    });
    entities_supported && systems_supported
}

fn prove_liveness_by_monitor_induction(
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    liveness: &transition::TransitionLivenessSpec<'_>,
    fair_event_keys: &[(String, String)],
    config: &VerifyConfig,
) -> Option<bool> {
    let system = liveness.system();
    let encoding = match transition::TransitionSmtEncoding::from_plan(
        transition::TransitionExecutionPlan::for_inductive_step(system.clone()),
    ) {
        Ok(encoding) => encoding,
        Err(_) => return None,
    };
    let pool = encoding.pool();
    let fire_tracking = encoding.fire_tracking();
    let solver = AbideSolver::new();
    solver.set_timeout(config.induction_timeout_ms);

    for c in encoding.domain_constraints() {
        solver.assert(c);
    }
    for c in &fire_tracking.constraints {
        solver.assert(c);
    }

    let true_lit = IRExpr::Lit {
        ty: IRType::Bool,
        value: crate::ir::types::LitVal::Bool { value: true },
        span: None,
    };
    let monitor_ctx = LivenessMonitorBuildCtx {
        pool,
        vctx,
        defs,
        system,
        fair_event_keys,
        fire_tracking,
        solver: &solver,
        true_lit: &true_lit,
    };
    let accepting_vars_step1 = liveness_accepting_step1(liveness, &monitor_ctx)?;
    let any_accepting = bool_or_owned(&accepting_vars_step1);
    solver.assert(&any_accepting);
    Some(solver.check() == SatResult::Unsat)
}

struct LivenessMonitorBuildCtx<'a> {
    pool: &'a SlotPool,
    vctx: &'a VerifyContext,
    defs: &'a defenv::DefEnv,
    system: &'a transition::TransitionSystemSpec<'a>,
    fair_event_keys: &'a [(String, String)],
    fire_tracking: &'a harness::FireTracking,
    solver: &'a AbideSolver,
    true_lit: &'a IRExpr,
}

fn liveness_accepting_step1(
    liveness: &transition::TransitionLivenessSpec<'_>,
    ctx: &LivenessMonitorBuildCtx<'_>,
) -> Option<Vec<Bool>> {
    let mut accepting = Vec::new();
    for recipe in liveness.recipes() {
        accepting.extend(liveness_recipe_accepting_step1(recipe, ctx)?);
    }
    Some(accepting)
}

fn liveness_recipe_accepting_step1(
    recipe: &transition::TransitionLivenessMonitorRecipe,
    ctx: &LivenessMonitorBuildCtx<'_>,
) -> Option<Vec<Bool>> {
    (0..recipe.slot_count())
        .map(|target_slot| liveness_slot_accepting_step1(recipe, target_slot, ctx))
        .collect()
}

fn liveness_slot_accepting_step1(
    recipe: &transition::TransitionLivenessMonitorRecipe,
    target_slot: usize,
    ctx: &LivenessMonitorBuildCtx<'_>,
) -> Option<Bool> {
    let prefix = liveness_monitor_prefix(recipe, target_slot);
    let pending_0 = smt::bool_named(&format!("{prefix}_pending_t0"));
    let pending_1 = smt::bool_named(&format!("{prefix}_pending_t1"));
    let saved_state = liveness_saved_state(ctx.pool, ctx.system, &prefix)?;
    let justice = liveness_justice_vars(ctx.fair_event_keys, &prefix);
    let prop_ctx = liveness_property_ctx(recipe, target_slot);
    let trigger_0 = encode_prop_expr(
        ctx.pool,
        ctx.vctx,
        ctx.defs,
        &prop_ctx,
        recipe.trigger(ctx.true_lit),
        0,
    )
    .ok()?;
    let response_0 = encode_prop_expr(
        ctx.pool,
        ctx.vctx,
        ctx.defs,
        &prop_ctx,
        recipe.response(),
        0,
    )
    .ok()?;
    let trigger_fires = smt::bool_and(&[
        &smt::bool_not(&pending_0),
        &trigger_0,
        &smt::bool_not(&response_0),
    ]);
    let discharge = smt::bool_and(&[&pending_0, &response_0]);
    let pending_1_val = smt::bool_ite(
        &trigger_fires,
        &smt::bool_const(true),
        &smt::bool_ite(&discharge, &smt::bool_const(false), &pending_0),
    );
    ctx.solver.assert(smt::bool_eq(&pending_1, &pending_1_val));
    assert_liveness_saved_state_capture(ctx.solver, ctx.pool, &saved_state, &trigger_fires);
    assert_liveness_justice_progress(
        ctx.solver,
        ctx.fire_tracking,
        ctx.fair_event_keys,
        &justice,
        &trigger_fires,
    );
    let state_matches = liveness_state_matches(ctx.pool, &saved_state);
    let all_justice = bool_and_owned(&justice.step1);
    Some(smt::bool_and(&[&pending_1, &state_matches, &all_justice]))
}

fn liveness_monitor_prefix(
    recipe: &transition::TransitionLivenessMonitorRecipe,
    target_slot: usize,
) -> String {
    if recipe.is_quantified() {
        format!("mon{}_s{target_slot}", recipe.assert_index())
    } else {
        format!("mon{}", recipe.assert_index())
    }
}

struct LivenessSavedState {
    fields: Vec<(String, usize, String, SmtValue)>,
    active: Vec<(String, usize, SmtValue)>,
}

struct LivenessJusticeVars {
    step0: Vec<Bool>,
    step1: Vec<Bool>,
}

fn liveness_saved_state(
    pool: &SlotPool,
    system: &transition::TransitionSystemSpec<'_>,
    prefix: &str,
) -> Option<LivenessSavedState> {
    let mut fields = Vec::new();
    let mut active = Vec::new();
    for entity in system.relevant_entities() {
        for slot in 0..pool.slots_for(&entity.name) {
            for field in &entity.fields {
                let name = format!("{prefix}_saved_{}_s{}_{}", entity.name, slot, field.name);
                // Snapshot the actual storage sort, including sequences and
                // collection arrays. A missing time slice cannot justify a
                // monitor that silently omits part of the state.
                let current = pool.field_at(&entity.name, slot, &field.name, 0)?;
                let next = pool.field_at(&entity.name, slot, &field.name, 1)?;
                let sort = smt::dynamic_sort(&current.to_dynamic());
                if smt::sort_name(&sort) != smt::sort_name(&smt::dynamic_sort(&next.to_dynamic())) {
                    return None;
                }
                let var = dynamic_to_smt_value(smt::dynamic_const(&name, &sort));
                fields.push((entity.name.clone(), slot, field.name.clone(), var));
            }
            active.push((
                entity.name.clone(),
                slot,
                smt::bool_var(&format!("{prefix}_saved_{}_s{}_active", entity.name, slot)),
            ));
        }
    }
    Some(LivenessSavedState { fields, active })
}

fn liveness_justice_vars(
    fair_event_keys: &[(String, String)],
    prefix: &str,
) -> LivenessJusticeVars {
    let step0 = fair_event_keys
        .iter()
        .enumerate()
        .map(|(i, _key)| smt::bool_named(&format!("{prefix}_justice{i}_t0")))
        .collect();
    let step1 = fair_event_keys
        .iter()
        .enumerate()
        .map(|(i, _key)| smt::bool_named(&format!("{prefix}_justice{i}_t1")))
        .collect();
    LivenessJusticeVars { step0, step1 }
}

fn liveness_property_ctx(
    recipe: &transition::TransitionLivenessMonitorRecipe,
    target_slot: usize,
) -> PropertyCtx {
    if let (Some(var), Some(ent_name)) = recipe.quantified_binding() {
        PropertyCtx::new().with_binding(var, ent_name, target_slot)
    } else {
        PropertyCtx::new()
    }
}

fn assert_liveness_saved_state_capture(
    solver: &AbideSolver,
    pool: &SlotPool,
    saved_state: &LivenessSavedState,
    trigger_fires: &Bool,
) {
    for (ent, slot, field, saved_var) in &saved_state.fields {
        if let Some(current) = pool.field_at(ent, *slot, field, 0) {
            let saved_val = smt::smt_ite(trigger_fires, current, saved_var);
            if let Ok(eq) = smt::smt_eq(&saved_val, saved_var) {
                solver.assert(&eq);
            }
        }
    }
    for (ent, slot, saved_act) in &saved_state.active {
        if let (Some(SmtValue::Bool(current)), SmtValue::Bool(saved_bool)) =
            (pool.active_at(ent, *slot, 0), saved_act)
        {
            let saved_val = smt::bool_ite(trigger_fires, current, saved_bool);
            solver.assert(smt::bool_eq(saved_bool, &saved_val));
        }
    }
}

fn assert_liveness_justice_progress(
    solver: &AbideSolver,
    fire_tracking: &harness::FireTracking,
    fair_event_keys: &[(String, String)],
    justice: &LivenessJusticeVars,
    trigger_fires: &Bool,
) {
    for (i, key) in fair_event_keys.iter().enumerate() {
        let fired_at_0 = fire_tracking
            .fire_vars
            .get(key)
            .and_then(|v| v.first())
            .cloned()
            .unwrap_or_else(|| smt::bool_const(false));
        let justice_val = smt::bool_ite(
            trigger_fires,
            &fired_at_0,
            &smt::bool_or(&[&justice.step0[i], &fired_at_0]),
        );
        solver.assert(smt::bool_eq(&justice.step1[i], &justice_val));
    }
}

fn liveness_state_matches(pool: &SlotPool, saved_state: &LivenessSavedState) -> Bool {
    let mut parts = Vec::new();
    for (ent, slot, field, saved_var) in &saved_state.fields {
        if let Some(current) = pool.field_at(ent, *slot, field, 1) {
            if let Ok(eq) = smt::smt_eq(saved_var, current) {
                parts.push(eq);
            }
        }
    }
    for (ent, slot, saved_act) in &saved_state.active {
        if let (Some(SmtValue::Bool(current)), SmtValue::Bool(saved_bool)) =
            (pool.active_at(ent, *slot, 1), saved_act)
        {
            parts.push(smt::bool_eq(saved_bool, current));
        }
    }
    bool_and_owned(&parts)
}

/// Independently re-validate a SyGuS-synthesized invariant through the
/// Z3/IR encoding path — a different encoder than the cvc5 path used both
/// during synthesis and by the plain-SMT recheck, giving defense-in-depth
/// against a bug shared by those two. Discharges the three inductive-safety
/// obligations over the system's own transition relation:
///
/// * init:      `initial(s) => inv(s)`
/// * induction: `inv(s) && trans(s, s') => inv(s')`
/// * safety:    `inv(s) => property(s)`
///
/// Returns `Ok(())` only when all three hold (each obligation's negated
/// violation is `UNSAT`). Any `SAT` (a genuine counterexample), `Unknown`,
/// or encoding failure returns `Err`, so the caller downgrades
/// conservatively. This gate is additive on top of the cvc5 plain-SMT
/// recheck, so it can only ever increase conservatism.
fn revalidate_sygus_invariant_via_z3(
    system: &transition::TransitionSystemSpec<'_>,
    invariant: &IRExpr,
    property: &IRExpr,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    config: &VerifyConfig,
) -> Result<(), String> {
    let encoding = transition::TransitionSmtEncoding::from_plan(
        transition::TransitionExecutionPlan::for_inductive_step(system.clone()),
    )?;
    let pool = encoding.pool();
    let systems = system.relevant_systems();
    let store_ranges: HashMap<String, VerifyStoreRange> = HashMap::new();

    let inv_curr = encode_property_at_step(pool, vctx, defs, invariant, 0, &store_ranges, systems)?;
    let inv_next = encode_property_at_step(pool, vctx, defs, invariant, 1, &store_ranges, systems)?;
    let prop_curr = encode_property_at_step(pool, vctx, defs, property, 0, &store_ranges, systems)?;

    let solver = AbideSolver::new();
    solver.set_timeout(config.induction_timeout_ms);
    // Variable domains/types hold in every state — assert globally.
    for c in encoding.domain_constraints() {
        solver.assert(c);
    }

    let require_unsat = |obligation: &str, extra: &[&Bool]| -> Result<(), String> {
        solver.push();
        for c in extra {
            solver.assert(*c);
        }
        let result = solver.check();
        solver.pop();
        match result {
            SatResult::Unsat => Ok(()),
            SatResult::Sat => Err(format!(
                "synthesized invariant failed independent Z3/IR {obligation} revalidation"
            )),
            SatResult::Error(error) => Err(error.to_string()),
            SatResult::Unknown(why) => Err(format!(
                "independent Z3/IR {obligation} revalidation was inconclusive: {why}"
            )),
        }
    };

    // init: every initial state satisfies inv. The inductive-step plan does
    // not pin the state to an initial one, so build the initial constraint
    // directly from the declared field defaults (`field == default`);
    // fields without a default are unconstrained. `initial(s) ∧ ¬inv(s)`
    // must be UNSAT.
    let not_inv_curr = smt::bool_not(&inv_curr);
    let mut init_eqs: Vec<Bool> = Vec::new();
    for sys in systems {
        for field in &sys.fields {
            if let Some(default) = &field.default {
                let eq = IRExpr::BinOp {
                    op: "OpEq".to_owned(),
                    left: Box::new(IRExpr::Var {
                        name: field.name.clone(),
                        ty: field.ty.clone(),
                        span: None,
                    }),
                    right: Box::new(default.clone()),
                    ty: IRType::Bool,
                    span: None,
                };
                init_eqs.push(encode_property_at_step(
                    pool,
                    vctx,
                    defs,
                    &eq,
                    0,
                    &store_ranges,
                    systems,
                )?);
            }
        }
    }
    let mut init_parts: Vec<&Bool> = init_eqs.iter().collect();
    init_parts.push(&not_inv_curr);
    require_unsat("init", &init_parts)?;

    // safety: inv(s) ∧ ¬property(s) must be UNSAT.
    let not_prop = smt::bool_not(&prop_curr);
    require_unsat("safety", &[&inv_curr, &not_prop])?;

    // induction: inv(s) ∧ trans(s, s') ∧ ¬inv(s') must be UNSAT.
    let not_inv_next = smt::bool_not(&inv_next);
    let mut ind_parts: Vec<&Bool> = vec![&inv_curr];
    ind_parts.extend(encoding.fire_tracking().constraints.iter());
    ind_parts.push(&not_inv_next);
    require_unsat("induction", &ind_parts)?;

    Ok(())
}

/// Independent slot-aware Z3/IR re-validation of a pooled SyGuS invariant
/// (abide-wnby.1.10).
///
/// The synthesized pooled invariant is expressed over the flat, slot-qualified
/// state names produced by the cvc5 pooled encoder:
///
/// * `<entity>_<slot>_active`  — the per-slot active flag
/// * `<entity>_<slot>_<field>` — a per-slot entity field
/// * `<field>`                 — a (globally unique) system field
///
/// `encode_property_at_step` maps abide-level names (entity quantifiers, system
/// fields) and cannot map these flat names, so the invariant is encoded through
/// `encode_pure_expr` against an explicit environment binding each slot-qualified
/// name to its pool SMT variable at the requested step. The property is still
/// encoded with the abide-level `encode_property_at_step`; both encoders target
/// the same pool variables, so the obligations compose on one solver.
///
/// The three obligations re-discharge what the SyGuS engine claimed, with `pre`
/// matching the cvc5 `pre_body` the invariant was synthesized against (every
/// slot inactive, every system + slot field pinned to its default):
///
/// * init:      `pre(s) ⇒ inv(s)`
/// * safety:    `inv(s) ⇒ property(s)`
/// * induction: `inv(s) ∧ trans(s, s') ⇒ inv(s')`
///
/// This is additive-safety: it runs on top of the cvc5 plain-SMT recheck, so a
/// bug here can only make the path more conservative (a spurious downgrade),
/// never relax it into a false PROVED.
fn revalidate_pooled_sygus_invariant_via_z3(
    system: &transition::TransitionSystemSpec<'_>,
    invariant: &IRExpr,
    property: &IRExpr,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    config: &VerifyConfig,
) -> Result<(), String> {
    let encoding = transition::TransitionSmtEncoding::from_plan(
        transition::TransitionExecutionPlan::for_inductive_step(system.clone()),
    )?;
    let pool = encoding.pool();
    let systems = system.relevant_systems();
    let entities = system.relevant_entities();
    // The property carries abide-level entity quantifiers (`all i: Item | …`)
    // that `encode_property_at_step` ranges over the declared store slots, so
    // it needs the verify block's real store ranges (an empty map would leave
    // the quantifier domain unconstrained).
    let store_ranges = system.store_ranges().clone();

    // Bind every slot-qualified state name to its pool SMT variable at `step`.
    let slot_env = |step: usize| -> Result<HashMap<String, SmtValue>, String> {
        let mut env: HashMap<String, SmtValue> = HashMap::new();
        for sys in systems {
            for field in &sys.fields {
                let value = pool
                    .system_field_at(&sys.name, &field.name, step)
                    .ok_or_else(|| {
                        format!(
                            "missing pooled SMT variable for system field `{}.{}` at step {step}",
                            sys.name, field.name
                        )
                    })?;
                env.insert(field.name.clone(), value.clone());
            }
        }
        for entity in entities {
            for slot in 0..pool.slots_for(&entity.name) {
                let active = pool.active_at(&entity.name, slot, step).ok_or_else(|| {
                    format!(
                        "missing pooled SMT active flag for `{}` slot {slot} at step {step}",
                        entity.name
                    )
                })?;
                env.insert(format!("{}_{}_active", entity.name, slot), active.clone());
                for field in &entity.fields {
                    let value = pool
                        .field_at(&entity.name, slot, &field.name, step)
                        .ok_or_else(|| {
                            format!(
                                "missing pooled SMT variable for `{}` slot {slot} field `{}` at step {step}",
                                entity.name, field.name
                            )
                        })?;
                    env.insert(
                        format!("{}_{}_{}", entity.name, slot, field.name),
                        value.clone(),
                    );
                }
            }
        }
        Ok(env)
    };

    let env_curr = slot_env(0)?;
    let env_next = slot_env(1)?;

    let inv_curr = encode_pure_expr(invariant, &env_curr, vctx, defs)?.to_bool()?;
    let inv_next = encode_pure_expr(invariant, &env_next, vctx, defs)?.to_bool()?;
    let prop_curr = encode_property_at_step(pool, vctx, defs, property, 0, &store_ranges, systems)?;

    let solver = AbideSolver::new();
    solver.set_timeout(config.induction_timeout_ms);
    // Variable domains/types hold in every state — assert globally.
    for c in encoding.domain_constraints() {
        solver.assert(c);
    }

    let require_unsat = |obligation: &str, extra: &[&Bool]| -> Result<(), String> {
        solver.push();
        for c in extra {
            solver.assert(*c);
        }
        let result = solver.check();
        solver.pop();
        match result {
            SatResult::Unsat => Ok(()),
            SatResult::Sat => Err(format!(
                "synthesized pooled invariant failed independent Z3/IR {obligation} revalidation"
            )),
            SatResult::Error(error) => Err(error.to_string()),
            SatResult::Unknown(why) => Err(format!(
                "independent Z3/IR {obligation} revalidation was inconclusive: {why}"
            )),
        }
    };

    // init: the synthesized invariant must hold in the SyGuS pre-state — every
    // slot inactive, every system + slot field pinned to its default. The
    // inductive-step plan does not pin the state to an initial one, so build
    // those facts directly and require `pre(s) ∧ ¬inv(s)` UNSAT.
    let field_default_eq =
        |name: String, ty: &IRType, default: &IRExpr, env: &HashMap<String, SmtValue>| {
            let eq = IRExpr::BinOp {
                op: "OpEq".to_owned(),
                left: Box::new(IRExpr::Var {
                    name,
                    ty: ty.clone(),
                    span: None,
                }),
                right: Box::new(default.clone()),
                ty: IRType::Bool,
                span: None,
            };
            encode_pure_expr(&eq, env, vctx, defs)?.to_bool()
        };

    let mut init_facts: Vec<Bool> = Vec::new();
    for sys in systems {
        for field in &sys.fields {
            if let Some(default) = &field.default {
                init_facts.push(field_default_eq(
                    field.name.clone(),
                    &field.ty,
                    default,
                    &env_curr,
                )?);
            }
        }
    }
    for entity in entities {
        for slot in 0..pool.slots_for(&entity.name) {
            let active = env_curr
                .get(&format!("{}_{}_active", entity.name, slot))
                .ok_or_else(|| format!("missing active flag for `{}` slot {slot}", entity.name))?
                .as_bool()?;
            init_facts.push(smt::bool_not(active));
            for field in &entity.fields {
                if let Some(default) = &field.default {
                    init_facts.push(field_default_eq(
                        format!("{}_{}_{}", entity.name, slot, field.name),
                        &field.ty,
                        default,
                        &env_curr,
                    )?);
                }
            }
        }
    }
    let not_inv_curr = smt::bool_not(&inv_curr);
    let mut init_parts: Vec<&Bool> = init_facts.iter().collect();
    init_parts.push(&not_inv_curr);
    require_unsat("init", &init_parts)?;

    // safety: inv(s) ∧ ¬property(s) must be UNSAT.
    let not_prop = smt::bool_not(&prop_curr);
    require_unsat("safety", &[&inv_curr, &not_prop])?;

    // induction: inv(s) ∧ trans(s, s') ∧ ¬inv(s') must be UNSAT.
    let not_inv_next = smt::bool_not(&inv_next);
    let mut ind_parts: Vec<&Bool> = vec![&inv_curr];
    ind_parts.extend(encoding.fire_tracking().constraints.iter());
    ind_parts.push(&not_inv_next);
    require_unsat("induction", &ind_parts)?;

    Ok(())
}

fn prove_liveness_by_ic3(
    ir: &IRProgram,
    system: &transition::TransitionSystemSpec<'_>,
    liveness: &transition::TransitionLivenessSpec<'_>,
    config: &VerifyConfig,
) -> Option<bool> {
    let has_quantified = liveness.has_quantified_patterns()
        || liveness
            .recipes()
            .iter()
            .any(|recipe| recipe.is_quantified());
    if has_quantified {
        let symmetric =
            quantified_liveness_symmetry_holds(ir, liveness.patterns(), system.relevant_systems());
        return symmetric.then_some(false);
    }
    debug_assert!(
        liveness
            .recipes()
            .iter()
            .all(|recipe| !recipe.is_quantified()),
        "quantified liveness recipes must not reach the IC3/BAS proof path"
    );
    for (recipe_index, recipe) in liveness.recipes().iter().enumerate() {
        for target_slot_idx in 0..recipe.slot_count() {
            let target_slot = recipe.is_quantified().then_some(target_slot_idx);
            let ic3_result = transition::solve_transition_obligation(liveness.obligation(
                recipe_index,
                target_slot,
                config.ic3_timeout_ms / 2,
            ));
            if !matches!(ic3_result, transition::TransitionResult::Proved) {
                return Some(false);
            }
        }
    }
    Some(true)
}

fn prove_liveness_safety_obligations(
    ir: &IRProgram,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    verify_block: &IRVerify,
    config: &VerifyConfig,
    safety_obligations: &[IRExpr],
) -> bool {
    if safety_obligations.is_empty() {
        return true;
    }
    let safety_verify = IRVerify {
        depth: None,
        name: verify_block.name.clone(),
        systems: verify_block.systems.clone(),
        stores: verify_block.stores.clone(),
        assumption_set: verify_block.assumption_set.clone(),
        activations: vec![],
        initial_constraints: vec![],
        asserts: safety_obligations.to_vec(),
        span: verify_block.span,
        file: verify_block.file.clone(),
        returns: Vec::new(),
    };
    let safety_proved =
        try_induction_on_verify(ir, vctx, defs, &safety_verify, config).or_else(|| {
            if config.no_ic3 {
                None
            } else {
                try_ic3_on_verify(ir, vctx, defs, &safety_verify, config)
            }
        });
    matches!(safety_proved, Some(VerificationResult::Proved { .. }))
}

fn liveness_reduction_result(
    ir: &IRProgram,
    verify_block: &IRVerify,
    method: &str,
    elapsed: u64,
) -> VerificationResult {
    VerificationResult::Proved {
        name: verify_block.name.clone(),
        method: method.to_owned(),
        time_ms: elapsed,
        assumptions: build_assumptions_for_system_scope(
            ir,
            &verify_block
                .systems
                .iter()
                .map(|s| s.name.clone())
                .collect::<Vec<_>>(),
            &verify_block.assumption_set,
            &[],
        ),
        span: None,
        file: None,
    }
}

fn bool_or_owned(vars: &[Bool]) -> Bool {
    if vars.len() == 1 {
        vars[0].clone()
    } else {
        smt::bool_or(&vars.iter().collect::<Vec<_>>())
    }
}

fn bool_and_owned(vars: &[Bool]) -> Bool {
    if vars.is_empty() {
        smt::bool_const(true)
    } else {
        smt::bool_and(&vars.iter().collect::<Vec<_>>())
    }
}

/// Try to prove a verify block using IC3/PDR via Z3's Spacer engine.
///
/// IC3 is more powerful than 1-induction: it automatically discovers
/// strengthening invariants, proving properties that aren't directly
/// inductive. Returns `Some(Proved)` if all asserts are proved, `None`
/// if any assert fails or can't be encoded.
fn try_ic3_on_verify(
    ir: &IRProgram,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    verify_block: &IRVerify,
    config: &VerifyConfig,
) -> Option<VerificationResult> {
    try_ic3_on_verify_with_diagnostics(ir, vctx, defs, verify_block, config).result
}

struct VerifyBackendAttempt {
    result: Option<VerificationResult>,
    diagnostics: Vec<BackendDiagnostic>,
}

fn try_ic3_on_verify_with_diagnostics(
    ir: &IRProgram,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    verify_block: &IRVerify,
    config: &VerifyConfig,
) -> VerifyBackendAttempt {
    let start = Instant::now();

    // shared scope helper. IC3 also widens
    // slots based on quantifier depth, layered on top of the canonical scope.
    let Some(safety) = transition::TransitionSafetySpec::for_verify(ir, vctx, verify_block, defs)
    else {
        return VerifyBackendAttempt {
            result: None,
            diagnostics: vec![BackendDiagnostic::ic3_unknown(
                "verify block did not produce a transition-system obligation".to_owned(),
            )],
        };
    };
    let mut diagnostics = Vec::new();

    // Try IC3 on each assert — all must pass for PROVED
    // Try IC3 on each assert — all must pass for PROVED.
    // IC3 Violated always falls to BMC for verify blocks: BMC produces
    // confirmed counterexamples from concrete solver models, while IC3
    // traces come from the over-approximated CHC encoding (ForAll
    // per-slot independence can produce spurious intermediate states).
    for (property_index, _) in safety.step_properties().iter().enumerate() {
        let result = transition::solve_transition_obligation(
            safety.obligation(property_index, config.ic3_timeout_ms),
        );
        match result {
            transition::TransitionResult::Proved => {} // this assert proved, continue
            transition::TransitionResult::Violated(_) => {
                return VerifyBackendAttempt {
                    result: None,
                    diagnostics,
                };
            }
            transition::TransitionResult::Unknown(reason) => {
                diagnostics.push(BackendDiagnostic::ic3_unknown(reason));
                return VerifyBackendAttempt {
                    result: None,
                    diagnostics,
                };
            }
        }
    }

    let elapsed = elapsed_ms(&start);
    VerifyBackendAttempt {
        result: Some(
            VerificationResult::Proved {
                name: verify_block.name.clone(),
                method: "IC3/PDR".to_owned(),
                time_ms: elapsed,
                assumptions: build_assumptions_for_system_scope(
                    ir,
                    &verify_block
                        .systems
                        .iter()
                        .map(|s| s.name.clone())
                        .collect::<Vec<_>>(),
                    &verify_block.assumption_set,
                    &[],
                ),
                span: None,
                file: None,
            }
            .with_finite_entity_scope(safety.system().slots_per_entity()),
        ),
        diagnostics,
    }
}

// ── BMC check for a single verify block ─────────────────────────────

/// Run bounded model checking on a single verify block.
///
/// 1. Build scope: `entity_name` → slot count from verify systems
/// 2. Create `SlotPool` with scope and bound
/// 3. Assert initial state, domain, and transition constraints
/// 4. Encode properties at every step
/// 5. Negate to search for counterexample
/// 6. UNSAT → CHECKED, SAT → COUNTEREXAMPLE
fn check_verify_block_with_depth_search(
    ir: &IRProgram,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    verify_block: &IRVerify,
    config: &VerifyConfig,
) -> VerificationResult {
    let Some(safety) = transition::TransitionSafetySpec::for_verify(ir, vctx, verify_block, defs)
    else {
        return check_verify_block(ir, vctx, defs, verify_block, config);
    };
    let final_bound = safety.system().bound();
    // Without stutter, a legal prefix may have no extension to the full bound.
    // Checking every prefix (including the initial state) is therefore required
    // for safety coverage, independently of shortest-counterexample search.
    let needs_prefix_coverage = !safety.system().assumptions().stutter();
    if !config.bmc_iterative_deepening && !needs_prefix_coverage {
        return check_verify_block(ir, vctx, defs, verify_block, config);
    }

    let first_depth = usize::from(!needs_prefix_coverage);
    for depth in first_depth..final_bound {
        let mut shallow_block = verify_block.clone();
        shallow_block.depth = Some(depth);
        let result = check_verify_block(ir, vctx, defs, &shallow_block, config);
        match result {
            VerificationResult::Counterexample { .. } | VerificationResult::Deadlock { .. } => {
                return result;
            }
            VerificationResult::Checked { .. } => {}
            _ => return result,
        }
    }

    check_verify_block(ir, vctx, defs, verify_block, config)
}

fn bmc_unknown_hint(config: &VerifyConfig, solver_reason: &str) -> String {
    let backend = solver_label(solver::active_solver_family());
    let reason = solver_reason.trim();
    if reason.eq_ignore_ascii_case("timeout") {
        if config.bmc_timeout_ms == 0 {
            format!("{backend} timed out")
        } else {
            format!("{backend} timed out after {}ms", config.bmc_timeout_ms)
        }
    } else if reason.is_empty() {
        format!("{backend} returned unknown")
    } else {
        format!("{backend} returned unknown: {reason}")
    }
}

fn bmc_unknown_result(
    verify_block: &IRVerify,
    config: &VerifyConfig,
    solver_reason: &str,
) -> VerificationResult {
    let hint = bmc_unknown_hint(config, solver_reason);

    VerificationResult::Unprovable {
        assumptions: Vec::new(),
        name: verify_block.name.clone(),
        hint,
        span: None,
        file: None,
    }
}

fn check_verify_block(
    ir: &IRProgram,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    verify_block: &IRVerify,
    config: &VerifyConfig,
) -> VerificationResult {
    let start = Instant::now();
    let Some(safety) = bmc_safety_spec(ir, vctx, defs, verify_block) else {
        return verify_unprovable(
            verify_block,
            "verify block did not produce a transition-system obligation".to_owned(),
            verify_block.span,
        );
    };
    let system = safety.system();
    let bound = system.bound();

    let needs_source_check = verify_block
        .asserts
        .iter()
        .any(|expr| defs.needs_strict_evaluation(expr));
    let edge_claim = verify_block.asserts.iter().any(IRExpr::contains_prime);
    // RustSAT already checks next-store relations over real edges. Keep its
    // fragment dispatch before the scalar encoder, which has no store values.
    if !needs_source_check && (!edge_claim || bound > 0) {
        if let Some(result) = relational::try_check_verify_block_relational(
            ir,
            verify_block,
            bound,
            config.witness_semantics,
            config.relational_symmetry_breaking,
        ) {
            return materialize_relational_verify_outcome(ir, verify_block, bound, result);
        }
    }

    if let Some(result) = validate_bmc_inputs(verify_block, &safety) {
        return result;
    }

    let encoding = match bmc_transition_encoding(system, bound) {
        Ok(encoding) => encoding,
        Err(msg) => {
            return verify_unprovable(
                verify_block,
                format!("transition encoding error: {msg}"),
                None,
            )
        }
    };
    let pool = encoding.pool();
    let fire_tracking = encoding.fire_tracking();
    let solver = bmc_solver(config, &encoding);

    if let Some(result) = detect_bmc_deadlock(DeadlockBmcCtx {
        ir,
        vctx,
        system,
        verify_block,
        bound,
        config,
    }) {
        return result;
    }

    if !needs_source_check && !edge_claim {
        call_domains::invariants::strengthen(&safety, config, &encoding, &solver);
    }
    let property_result = if needs_source_check {
        // Check the source assertions before expansion or simplification can
        // erase a strict argument. Presence is proved against this prefix,
        // before the property itself is asserted.
        let ctx = match system.property_context() {
            Ok(ctx) => ctx,
            Err(error) => return verify_unprovable(verify_block, error, verify_block.span),
        };
        let mut properties = Vec::new();
        for property in &verify_block.asserts {
            for step in property::property_steps(property, 0, bound) {
                match ctx.at_reached_state(&solver, |ctx| {
                    property::encode_prop_expr_with_ctx(pool, vctx, defs, ctx, property, step)
                }) {
                    Ok(value) => properties.push(value),
                    Err(error) => return verify_unprovable(verify_block, error, verify_block.span),
                }
            }
        }
        Ok(smt::bool_and(&properties.iter().collect::<Vec<_>>()))
    } else {
        bmc_properties_all_steps(pool, vctx, defs, &safety)
    };
    let property_at_all_steps = match property_result {
        Ok(prop) => prop,
        Err(msg) => return verify_unprovable(verify_block, format!("encoding error: {msg}"), None),
    };
    let ctx = BmcResultCtx {
        ir,
        vctx,
        system,
        verify_block,
        config,
        bound,
        started_at: start,
    };
    let predicates = if needs_source_check {
        &verify_block.asserts[..]
    } else {
        safety.step_properties()
    };
    let solver = match if edge_claim {
        None
    } else {
        harness::collection_paths::proves(system, pool, predicates, config)
    } {
        Some(true) => return bmc_checked(&ctx),
        // Rebuild the original constraints with model search enabled before
        // any assertions. No path assumptions participate in extraction.
        Some(false) => bmc_solver_with_search(config, &encoding, true),
        None => solver,
    };
    solver.assert(smt::bool_not(&property_at_all_steps));
    bmc_solver_result(ctx, &solver, pool, fire_tracking)
}

fn bmc_safety_spec<'a>(
    ir: &'a IRProgram,
    vctx: &'a VerifyContext,
    defs: &defenv::DefEnv,
    verify_block: &IRVerify,
) -> Option<transition::TransitionSafetySpec<'a>> {
    transition::TransitionSafetySpec::for_verify(ir, vctx, verify_block, defs)
}

/// Reachability-aware well-definedness pre-check for integer division/modulo.
///
/// Integer `/` and `%` are undefined when the divisor is zero; the concrete
/// evaluators reject it, but the SMT solver leaves div/mod total and would
/// silently absorb a div-by-zero into an arbitrary value. This checks whether a
/// reachable state evaluates a `/` or `%` with a zero divisor (where the
/// division is actually reached — its path guard holds) and, if so, reports it.
///
/// It runs *before* any proof technique (induction/IC3/BMC/lasso), so a
/// div-by-zero can never be proved around. The discharge is reachability-aware
/// (it asserts the transition-system constraints), so a divisor kept non-zero by
/// an invariant or a path guard is not falsely flagged.
fn check_div_by_zero_reachable(
    ir: &IRProgram,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    verify_block: &IRVerify,
    config: &VerifyConfig,
) -> Option<VerificationResult> {
    let safety = bmc_safety_spec(ir, vctx, defs, verify_block)?;
    let hint = match div_by_zero_well_definedness(&safety, vctx, defs, config) {
        DivWellDefinedness::Defined => return None,
        DivWellDefinedness::Reachable => crate::messages::REACHABLE_DIVISION_BY_ZERO,
        DivWellDefinedness::Inconclusive => crate::messages::DIVISION_WELL_DEFINEDNESS_INCONCLUSIVE,
    };
    Some(verify_unprovable(
        verify_block,
        hint.to_owned(),
        single_assert_span(verify_block),
    ))
}

/// Result of discharging the numeric div/mod well-definedness obligation.
pub(super) enum DivWellDefinedness {
    /// No checked div/mod is present, or every divisor is provably non-zero in
    /// every reachable state — the proof may proceed.
    Defined,
    /// Some divisor can be zero, under its path guard, in a reachable state.
    Reachable,
    /// The obligation is present but could not be discharged (encoding/property
    /// collection error, or the solver returned `unknown`). The proof must NOT
    /// fall through to PROVED/CHECKED.
    Inconclusive,
}

/// Core of the div-by-zero check, shared by the verify-block and theorem paths:
/// encode the safety spec's step properties (collecting each checked `/`/`%`
/// divisor and its path guard), then check whether some divisor can be zero
/// under its guard in a state consistent with the transition system.
///
/// Callers gate on div/mod presence first, so an encoding/collection error or a
/// solver `unknown` here means the obligation could not be discharged and is
/// reported `Inconclusive` rather than silently allowing the proof to continue.
pub(super) fn div_by_zero_well_definedness(
    safety: &transition::TransitionSafetySpec<'_>,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    config: &VerifyConfig,
) -> DivWellDefinedness {
    let system = safety.system();
    match call_domains::check_system(system, config) {
        Err(reason) if reason == crate::messages::REACHABLE_DIVISION_BY_ZERO => {
            return DivWellDefinedness::Reachable
        }
        Err(_) => return DivWellDefinedness::Inconclusive,
        Ok(call_domains::Scope::Bounded) if !config.bounded_only => {
            return DivWellDefinedness::Inconclusive
        }
        Ok(_) => {}
    }
    let bound = system.bound();
    // Clear before encoding so both transition-update divisors (recorded by the
    // harness while building the transition relation) and property divisors
    // (recorded below) are collected against the same pool.
    clear_prop_div_obligations();
    let encoding = match bmc_transition_encoding(system, bound) {
        Ok(encoding) => encoding,
        Err(_) => return DivWellDefinedness::Inconclusive,
    };
    let pool = encoding.pool();

    // Collect div/mod obligations produced while encoding the properties at
    // every step. The terms reference the same pool as the reachability solver.
    let property_result = bmc_properties_all_steps(pool, vctx, defs, safety);
    let obligations = take_prop_div_obligations();
    if property_result.is_err() {
        // Collection is incomplete while div/mod is known present — do not
        // claim well-definedness.
        return DivWellDefinedness::Inconclusive;
    }
    if obligations.is_empty() {
        return DivWellDefinedness::Defined;
    }

    let mut div_zero: Vec<Bool> = Vec::new();
    for (guard, divisor) in &obligations {
        if let Some(is_zero) = property::divisor_zero_condition(divisor) {
            div_zero.push(smt::bool_and(&[guard, &is_zero]));
        }
    }
    if div_zero.is_empty() {
        return DivWellDefinedness::Defined;
    }

    let solver = bmc_solver(config, &encoding);
    let refs: Vec<&Bool> = div_zero.iter().collect();
    solver.assert(smt::bool_or(&refs));
    match solver.check() {
        SatResult::Sat => DivWellDefinedness::Reachable,
        SatResult::Unsat => DivWellDefinedness::Defined,
        SatResult::Error(_) | SatResult::Unknown(_) => DivWellDefinedness::Inconclusive,
    }
}

fn validate_bmc_inputs(
    verify_block: &IRVerify,
    safety: &transition::TransitionSafetySpec<'_>,
) -> Option<VerificationResult> {
    validate_bmc_asserts(verify_block, safety)
        .or_else(|| validate_bmc_transitions(verify_block, safety.system()))
        .or_else(|| validate_bmc_events(verify_block, safety.system()))
}

fn validate_bmc_asserts(
    verify_block: &IRVerify,
    safety: &transition::TransitionSafetySpec<'_>,
) -> Option<VerificationResult> {
    for (assert_expr, property) in verify_block.asserts.iter().zip(safety.step_properties()) {
        if let Some(kind) = find_unsupported_transition_expr(
            &strip_assert_assume(property),
            &safety.system().vctx.defs,
        ) {
            return Some(verify_unprovable(
                verify_block,
                format!("unsupported expression kind in verify assert: {kind}"),
                expr_span(assert_expr),
            ));
        }
    }
    None
}

fn validate_bmc_transitions(
    verify_block: &IRVerify,
    system: &transition::TransitionSystemSpec<'_>,
) -> Option<VerificationResult> {
    for entity in system.relevant_entities() {
        for transition in &entity.transitions {
            if let Some(kind) =
                find_unsupported_transition_expr(&transition.guard, &system.vctx.defs)
            {
                return Some(verify_unprovable(
                    verify_block,
                    format!(
                        "unsupported expression in {}.{} guard: {kind}",
                        entity.name, transition.name
                    ),
                    None,
                ));
            }
            for update in &transition.updates {
                if let Some(kind) =
                    find_unsupported_transition_expr(&update.value, &system.vctx.defs)
                {
                    return Some(verify_unprovable(
                        verify_block,
                        format!(
                            "unsupported expression in {}.{} update of {}: {kind}",
                            entity.name, transition.name, update.field
                        ),
                        None,
                    ));
                }
            }
        }
    }
    None
}

fn validate_bmc_events(
    verify_block: &IRVerify,
    system: &transition::TransitionSystemSpec<'_>,
) -> Option<VerificationResult> {
    let defs = &system.vctx.defs;
    for system in system.relevant_systems() {
        for event in &system.actions {
            if let Some(kind) = find_unsupported_transition_expr(&event.guard, defs) {
                if kind != crate::messages::PRECHECK_UNRESOLVED_FN {
                    return Some(verify_unprovable(
                        verify_block,
                        format!(
                            "unsupported expression in {}.{} event guard: {kind}",
                            system.name, event.name
                        ),
                        None,
                    ));
                }
            }
            if let Some(kind) = find_unsupported_in_actions_inner(&event.body, Some(defs)) {
                return Some(verify_unprovable(
                    verify_block,
                    format!(
                        "unsupported expression in {}.{} event body: {kind}",
                        system.name, event.name
                    ),
                    None,
                ));
            }
        }
    }
    None
}

fn bmc_transition_encoding<'a>(
    system: &'a transition::TransitionSystemSpec<'a>,
    bound: usize,
) -> Result<transition::TransitionSmtEncoding<'a>, String> {
    transition::TransitionSmtEncoding::from_plan(transition::TransitionExecutionPlan::for_bmc(
        system.clone(),
        bound,
    ))
}

fn bmc_solver(
    config: &VerifyConfig,
    encoding: &transition::TransitionSmtEncoding<'_>,
) -> AbideSolver {
    bmc_solver_with_search(config, encoding, false)
}

fn bmc_solver_with_search(
    config: &VerifyConfig,
    encoding: &transition::TransitionSmtEncoding<'_>,
    search: bool,
) -> AbideSolver {
    let solver = AbideSolver::new();
    if search
        || encoding
            .system()
            .relevant_systems()
            .iter()
            .flat_map(|system| &system.actions)
            .flat_map(|event| &event.params)
            .any(|param| harness::needs_finite_input_search(&param.ty))
    {
        solver.enable_finite_input_model_search();
    }
    if config.bmc_timeout_ms > 0 {
        solver.set_timeout(config.bmc_timeout_ms);
    }
    for c in encoding.initial_constraints() {
        solver.assert(c);
    }
    for c in encoding.system_initial_constraints() {
        solver.assert(c);
    }
    for c in encoding.symmetry_constraints() {
        solver.assert(c);
    }
    for c in encoding.domain_constraints() {
        solver.assert(c);
    }
    for c in &encoding.fire_tracking().constraints {
        solver.assert(c);
    }
    solver
}

struct DeadlockBmcCtx<'a> {
    ir: &'a IRProgram,
    vctx: &'a VerifyContext,
    system: &'a transition::TransitionSystemSpec<'a>,
    verify_block: &'a IRVerify,
    bound: usize,
    config: &'a VerifyConfig,
}

fn detect_bmc_deadlock(ctx: DeadlockBmcCtx<'_>) -> Option<VerificationResult> {
    if ctx.verify_block.assumption_set.stutter {
        return None;
    }
    match find_deadlock_step(DeadlockProbeCtx {
        ir: ctx.ir,
        relevant_entities: ctx.system.relevant_entities(),
        relevant_systems: ctx.system.relevant_systems(),
        vctx: ctx.vctx,
        scope: ctx.system.slots_per_entity(),
        store_ranges: ctx.system.store_ranges(),
        verify_block: ctx.verify_block,
        bound: ctx.bound,
        config: ctx.config,
        witness_semantics: ctx.config.witness_semantics,
    }) {
        Ok(None) => None,
        Err(hint) => Some(verify_unprovable(ctx.verify_block, hint, single_assert_span(ctx.verify_block))),
        Ok(Some((step, evidence, evidence_extraction_error, event_diagnostics))) => {
            Some(VerificationResult::Deadlock {
                name: ctx.verify_block.name.clone(),
                evidence,
                evidence_extraction_error,
                step,
                reason: format!("the system deadlocks at step {step} — no events are enabled and stutter is opted out"),
                event_diagnostics,
                assumptions: verify_assumptions(ctx.ir, ctx.verify_block),
                span: single_assert_span(ctx.verify_block),
                file: None,
            })
        }
    }
}

fn bmc_properties_all_steps(
    pool: &SlotPool,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    safety: &transition::TransitionSafetySpec<'_>,
) -> Result<Bool, String> {
    let system = safety.system();
    encode_step_properties_all_steps(
        pool,
        vctx,
        defs,
        safety.step_properties(),
        system.bound(),
        &system.property_context()?,
    )
}

struct BmcResultCtx<'a> {
    ir: &'a IRProgram,
    vctx: &'a VerifyContext,
    system: &'a transition::TransitionSystemSpec<'a>,
    verify_block: &'a IRVerify,
    config: &'a VerifyConfig,
    bound: usize,
    started_at: Instant,
}

fn bmc_checked(ctx: &BmcResultCtx<'_>) -> VerificationResult {
    let elapsed = elapsed_ms(&ctx.started_at);
    VerificationResult::Checked {
        name: ctx.verify_block.name.clone(),
        depth: ctx.bound,
        method: (ctx.bound == 0 && ctx.verify_block.asserts.iter().any(IRExpr::contains_prime))
            .then(|| {
                "bounded safety (no transitions, primed assertions hold vacuously)".to_owned()
            }),
        time_ms: elapsed,
        assumptions: verify_assumptions(ctx.ir, ctx.verify_block),
        backend_diagnostics: vec![],
        span: None,
        file: None,
    }
}

fn bmc_solver_result(
    ctx: BmcResultCtx<'_>,
    solver: &AbideSolver,
    pool: &SlotPool,
    fire_tracking: &harness::FireTracking,
) -> VerificationResult {
    match solver.check() {
        SatResult::Unsat => bmc_checked(&ctx),
        SatResult::Sat => bmc_counterexample(ctx, solver, pool, fire_tracking),
        SatResult::Error(error) => backend_failure_result(&ctx.verify_block.name, &error),
        SatResult::Unknown(reason) => bmc_unknown_result(ctx.verify_block, ctx.config, &reason),
    }
}

fn bmc_counterexample(
    ctx: BmcResultCtx<'_>,
    solver: &AbideSolver,
    pool: &SlotPool,
    fire_tracking: &harness::FireTracking,
) -> VerificationResult {
    let (evidence, replay) = match ctx.config.witness_semantics {
        WitnessSemantics::Operational => match extract_operational_counterexample_with_fire(
            solver,
            pool,
            ctx.vctx,
            ctx.system.relevant_entities(),
            ctx.system.relevant_systems(),
            fire_tracking,
            ctx.bound,
        ) {
            Ok(witness) => {
                let witness =
                    explicit::complete_counterexample_choices(ctx.ir, ctx.verify_block, witness);
                let replay = replay_counterexample_witness(ctx.ir, ctx.verify_block, &witness);
                (operational_evidence(witness), Some(replay))
            }
            Err(err) => (Err(err), None),
        },
        WitnessSemantics::Relational => (
            extract_relational_counterexample(
                solver,
                pool,
                ctx.vctx,
                ctx.system.relevant_entities(),
                ctx.system.relevant_systems(),
                ctx.bound,
            )
            .and_then(relational_evidence),
            None,
        ),
    };
    let (evidence, evidence_extraction_error) = match evidence {
        Ok(evidence) => (Some(evidence), None),
        Err(err) => (None, Some(err)),
    };
    VerificationResult::Counterexample {
        name: ctx.verify_block.name.clone(),
        evidence,
        replay,
        evidence_extraction_error,
        assumptions: verify_assumptions(ctx.ir, ctx.verify_block),
        span: single_assert_span(ctx.verify_block),
        file: None,
    }
}

fn verify_unprovable(
    verify_block: &IRVerify,
    hint: String,
    span: Option<crate::span::Span>,
) -> VerificationResult {
    VerificationResult::Unprovable {
        assumptions: Vec::new(),
        name: verify_block.name.clone(),
        hint,
        span,
        file: None,
    }
}

fn single_assert_span(verify_block: &IRVerify) -> Option<crate::span::Span> {
    (verify_block.asserts.len() == 1)
        .then(|| expr_span(&verify_block.asserts[0]))
        .flatten()
}

fn verify_assumptions(ir: &IRProgram, verify_block: &IRVerify) -> Vec<TrustedAssumption> {
    build_assumptions_for_system_scope(
        ir,
        &verify_block
            .systems
            .iter()
            .map(|s| s.name.clone())
            .collect::<Vec<_>>(),
        &verify_block.assumption_set,
        &[],
    )
}

// ── Scene checking (SAT) ────────────────────────────────────────────
//
// Check a scene block by encoding given/when/then as a SAT problem.
// Scenes are existential: "does there exist an execution matching
// given+when that satisfies then?" This is the dual of verify blocks
// (which are universal).

// ── Lasso BMC for liveness properties ────────────────────────────────

/// Lasso-shaped BMC for liveness verification with fairness.
///
/// A lasso is a trace: s₀ → s₁ →... → `s_l` →... → `s_N` → `s_l` (loop back).
/// The solver searches for a lasso where the liveness property is violated
/// on the loop (P never holds at any step in the loop). If SAT, this is a
/// true infinite counterexample. If UNSAT, no violation exists at this bound.
///
/// Fairness: for each fair event, if it is enabled somewhere in the loop,
/// it must fire somewhere in the loop. This excludes degenerate stutter loops.
/// Lasso search only checks future-time violations. Safety assertions (including
/// past-time history and entity invariants) must hold on every finite prefix,
/// even when a prefix has no loop-back within this particular lasso bound.
fn check_lasso_safety_prefixes(
    ir: &IRProgram,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    verify_block: &IRVerify,
    config: &VerifyConfig,
    obligation: &transition::TransitionVerifyObligation<'_>,
) -> Option<VerificationResult> {
    let mut asserts = Vec::new();
    for compiled in obligation.verify().compiled_asserts() {
        if !compiled.contains_liveness() {
            asserts.push(compiled.expanded().clone());
        } else if let Some(extraction) = compiled.extraction() {
            // Only independently required conjuncts may be split out; never
            // strengthen a disjunction or move a temporal quantifier.
            asserts.extend(extraction.safety_conjuncts.iter().cloned());
        }
    }
    if asserts.is_empty() {
        return None;
    }
    let mut safety_block = verify_block.clone();
    safety_block.asserts = asserts;
    match check_verify_block_with_depth_search(ir, vctx, defs, &safety_block, config) {
        VerificationResult::Checked { .. } => None,
        result => Some(result),
    }
}

fn check_verify_block_lasso(
    ir: &IRProgram,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    verify_block: &IRVerify,
    config: &VerifyConfig,
) -> VerificationResult {
    let start = Instant::now();
    let Some(obligation) =
        transition::TransitionVerifyObligation::for_verify(ir, vctx, verify_block, defs)
    else {
        return verify_unprovable(
            verify_block,
            "verify block did not produce a transition-system obligation".to_owned(),
            verify_block.span,
        );
    };
    if let Some(result) =
        check_lasso_safety_prefixes(ir, vctx, defs, verify_block, config, &obligation)
    {
        return result;
    }
    let system = obligation.system();

    if system.slots_per_entity().is_empty() {
        // No entities — lasso BMC requires entity state for loop-back.
        // Fall back to linear BMC.
        return check_verify_block(ir, vctx, defs, verify_block, config);
    }
    let bound = system.bound();

    let encoding = match transition::TransitionSmtEncoding::from_plan(obligation.lasso_plan()) {
        Ok(encoding) => encoding,
        Err(msg) => {
            return verify_unprovable(
                verify_block,
                format!("lasso transition encoding error: {msg}"),
                None,
            )
        }
    };
    let pool = encoding.pool();
    let fire_tracking = encoding.fire_tracking();
    let solver = lasso_solver(config, &encoding);

    let Some(lasso) = encoding.lasso() else {
        return verify_unprovable(
            verify_block,
            "internal verifier error while encoding lasso loop".to_owned(),
            verify_block.span,
        );
    };
    for c in &lasso.constraints {
        solver.assert(c);
    }
    for c in encoding.fairness_constraints() {
        solver.assert(c);
    }

    let ctx = LassoCheckCtx {
        ir,
        vctx,
        defs,
        system,
        verify_block,
        config,
        bound,
        pool,
        fire_tracking,
        lasso,
    };
    if let Some(result) = check_lasso_asserts(&ctx, &solver) {
        return result;
    }

    VerificationResult::Checked {
        name: verify_block.name.clone(),
        depth: bound,
        method: None,
        time_ms: elapsed_ms(&start),
        assumptions: verify_assumptions(ir, verify_block),
        backend_diagnostics: vec![],
        span: None,
        file: None,
    }
}

fn lasso_solver(
    config: &VerifyConfig,
    encoding: &transition::TransitionSmtEncoding<'_>,
) -> AbideSolver {
    let solver = AbideSolver::new();
    if config.bmc_timeout_ms > 0 {
        solver.set_timeout(config.bmc_timeout_ms);
    }
    for c in encoding.initial_constraints() {
        solver.assert(c);
    }
    for c in encoding.system_initial_constraints() {
        solver.assert(c);
    }
    for c in encoding.symmetry_constraints() {
        solver.assert(c);
    }
    for c in encoding.domain_constraints() {
        solver.assert(c);
    }
    for c in &encoding.fire_tracking().constraints {
        solver.assert(c);
    }
    solver
}

struct LassoCheckCtx<'a> {
    ir: &'a IRProgram,
    vctx: &'a VerifyContext,
    defs: &'a defenv::DefEnv,
    system: &'a transition::TransitionSystemSpec<'a>,
    verify_block: &'a IRVerify,
    config: &'a VerifyConfig,
    bound: usize,
    pool: &'a SlotPool,
    fire_tracking: &'a harness::FireTracking,
    lasso: &'a harness::LassoLoop,
}

fn check_lasso_asserts(
    ctx: &LassoCheckCtx<'_>,
    solver: &AbideSolver,
) -> Option<VerificationResult> {
    for assert_expr in &ctx.verify_block.asserts {
        let compiled = CompiledTemporalFormula::for_verify_assert(assert_expr, ctx.defs);
        let violation = match encode_lasso_liveness_violation(
            ctx.pool,
            ctx.vctx,
            ctx.defs,
            compiled.expanded(),
            &ctx.lasso.loop_indicators,
            ctx.bound,
        ) {
            Ok(violation) => violation,
            Err(msg) => {
                return Some(verify_unprovable(
                    ctx.verify_block,
                    format!("lasso encoding error: {msg}"),
                    expr_span(assert_expr),
                ));
            }
        };

        solver.push();
        solver.assert(&violation);
        let result = match solver.check() {
            SatResult::Sat => Some(lasso_violation_result(ctx, solver, assert_expr)),
            SatResult::Error(error) => Some(backend_failure_result(&ctx.verify_block.name, &error)),
            SatResult::Unknown(reason) => Some(verify_unprovable(
                ctx.verify_block,
                bmc_unknown_hint(ctx.config, &reason),
                expr_span(assert_expr),
            )),
            SatResult::Unsat => None,
        };
        solver.pop();
        if result.is_some() {
            return result;
        }
    }
    None
}

fn lasso_violation_result(
    ctx: &LassoCheckCtx<'_>,
    solver: &AbideSolver,
    assert_expr: &IRExpr,
) -> VerificationResult {
    let Some(loop_start) = lasso_model_loop_start(solver, &ctx.lasso.loop_indicators) else {
        return verify_unprovable(
            ctx.verify_block,
            "solver reported sat for liveness check but did not provide a model".to_owned(),
            expr_span(assert_expr),
        );
    };
    let evidence = lasso_evidence(ctx, solver, loop_start);
    let (evidence, evidence_extraction_error) = match evidence {
        Ok(evidence) => (Some(evidence), None),
        Err(err) => (None, Some(err)),
    };
    VerificationResult::LivenessViolation {
        name: ctx.verify_block.name.clone(),
        evidence,
        evidence_extraction_error,
        loop_start,
        fairness_analysis: extract_fairness_analysis(FairnessAnalysisCtx {
            witness: lasso_witness_ctx(ctx, solver),
            fire_tracking: ctx.fire_tracking,
            loop_start,
            bound: ctx.bound,
            assumption_set: &ctx.verify_block.assumption_set,
        }),
        pending_invocation: None,
        assumptions: verify_assumptions(ctx.ir, ctx.verify_block),
        span: expr_span(assert_expr),
        file: None,
    }
}

fn lasso_model_loop_start(solver: &AbideSolver, loop_indicators: &[Bool]) -> Option<usize> {
    let model = solver.get_model()?;
    for (loop_start, indicator) in loop_indicators.iter().enumerate() {
        if let Some(true) = model
            .eval(indicator, true)
            .and_then(|value| value.as_bool())
        {
            return Some(loop_start);
        }
    }
    Some(0)
}

fn lasso_evidence(
    ctx: &LassoCheckCtx<'_>,
    solver: &AbideSolver,
    loop_start: usize,
) -> Result<EvidenceEnvelope, String> {
    match ctx.config.witness_semantics {
        WitnessSemantics::Operational => extract_operational_liveness_with_fire(
            &lasso_witness_ctx(ctx, solver),
            ctx.fire_tracking,
            ctx.bound,
            loop_start,
        )
        .and_then(operational_evidence),
        WitnessSemantics::Relational => extract_relational_liveness(
            solver,
            ctx.pool,
            ctx.vctx,
            ctx.system.relevant_entities(),
            ctx.system.relevant_systems(),
            ctx.bound,
            loop_start,
        )
        .and_then(relational_evidence),
    }
}

fn lasso_witness_ctx<'a>(
    ctx: &'a LassoCheckCtx<'a>,
    solver: &'a AbideSolver,
) -> WitnessExtractionCtx<'a> {
    WitnessExtractionCtx {
        solver,
        pool: ctx.pool,
        vctx: ctx.vctx,
        entities: ctx.system.relevant_entities(),
        systems: ctx.system.relevant_systems(),
    }
}

/// Encode the negation of a source property on the selected lasso. Preserve
/// quantifier scope and evaluation time when propositional Buchi compilation
/// cannot represent a temporal entity quantifier.
fn encode_lasso_liveness_violation(
    pool: &SlotPool,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    assert_expr: &IRExpr,
    loop_indicators: &[Bool],
    bound: usize,
) -> Result<Bool, String> {
    if !contains_liveness(assert_expr) {
        // Safety is checked separately on every required finite prefix.
        return Ok(smt::bool_const(false));
    }
    let compiled = CompiledTemporalFormula::from_expanded(negate_temporal_expr(assert_expr));
    if let Some(buchi) = compiled.buchi() {
        return encode_buchi_lasso_violation(
            pool,
            vctx,
            defs,
            buchi,
            loop_indicators,
            bound,
            &PropertyCtx::new(),
        );
    }
    quantified_lasso::violation(pool, vctx, defs, assert_expr, loop_indicators, bound)
}

fn negate_temporal_expr(expr: &IRExpr) -> IRExpr {
    IRExpr::UnOp {
        op: "OpNot".to_owned(),
        operand: Box::new(expr.clone()),
        ty: crate::ir::types::IRType::Bool,
        span: expr_span(expr),
    }
}

fn encode_buchi_lasso_violation(
    pool: &SlotPool,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    buchi: &CompiledBuchiFormula,
    loop_indicators: &[Bool],
    bound: usize,
    ctx: &PropertyCtx,
) -> Result<Bool, String> {
    let automaton = buchi.automaton();
    if automaton.state_count() == 0 {
        // An empty automaton (zero states) is only produced when Büchi
        // construction is aborted — the formula's subformula closure exceeds
        // the u128 state-bit width (see `GeneralizedBuchi::from_formula`). A
        // property that genuinely holds still yields a non-empty automaton with
        // no accepting lasso. So treat emptiness as a construction failure and
        // report Unprovable, rather than returning an always-UNSAT violation
        // that would be read as a vacuous CHECKED.
        return Err(crate::messages::LTL_AUTOMATON_TOO_LARGE.to_owned());
    }

    let var_prefix = buchi_state_var_prefix(ctx);
    let state_vars = (0..=bound)
        .map(|step| {
            (0..automaton.state_count())
                .map(|state| smt::bool_named(&format!("{var_prefix}_s{state}_t{step}")))
                .collect::<Vec<_>>()
        })
        .collect::<Vec<_>>();

    let mut constraints = Vec::new();

    for step_vars in &state_vars {
        constraints.push(exactly_one_bool(step_vars));
    }

    let initial_refs = automaton
        .initial_states()
        .iter()
        .map(|state| &state_vars[0][*state])
        .collect::<Vec<_>>();
    constraints.push(smt::bool_or(&initial_refs));

    for (step, vars_at_step) in state_vars.iter().enumerate() {
        for (state_id, state_var) in vars_at_step.iter().enumerate() {
            let state_atoms = automaton.state_atoms(state_id);
            for atom in 0..buchi.atoms() {
                let Some(atom_expr) = buchi.atom_expr(atom) else {
                    return Err(format!(
                        "Büchi atom p{atom} is missing its source expression"
                    ));
                };
                let atom_value = encode_prop_expr(pool, vctx, defs, ctx, atom_expr, step)?;
                let required = if state_atoms.contains(&atom) {
                    atom_value
                } else {
                    smt::bool_not(&atom_value)
                };
                constraints.push(smt::bool_implies(state_var, &required));
            }
        }
    }

    for step in 0..bound {
        for (source, targets) in automaton.transitions().iter().enumerate() {
            let target_refs = targets
                .iter()
                .map(|target| &state_vars[step + 1][*target])
                .collect::<Vec<_>>();
            let target_disjunction = smt::bool_or(&target_refs);
            constraints.push(smt::bool_implies(
                &state_vars[step][source],
                &target_disjunction,
            ));
        }
    }

    for (loop_start, loop_ind) in loop_indicators.iter().enumerate() {
        for (source, targets) in automaton.transitions().iter().enumerate() {
            let target_refs = targets
                .iter()
                .map(|target| &state_vars[loop_start][*target])
                .collect::<Vec<_>>();
            let target_disjunction = smt::bool_or(&target_refs);
            let source_on_loop = smt::bool_and(&[loop_ind, &state_vars[bound][source]]);
            constraints.push(smt::bool_implies(&source_on_loop, &target_disjunction));
        }

        for acceptance_id in 0..automaton.acceptance_set_count() {
            let mut accepting_hits = Vec::new();
            for step_vars in state_vars.iter().take(bound + 1).skip(loop_start) {
                for (state, state_var) in step_vars.iter().enumerate() {
                    if automaton.state_satisfies_acceptance(state, acceptance_id) {
                        accepting_hits.push(state_var);
                    }
                }
            }
            let acceptance_seen = smt::bool_or(&accepting_hits);
            constraints.push(smt::bool_implies(loop_ind, &acceptance_seen));
        }
    }

    let refs = constraints.iter().collect::<Vec<_>>();
    Ok(smt::bool_and(&refs))
}

fn buchi_state_var_prefix(ctx: &PropertyCtx) -> String {
    let mut bindings = ctx
        .bindings
        .iter()
        .map(|(var, (entity, slot))| format!("{var}_{entity}_{slot}"))
        .collect::<Vec<_>>();
    bindings.sort();
    if bindings.is_empty() {
        "ltl_buchi".to_owned()
    } else {
        format!("ltl_buchi_{}", bindings.join("_"))
    }
}

fn exactly_one_bool(vars: &[Bool]) -> Bool {
    if vars.is_empty() {
        return smt::bool_const(false);
    }

    let mut constraints = Vec::new();
    let at_least_one = smt::bool_or(&vars.iter().collect::<Vec<_>>());
    constraints.push(at_least_one);

    for i in 0..vars.len() {
        for j in i + 1..vars.len() {
            constraints.push(smt::bool_not(&smt::bool_and(&[&vars[i], &vars[j]])));
        }
    }

    let refs = constraints.iter().collect::<Vec<_>>();
    smt::bool_and(&refs)
}

// ── Property encoding for BMC ───────────────────────────────────────

/// Expand an IR expression through the `DefEnv` — replace Var refs matching
/// nullary defs with their bodies, and App chains matching parameterized defs
/// with their beta-reduced bodies. Used to resolve pred/prop references in
/// given constraints before scanning for field references.
/// Recursively unwrap transparent `assert`/`assume` wrappers from a verifier
/// expression (`assert e` / `assume e` → `e`) WITHOUT expanding definitions.
/// This is the same wrapper removal [`expand_through_defs`] performs, so the
/// property support gate and the property encoder agree on nested wrappers
/// such as `always (assert P)`. The encoder uses this rather than
/// `expand_through_defs` because re-running definition expansion at encoding
/// time would re-derive already-resolved scopes (it regressed call-site /
/// path-guard encoding); an empty environment expands nothing.
/// Recursively unwrap transparent `assert`/`assume` wrappers in every
/// sub-position of a property/verifier expression, leaving every other node
/// structurally unchanged.
///
/// `assert e` / `assume e` are value-transparent in boolean/property
/// positions (their value is just `e`), so a property like `not (assume P)`,
/// `(assert P) and Q`, or `if c { assert P } else { Q }` must encode as the
/// bare property. This is the single normalizer shared by the property
/// encoder ([`property::encode_prop_expr_with_ctx`]) and the property-claim
/// support gates, so validation and encoding agree on every wrapper position.
///
/// This is a *wrapper-only* pass: unlike [`expand_through_defs`] it performs
/// no definition expansion, so it is safe in isolation and never re-expands
/// `def`s. It does **not** make `assert`/`assume` legal in value or
/// imperative statement positions: those are checked by separate walkers
/// (the pure encoder, `find_unsupported_in_actions`, the raw support walker)
/// that do not route through this helper and keep rejecting the misuse.
///
/// The match is intentionally exhaustive so a new `IRExpr` variant forces an
/// explicit decision about wrapper transparency rather than silently halting
/// the recursion.
pub(super) fn strip_assert_assume(expr: &IRExpr) -> IRExpr {
    use crate::ir::types::LetBinding;
    fn boxed(expr: &IRExpr) -> Box<IRExpr> {
        Box::new(strip_assert_assume(expr))
    }
    fn opt(expr: &Option<Box<IRExpr>>) -> Option<Box<IRExpr>> {
        expr.as_ref().map(|e| boxed(e))
    }
    match expr {
        // Transparent wrappers: the value is just the inner expression.
        IRExpr::Assert { expr: inner, .. } | IRExpr::Assume { expr: inner, .. } => {
            strip_assert_assume(inner)
        }
        // Leaves with no expression children.
        IRExpr::Lit { .. } | IRExpr::Var { .. } | IRExpr::Sorry { .. } | IRExpr::Todo { .. } => {
            expr.clone()
        }
        IRExpr::Ctor {
            enum_name,
            ctor,
            args,
            span,
        } => IRExpr::Ctor {
            enum_name: enum_name.clone(),
            ctor: ctor.clone(),
            args: args
                .iter()
                .map(|(name, value)| (name.clone(), strip_assert_assume(value)))
                .collect(),
            span: *span,
        },
        IRExpr::BinOp {
            op,
            left,
            right,
            ty,
            span,
        } => IRExpr::BinOp {
            op: op.clone(),
            left: boxed(left),
            right: boxed(right),
            ty: ty.clone(),
            span: *span,
        },
        IRExpr::UnOp {
            op,
            operand,
            ty,
            span,
        } => IRExpr::UnOp {
            op: op.clone(),
            operand: boxed(operand),
            ty: ty.clone(),
            span: *span,
        },
        IRExpr::App {
            func,
            arg,
            ty,
            span,
        } => IRExpr::App {
            func: boxed(func),
            arg: arg.as_deref().map(boxed),
            ty: ty.clone(),
            span: *span,
        },
        IRExpr::Lam {
            param,
            param_type,
            body,
            span,
        } => IRExpr::Lam {
            param: param.clone(),
            param_type: param_type.clone(),
            body: boxed(body),
            span: *span,
        },
        IRExpr::Let {
            bindings,
            body,
            span,
        } => IRExpr::Let {
            bindings: bindings
                .iter()
                .map(|b| LetBinding {
                    name: b.name.clone(),
                    ty: b.ty.clone(),
                    expr: strip_assert_assume(&b.expr),
                })
                .collect(),
            body: boxed(body),
            span: *span,
        },
        IRExpr::Forall {
            var,
            domain,
            body,
            span,
        } => IRExpr::Forall {
            var: var.clone(),
            domain: domain.clone(),
            body: boxed(body),
            span: *span,
        },
        IRExpr::Exists {
            var,
            domain,
            body,
            span,
        } => IRExpr::Exists {
            var: var.clone(),
            domain: domain.clone(),
            body: boxed(body),
            span: *span,
        },
        IRExpr::One {
            var,
            domain,
            body,
            span,
        } => IRExpr::One {
            var: var.clone(),
            domain: domain.clone(),
            body: boxed(body),
            span: *span,
        },
        IRExpr::Lone {
            var,
            domain,
            body,
            span,
        } => IRExpr::Lone {
            var: var.clone(),
            domain: domain.clone(),
            body: boxed(body),
            span: *span,
        },
        IRExpr::Field {
            expr: inner,
            field,
            ty,
            span,
        } => IRExpr::Field {
            expr: boxed(inner),
            field: field.clone(),
            ty: ty.clone(),
            span: *span,
        },
        IRExpr::Prime { expr: inner, span } => IRExpr::Prime {
            expr: boxed(inner),
            span: *span,
        },
        IRExpr::Always { body, span } => IRExpr::Always {
            body: boxed(body),
            span: *span,
        },
        IRExpr::Eventually { body, span } => IRExpr::Eventually {
            body: boxed(body),
            span: *span,
        },
        IRExpr::Until { left, right, span } => IRExpr::Until {
            left: boxed(left),
            right: boxed(right),
            span: *span,
        },
        IRExpr::Historically { body, span } => IRExpr::Historically {
            body: boxed(body),
            span: *span,
        },
        IRExpr::Once { body, span } => IRExpr::Once {
            body: boxed(body),
            span: *span,
        },
        IRExpr::Previously { body, span } => IRExpr::Previously {
            body: boxed(body),
            span: *span,
        },
        IRExpr::Since { left, right, span } => IRExpr::Since {
            left: boxed(left),
            right: boxed(right),
            span: *span,
        },
        IRExpr::Aggregate {
            kind,
            var,
            domain,
            body,
            in_filter,
            span,
        } => IRExpr::Aggregate {
            kind: *kind,
            var: var.clone(),
            domain: domain.clone(),
            body: boxed(body),
            in_filter: opt(in_filter),
            span: *span,
        },
        IRExpr::Saw {
            instance,
            system_name,
            event_name,
            args,
            span,
        } => IRExpr::Saw {
            instance: instance.clone(),
            system_name: system_name.clone(),
            event_name: event_name.clone(),
            args: args.iter().map(opt).collect(),
            span: *span,
        },
        IRExpr::Match {
            scrutinee,
            arms,
            span,
        } => IRExpr::Match {
            scrutinee: boxed(scrutinee),
            arms: arms
                .iter()
                .map(|arm| crate::ir::types::IRMatchArm {
                    pattern: arm.pattern.clone(),
                    guard: arm.guard.as_ref().map(strip_assert_assume),
                    body: strip_assert_assume(&arm.body),
                })
                .collect(),
            span: *span,
        },
        IRExpr::Choose {
            var,
            domain,
            predicate,
            ty,
            span,
        } => IRExpr::Choose {
            var: var.clone(),
            domain: domain.clone(),
            predicate: opt(predicate),
            ty: ty.clone(),
            span: *span,
        },
        IRExpr::MapUpdate {
            map,
            key,
            value,
            ty,
            span,
        } => IRExpr::MapUpdate {
            map: boxed(map),
            key: boxed(key),
            value: boxed(value),
            ty: ty.clone(),
            span: *span,
        },
        IRExpr::Index { map, key, ty, span } => IRExpr::Index {
            map: boxed(map),
            key: boxed(key),
            ty: ty.clone(),
            span: *span,
        },
        IRExpr::SetLit { elements, ty, span } => IRExpr::SetLit {
            elements: elements.iter().map(strip_assert_assume).collect(),
            ty: ty.clone(),
            span: *span,
        },
        IRExpr::SeqLit { elements, ty, span } => IRExpr::SeqLit {
            elements: elements.iter().map(strip_assert_assume).collect(),
            ty: ty.clone(),
            span: *span,
        },
        IRExpr::Tuple { elements, ty, span } => IRExpr::Tuple {
            elements: elements.iter().map(strip_assert_assume).collect(),
            ty: ty.clone(),
            span: *span,
        },
        IRExpr::MapLit { entries, ty, span } => IRExpr::MapLit {
            entries: entries
                .iter()
                .map(|(k, v)| (strip_assert_assume(k), strip_assert_assume(v)))
                .collect(),
            ty: ty.clone(),
            span: *span,
        },
        IRExpr::SetComp {
            var,
            domain,
            source,
            filter,
            projection,
            ty,
            span,
        } => IRExpr::SetComp {
            var: var.clone(),
            domain: domain.clone(),
            source: opt(source),
            filter: boxed(filter),
            projection: opt(projection),
            ty: ty.clone(),
            span: *span,
        },
        IRExpr::RelComp {
            projection,
            bindings,
            filter,
            ty,
            span,
        } => IRExpr::RelComp {
            projection: boxed(projection),
            bindings: bindings
                .iter()
                .map(|b| crate::ir::types::IRRelCompBinding {
                    var: b.var.clone(),
                    domain: b.domain.clone(),
                    source: opt(&b.source),
                })
                .collect(),
            filter: boxed(filter),
            ty: ty.clone(),
            span: *span,
        },
        IRExpr::Card { expr: inner, span } => IRExpr::Card {
            expr: boxed(inner),
            span: *span,
        },
        IRExpr::Block { exprs, span } => IRExpr::Block {
            exprs: exprs.iter().map(strip_assert_assume).collect(),
            span: *span,
        },
        IRExpr::VarDecl {
            name,
            ty,
            init,
            rest,
            span,
        } => IRExpr::VarDecl {
            name: name.clone(),
            ty: ty.clone(),
            init: boxed(init),
            rest: boxed(rest),
            span: *span,
        },
        IRExpr::While {
            cond,
            invariants,
            decreases,
            body,
            span,
        } => IRExpr::While {
            cond: boxed(cond),
            invariants: invariants.iter().map(strip_assert_assume).collect(),
            decreases: decreases.clone(),
            body: boxed(body),
            span: *span,
        },
        IRExpr::IfElse {
            cond,
            then_body,
            else_body,
            span,
        } => IRExpr::IfElse {
            cond: boxed(cond),
            then_body: boxed(then_body),
            else_body: opt(else_body),
            span: *span,
        },
    }
}

/// Definition-expanding verifier-expression normalizer. As a side effect it
/// also unwraps transparent `assert`/`assume` wrappers (see
/// [`strip_assert_assume`]). This must only be applied by callers that have
/// already established a property / verifier-expression context: the wrapper
/// unwrapping is correct only in boolean/property positions. Value- and
/// imperative-position checks (Create field values, transition guards and
/// updates, the pure expression encoder, the raw support walker) must NOT
/// route through this helper — there `assert`/`assume` are misused statements
/// that stay rejected.
pub(super) fn expand_through_defs(expr: &IRExpr, defs: &defenv::DefEnv) -> IRExpr {
    if let IRExpr::Assert { expr: inner, .. } | IRExpr::Assume { expr: inner, .. } = expr {
        return expand_through_defs(inner, defs);
    }
    if let Some(expanded) = expand_direct_def(expr, defs) {
        return expand_through_defs(&expanded, defs);
    }
    expand_expr_node(expr, defs)
}

fn expand_direct_def(expr: &IRExpr, defs: &defenv::DefEnv) -> Option<IRExpr> {
    if let IRExpr::Var { name, .. } = expr {
        if let Some(expanded) = defs.expand_var(name) {
            return Some(expanded);
        }
    }
    if let IRExpr::App { .. } = expr {
        if let Some(expanded) = defs.expand_state_app(expr) {
            return Some(expanded);
        }
    }
    None
}

fn expand_expr_node(expr: &IRExpr, defs: &defenv::DefEnv) -> IRExpr {
    if let Some(expanded) = expand_basic_expr_node(expr, defs) {
        return expanded;
    }
    match expr {
        IRExpr::Field {
            expr: inner,
            field,
            ty,
            ..
        } => {
            // try to expand as an entity-level
            // derived field reference. The receiver's expanded form
            // is what we look up the entity type on, since the inner
            // may itself be a chain that expands.
            let expanded_inner = expand_through_defs(inner, defs);
            if let Some(expanded) = defs.expand_entity_derived(&expanded_inner, field) {
                return expand_through_defs(&expanded, defs);
            }
            IRExpr::Field {
                expr: Box::new(expanded_inner),
                field: field.clone(),
                ty: ty.clone(),
                span: None,
            }
        }
        IRExpr::Prime { expr: inner, .. } => IRExpr::Prime {
            expr: Box::new(expand_through_defs(inner, defs)),
            span: None,
        },
        IRExpr::App { func, arg, ty, .. } => IRExpr::App {
            func: Box::new(expand_through_defs(func, defs)),
            arg: arg
                .as_deref()
                .map(|a| Box::new(expand_through_defs(a, defs))),
            ty: ty.clone(),
            span: None,
        },
        IRExpr::Let { bindings, body, .. } => IRExpr::Let {
            bindings: bindings
                .iter()
                .map(|b| crate::ir::types::LetBinding {
                    name: b.name.clone(),
                    ty: b.ty.clone(),
                    expr: expand_through_defs(&b.expr, defs),
                })
                .collect(),
            body: Box::new(expand_through_defs(body, defs)),
            span: None,
        },
        IRExpr::Lam {
            param,
            param_type,
            body,
            ..
        } => IRExpr::Lam {
            param: param.clone(),
            param_type: param_type.clone(),
            body: Box::new(expand_through_defs(body, defs)),
            span: None,
        },
        IRExpr::Match {
            scrutinee, arms, ..
        } => IRExpr::Match {
            scrutinee: Box::new(expand_through_defs(scrutinee, defs)),
            arms: arms
                .iter()
                .map(|arm| crate::ir::types::IRMatchArm {
                    pattern: arm.pattern.clone(),
                    guard: arm.guard.as_ref().map(|g| expand_through_defs(g, defs)),
                    body: expand_through_defs(&arm.body, defs),
                })
                .collect(),
            span: None,
        },
        IRExpr::MapUpdate {
            map,
            key,
            value,
            ty,
            ..
        } => IRExpr::MapUpdate {
            map: Box::new(expand_through_defs(map, defs)),
            key: Box::new(expand_through_defs(key, defs)),
            value: Box::new(expand_through_defs(value, defs)),
            ty: ty.clone(),
            span: None,
        },
        IRExpr::Index { map, key, ty, .. } => IRExpr::Index {
            map: Box::new(expand_through_defs(map, defs)),
            key: Box::new(expand_through_defs(key, defs)),
            ty: ty.clone(),
            span: None,
        },
        IRExpr::Card { expr: inner, .. } => IRExpr::Card {
            expr: Box::new(expand_through_defs(inner, defs)),
            span: None,
        },
        IRExpr::SetComp {
            var,
            domain,
            source,
            filter,
            projection,
            ty,
            ..
        } => IRExpr::SetComp {
            var: var.clone(),
            domain: domain.clone(),
            source: source
                .as_ref()
                .map(|source| Box::new(expand_through_defs(source, defs))),
            filter: Box::new(expand_through_defs(filter, defs)),
            projection: projection
                .as_ref()
                .map(|p| Box::new(expand_through_defs(p, defs))),
            ty: ty.clone(),
            span: None,
        },
        // / — saw operator: expand defs in args.
        IRExpr::Saw {
            instance,
            system_name,
            event_name,
            args,
            span,
        } => IRExpr::Saw {
            instance: instance.clone(),
            system_name: system_name.clone(),
            event_name: event_name.clone(),
            args: args
                .iter()
                .map(|a| a.as_ref().map(|e| Box::new(expand_through_defs(e, defs))))
                .collect(),
            span: *span,
        },
        _ => expr.clone(),
    }
}

fn expand_basic_expr_node(expr: &IRExpr, defs: &defenv::DefEnv) -> Option<IRExpr> {
    Some(match expr {
        IRExpr::BinOp {
            op,
            left,
            right,
            ty,
            ..
        } => IRExpr::BinOp {
            op: op.clone(),
            left: expand_box(left, defs),
            right: expand_box(right, defs),
            ty: ty.clone(),
            span: None,
        },
        IRExpr::UnOp {
            op, operand, ty, ..
        } => IRExpr::UnOp {
            op: op.clone(),
            operand: expand_box(operand, defs),
            ty: ty.clone(),
            span: None,
        },
        IRExpr::Forall {
            var, domain, body, ..
        } => IRExpr::Forall {
            var: var.clone(),
            domain: domain.clone(),
            body: expand_box(body, defs),
            span: None,
        },
        IRExpr::Exists {
            var, domain, body, ..
        } => IRExpr::Exists {
            var: var.clone(),
            domain: domain.clone(),
            body: expand_box(body, defs),
            span: None,
        },
        IRExpr::One {
            var, domain, body, ..
        } => IRExpr::One {
            var: var.clone(),
            domain: domain.clone(),
            body: expand_box(body, defs),
            span: None,
        },
        IRExpr::Lone {
            var, domain, body, ..
        } => IRExpr::Lone {
            var: var.clone(),
            domain: domain.clone(),
            body: expand_box(body, defs),
            span: None,
        },
        IRExpr::Always { body, .. } => IRExpr::Always {
            body: expand_box(body, defs),
            span: None,
        },
        IRExpr::Eventually { body, .. } => IRExpr::Eventually {
            body: expand_box(body, defs),
            span: None,
        },
        IRExpr::Until { left, right, .. } => IRExpr::Until {
            left: expand_box(left, defs),
            right: expand_box(right, defs),
            span: None,
        },
        IRExpr::Historically { body, .. } => IRExpr::Historically {
            body: expand_box(body, defs),
            span: None,
        },
        IRExpr::Once { body, .. } => IRExpr::Once {
            body: expand_box(body, defs),
            span: None,
        },
        IRExpr::Previously { body, .. } => IRExpr::Previously {
            body: expand_box(body, defs),
            span: None,
        },
        IRExpr::Since { left, right, .. } => IRExpr::Since {
            left: expand_box(left, defs),
            right: expand_box(right, defs),
            span: None,
        },
        IRExpr::Prime { expr: inner, .. } => IRExpr::Prime {
            expr: expand_box(inner, defs),
            span: None,
        },
        _ => return None,
    })
}

fn expand_box(expr: &IRExpr, defs: &defenv::DefEnv) -> Box<IRExpr> {
    Box::new(expand_through_defs(expr, defs))
}

/// Collect variable names referenced in an IR expression (for scene var tracking).
/// Looks for `Field(Var(name), _)` patterns — `res.id` means `res` is referenced.
fn collect_var_refs_in_expr(expr: &IRExpr, refs: &mut HashSet<String>) {
    match expr {
        IRExpr::Field { expr: inner, .. } => {
            if let IRExpr::Var { name, .. } = inner.as_ref() {
                refs.insert(name.clone());
            }
            collect_var_refs_in_expr(inner, refs);
        }
        IRExpr::BinOp { left, right, .. } => {
            collect_var_refs_in_expr(left, refs);
            collect_var_refs_in_expr(right, refs);
        }
        IRExpr::UnOp { operand, .. } => collect_var_refs_in_expr(operand, refs),
        IRExpr::App { func, arg, .. } => {
            collect_var_refs_in_expr(func, refs);
            if let Some(arg) = arg {
                collect_var_refs_in_expr(arg, refs);
            }
        }
        _ => {}
    }
}

/// Scan action bodies for unsupported expression forms.
///
/// Walks Choose/ForAll/Apply/Create/CrossCall/ExprStmt and checks guards,
/// filters, create field values for unsupported expressions.
pub(super) fn find_unsupported_in_actions(actions: &[IRAction]) -> Option<&'static str> {
    find_unsupported_in_actions_inner(actions, None)
}

/// As [`find_unsupported_in_actions`], resolving calls through `defs` the way
/// the encoder does, so a checked atomic computation helper is not mistaken
/// for an unresolved call.
pub(super) fn find_unsupported_in_actions_with_defs(
    actions: &[IRAction],
    defs: &defenv::DefEnv,
) -> Option<&'static str> {
    find_unsupported_in_actions_inner(actions, Some(defs))
}

fn find_unsupported_in_actions_inner(
    actions: &[IRAction],
    defs: Option<&defenv::DefEnv>,
) -> Option<&'static str> {
    let check = |expr: &IRExpr| match defs {
        Some(defs) => find_unsupported_transition_expr(expr, defs),
        None => find_unsupported_scene_expr(expr),
    };
    for action in actions {
        if let IRAction::UpdateGroup { ops } = action {
            if !IRAction::valid_update_group(ops) {
                return Some("invalid atomic update group");
            }
        }
        match action {
            IRAction::Choose { filter, ops, .. } => {
                if let Some(kind) = check(filter) {
                    return Some(kind);
                }
                if let Some(kind) = find_unsupported_in_actions_inner(ops, defs) {
                    return Some(kind);
                }
            }
            IRAction::ForAll { ops, .. } | IRAction::UpdateGroup { ops } => {
                if let Some(kind) = find_unsupported_in_actions_inner(ops, defs) {
                    return Some(kind);
                }
            }
            IRAction::Create { fields, .. } => {
                for f in fields {
                    if let Some(kind) = check(&f.value) {
                        return Some(kind);
                    }
                }
            }
            IRAction::ExprStmt {
                expr: IRExpr::VarDecl { init, rest, .. },
            } => {
                if !matches!(rest.as_ref(), IRExpr::Tuple { elements, .. } if elements.is_empty()) {
                    return Some("operational local declaration has an expression continuation");
                }
                if let Some(kind) = check(init) {
                    return Some(kind);
                }
            }
            IRAction::ExprStmt {
                expr: IRExpr::Let { bindings, body, .. },
            } => {
                if !matches!(body.as_ref(), IRExpr::Tuple { elements, .. } if elements.is_empty()) {
                    return Some("operational let must not discard an expression body");
                }
                for binding in bindings {
                    if let Some(kind) = check(&binding.expr) {
                        return Some(kind);
                    }
                }
            }
            IRAction::ExprStmt {
                expr: IRExpr::BinOp {
                    op, left, right, ..
                },
            } if op == "OpAssign" && matches!(left.as_ref(), IRExpr::Var { .. }) => {
                if let Some(kind) = check(right) {
                    return Some(kind);
                }
            }
            IRAction::ExprStmt { expr } => {
                if let Some(kind) = check(expr) {
                    return Some(kind);
                }
                if !is_action_assignment_statement(expr) {
                    return Some("action statement must be an assignment equality");
                }
            }
            IRAction::Apply { args, .. }
            | IRAction::CrossCall { args, .. }
            | IRAction::LetCrossCall { args, .. } => {
                for arg in args {
                    if let Some(kind) = check(arg) {
                        return Some(kind);
                    }
                }
            }
            IRAction::Match { arms, .. } => {
                for arm in arms {
                    if let Some(guard) = &arm.guard {
                        if let Some(kind) = check(guard) {
                            return Some(kind);
                        }
                    }
                    if let Some(kind) = find_unsupported_in_actions_inner(&arm.body, defs) {
                        return Some(kind);
                    }
                }
            }
        }
    }
    None
}

fn is_action_assignment_statement(expr: &IRExpr) -> bool {
    let IRExpr::BinOp { op, left, .. } = expr else {
        return false;
    };
    matches!(op.as_str(), "OpEq" | "==") && matches!(left.as_ref(), IRExpr::Prime { .. })
}

// ── Assumption formatting ────────────────────────────────────────────

/// Format an assumption list for display in verdict annotations.
/// Order: stutter first, then WF (alphabetical), then SF (alphabetical),
/// then lemmas, then axioms.
/// Returns empty string if the list is empty.
fn format_assumptions(assumptions: &[TrustedAssumption]) -> String {
    if assumptions.is_empty() {
        return String::new();
    }
    let mut parts: Vec<String> = Vec::new();

    // Stutter mode first
    if assumptions
        .iter()
        .any(|a| matches!(a, TrustedAssumption::DefaultStutter))
    {
        parts.push("default stutter".to_owned());
    } else if assumptions
        .iter()
        .any(|a| matches!(a, TrustedAssumption::Stutter))
    {
        parts.push("stutter".to_owned());
    } else if assumptions
        .iter()
        .any(|a| matches!(a, TrustedAssumption::NoStutter))
    {
        parts.push("no stutter".to_owned());
    }

    // Weak fairness (alphabetical, deduplicated)
    let mut wf: Vec<String> = assumptions
        .iter()
        .filter_map(|a| match a {
            TrustedAssumption::WeakFairness { system, command } => {
                Some(format!("WF {system}::{command}"))
            }
            TrustedAssumption::PerTupleWeakFairness { system, command } => {
                Some(format!("WF per-tuple {system}::{command}"))
            }
            _ => None,
        })
        .collect();
    wf.sort();
    wf.dedup();
    parts.extend(wf);

    // Strong fairness (alphabetical, deduplicated)
    let mut sf: Vec<String> = assumptions
        .iter()
        .filter_map(|a| match a {
            TrustedAssumption::StrongFairness { system, command } => {
                Some(format!("SF {system}::{command}"))
            }
            TrustedAssumption::PerTupleStrongFairness { system, command } => {
                Some(format!("SF per-tuple {system}::{command}"))
            }
            _ => None,
        })
        .collect();
    sf.sort();
    sf.dedup();
    parts.extend(sf);

    // Lemmas (deduplicated)
    let mut lemmas: Vec<&String> = assumptions
        .iter()
        .filter_map(|a| match a {
            TrustedAssumption::Lemma { name } => Some(name),
            _ => None,
        })
        .collect();
    lemmas.sort();
    lemmas.dedup();
    for l in lemmas {
        parts.push(format!("by {l}"));
    }

    // Axioms (deduplicated)
    let mut axioms: Vec<String> = assumptions
        .iter()
        .filter_map(|a| match a {
            TrustedAssumption::Axiom {
                name,
                proof_artifact,
            } => Some(match proof_artifact {
                Some(proof_artifact) if proof_artifact.is_checked() => {
                    format!(
                        "axiom {name} by \"{}\" (checked proof artifact)",
                        proof_artifact.locator()
                    )
                }
                Some(proof_artifact) => format!(
                    "axiom {name} by \"{}\" (unchecked trusted reference)",
                    proof_artifact.locator()
                ),
                None => format!("axiom {name}"),
            }),
            _ => None,
        })
        .collect();
    axioms.sort();
    axioms.dedup();
    parts.extend(axioms);

    let mut extern_assumes: Vec<String> = assumptions
        .iter()
        .filter_map(|a| match a {
            TrustedAssumption::ExternAssume { external, detail } => {
                Some(format!("extern {external} {detail}"))
            }
            _ => None,
        })
        .collect();
    extern_assumes.sort();
    extern_assumes.dedup();
    parts.extend(extern_assumes);

    let mut scopes: Vec<_> = assumptions
        .iter()
        .filter_map(|assumption| {
            if let TrustedAssumption::FiniteEntityScope { entity, slots } = assumption {
                Some(format!("finite entity scope: {entity}={slots}"))
            } else {
                None
            }
        })
        .collect();
    scopes.sort();
    scopes.dedup();
    parts.extend(scopes);

    if parts.is_empty() {
        String::new()
    } else {
        format!(" under {}", parts.join(", "))
    }
}

pub(super) fn proof_artifact_ref_for_locator(
    locator: &str,
    label: Option<&str>,
) -> Result<ProofArtifactRef, String> {
    let mut proof_artifact = ProofArtifactRef::new(locator)
        .map_err(|err| format!("invalid proof artifact locator `{locator}`: {err}"))?
        .checked(false);
    if let Some(label) = label {
        proof_artifact = proof_artifact.label(label.to_owned());
    }
    if let Some(backend) = infer_proof_artifact_backend(locator) {
        proof_artifact = proof_artifact.backend(backend);
    }
    Ok(proof_artifact)
}

pub(super) fn infer_proof_artifact_backend(locator: &str) -> Option<&'static str> {
    let ext = Path::new(locator).extension()?.to_str()?;
    match ext {
        "agda" | "agdai" => Some("agda"),
        "lean" | "olean" => Some("lean"),
        "v" | "vo" | "rocq" => Some("rocq"),
        "tlaps" => Some("tlaps"),
        _ => None,
    }
}

fn behavior_system_count(behavior: &op::Behavior) -> usize {
    let mut systems = HashSet::new();
    for state in behavior.states() {
        systems.extend(state.system_fields().keys().map(String::as_str));
    }
    for transition in behavior.transitions() {
        systems.extend(transition.atomic_steps().iter().map(op::AtomicStep::system));
    }
    systems.len()
}

fn write_trace_steps(
    f: &mut std::fmt::Formatter<'_>,
    steps: &[TraceStep],
    indent: &str,
) -> std::fmt::Result {
    for step in steps {
        if step.step == 0 {
            writeln!(f, "{indent}step 0: (initial)")?;
        } else if let Some(event) = &step.event {
            writeln!(f, "{indent}step {}: event {event}", step.step)?;
        } else {
            writeln!(f, "{indent}step {}:", step.step)?;
        }
        for (entity, field, value) in &step.assignments {
            writeln!(f, "{indent}  {entity}.{field} = {value}")?;
        }
    }
    Ok(())
}

fn format_relation_id(id: &rel::RelationId) -> String {
    match id {
        rel::RelationId::StoreExtent { store } => format!("store {store}"),
        rel::RelationId::Field { owner, field } => format!("{owner}.{field}"),
        rel::RelationId::Named { name } => name.clone(),
        rel::RelationId::Derived { name } => format!("derived {name}"),
    }
}

fn write_relational_state(
    f: &mut std::fmt::Formatter<'_>,
    state: &rel::RelationalState,
    indent: &str,
) -> std::fmt::Result {
    for relation in state.relation_instances() {
        writeln!(
            f,
            "{indent}relation {} (arity {}):",
            format_relation_id(relation.id()),
            relation.relation().arity()
        )?;
        for tuple in relation.relation().tuples() {
            let tuple_values = tuple
                .values()
                .iter()
                .map(render_witness_value)
                .collect::<Vec<_>>()
                .join(", ");
            writeln!(f, "{indent}  ({tuple_values})")?;
        }
    }
    for (name, value) in state.evaluations() {
        writeln!(f, "{indent}eval {name} = {}", render_witness_value(value))?;
    }
    Ok(())
}

fn write_counterexample_evidence(
    f: &mut std::fmt::Formatter<'_>,
    evidence: Option<&EvidenceEnvelope>,
) -> std::fmt::Result {
    match evidence {
        Some(evidence) => {
            if let Some(countermodel) = evidence.as_countermodel() {
                if let Some(summary) = countermodel.summary_text() {
                    writeln!(f, "  countermodel: {summary}")?;
                }
                if let Some(backend) = countermodel.backend_name() {
                    writeln!(f, "  backend: {backend}")?;
                }
                for binding in countermodel.bindings() {
                    writeln!(
                        f,
                        "    {} = {}",
                        binding.name(),
                        render_witness_value(binding.value())
                    )?;
                }
                return Ok(());
            }
            if let Some(proof_artifact_ref) = evidence.as_proof_artifact_ref() {
                writeln!(f, "  proof artifact: {}", proof_artifact_ref.locator())?;
                if let Some(backend) = proof_artifact_ref.backend_name() {
                    writeln!(f, "  backend: {backend}")?;
                }
                if let Some(label) = proof_artifact_ref.label_text() {
                    writeln!(f, "  label: {label}")?;
                }
                if proof_artifact_ref.is_checked() {
                    writeln!(f, "  checked: true")?;
                } else {
                    writeln!(
                        f,
                        "  checked: false (unchecked trusted proof artifact reference)"
                    )?;
                }
                return Ok(());
            }
            if let Some(witness) = evidence.as_witness() {
                if let Some(operational) = witness.as_operational() {
                    let trace = behavior_to_trace_steps(
                        operational.behavior(),
                        behavior_system_count(operational.behavior()),
                    );
                    return write_trace_steps(f, &trace, "  ");
                }
                if let Some(relational) = witness.as_relational() {
                    match relational {
                        rel::RelationalWitness::Snapshot(state) => {
                            writeln!(f, "  state 0:")?;
                            write_relational_state(f, state, "    ")?;
                        }
                        rel::RelationalWitness::Temporal(witness) => {
                            for (idx, state) in witness.states().iter().enumerate() {
                                writeln!(f, "  state {idx}:")?;
                                write_relational_state(f, state, "    ")?;
                            }
                            if let Some(loop_start) = witness.loop_start() {
                                writeln!(f, "  [loops back to state {loop_start}]")?;
                            }
                        }
                    }
                    return Ok(());
                }
            }
            writeln!(f, "  [no native evidence available]")
        }
        None => writeln!(f, "  [no native evidence available]"),
    }
}

// ── Display ─────────────────────────────────────────────────────────

impl std::fmt::Display for VerificationResult {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            VerificationResult::Proved {
                name,
                method,
                time_ms,
                assumptions,
                ..
            } => {
                let under = format_assumptions(assumptions);
                write!(f, "PROVED  {name} (method: {method}, {time_ms}ms{under})")
            }
            VerificationResult::Admitted {
                name,
                reason,
                time_ms,
                evidence,
                assumptions,
                ..
            } => {
                let under = format_assumptions(assumptions);
                writeln!(f, "ADMITTED {name} ({reason}, {time_ms}ms{under})")?;
                if let Some(proof_artifact_ref) = evidence
                    .as_ref()
                    .and_then(EvidenceEnvelope::as_proof_artifact_ref)
                {
                    writeln!(f, "  proof artifact: {}", proof_artifact_ref.locator())?;
                    if let Some(backend) = proof_artifact_ref.backend_name() {
                        writeln!(f, "  backend: {backend}")?;
                    }
                    if let Some(label) = proof_artifact_ref.label_text() {
                        writeln!(f, "  label: {label}")?;
                    }
                    if proof_artifact_ref.is_checked() {
                        writeln!(f, "  checked: true")?;
                    } else {
                        writeln!(
                            f,
                            "  checked: false (unchecked trusted proof artifact reference)"
                        )?;
                    }
                }
                Ok(())
            }
            VerificationResult::Checked {
                name,
                depth,
                method,
                time_ms,
                assumptions,
                ..
            } => {
                let under = format_assumptions(assumptions);
                if let Some(method) = method {
                    write!(
                        f,
                        "CHECKED {name} (method: {method}, bounded trace-prefix depth: {depth}, {time_ms}ms, depth may include stutter steps, not exhaustive reachable-state/all-instance coverage{under})"
                    )
                } else {
                    write!(
                        f,
                        "CHECKED {name} (bounded trace-prefix depth: {depth}, {time_ms}ms, depth may include stutter steps, not exhaustive reachable-state/all-instance coverage{under})"
                    )
                }
            }
            VerificationResult::Counterexample {
                name,
                evidence,
                assumptions,
                ..
            } => {
                let under = format_assumptions(assumptions);
                writeln!(f, "COUNTEREXAMPLE {name}{under}")?;
                write_counterexample_evidence(f, evidence.as_ref())
            }
            VerificationResult::ScenePass { name, time_ms, .. } => {
                write!(f, "PASS    {name} ({time_ms}ms)")
            }
            VerificationResult::SceneFail { name, reason, .. } => {
                write!(f, "FAIL    {name}: {reason}")
            }
            VerificationResult::VerificationError {
                name,
                category,
                phase,
                backend,
                reason,
                ..
            } => {
                write!(
                    f,
                    "ERROR   {name} ({category:?}, {phase:?}, {backend}): {reason}"
                )
            }
            VerificationResult::SceneUnknown { name, reason, .. } => {
                write!(f, "UNKNOWN {name}: {reason}")
            }
            VerificationResult::Unprovable { name, hint, .. } => {
                write!(f, "UNPROVABLE {name}: {hint}")
            }
            VerificationResult::FnContractProved { name, time_ms, .. } => {
                write!(f, "PROVED  fn {name} (contract, {time_ms}ms)")
            }
            VerificationResult::FnContractAdmitted {
                name,
                reason,
                time_ms,
                ..
            } => {
                write!(f, "ADMITTED fn {name} ({reason}, {time_ms}ms)")
            }
            VerificationResult::FnContractFailed {
                name,
                counterexample,
                ..
            } => {
                writeln!(f, "FAILED  fn {name} (contract violated)")?;
                for (param, value) in counterexample {
                    writeln!(f, "    {param} = {value}")?;
                }
                Ok(())
            }
            VerificationResult::LivenessViolation {
                name,
                evidence,
                loop_start,
                fairness_analysis,
                assumptions,
                ..
            } => {
                let under = format_assumptions(assumptions);
                writeln!(f, "LIVENESS_VIOLATION {name}{under}")?;
                if let Some(operational) = evidence
                    .as_ref()
                    .and_then(EvidenceEnvelope::as_witness)
                    .and_then(WitnessEnvelope::as_operational)
                {
                    let trace = behavior_to_trace_steps(
                        operational.behavior(),
                        behavior_system_count(operational.behavior()),
                    );
                    let split_at = (*loop_start).min(trace.len());
                    if split_at > 0 {
                        writeln!(f, "  prefix (steps 0..{loop_start}):")?;
                        write_trace_steps(f, &trace[..split_at], "    ")?;
                    }
                    writeln!(f, "  loop (repeats forever):")?;
                    write_trace_steps(f, &trace[split_at..], "    ")?;
                    writeln!(f, "    [loops back to step {loop_start}]")?;
                } else if let Some(relational) = evidence
                    .as_ref()
                    .and_then(EvidenceEnvelope::as_witness)
                    .and_then(WitnessEnvelope::as_relational)
                {
                    if let Some(temporal) = relational.as_temporal() {
                        let split_at = (*loop_start).min(temporal.states().len());
                        if split_at > 0 {
                            writeln!(f, "  prefix (states 0..{loop_start}):")?;
                            for (idx, state) in temporal.states()[..split_at].iter().enumerate() {
                                writeln!(f, "    state {idx}:")?;
                                write_relational_state(f, state, "      ")?;
                            }
                        }
                        writeln!(f, "  loop (repeats forever):")?;
                        for (offset, state) in temporal.states()[split_at..].iter().enumerate() {
                            let idx = split_at + offset;
                            writeln!(f, "    state {idx}:")?;
                            write_relational_state(f, state, "      ")?;
                        }
                        writeln!(f, "    [loops back to state {loop_start}]")?;
                    } else {
                        writeln!(f, "  [native liveness evidence is not temporal]")?;
                    }
                } else {
                    writeln!(f, "  [no native evidence available]")?;
                }
                if !fairness_analysis.is_empty() {
                    writeln!(f, "  Loop fairness analysis:")?;
                    for fa in fairness_analysis {
                        let kind_str = match fa.kind {
                            FairnessKind::Weak => "WF",
                            FairnessKind::Strong => "SF",
                        };
                        let status_str = match fa.status {
                            FairnessStatus::EnabledAndFired => "ENABLED + FIRED",
                            FairnessStatus::EnabledButStarved => "ENABLED + NEVER FIRED",
                            FairnessStatus::NeverEnabled => "NEVER ENABLED",
                        };
                        writeln!(
                            f,
                            "    {kind_str} {}::{}: {status_str}",
                            fa.system, fa.event
                        )?;
                    }
                }
                Ok(())
            }
            VerificationResult::Deadlock {
                name,
                evidence,
                step,
                reason,
                event_diagnostics,
                assumptions,
                ..
            } => {
                let under = format_assumptions(assumptions);
                writeln!(f, "DEADLOCK {name} (at step {step}: {reason}{under})")?;
                if let Some(operational) = evidence
                    .as_ref()
                    .and_then(EvidenceEnvelope::as_witness)
                    .and_then(WitnessEnvelope::as_operational)
                {
                    let trace = behavior_to_trace_steps(
                        operational.behavior(),
                        behavior_system_count(operational.behavior()),
                    );
                    write_trace_steps(f, &trace, "  ")?;
                } else if let Some(relational) = evidence
                    .as_ref()
                    .and_then(EvidenceEnvelope::as_witness)
                    .and_then(WitnessEnvelope::as_relational)
                {
                    match relational {
                        rel::RelationalWitness::Snapshot(state) => {
                            writeln!(f, "  state 0:")?;
                            write_relational_state(f, state, "    ")?;
                        }
                        rel::RelationalWitness::Temporal(witness) => {
                            for (idx, state) in witness.states().iter().enumerate() {
                                writeln!(f, "  state {idx}:")?;
                                write_relational_state(f, state, "    ")?;
                            }
                        }
                    }
                } else {
                    writeln!(f, "  [no native evidence available]")?;
                }
                writeln!(
                    f,
                    "  [no events enabled at step {step}; stutter is opted out]"
                )?;
                if !event_diagnostics.is_empty() {
                    writeln!(f, "  Event diagnostics:")?;
                    for diag in event_diagnostics {
                        writeln!(f, "    {}::{}: {}", diag.system, diag.event, diag.reason)?;
                    }
                }
                Ok(())
            }
        }
    }
}

// ── Tests ───────────────────────────────────────────────────────────

#[cfg(test)]
mod tests;

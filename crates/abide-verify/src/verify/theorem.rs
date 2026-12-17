//! Theorem and lemma proving — IC3/PDR, 1-induction, tautology checking.

#[cfg(test)]
#[path = "theorem/induction_tests.rs"]
mod induction_tests;

use std::collections::{HashMap, HashSet};
use std::time::Instant;

use abide_witness::{Countermodel, EvidenceEnvelope};

use crate::ir::types::{
    IREntity, IRExpr, IRProgram, IRStoreDecl, IRSystem, IRTheorem, IRVerify, IRVerifySystem,
};

use super::context::VerifyContext;
use super::defenv;
use super::encode::encode_pure_expr_inner;
use super::harness::{
    create_slot_pool_with_systems, domain_constraints, initial_active_slots_with_store_ranges,
    initial_state_constraints_with_store_ranges, store_active_cardinality_constraints,
    try_initial_field_constraints, try_transition_cases, try_transition_constraints, SlotPool,
};
use super::property::{
    clear_prop_div_obligations, encode_prop_expr_with_ctx, prop_div_obligations_present,
    PropertyCtx,
};
use super::scope::VerifyStoreRange;
use super::smt::{self, AbideSolver, Bool, SatResult, SmtValue};
use super::{
    assert_lambda_axioms_on, collect_in_scope_invariants, compute_theorem_scope, contains_temporal,
    proof_artifact_ref_for_locator, select_verify_relevant, CompiledTemporalFormula,
};
use super::{
    clamp_timeout_to_deadline, div_by_zero_well_definedness, elapsed_ms, encode_property_at_step,
    expand_through_defs, expr_span, find_unsupported_in_actions_with_defs,
    find_unsupported_scene_expr, find_unsupported_transition_expr, strip_assert_assume,
    try_liveness_reduction, verification_timeout_hint, DivWellDefinedness, VerificationResult,
    VerifyConfig, WitnessSemantics,
};

fn encode_pure_property_expr(
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    expr: &IRExpr,
) -> Result<Bool, String> {
    if !needs_property_encoder(expr) {
        let env = HashMap::<String, SmtValue>::new();
        let val = encode_pure_expr_inner(expr, &env, vctx, defs, None)?;
        return val.to_bool().map_err(|e| e.to_string());
    }
    let pool = create_slot_pool_with_systems(&[], &HashMap::new(), 0, &[])?;
    encode_prop_expr_with_ctx(&pool, vctx, defs, &PropertyCtx::new(), expr, 0)
}

fn needs_property_encoder(expr: &IRExpr) -> bool {
    match expr {
        IRExpr::Choose { .. } | IRExpr::Assert { .. } | IRExpr::Assume { .. } => true,
        IRExpr::Lam { body, .. }
        | IRExpr::Always { body, .. }
        | IRExpr::Eventually { body, .. }
        | IRExpr::Historically { body, .. }
        | IRExpr::Once { body, .. }
        | IRExpr::Previously { body, .. }
        | IRExpr::Card { expr: body, .. }
        | IRExpr::UnOp { operand: body, .. } => needs_property_encoder(body),
        IRExpr::Let { bindings, body, .. } => {
            bindings
                .iter()
                .any(|binding| needs_property_encoder(&binding.expr))
                || needs_property_encoder(body)
        }
        IRExpr::VarDecl { init, rest, .. } => {
            needs_property_encoder(init) || needs_property_encoder(rest)
        }
        IRExpr::IfElse {
            cond,
            then_body,
            else_body,
            ..
        } => {
            needs_property_encoder(cond)
                || needs_property_encoder(then_body)
                || else_body
                    .as_ref()
                    .is_some_and(|e| needs_property_encoder(e))
        }
        IRExpr::BinOp { left, right, .. }
        | IRExpr::Until { left, right, .. }
        | IRExpr::Since { left, right, .. } => {
            needs_property_encoder(left) || needs_property_encoder(right)
        }
        IRExpr::App { func, arg, .. } => {
            needs_property_encoder(func) || arg.as_deref().is_some_and(needs_property_encoder)
        }
        IRExpr::Forall { domain, body, .. }
        | IRExpr::Exists { domain, body, .. }
        | IRExpr::One { domain, body, .. }
        | IRExpr::Lone { domain, body, .. } => {
            matches!(domain, crate::ir::types::IRType::Entity { .. })
                || needs_property_encoder(body)
        }
        IRExpr::Aggregate {
            body, in_filter, ..
        } => {
            needs_property_encoder(body)
                || in_filter
                    .as_ref()
                    .is_some_and(|e| needs_property_encoder(e))
        }
        IRExpr::Field { expr, .. } => needs_property_encoder(expr),
        IRExpr::SetLit {
            elements: items, ..
        }
        | IRExpr::SeqLit {
            elements: items, ..
        }
        | IRExpr::Tuple {
            elements: items, ..
        } => items.iter().any(needs_property_encoder),
        IRExpr::MapLit { entries, .. } => entries
            .iter()
            .any(|(k, v)| needs_property_encoder(k) || needs_property_encoder(v)),
        IRExpr::MapUpdate {
            map, key, value, ..
        } => {
            needs_property_encoder(map)
                || needs_property_encoder(key)
                || needs_property_encoder(value)
        }
        IRExpr::Index { map, key, .. } => {
            needs_property_encoder(map) || needs_property_encoder(key)
        }
        IRExpr::Match {
            scrutinee, arms, ..
        } => {
            needs_property_encoder(scrutinee)
                || arms.iter().any(|arm| {
                    arm.guard.as_ref().is_some_and(needs_property_encoder)
                        || needs_property_encoder(&arm.body)
                })
        }
        IRExpr::Block { exprs, .. } => exprs.iter().any(needs_property_encoder),
        IRExpr::While {
            cond,
            invariants,
            body,
            ..
        } => {
            needs_property_encoder(cond)
                || invariants.iter().any(needs_property_encoder)
                || needs_property_encoder(body)
        }
        IRExpr::Ctor { args, .. } => args.iter().any(|(_, arg)| needs_property_encoder(arg)),
        IRExpr::Saw { args, .. } => args.iter().flatten().any(|arg| needs_property_encoder(arg)),
        IRExpr::SetComp {
            filter, projection, ..
        } => {
            needs_property_encoder(filter)
                || projection
                    .as_ref()
                    .is_some_and(|expr| needs_property_encoder(expr))
        }
        IRExpr::RelComp {
            projection,
            bindings,
            filter,
            ..
        } => {
            needs_property_encoder(projection)
                || needs_property_encoder(filter)
                || bindings.iter().any(|binding| {
                    binding
                        .source
                        .as_ref()
                        .is_some_and(|source| needs_property_encoder(source))
                })
        }
        IRExpr::Lit { .. }
        | IRExpr::Var { .. }
        | IRExpr::Prime { .. }
        | IRExpr::Sorry { .. }
        | IRExpr::Todo { .. } => false,
    }
}

// ── Theorem proving (optional IC3 → 1-induction) ────────────────────

#[derive(Clone, Copy)]
struct TheoremInductionCtx<'a> {
    ir: &'a IRProgram,
    theorem: &'a IRTheorem,
    vctx: &'a VerifyContext,
    defs: &'a defenv::DefEnv,
    config: &'a VerifyConfig,
    deadline: Option<Instant>,
    scope: &'a HashMap<String, usize>,
    store_ranges: &'a HashMap<String, VerifyStoreRange>,
    relevant_entities: &'a [IREntity],
    relevant_systems: &'a [IRSystem],
    show_exprs: &'a [&'a IRExpr],
    lemma_bools: &'a [Bool],
}

type TheoremScope = (
    HashMap<String, usize>,
    Vec<String>,
    HashMap<String, VerifyStoreRange>,
);
type BoxedVerificationResult = Box<VerificationResult>;

/// Check a theorem block using IC3/PDR, then 1-induction as fallback.
///
/// **IC3/PDR** is tried first — it automatically discovers strengthening
/// invariants, proving properties that aren't directly 1-inductive.
///
/// If IC3 fails, falls back to staged
/// 1-induction with user-provided invariants:
///
/// 0. Invariant base: I holds at step 0
/// 1. Invariant step: I(k) ∧ transition → I(k+1)
/// 2. Property base: P holds at step 0
/// 3. Property step: I(k) ∧ P(k) ∧ transition → P(k+1)
///
/// If every pass succeeds, return `PROVED`. Otherwise return `UNPROVABLE`
/// with a hint.
/// Reachability-aware div-by-zero well-definedness check for the theorem path.
///
/// Theorems over entity/store systems are proved unbounded via 1-induction/IC3,
/// which would silently absorb a reachable div-by-zero into the solver's total
/// div/mod. This reports the div-by-zero instead. Gated on a cheap single-step
/// encoding so a div-free theorem pays nothing for the all-steps reachability
/// discharge.
fn theorem_reachable_div_by_zero(
    ir: &IRProgram,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    theorem: &IRTheorem,
    config: &VerifyConfig,
) -> Option<VerificationResult> {
    let safety = super::transition::TransitionSafetySpec::for_theorem(ir, vctx, theorem, defs)?;
    let system = safety.system();

    // Gate: single-step encoding to detect integer div/mod presence.
    clear_prop_div_obligations();
    let pool0 = match create_slot_pool_with_systems(
        system.relevant_entities(),
        system.slots_per_entity(),
        1,
        system.relevant_systems(),
    ) {
        Ok(value) => value,
        Err(reason) => return Some(super::encoding_failure_result(&theorem.name, reason)),
    };
    for prop in &theorem.shows {
        if let Err(error) = encode_property_at_step(
            &pool0,
            vctx,
            defs,
            prop,
            0,
            system.store_ranges(),
            system.relevant_systems(),
        ) {
            if error.contains(super::call_domains::MAP_KEY_DOMAIN)
                || error.contains(super::call_domains::SLICE_DOMAIN)
            {
                return Some(VerificationResult::Unprovable {
                    assumptions: Vec::new(),
                    name: theorem.name.clone(),
                    hint: error,
                    file: theorem.file.clone(),
                    span: theorem.span,
                });
            }
        }
    }
    // The single-step encoding detects div in non-temporal positions; the
    // structural scans additionally catch div inside temporal `show` bodies and
    // in transition/command update values.
    let has_div = prop_div_obligations_present()
        || theorem_show_exprs(theorem)
            .iter()
            .any(|e| super::contains_integer_div(e))
        || super::transitions_contain_integer_div(
            system.relevant_entities(),
            system.relevant_systems(),
        );
    if !has_div {
        return None;
    }

    let hint = match div_by_zero_well_definedness(&safety, vctx, defs, config) {
        DivWellDefinedness::Defined => return None,
        DivWellDefinedness::Reachable => crate::messages::REACHABLE_DIVISION_BY_ZERO,
        DivWellDefinedness::Inconclusive => crate::messages::DIVISION_WELL_DEFINEDNESS_INCONCLUSIVE,
    };
    Some(VerificationResult::Unprovable {
        assumptions: Vec::new(),
        name: theorem.name.clone(),
        hint: hint.to_owned(),
        span: theorem.span,
        file: theorem.file.clone(),
    })
}

pub(super) fn check_theorem_block(
    ir: &IRProgram,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    theorem: &IRTheorem,
    config: &VerifyConfig,
    _deadline: Option<Instant>,
) -> VerificationResult {
    let start = Instant::now();

    if let Some(result) = admit_theorem_by_external_artifact(ir, theorem, &start) {
        return result;
    }

    let (scope, system_names, store_ranges) = match theorem_scope(ir, theorem, defs) {
        Ok(scope) => scope,
        Err(result) => return *result,
    };
    let (relevant_entities, relevant_systems) = select_verify_relevant(ir, &scope, &system_names);
    let theorem_with_invariants =
        theorem_with_scope_invariants(ir, defs, theorem, &relevant_entities);
    let theorem = theorem_with_invariants.as_ref().unwrap_or(theorem);
    let show_exprs = theorem_show_exprs(theorem);

    if let Some(result) = validate_theorem_temporal_forms(theorem, &show_exprs, defs) {
        return result;
    }
    if let Some(result) = handle_theorem_liveness(ir, vctx, defs, theorem, &show_exprs) {
        return result;
    }
    if let Some(result) = validate_theorem_supported_forms(
        theorem,
        &show_exprs,
        defs,
        &relevant_entities,
        &relevant_systems,
    ) {
        return result;
    }

    // Well-definedness: a `show` that evaluates an integer `/` or `%` with a
    // reachable zero divisor must not be PROVED on the solver's total div/mod.
    // Checked before any proof technique so it cannot be proved around.
    // Match verify's prefix gate. A guard may reach a partial operation
    // inside a predicate even when the guard itself has no arithmetic.
    if super::call_domains::needs_prefix_check(ir) {
        let Some(safety) =
            super::transition::TransitionSafetySpec::for_theorem(ir, vctx, theorem, defs)
        else {
            return VerificationResult::Unprovable {
                assumptions: Vec::new(),
                name: theorem.name.clone(),
                hint: "operation caller contracts could not be checked for this theorem scope"
                    .to_owned(),
                span: theorem.span,
                file: theorem.file.clone(),
            };
        };
        let hint = match super::call_domains::check_system(safety.system(), config) {
            Ok(super::call_domains::Scope::Unbounded) => None,
            Ok(super::call_domains::Scope::Bounded) => {
                // Theorems have no finite trace bound. Check the initial
                // attempt for a specific diagnostic, never for a proof.
                let mut reason = "theorem requires an unbounded call-domain proof".to_owned();
                if let Err(detail) = super::call_domains::check_prefix(safety.system(), config, 0) {
                    reason.push_str(": ");
                    reason.push_str(&detail);
                }
                Some(reason)
            }
            Err(hint) => Some(hint),
        };
        if let Some(hint) = hint {
            return VerificationResult::Unprovable {
                assumptions: Vec::new(),
                name: theorem.name.clone(),
                hint,
                span: theorem.span,
                file: theorem.file.clone(),
            };
        }
    }
    if let Some(result) = theorem_reachable_div_by_zero(ir, vctx, defs, theorem, config) {
        return result;
    }
    if let Some(result) = theorem_initial_state_falsification(ir, vctx, defs, theorem, config) {
        return result;
    }

    // ── bounded-only: theorems cannot be proved by BMC ────────────
    if config.bounded_only {
        return VerificationResult::Unprovable {
            assumptions: Vec::new(),
            name: theorem.name.clone(),
            hint: "--bounded-only was specified — theorems require unbounded proof \
                   (induction or IC3), not bounded model checking"
                .to_owned(),
            span: None,
            file: None,
        };
    }

    // ── Try IC3/PDR when explicitly enabled ───────────────────────
    // IC3 discovers strengthening invariants automatically. If it proves
    // the property, we're done. If not, fall through to staged induction
    // which can leverage user-provided invariants.
    if !config.no_ic3 {
        if let Some(result) = try_ic3_on_theorem(ir, vctx, defs, theorem, config, _deadline) {
            return result;
        }
    }

    let lemma_bools = match encode_theorem_lemma_assumptions(vctx, defs, theorem) {
        Ok(lemma_bools) => lemma_bools,
        Err(result) => return *result,
    };
    let induction_ctx = TheoremInductionCtx {
        ir,
        theorem,
        vctx,
        defs,
        config,
        deadline: _deadline,
        scope: &scope,
        store_ranges: &store_ranges,
        relevant_entities: &relevant_entities,
        relevant_systems: &relevant_systems,
        show_exprs: &show_exprs,
        lemma_bools: &lemma_bools,
    };
    if let Some(result) = run_theorem_induction(induction_ctx) {
        return result;
    }
    if let Some(result) =
        find_theorem_bounded_counterexample(ir, vctx, defs, theorem, config, _deadline, &scope)
    {
        return result;
    }

    // Both base and step passed
    let elapsed = elapsed_ms(&start);

    VerificationResult::Proved {
        name: theorem.name.clone(),
        method: "1-induction".to_owned(),
        time_ms: elapsed,
        assumptions: super::build_assumptions_for_system_scope(
            ir,
            &theorem.systems,
            &theorem.assumption_set,
            &theorem.by_lemmas,
        ),
        span: None,
        file: None,
    }
    .with_finite_entity_scope(&scope)
}

fn theorem_initial_state_falsification(
    ir: &IRProgram,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    theorem: &IRTheorem,
    config: &VerifyConfig,
) -> Option<VerificationResult> {
    let safety = super::transition::TransitionSafetySpec::for_theorem(ir, vctx, theorem, defs)?;
    let system = safety.system();
    let pool = match create_slot_pool_with_systems(
        system.relevant_entities(),
        system.slots_per_entity(),
        0,
        system.relevant_systems(),
    ) {
        Ok(value) => value,
        Err(reason) => return Some(super::encoding_failure_result(&theorem.name, reason)),
    };
    let solver = AbideSolver::new();
    solver.set_timeout(config.induction_timeout_ms);
    let initial_bindings =
        super::scope::allocate_initial_activations(system.store_ranges(), system.activations())
            .ok()?;
    let initial_active_slots = initial_active_slots_with_store_ranges(
        &initial_bindings.active_slots,
        system.store_ranges(),
    );
    for constraint in initial_state_constraints_with_store_ranges(
        &pool,
        &initial_bindings.active_slots,
        system.store_ranges(),
    ) {
        solver.assert(&constraint);
    }
    for constraint in try_initial_field_constraints(
        &pool,
        vctx,
        system.relevant_entities(),
        system.relevant_systems(),
        &initial_active_slots,
    )
    .ok()?
    {
        solver.assert(&constraint);
    }
    for constraint in store_active_cardinality_constraints(&pool, system.store_ranges()) {
        solver.assert(&constraint);
    }
    for constraint in match domain_constraints(&pool, vctx, system.relevant_entities()) {
        Ok(value) => value,
        Err(reason) => return Some(super::encoding_failure_result(&theorem.name, reason)),
    } {
        solver.assert(&constraint);
    }
    let mut negated = Vec::new();
    for property in safety.step_properties() {
        let prop = match encode_property_at_step(
            &pool,
            vctx,
            defs,
            property,
            0,
            system.store_ranges(),
            system.relevant_systems(),
        ) {
            Ok(prop) => prop,
            Err(msg) => {
                return Some(VerificationResult::Unprovable {
                    assumptions: Vec::new(),
                    name: theorem.name.clone(),
                    hint: format!("initial theorem property encoding error: {msg}"),
                    span: theorem.span,
                    file: theorem.file.clone(),
                });
            }
        };
        negated.push(smt::bool_not(&prop));
    }
    let refs: Vec<&Bool> = negated.iter().collect();
    if refs.is_empty() {
        return None;
    }
    solver.assert(smt::bool_or(&refs));
    match solver.check() {
        SatResult::Sat => Some(VerificationResult::Unprovable {
            assumptions: Vec::new(),
            name: theorem.name.clone(),
            hint: crate::messages::THEOREM_BASE_FAILED.to_owned(),
            span: theorem.span,
            file: theorem.file.clone(),
        }),
        SatResult::Unsat => None,
        SatResult::Error(error) => Some(super::backend_failure_result(&theorem.name, &error)),
        SatResult::Unknown(_) => Some(VerificationResult::Unprovable {
            assumptions: Vec::new(),
            name: theorem.name.clone(),
            hint: crate::messages::THEOREM_BASE_UNKNOWN.to_owned(),
            span: theorem.span,
            file: theorem.file.clone(),
        }),
    }
}

fn admit_theorem_by_external_artifact(
    ir: &IRProgram,
    theorem: &IRTheorem,
    start: &Instant,
) -> Option<VerificationResult> {
    let by_file = theorem.by_file.as_deref()?;
    let elapsed = elapsed_ms(start);
    let evidence = match proof_artifact_ref_for_locator(by_file, Some(&theorem.name)) {
        Ok(proof_artifact) => Some(
            EvidenceEnvelope::proof_artifact_ref(proof_artifact)
                .map_err(|err| format!("theorem proof artifact evidence validation failed: {err}")),
        ),
        Err(err) => {
            return Some(VerificationResult::Unprovable {
                assumptions: Vec::new(),
                name: theorem.name.clone(),
                hint: err,
                span: theorem.span,
                file: theorem.file.clone(),
            });
        }
    };
    let (evidence, evidence_error) = match evidence {
        Some(Ok(evidence)) => (Some(evidence), None),
        Some(Err(err)) => (None, Some(err)),
        None => (None, None),
    };
    let reason = if let Some(err) = evidence_error {
        format!("external proof artifact reference ({err})")
    } else {
        "external proof artifact reference".to_owned()
    };
    Some(VerificationResult::Admitted {
        name: theorem.name.clone(),
        reason,
        time_ms: elapsed,
        evidence,
        assumptions: super::build_assumptions_for_system_scope(
            ir,
            &theorem.systems,
            &theorem.assumption_set,
            &theorem.by_lemmas,
        ),
        span: theorem.span,
        file: theorem.file.clone(),
    })
}

fn theorem_scope(
    ir: &IRProgram,
    theorem: &IRTheorem,
    defs: &defenv::DefEnv,
) -> Result<TheoremScope, BoxedVerificationResult> {
    let quantifier_exprs: Vec<&IRExpr> = theorem
        .shows
        .iter()
        .chain(theorem.invariants.iter())
        .collect();
    let scope_parts = compute_theorem_scope(ir, theorem, &quantifier_exprs, defs);

    let has_system_state = ir
        .systems
        .iter()
        .any(|system| scope_parts.system_names.contains(&system.name) && !system.fields.is_empty());
    if (scope_parts.slots_per_entity.is_empty() && !has_system_state)
        || theorem
            .systems
            .iter()
            .any(|name| !ir.systems.iter().any(|system| &system.name == name))
    {
        return Err(Box::new(VerificationResult::Unprovable {
            assumptions: Vec::new(),
            name: theorem.name.clone(),
            hint: crate::messages::VERIFY_EMPTY_SCOPE.to_owned(),
            span: None,
            file: None,
        }));
    }
    for entity_name in scope_parts.required_slots.keys() {
        if !scope_parts.slots_per_entity.contains_key(entity_name) {
            return Err(Box::new(VerificationResult::Unprovable {
                assumptions: Vec::new(),
                name: theorem.name.clone(),
                hint: format!(
                    "theorem quantifies over entity {entity_name} which is not in scope \
                     of systems {:?} — quantifier would be vacuous",
                    theorem.systems
                ),
                span: None,
                file: None,
            }));
        }
    }
    Ok((
        scope_parts.slots_per_entity,
        scope_parts.system_names,
        scope_parts.store_ranges,
    ))
}

fn theorem_store_decls(
    ir: &IRProgram,
    theorem: &IRTheorem,
    defs: &defenv::DefEnv,
) -> Vec<IRStoreDecl> {
    let quantifier_exprs: Vec<&IRExpr> = theorem
        .shows
        .iter()
        .chain(theorem.invariants.iter())
        .collect();
    let scope = compute_theorem_scope(ir, theorem, &quantifier_exprs, defs);
    let mut ranges: Vec<_> = scope.store_ranges.into_iter().collect();
    ranges.sort_by(|(left_name, left), (right_name, right)| {
        left.entity_type
            .cmp(&right.entity_type)
            .then(left.start_slot.cmp(&right.start_slot))
            .then(left_name.cmp(right_name))
    });
    ranges
        .into_iter()
        .map(|(name, range)| IRStoreDecl {
            name,
            entity_type: range.entity_type,
            lo: i64::try_from(range.min_active).unwrap_or(i64::MAX),
            hi: i64::try_from(range.slot_count).unwrap_or(i64::MAX),
        })
        .collect()
}

fn theorem_with_scope_invariants(
    ir: &IRProgram,
    defs: &defenv::DefEnv,
    theorem: &IRTheorem,
    relevant_entities: &[IREntity],
) -> Option<IRTheorem> {
    let target_system_names: HashSet<String> = theorem.systems.iter().cloned().collect();
    let target_systems: Vec<IRSystem> = ir
        .systems
        .iter()
        .filter(|s| target_system_names.contains(&s.name))
        .cloned()
        .collect();
    let extra_invariants = collect_in_scope_invariants(defs, relevant_entities, &target_systems);
    if extra_invariants.is_empty() {
        return None;
    }

    let mut merged = theorem.invariants.clone();
    for inv in extra_invariants {
        let stripped = match inv {
            IRExpr::Always { body, .. } => *body,
            other => other,
        };
        merged.push(stripped);
    }
    Some(IRTheorem {
        name: theorem.name.clone(),
        systems: theorem.systems.clone(),
        stores: theorem.stores.clone(),
        assumption_set: theorem.assumption_set.clone(),
        invariants: merged,
        shows: theorem.shows.clone(),
        by_file: theorem.by_file.clone(),
        by_lemmas: theorem.by_lemmas.clone(),
        span: theorem.span,
        file: theorem.file.clone(),
    })
}

fn theorem_show_exprs(theorem: &IRTheorem) -> Vec<&IRExpr> {
    theorem
        .shows
        .iter()
        .map(|show| match show {
            IRExpr::Always { body, .. } => body.as_ref(),
            other => other,
        })
        .collect()
}

fn validate_theorem_temporal_forms(
    theorem: &IRTheorem,
    show_exprs: &[&IRExpr],
    defs: &defenv::DefEnv,
) -> Option<VerificationResult> {
    for (i, show_expr) in show_exprs.iter().enumerate() {
        let compiled = CompiledTemporalFormula::from_expr(show_expr, defs);
        if compiled.contains_past_time() {
            return Some(VerificationResult::Unprovable {
                assumptions: Vec::new(),
                name: theorem.name.clone(),
                hint: format!(
                    "{}\n\t{}",
                    crate::messages::THEOREM_PAST_TIME_UNSUPPORTED,
                    crate::messages::HINT_THEOREM_PAST_TIME_UNSUPPORTED
                ),
                span: expr_span(theorem.shows.get(i).unwrap_or(show_expr)),
                file: None,
            });
        }
    }
    for inv_expr in &theorem.invariants {
        let compiled = CompiledTemporalFormula::from_expr(inv_expr, defs);
        if compiled.contains_past_time() {
            return Some(VerificationResult::Unprovable {
                assumptions: Vec::new(),
                name: theorem.name.clone(),
                hint: format!(
                    "{}: merged invariant contains a past-time operator\n\t{}",
                    crate::messages::THEOREM_PAST_TIME_UNSUPPORTED,
                    crate::messages::HINT_THEOREM_PAST_TIME_UNSUPPORTED
                ),
                span: expr_span(inv_expr),
                file: None,
            });
        }
    }
    None
}

fn handle_theorem_liveness(
    ir: &IRProgram,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    theorem: &IRTheorem,
    show_exprs: &[&IRExpr],
) -> Option<VerificationResult> {
    let has_liveness_shows = show_exprs
        .iter()
        .any(|e| CompiledTemporalFormula::from_expr(e, defs).contains_liveness());
    if !has_liveness_shows {
        return None;
    }

    let mut virtual_asserts = theorem.shows.clone();
    for inv in &theorem.invariants {
        virtual_asserts.push(IRExpr::Always {
            body: Box::new(inv.clone()),
            span: None,
        });
    }
    let virtual_verify = IRVerify {
        name: theorem.name.clone(),
        depth: None,
        systems: theorem
            .systems
            .iter()
            .map(|s| crate::ir::types::IRVerifySystem {
                instance: None,
                name: s.clone(),
                lo: 0,
                hi: 10,
            })
            .collect(),
        stores: theorem_store_decls(ir, theorem, defs),
        assumption_set: theorem.assumption_set.clone(),
        activations: vec![],
        initial_constraints: vec![],
        asserts: virtual_asserts,
        span: theorem.span,
        file: theorem.file.clone(),
        returns: Vec::new(),
    };
    if virtual_verify
        .asserts
        .iter()
        .any(|expr| defs.needs_strict_evaluation(expr))
        || super::call_domains::needs_prefix_check(ir)
    {
        if let Err(hint) =
            super::record_verify_assert_precondition_obligations(ir, vctx, defs, &virtual_verify)
        {
            return Some(super::verify_unprovable(
                &virtual_verify,
                hint,
                theorem.span,
            ));
        }
        if let Some(system) =
            super::transition::TransitionSystemSpec::for_verify(ir, vctx, &virtual_verify, defs)
        {
            match super::call_domains::check_system(&system, &VerifyConfig::default()) {
                Ok(super::call_domains::Scope::Unbounded) => {}
                Ok(super::call_domains::Scope::Bounded) => {
                    return Some(super::verify_unprovable(
                        &virtual_verify,
                        "operation domains established only within the bounded scope".to_owned(),
                        theorem.span,
                    ))
                }
                Err(hint) => {
                    return Some(super::verify_unprovable(
                        &virtual_verify,
                        hint,
                        theorem.span,
                    ))
                }
            }
        } else {
            return Some(super::verify_unprovable(
                &virtual_verify,
                "could not establish map lookup domains in the theorem scope".to_owned(),
                theorem.span,
            ));
        }
    }
    let config = VerifyConfig::default();
    try_liveness_reduction(ir, vctx, defs, &virtual_verify, &config).or_else(|| {
        Some(VerificationResult::Unprovable {
            assumptions: Vec::new(),
            name: theorem.name.clone(),
            hint: crate::messages::LIVENESS_REDUCTION_FAILED.to_owned(),
            span: None,
            file: None,
        })
    })
}

fn validate_theorem_supported_forms(
    theorem: &IRTheorem,
    show_exprs: &[&IRExpr],
    defs: &defenv::DefEnv,
    relevant_entities: &[IREntity],
    relevant_systems: &[IRSystem],
) -> Option<VerificationResult> {
    for (i, show_expr) in show_exprs.iter().enumerate() {
        let expanded = expand_through_defs(show_expr, defs);
        if let Some(kind) = find_unsupported_scene_expr(&strip_assert_assume(&expanded)) {
            return Some(VerificationResult::Unprovable {
                assumptions: Vec::new(),
                name: theorem.name.clone(),
                hint: format!("unsupported expression kind in theorem show: {kind}"),
                span: expr_span(theorem.shows.get(i).unwrap_or(show_expr)),
                file: None,
            });
        }
    }
    for inv_expr in &theorem.invariants {
        let expanded = expand_through_defs(inv_expr, defs);
        if let Some(kind) = find_unsupported_scene_expr(&strip_assert_assume(&expanded)) {
            return Some(VerificationResult::Unprovable {
                assumptions: Vec::new(),
                name: theorem.name.clone(),
                hint: format!("unsupported expression kind in theorem invariant: {kind}"),
                span: expr_span(inv_expr),
                file: None,
            });
        }
    }
    validate_theorem_transition_forms(theorem, defs, relevant_entities, relevant_systems)
}

fn validate_theorem_transition_forms(
    theorem: &IRTheorem,
    defs: &defenv::DefEnv,
    relevant_entities: &[IREntity],
    relevant_systems: &[IRSystem],
) -> Option<VerificationResult> {
    for entity in relevant_entities {
        for trans in &entity.transitions {
            if let Some(kind) = find_unsupported_transition_expr(&trans.guard, defs) {
                return Some(VerificationResult::Unprovable {
                    assumptions: Vec::new(),
                    name: theorem.name.clone(),
                    hint: format!(
                        "unsupported expression in {}.{} guard: {kind}",
                        entity.name, trans.name
                    ),
                    span: None,
                    file: None,
                });
            }
            for upd in &trans.updates {
                if let Some(kind) = find_unsupported_transition_expr(&upd.value, defs) {
                    return Some(VerificationResult::Unprovable {
                        assumptions: Vec::new(),
                        name: theorem.name.clone(),
                        hint: format!(
                            "unsupported expression in {}.{} update of {}: {kind}",
                            entity.name, trans.name, upd.field
                        ),
                        span: None,
                        file: None,
                    });
                }
            }
        }
    }
    for sys in relevant_systems {
        for event in &sys.actions {
            if let Some(kind) = find_unsupported_transition_expr(&event.guard, defs) {
                return Some(VerificationResult::Unprovable {
                    assumptions: Vec::new(),
                    name: theorem.name.clone(),
                    hint: format!(
                        "unsupported expression in {}.{} event guard: {kind}",
                        sys.name, event.name
                    ),
                    span: None,
                    file: None,
                });
            }
            if let Some(kind) = find_unsupported_in_actions_with_defs(&event.body, defs) {
                return Some(VerificationResult::Unprovable {
                    assumptions: Vec::new(),
                    name: theorem.name.clone(),
                    hint: format!(
                        "unsupported expression in {}.{} event body: {kind}",
                        sys.name, event.name
                    ),
                    span: None,
                    file: None,
                });
            }
        }
    }
    None
}

fn encode_theorem_lemma_assumptions(
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    theorem: &IRTheorem,
) -> Result<Vec<Bool>, BoxedVerificationResult> {
    let mut lemma_bools = Vec::new();
    for lemma_name in &theorem.by_lemmas {
        let bare = lemma_name.rsplit("::").next().unwrap_or(lemma_name);
        let body = defs
            .expand_var(lemma_name)
            .or_else(|| defs.expand_var(bare));
        match body {
            Some(body) => match encode_pure_property_expr(vctx, defs, &body) {
                Ok(b) => lemma_bools.push(b),
                Err(e) => {
                    return Err(Box::new(VerificationResult::Unprovable {
                        assumptions: Vec::new(),
                        name: theorem.name.clone(),
                        hint: format!("failed to encode lemma `{lemma_name}`: {e}"),
                        span: theorem.span,
                        file: theorem.file.clone(),
                    }));
                }
            },
            None => {
                return Err(Box::new(VerificationResult::Unprovable {
                    assumptions: Vec::new(),
                    name: theorem.name.clone(),
                    hint: format!(
                        "lemma `{lemma_name}` referenced by `by` was not proved \
                         or not found — cannot inject its conclusion as an assumption"
                    ),
                    span: theorem.span,
                    file: theorem.file.clone(),
                }));
            }
        }
    }
    Ok(lemma_bools)
}

fn run_theorem_induction(ctx: TheoremInductionCtx<'_>) -> Option<VerificationResult> {
    if let Some(result) = assert_non_vacuous_no_stutter(&ctx) {
        return Some(result);
    }
    if !ctx.theorem.invariants.is_empty() {
        if let Some(result) = prove_invariant_base(&ctx) {
            return Some(result);
        }
        if let Some(result) = prove_invariant_step(&ctx) {
            return Some(result);
        }
    }
    prove_theorem_base(&ctx).or_else(|| prove_theorem_step(&ctx))
}

fn prove_invariant_base(ctx: &TheoremInductionCtx<'_>) -> Option<VerificationResult> {
    let pool = match create_slot_pool_with_systems(
        ctx.relevant_entities,
        ctx.scope,
        0,
        ctx.relevant_systems,
    ) {
        Ok(value) => value,
        Err(reason) => return Some(super::encoding_failure_result(&ctx.theorem.name, reason)),
    };
    let solver = match induction_solver(ctx) {
        Ok(solver) => solver,
        Err(result) => return Some(*result),
    };
    if let Some(result) = assert_theorem_initial_state(ctx, &pool, &solver) {
        return Some(result);
    }
    if let Err(reason) = assert_domain_and_lemmas(ctx, &pool, &solver) {
        return Some(super::encoding_failure_result(&ctx.theorem.name, reason));
    }
    if let Some(result) =
        assert_negated_properties(ctx, &pool, &solver, &ctx.theorem.invariants, 0, "invariant")
    {
        return Some(result);
    }
    match solver.check() {
        SatResult::Unsat => None,
        SatResult::Sat => Some(VerificationResult::Unprovable {
            assumptions: Vec::new(),
            name: ctx.theorem.name.clone(),
            hint: "invariant does not hold at initial state — \
                   check that invariants are valid for the empty/initial configuration"
                .to_owned(),
            span: None,
            file: None,
        }),
        SatResult::Error(error) => Some(super::backend_failure_result(&ctx.theorem.name, &error)),
        SatResult::Unknown(_) => Some(VerificationResult::Unprovable {
            assumptions: Vec::new(),
            name: ctx.theorem.name.clone(),
            hint: crate::messages::THEOREM_INV_BASE_UNKNOWN.to_owned(),
            span: None,
            file: None,
        }),
    }
}

fn prove_invariant_step(ctx: &TheoremInductionCtx<'_>) -> Option<VerificationResult> {
    let pool = match create_slot_pool_with_systems(
        ctx.relevant_entities,
        ctx.scope,
        1,
        ctx.relevant_systems,
    ) {
        Ok(value) => value,
        Err(reason) => return Some(super::encoding_failure_result(&ctx.theorem.name, reason)),
    }
    .with_scheduled_systems(&ctx.theorem.systems);
    let solver = match induction_solver(ctx) {
        Ok(solver) => solver,
        Err(result) => return Some(*result),
    };
    if let Err(reason) = assert_domain_and_lemmas(ctx, &pool, &solver) {
        return Some(super::encoding_failure_result(&ctx.theorem.name, reason));
    }
    if let Some(result) =
        assert_properties(ctx, &pool, &solver, &ctx.theorem.invariants, 0, "invariant")
    {
        return Some(result);
    }
    let cases = match transition_cases(ctx, &pool) {
        Ok(cases) => cases,
        Err(result) => return Some(*result),
    };
    if let Some(result) =
        assert_negated_properties(ctx, &pool, &solver, &ctx.theorem.invariants, 1, "invariant")
    {
        return Some(result);
    }
    match check_preservation_cases(
        &solver,
        &cases,
        ctx.config.induction_timeout_ms,
        ctx.deadline,
    ) {
        SatResult::Unsat => None,
        SatResult::Sat => Some(VerificationResult::Unprovable {
            assumptions: Vec::new(),
            name: ctx.theorem.name.clone(),
            hint: "invariant is not preserved by transitions — \
                   the invariant itself is not inductive"
                .to_owned(),
            span: None,
            file: None,
        }),
        SatResult::Error(error) => Some(super::backend_failure_result(&ctx.theorem.name, &error)),
        SatResult::Unknown(_) => Some(VerificationResult::Unprovable {
            assumptions: Vec::new(),
            name: ctx.theorem.name.clone(),
            hint: crate::messages::THEOREM_INV_STEP_UNKNOWN.to_owned(),
            span: None,
            file: None,
        }),
    }
}

// I ∧ (T₁ ∨ … ∨ Tₙ) ∧ ¬I' is unsatisfiable iff each I ∧ Tᵢ ∧ ¬I' is.
// Keep the original single query budget across all cases.
fn check_preservation_cases(
    solver: &AbideSolver,
    cases: &[Bool],
    timeout_ms: u64,
    deadline: Option<Instant>,
) -> SatResult {
    let Some(budget) = clamp_timeout_to_deadline(timeout_ms, deadline) else {
        return SatResult::Unknown("invariant step timed out".to_owned());
    };
    if cases.len() <= 1 {
        // Retain the one-shot query, including the empty disjunction.
        if budget > 0 {
            solver.set_timeout(budget);
        }
        solver.assert(smt::bool_or(&cases.iter().collect::<Vec<_>>()));
        return solver.check();
    }
    let start = Instant::now();
    for case in cases {
        solver.push();
        solver.assert(case);
        if budget > 0 {
            let remaining = budget.saturating_sub(elapsed_ms(&start));
            if remaining == 0 {
                solver.pop();
                return SatResult::Unknown("invariant step timed out".to_owned());
            }
            solver.set_timeout(remaining);
        }
        let result = solver.check();
        solver.pop();
        if let Err(error) = solver.status() {
            return SatResult::Error(error);
        }
        if !matches!(result, SatResult::Unsat) {
            return result;
        }
    }
    SatResult::Unsat
}

fn prove_theorem_base(ctx: &TheoremInductionCtx<'_>) -> Option<VerificationResult> {
    let pool = match create_slot_pool_with_systems(
        ctx.relevant_entities,
        ctx.scope,
        0,
        ctx.relevant_systems,
    ) {
        Ok(value) => value,
        Err(reason) => return Some(super::encoding_failure_result(&ctx.theorem.name, reason)),
    };
    let solver = match induction_solver(ctx) {
        Ok(solver) => solver,
        Err(result) => return Some(*result),
    };
    if let Some(result) = assert_theorem_initial_state(ctx, &pool, &solver) {
        return Some(result);
    }
    if let Err(reason) = assert_domain_and_lemmas(ctx, &pool, &solver) {
        return Some(super::encoding_failure_result(&ctx.theorem.name, reason));
    }
    if let Some(result) = assert_negated_properties(
        ctx,
        &pool,
        &solver,
        ctx.show_exprs.iter().copied(),
        0,
        "show expression",
    ) {
        return Some(result);
    }
    match solver.check() {
        SatResult::Unsat => None,
        SatResult::Sat => Some(VerificationResult::Unprovable {
            assumptions: Vec::new(),
            name: ctx.theorem.name.clone(),
            hint: crate::messages::THEOREM_BASE_FAILED.to_owned(),
            span: None,
            file: None,
        }),
        SatResult::Error(error) => Some(super::backend_failure_result(&ctx.theorem.name, &error)),
        SatResult::Unknown(_) => Some(VerificationResult::Unprovable {
            assumptions: Vec::new(),
            name: ctx.theorem.name.clone(),
            hint: crate::messages::THEOREM_BASE_UNKNOWN.to_owned(),
            span: None,
            file: None,
        }),
    }
}

fn prove_theorem_step(ctx: &TheoremInductionCtx<'_>) -> Option<VerificationResult> {
    let pool = match create_slot_pool_with_systems(
        ctx.relevant_entities,
        ctx.scope,
        1,
        ctx.relevant_systems,
    ) {
        Ok(value) => value,
        Err(reason) => return Some(super::encoding_failure_result(&ctx.theorem.name, reason)),
    }
    .with_scheduled_systems(&ctx.theorem.systems);
    let solver = match induction_solver(ctx) {
        Ok(solver) => solver,
        Err(result) => return Some(*result),
    };
    if let Err(reason) = assert_domain_and_lemmas(ctx, &pool, &solver) {
        return Some(super::encoding_failure_result(&ctx.theorem.name, reason));
    }
    if let Some(result) =
        assert_properties(ctx, &pool, &solver, &ctx.theorem.invariants, 0, "invariant")
    {
        return Some(result);
    }
    if let Some(result) = assert_properties(
        ctx,
        &pool,
        &solver,
        ctx.show_exprs.iter().copied(),
        0,
        "show expression",
    ) {
        return Some(result);
    }
    if let Some(result) = assert_transition_step(ctx, &pool, &solver) {
        return Some(result);
    }
    if let Some(result) = assert_negated_properties(
        ctx,
        &pool,
        &solver,
        ctx.show_exprs.iter().copied(),
        1,
        "show expression",
    ) {
        return Some(result);
    }
    match solver.check() {
        SatResult::Unsat => None,
        SatResult::Sat => Some(VerificationResult::Unprovable {
            assumptions: Vec::new(),
            name: ctx.theorem.name.clone(),
            hint:
                "inductive step found a counterexample to induction; reachability is not confirmed"
                    .to_owned(),
            span: ctx.theorem.span,
            file: ctx.theorem.file.clone(),
        }),
        SatResult::Error(error) => Some(super::backend_failure_result(&ctx.theorem.name, &error)),
        SatResult::Unknown(_) => Some(VerificationResult::Unprovable {
            assumptions: Vec::new(),
            name: ctx.theorem.name.clone(),
            hint: crate::messages::THEOREM_STEP_UNKNOWN.to_owned(),
            span: None,
            file: None,
        }),
    }
}

fn find_theorem_bounded_counterexample(
    ir: &IRProgram,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    theorem: &IRTheorem,
    config: &VerifyConfig,
    deadline: Option<Instant>,
    scope: &HashMap<String, usize>,
) -> Option<VerificationResult> {
    let depth = scope.values().copied().max().unwrap_or(2).max(2);
    let verify_block = IRVerify {
        name: theorem.name.clone(),
        depth: Some(depth),
        systems: theorem
            .systems
            .iter()
            .map(|name| IRVerifySystem {
                instance: None,
                name: name.clone(),
                lo: 0,
                hi: i64::try_from(depth).unwrap_or(i64::MAX),
            })
            .collect(),
        stores: theorem_store_decls(ir, theorem, defs),
        assumption_set: theorem.assumption_set.clone(),
        activations: vec![],
        initial_constraints: vec![],
        asserts: theorem_show_exprs(theorem).into_iter().cloned().collect(),
        span: theorem.span,
        file: theorem.file.clone(),
        returns: Vec::new(),
    };
    let bounded_config = VerifyConfig {
        bounded_only: true,
        no_ic3: true,
        bmc_timeout_ms: config.bmc_timeout_ms,
        overall_timeout_ms: config.overall_timeout_ms,
        witness_semantics: config.witness_semantics,
        ..VerifyConfig::default()
    };
    let result = super::explicit::try_check_verify_block_explicit(
        ir,
        vctx,
        defs,
        &verify_block,
        &bounded_config,
        deadline,
    );
    match result {
        Some(VerificationResult::Counterexample { .. }) => result,
        Some(
            VerificationResult::Deadlock { .. } | VerificationResult::LivenessViolation { .. },
        ) => None,
        _ => None,
    }
}

fn assert_theorem_initial_state(
    ctx: &TheoremInductionCtx<'_>,
    pool: &SlotPool,
    solver: &AbideSolver,
) -> Option<VerificationResult> {
    for constraint in
        initial_state_constraints_with_store_ranges(pool, &HashSet::new(), ctx.store_ranges)
    {
        solver.assert(&constraint);
    }
    let active_slots = initial_active_slots_with_store_ranges(&HashSet::new(), ctx.store_ranges);
    let field_constraints = match try_initial_field_constraints(
        pool,
        ctx.vctx,
        ctx.relevant_entities,
        ctx.relevant_systems,
        &active_slots,
    ) {
        Ok(constraints) => constraints,
        Err(msg) => {
            return Some(VerificationResult::Unprovable {
                assumptions: Vec::new(),
                name: ctx.theorem.name.clone(),
                hint: format!("initial field encoding error: {msg}"),
                span: ctx.theorem.span,
                file: ctx.theorem.file.clone(),
            });
        }
    };
    for constraint in field_constraints {
        solver.assert(&constraint);
    }
    for constraint in store_active_cardinality_constraints(pool, ctx.store_ranges) {
        solver.assert(&constraint);
    }
    None
}

fn induction_solver(ctx: &TheoremInductionCtx<'_>) -> Result<AbideSolver, BoxedVerificationResult> {
    let Some(timeout_ms) = clamp_timeout_to_deadline(ctx.config.induction_timeout_ms, ctx.deadline)
    else {
        return Err(Box::new(VerificationResult::Unprovable {
            assumptions: Vec::new(),
            name: ctx.theorem.name.clone(),
            hint: verification_timeout_hint(ctx.config),
            span: ctx.theorem.span,
            file: ctx.theorem.file.clone(),
        }));
    };
    let solver = AbideSolver::new();
    if timeout_ms > 0 {
        solver.set_timeout(timeout_ms);
    }
    Ok(solver)
}

fn assert_domain_and_lemmas(
    ctx: &TheoremInductionCtx<'_>,
    pool: &SlotPool,
    solver: &AbideSolver,
) -> Result<(), String> {
    for c in domain_constraints(pool, ctx.vctx, ctx.relevant_entities)? {
        solver.assert(&c);
    }
    for lb in ctx.lemma_bools {
        solver.assert(lb);
    }
    solver.status().map_err(String::from)
}

fn assert_properties<'a>(
    ctx: &TheoremInductionCtx<'_>,
    pool: &SlotPool,
    solver: &AbideSolver,
    exprs: impl IntoIterator<Item = &'a IRExpr>,
    step: usize,
    label: &str,
) -> Option<VerificationResult> {
    for expr in exprs {
        let prop = match encode_property_at_step(
            pool,
            ctx.vctx,
            ctx.defs,
            expr,
            step,
            ctx.store_ranges,
            ctx.relevant_systems,
        ) {
            Ok(prop) => prop,
            Err(msg) => {
                return Some(VerificationResult::Unprovable {
                    assumptions: Vec::new(),
                    name: ctx.theorem.name.clone(),
                    hint: format!("encoding error in {label}: {msg}"),
                    span: if label == "invariant" {
                        expr_span(expr)
                    } else {
                        None
                    },
                    file: None,
                });
            }
        };
        solver.assert(&prop);
    }
    None
}

fn assert_negated_properties<'a>(
    ctx: &TheoremInductionCtx<'_>,
    pool: &SlotPool,
    solver: &AbideSolver,
    exprs: impl IntoIterator<Item = &'a IRExpr>,
    step: usize,
    label: &str,
) -> Option<VerificationResult> {
    let mut negated = Vec::new();
    for expr in exprs {
        let prop = match encode_property_at_step(
            pool,
            ctx.vctx,
            ctx.defs,
            expr,
            step,
            ctx.store_ranges,
            ctx.relevant_systems,
        ) {
            Ok(prop) => prop,
            Err(msg) => {
                return Some(VerificationResult::Unprovable {
                    assumptions: Vec::new(),
                    name: ctx.theorem.name.clone(),
                    hint: format!("encoding error in {label}: {msg}"),
                    span: if label == "invariant" {
                        expr_span(expr)
                    } else {
                        None
                    },
                    file: None,
                });
            }
        };
        negated.push(smt::bool_not(&prop));
    }
    let neg_refs: Vec<&Bool> = negated.iter().collect();
    if !neg_refs.is_empty() {
        solver.assert(smt::bool_or(&neg_refs));
    }
    None
}

fn transition_cases(
    ctx: &TheoremInductionCtx<'_>,
    pool: &SlotPool,
) -> Result<Vec<Bool>, BoxedVerificationResult> {
    try_transition_cases(
        pool,
        ctx.vctx,
        ctx.relevant_entities,
        ctx.relevant_systems,
        0,
        &ctx.theorem.assumption_set,
    )
    .map_err(|msg| {
        Box::new(VerificationResult::Unprovable {
            assumptions: Vec::new(),
            name: ctx.theorem.name.clone(),
            hint: format!("transition encoding error: {msg}"),
            span: None,
            file: None,
        })
    })
}

fn assert_transition_step(
    ctx: &TheoremInductionCtx<'_>,
    pool: &SlotPool,
    solver: &AbideSolver,
) -> Option<VerificationResult> {
    let cases = match transition_cases(ctx, pool) {
        Ok(cases) => cases,
        Err(result) => return Some(*result),
    };
    solver.assert(smt::bool_or(&cases.iter().collect::<Vec<_>>()));
    None
}

fn assert_non_vacuous_no_stutter(ctx: &TheoremInductionCtx<'_>) -> Option<VerificationResult> {
    if ctx.theorem.assumption_set.stutter {
        return None;
    }
    let deadlock_probe = IRVerify {
        name: ctx.theorem.name.clone(),
        depth: Some(1),
        systems: ctx
            .theorem
            .systems
            .iter()
            .map(|name| IRVerifySystem {
                instance: None,
                name: name.clone(),
                lo: 0,
                hi: 1,
            })
            .collect(),
        stores: theorem_store_decls(ctx.ir, ctx.theorem, ctx.defs),
        assumption_set: ctx.theorem.assumption_set.clone(),
        activations: vec![],
        initial_constraints: vec![],
        asserts: vec![],
        span: ctx.theorem.span,
        file: ctx.theorem.file.clone(),
        returns: Vec::new(),
    };
    if matches!(
        super::check_for_deadlock(
            // The deadlock probe only reads the IR graph and synthesized
            // verification site; it does not dispatch verify blocks.
            ctx.ir,
            ctx.vctx,
            &deadlock_probe,
            ctx.config,
            ctx.deadline,
            WitnessSemantics::Operational,
        ),
        Some(VerificationResult::Deadlock { .. })
    ) {
        return Some(VerificationResult::Unprovable {
            assumptions: Vec::new(),
            name: ctx.theorem.name.clone(),
            hint: crate::messages::THEOREM_VACUOUS_UNDER_NO_STUTTER.to_owned(),
            span: None,
            file: None,
        });
    }
    let pool = match create_slot_pool_with_systems(
        ctx.relevant_entities,
        ctx.scope,
        1,
        ctx.relevant_systems,
    ) {
        Ok(value) => value,
        Err(reason) => return Some(super::encoding_failure_result(&ctx.theorem.name, reason)),
    }
    .with_scheduled_systems(&ctx.theorem.systems);
    let solver = match induction_solver(ctx) {
        Ok(solver) => solver,
        Err(result) => return Some(*result),
    };
    if let Some(result) = assert_theorem_initial_state(ctx, &pool, &solver) {
        return Some(result);
    }
    for c in match domain_constraints(&pool, ctx.vctx, ctx.relevant_entities) {
        Ok(value) => value,
        Err(reason) => return Some(super::encoding_failure_result(&ctx.theorem.name, reason)),
    } {
        solver.assert(&c);
    }
    if let Some(result) = assert_transition_step(ctx, &pool, &solver) {
        return Some(result);
    }
    if matches!(solver.check(), SatResult::Unsat) {
        return Some(VerificationResult::Unprovable {
            assumptions: Vec::new(),
            name: ctx.theorem.name.clone(),
            hint: crate::messages::THEOREM_VACUOUS_UNDER_NO_STUTTER.to_owned(),
            span: None,
            file: None,
        });
    }
    None
}

/// Try to prove a theorem's show expressions using IC3/PDR.
///
/// IC3 discovers strengthening invariants automatically, so user-provided
/// invariants are not needed. This is tried before staged induction (since
/// IC3 is strictly more powerful for properties that need invariant discovery).
fn try_ic3_on_theorem(
    ir: &IRProgram,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    theorem: &IRTheorem,
    config: &VerifyConfig,
    deadline: Option<Instant>,
) -> Option<VerificationResult> {
    // The CHC initial relation starts with no active entities. Use staged
    // induction when that would omit a required initial population.
    if theorem.stores.iter().any(|store| store.lo > 0) {
        return None;
    }
    let start = Instant::now();

    let safety = super::transition::TransitionSafetySpec::for_theorem(ir, vctx, theorem, defs)?;
    let system = safety.system();

    // trace-validity guard for the IC3 path.
    // When the theorem opts out of stutter and the transition relation
    // is unsatisfiable from the initial state (no events enabled, no
    // stutter to fall back on), IC3's CHC encoding has the same
    // vacuity hole as 1-induction: `forall states. trans → P'` is
    // trivially valid when `trans` is `false`, so IC3 reports PROVED
    // from a contradictory transition relation. Bail to UNPROVABLE
    // here (mirroring the induction-side fix in `check_theorem_block`).
    if !theorem.assumption_set.stutter {
        let pool = match create_slot_pool_with_systems(
            system.relevant_entities(),
            system.slots_per_entity(),
            1,
            system.relevant_systems(),
        ) {
            Ok(value) => value,
            Err(reason) => return Some(super::encoding_failure_result(&theorem.name, reason)),
        }
        .with_scheduled_systems(system.selected_system_names());
        let probe_solver = AbideSolver::new();
        if let Some(timeout_ms) = clamp_timeout_to_deadline(config.ic3_timeout_ms, deadline) {
            if timeout_ms > 0 {
                probe_solver.set_timeout(timeout_ms);
            }
        } else {
            return Some(VerificationResult::Unprovable {
                assumptions: Vec::new(),
                name: theorem.name.clone(),
                hint: verification_timeout_hint(config),
                span: theorem.span,
                file: theorem.file.clone(),
            });
        }
        for c in initial_state_constraints_with_store_ranges(
            &pool,
            &HashSet::new(),
            system.store_ranges(),
        ) {
            probe_solver.assert(&c);
        }
        let active_slots =
            initial_active_slots_with_store_ranges(&HashSet::new(), system.store_ranges());
        let field_constraints = match try_initial_field_constraints(
            &pool,
            vctx,
            system.relevant_entities(),
            system.relevant_systems(),
            &active_slots,
        ) {
            Ok(constraints) => constraints,
            Err(msg) => {
                return Some(VerificationResult::Unprovable {
                    assumptions: Vec::new(),
                    name: theorem.name.clone(),
                    hint: format!("initial field encoding error: {msg}"),
                    span: theorem.span,
                    file: theorem.file.clone(),
                });
            }
        };
        for c in field_constraints {
            probe_solver.assert(&c);
        }
        for c in store_active_cardinality_constraints(&pool, system.store_ranges()) {
            probe_solver.assert(&c);
        }
        for c in match domain_constraints(&pool, vctx, system.relevant_entities()) {
            Ok(value) => value,
            Err(reason) => return Some(super::encoding_failure_result(&theorem.name, reason)),
        } {
            probe_solver.assert(&c);
        }
        let trans = match try_transition_constraints(
            &pool,
            vctx,
            system.relevant_entities(),
            system.relevant_systems(),
            0,
            &theorem.assumption_set,
        ) {
            Ok(trans) => trans,
            Err(msg) => {
                return Some(VerificationResult::Unprovable {
                    assumptions: Vec::new(),
                    name: theorem.name.clone(),
                    hint: format!("transition encoding error: {msg}"),
                    span: None,
                    file: None,
                });
            }
        };
        probe_solver.assert(&trans);

        if matches!(probe_solver.check(), SatResult::Unsat) {
            return Some(VerificationResult::Unprovable {
                assumptions: Vec::new(),
                name: theorem.name.clone(),
                hint: crate::messages::THEOREM_VACUOUS_UNDER_NO_STUTTER.to_owned(),
                span: None,
                file: None,
            });
        }
    }

    // Try IC3 on each show expression
    for (property_index, _) in safety.step_properties().iter().enumerate() {
        let timeout_ms = match clamp_timeout_to_deadline(config.ic3_timeout_ms, deadline) {
            Some(timeout_ms) => timeout_ms,
            None => {
                return Some(VerificationResult::Unprovable {
                    assumptions: Vec::new(),
                    name: theorem.name.clone(),
                    hint: verification_timeout_hint(config),
                    span: theorem.span,
                    file: theorem.file.clone(),
                })
            }
        };
        let result = super::transition::solve_transition_obligation(
            safety.obligation(property_index, timeout_ms),
        );
        match result {
            super::transition::TransitionResult::Proved => {}
            super::transition::TransitionResult::Violated(trace) if !trace.is_empty() => {
                return Some(VerificationResult::Unprovable {
                    assumptions: Vec::new(),
                    name: theorem.name.clone(),
                    hint: "IC3 produced a theorem counterexample candidate, but reachability is not replay-confirmed"
                        .to_owned(),
                    span: theorem.span,
                    file: theorem.file.clone(),
                });
            }
            super::transition::TransitionResult::Violated(_)
            | super::transition::TransitionResult::Unknown(_) => return None,
        }
    }

    let elapsed = elapsed_ms(&start);
    // IC3 path does not inject by_lemmas into the CHC encoding,
    // so do not claim them as assumptions in the result.
    Some(
        VerificationResult::Proved {
            name: theorem.name.clone(),
            method: "IC3/PDR".to_owned(),
            time_ms: elapsed,
            assumptions: super::build_assumptions_for_system_scope(
                ir,
                &theorem.systems,
                &theorem.assumption_set,
                &[],
            ),
            span: None,
            file: None,
        }
        .with_finite_entity_scope(system.slots_per_entity()),
    )
}

/// Verify a lemma block.
///
/// Lemmas are system-independent properties: each body expression must be a
/// tautology (universally true). We encode the conjunction of all body
/// expressions via the pure expression encoder, negate it, and check UNSAT.
pub(super) fn check_lemma_block(
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    lemma: &crate::ir::types::IRLemma,
    config: &VerifyConfig,
) -> VerificationResult {
    let start = Instant::now();

    if lemma.body.is_empty() {
        let elapsed = elapsed_ms(&start);
        return VerificationResult::Proved {
            name: lemma.name.clone(),
            method: "lemma (empty body)".to_owned(),
            time_ms: elapsed,
            assumptions: super::build_assumptions(&lemma.assumption_set, &[]),
            span: lemma.span,
            file: lemma.file.clone(),
        };
    }

    // detect temporal operators in the
    // lemma body BEFORE theorem/property encoding. The
    // property encoder rejects temporal operators here because lemmas
    // are state-independent tautologies, so surface a
    // lemma-specific diagnostic that points the user at `verify`
    // (BMC) or `theorem` (induction/IC3) instead.
    //
    // Past-time operators get the same treatment via this single
    // check — they have the same fundamental limitation in lemmas
    // (no trace state in the encoder), so a single message covers
    // both cases without conflating them with the theorem-path
    // past-time message (which is about induction unsoundness, not
    // pure-expression encoding).
    // Claims that call a proved recursive function cannot be expanded by
    // definition. They are proved through the function-contract route below.
    let calls_recursive = lemma.body.iter().any(|body_expr| {
        let called = defenv::free_vars(&expand_through_defs(body_expr, defs));
        defs.recursive_functions
            .borrow()
            .keys()
            .any(|name| called.contains(name))
    });

    for body_expr in &lemma.body {
        let expanded = expand_through_defs(body_expr, defs);
        if contains_temporal(&expanded) {
            return VerificationResult::Unprovable {
                assumptions: Vec::new(),
                name: lemma.name.clone(),
                hint: format!(
                    "{}\n\t{}",
                    crate::messages::LEMMA_TEMPORAL_UNSUPPORTED,
                    crate::messages::HINT_LEMMA_TEMPORAL_UNSUPPORTED
                ),
                span: lemma.span,
                file: lemma.file.clone(),
            };
        }
        if calls_recursive {
            continue;
        }
        if let Some(kind) = find_unsupported_scene_expr(&strip_assert_assume(&expanded)) {
            return VerificationResult::Unprovable {
                assumptions: Vec::new(),
                name: lemma.name.clone(),
                hint: format!("unsupported expression kind in lemma body: {kind}"),
                span: expr_span(body_expr).or(lemma.span),
                file: lemma.file.clone(),
            };
        }
    }

    if calls_recursive {
        let claims = lemma
            .body
            .iter()
            .map(|body_expr| strip_assert_assume(&expand_through_defs(body_expr, defs)))
            .collect();
        let outcome = super::fn_verify::verify_claims_as_contract(
            &lemma.name,
            claims,
            lemma.span,
            lemma.file.clone(),
            vctx,
            defs,
            config,
        );
        let elapsed = elapsed_ms(&start);
        return match outcome {
            Ok(()) => VerificationResult::Proved {
                name: lemma.name.clone(),
                method: "lemma (recursive function contracts)".to_owned(),
                time_ms: elapsed,
                assumptions: super::build_assumptions(&lemma.assumption_set, &[]),
                span: lemma.span,
                file: lemma.file.clone(),
            },
            Err(super::fn_verify::FnContractError::Counterexample(_)) => {
                let (evidence, evidence_extraction_error) = match super::countermodel_evidence(
                    Countermodel::new()
                        .backend(match super::solver::active_solver_family() {
                            super::solver::SolverFamily::Z3 => "z3",
                            super::solver::SolverFamily::Cvc5 => "cvc5",
                        })
                        .summary("satisfying model for negated lemma body"),
                ) {
                    Ok(evidence) => (Some(evidence), None),
                    Err(err) => (None, Some(err)),
                };
                VerificationResult::Counterexample {
                    name: lemma.name.clone(),
                    evidence,
                    replay: None,
                    evidence_extraction_error,
                    assumptions: super::build_assumptions(&lemma.assumption_set, &[]),
                    span: lemma.span,
                    file: lemma.file.clone(),
                }
            }
            Err(error) => {
                let (hint, obligation_span) = error.into_message_and_span();
                VerificationResult::Unprovable {
                    assumptions: Vec::new(),
                    name: lemma.name.clone(),
                    hint,
                    span: obligation_span.or(lemma.span),
                    file: lemma.file.clone(),
                }
            }
        };
    }

    // Encode each body expression and conjoin
    let mut conjuncts = Vec::new();
    for body_expr in &lemma.body {
        let expanded = expand_through_defs(body_expr, defs);
        match encode_pure_property_expr(vctx, defs, &expanded) {
            Ok(b) => conjuncts.push(b),
            Err(e) => {
                return VerificationResult::Unprovable {
                    assumptions: Vec::new(),
                    name: lemma.name.clone(),
                    hint: format!("lemma body encoding error: {e}"),
                    span: lemma.span,
                    file: lemma.file.clone(),
                };
            }
        }
    }

    let refs: Vec<&Bool> = conjuncts.iter().collect();
    let lemma_body = smt::bool_and(&refs);

    // Negate and check: if UNSAT, the lemma is a tautology
    let solver = AbideSolver::new();
    if let Some(timeout_ms) = clamp_timeout_to_deadline(config.induction_timeout_ms, None) {
        if timeout_ms > 0 {
            solver.set_timeout(timeout_ms);
        }
    }
    assert_lambda_axioms_on(&solver);
    solver.assert(smt::bool_not(&lemma_body));

    let elapsed = elapsed_ms(&start);
    match solver.check() {
        SatResult::Unsat => VerificationResult::Proved {
            name: lemma.name.clone(),
            method: "lemma".to_owned(),
            time_ms: elapsed,
            assumptions: super::build_assumptions(&lemma.assumption_set, &[]),
            span: lemma.span,
            file: lemma.file.clone(),
        },
        SatResult::Sat => {
            let (evidence, evidence_extraction_error) = match super::countermodel_evidence(
                Countermodel::new()
                    .backend("z3")
                    .summary("satisfying model for negated lemma body"),
            ) {
                Ok(evidence) => (Some(evidence), None),
                Err(err) => (None, Some(err)),
            };
            VerificationResult::Counterexample {
                name: lemma.name.clone(),
                evidence,
                replay: None,
                evidence_extraction_error,
                assumptions: super::build_assumptions(&lemma.assumption_set, &[]),
                span: lemma.span,
                file: lemma.file.clone(),
            }
        }
        SatResult::Error(error) => super::backend_failure_result(&lemma.name, &error),
        SatResult::Unknown(_) => VerificationResult::Unprovable {
            assumptions: Vec::new(),
            name: lemma.name.clone(),
            hint: "Z3 returned unknown for lemma".to_owned(),
            span: lemma.span,
            file: lemma.file.clone(),
        },
    }
}

#[cfg(test)]
mod tests {
    use crate::ir::types::{
        IRAggKind, IRAssumptionSet, IRAxiom, IREntity, IRExpr, IRLemma, IRMatchArm, IRPattern,
        IRProgram, IRScene, IRSystem, IRTheorem, IRType, IRVerify, LetBinding, LitVal,
    };

    use super::{
        check_lemma_block, check_theorem_block, encode_pure_property_expr, needs_property_encoder,
    };
    use crate::verify::context::VerifyContext;
    use crate::verify::defenv::DefEnv;
    use crate::verify::unsupported_corpus;
    use crate::verify::{VerificationResult, VerifyConfig};

    fn bool_lit(value: bool) -> IRExpr {
        IRExpr::Lit {
            ty: IRType::Bool,
            value: LitVal::Bool { value },
            span: None,
        }
    }

    fn int_lit(value: i64) -> IRExpr {
        IRExpr::Lit {
            ty: IRType::Int,
            value: LitVal::Int { value },
            span: None,
        }
    }

    fn var(name: &str, ty: IRType) -> IRExpr {
        IRExpr::Var {
            name: name.to_owned(),
            ty,
            span: None,
        }
    }

    fn empty_ir() -> IRProgram {
        IRProgram {
            interfaces: vec![],
            types: vec![],
            constants: vec![],
            functions: vec![],
            entities: vec![],
            systems: vec![],
            verifies: Vec::<IRVerify>::new(),
            theorems: Vec::<IRTheorem>::new(),
            axioms: Vec::<IRAxiom>::new(),
            lemmas: Vec::<IRLemma>::new(),
            scenes: Vec::<IRScene>::new(),
        }
    }

    fn ir_with_system_entity() -> IRProgram {
        IRProgram {
            interfaces: vec![],
            entities: vec![IREntity {
                name: "Task".to_owned(),
                fields: vec![],
                transitions: vec![],
                derived_fields: vec![],
                invariants: vec![],
                fsm_decls: vec![],
            }],
            systems: vec![IRSystem {
                name: "Workflow".to_owned(),
                store_params: vec![],
                fields: vec![],
                entities: vec!["Task".to_owned()],
                commands: vec![],
                actions: vec![],
                fsm_decls: vec![],
                derived_fields: vec![],
                invariants: vec![],
                queries: vec![],
                preds: vec![],
                let_bindings: vec![],
                procs: vec![],
            }],
            ..empty_ir()
        }
    }

    fn lemma(name: &str, body: Vec<IRExpr>) -> IRLemma {
        IRLemma {
            name: name.to_owned(),
            assumption_set: IRAssumptionSet::default_for_theorem_or_lemma(),
            body,
            span: None,
            file: None,
        }
    }

    fn theorem(name: &str, shows: Vec<IRExpr>, by_file: Option<&str>) -> IRTheorem {
        IRTheorem {
            stores: vec![],
            name: name.to_owned(),
            systems: vec![],
            assumption_set: IRAssumptionSet::default_for_theorem_or_lemma(),
            invariants: vec![],
            shows,
            by_file: by_file.map(str::to_owned),
            by_lemmas: vec![],
            span: None,
            file: None,
        }
    }

    fn scoped_theorem(name: &str, shows: Vec<IRExpr>) -> IRTheorem {
        IRTheorem {
            systems: vec!["Workflow".to_owned()],
            ..theorem(name, shows, None)
        }
    }

    fn assert_needs(expr: IRExpr) {
        assert!(needs_property_encoder(&expr), "expected property encoder");
    }

    fn assert_pure(expr: IRExpr) {
        assert!(
            !needs_property_encoder(&expr),
            "expected pure expression encoder"
        );
    }

    #[test]
    fn needs_property_encoder_distinguishes_direct_property_only_forms() {
        assert_pure(bool_lit(true));
        assert_pure(var("x", IRType::Bool));
        assert_pure(IRExpr::Sorry { span: None });
        assert_pure(IRExpr::Todo { span: None });
        assert_pure(IRExpr::Prime {
            expr: Box::new(var("x", IRType::Bool)),
            span: None,
        });

        assert_needs(IRExpr::Choose {
            var: "x".to_owned(),
            domain: IRType::Int,
            predicate: Some(Box::new(bool_lit(true))),
            ty: IRType::Int,
            span: None,
        });
        assert_needs(IRExpr::Forall {
            var: "entity".to_owned(),
            domain: IRType::Entity {
                name: "Thing".to_owned(),
            },
            body: Box::new(bool_lit(true)),
            span: None,
        });
        assert_needs(IRExpr::Assert {
            local_domain: None,
            expr: Box::new(bool_lit(true)),
            span: None,
        });
        assert_needs(IRExpr::Assume {
            expr: Box::new(bool_lit(true)),
            span: None,
        });
    }

    #[test]
    fn needs_property_encoder_walks_recursive_expression_shapes() {
        let choose = IRExpr::Choose {
            var: "x".to_owned(),
            domain: IRType::Int,
            predicate: None,
            ty: IRType::Int,
            span: None,
        };

        assert_needs(IRExpr::Lam {
            param: "x".to_owned(),
            param_type: IRType::Int,
            body: Box::new(choose.clone()),
            span: None,
        });
        assert_needs(IRExpr::Always {
            body: Box::new(choose.clone()),
            span: None,
        });
        assert_needs(IRExpr::Eventually {
            body: Box::new(choose.clone()),
            span: None,
        });
        assert_needs(IRExpr::Historically {
            body: Box::new(choose.clone()),
            span: None,
        });
        assert_needs(IRExpr::Once {
            body: Box::new(choose.clone()),
            span: None,
        });
        assert_needs(IRExpr::Previously {
            body: Box::new(choose.clone()),
            span: None,
        });
        assert_needs(IRExpr::Card {
            expr: Box::new(choose.clone()),
            span: None,
        });
        assert_needs(IRExpr::UnOp {
            op: "!".to_owned(),
            operand: Box::new(choose.clone()),
            ty: IRType::Bool,
            span: None,
        });
        assert_needs(IRExpr::Let {
            bindings: vec![LetBinding {
                name: "w".to_owned(),
                ty: IRType::Int,
                expr: choose.clone(),
            }],
            body: Box::new(bool_lit(true)),
            span: None,
        });
        assert_needs(IRExpr::VarDecl {
            name: "w".to_owned(),
            ty: IRType::Int,
            init: Box::new(int_lit(0)),
            rest: Box::new(choose.clone()),
            span: None,
        });
        assert_needs(IRExpr::IfElse {
            cond: Box::new(bool_lit(true)),
            then_body: Box::new(bool_lit(true)),
            else_body: Some(Box::new(choose.clone())),
            span: None,
        });
        assert_needs(IRExpr::BinOp {
            op: "&&".to_owned(),
            left: Box::new(bool_lit(true)),
            right: Box::new(choose.clone()),
            ty: IRType::Bool,
            span: None,
        });
        assert_needs(IRExpr::Until {
            left: Box::new(bool_lit(true)),
            right: Box::new(choose.clone()),
            span: None,
        });
        assert_needs(IRExpr::Since {
            left: Box::new(bool_lit(true)),
            right: Box::new(choose.clone()),
            span: None,
        });
        assert_needs(IRExpr::App {
            func: Box::new(var("f", IRType::Bool)),
            arg: Some(Box::new(choose.clone())),
            ty: IRType::Bool,
            span: None,
        });
    }

    #[test]
    fn needs_property_encoder_walks_collection_match_and_imperative_shapes() {
        let choose = IRExpr::Choose {
            var: "x".to_owned(),
            domain: IRType::Int,
            predicate: None,
            ty: IRType::Int,
            span: None,
        };

        assert_needs(IRExpr::Forall {
            var: "x".to_owned(),
            domain: IRType::Int,
            body: Box::new(choose.clone()),
            span: None,
        });
        assert_needs(IRExpr::Exists {
            var: "x".to_owned(),
            domain: IRType::Int,
            body: Box::new(choose.clone()),
            span: None,
        });
        assert_needs(IRExpr::One {
            var: "x".to_owned(),
            domain: IRType::Int,
            body: Box::new(choose.clone()),
            span: None,
        });
        assert_needs(IRExpr::Lone {
            var: "x".to_owned(),
            domain: IRType::Int,
            body: Box::new(choose.clone()),
            span: None,
        });
        assert_needs(IRExpr::Aggregate {
            kind: IRAggKind::Sum,
            var: "x".to_owned(),
            domain: IRType::Int,
            body: Box::new(int_lit(1)),
            in_filter: Some(Box::new(choose.clone())),
            span: None,
        });
        assert_needs(IRExpr::Field {
            expr: Box::new(choose.clone()),
            field: "status".to_owned(),
            ty: IRType::Bool,
            span: None,
        });
        assert_needs(IRExpr::SetLit {
            elements: vec![choose.clone()],
            ty: IRType::Set {
                element: Box::new(IRType::Int),
            },
            span: None,
        });
        assert_needs(IRExpr::SeqLit {
            elements: vec![choose.clone()],
            ty: IRType::Seq {
                element: Box::new(IRType::Int),
            },
            span: None,
        });
        assert_needs(IRExpr::MapLit {
            entries: vec![(int_lit(0), choose.clone())],
            ty: IRType::Map {
                key: Box::new(IRType::Int),
                value: Box::new(IRType::Int),
            },
            span: None,
        });
        assert_needs(IRExpr::MapUpdate {
            map: Box::new(var(
                "m",
                IRType::Map {
                    key: Box::new(IRType::Int),
                    value: Box::new(IRType::Int),
                },
            )),
            key: Box::new(int_lit(0)),
            value: Box::new(choose.clone()),
            ty: IRType::Map {
                key: Box::new(IRType::Int),
                value: Box::new(IRType::Int),
            },
            span: None,
        });
        assert_needs(IRExpr::Index {
            map: Box::new(var(
                "m",
                IRType::Map {
                    key: Box::new(IRType::Int),
                    value: Box::new(IRType::Int),
                },
            )),
            key: Box::new(choose.clone()),
            ty: IRType::Int,
            span: None,
        });
        assert_needs(IRExpr::Match {
            scrutinee: Box::new(var("flag", IRType::Bool)),
            arms: vec![IRMatchArm {
                pattern: IRPattern::PWild,
                guard: Some(choose.clone()),
                body: bool_lit(true),
            }],
            span: None,
        });
        assert_needs(IRExpr::Block {
            exprs: vec![bool_lit(true), choose.clone()],
            span: None,
        });
        assert_needs(IRExpr::While {
            cond: Box::new(bool_lit(true)),
            invariants: vec![choose.clone()],
            decreases: None,
            body: Box::new(bool_lit(true)),
            span: None,
        });
    }

    #[test]
    fn needs_property_encoder_walks_constructor_saw_and_comprehension_shapes() {
        let choose = IRExpr::Choose {
            var: "x".to_owned(),
            domain: IRType::Int,
            predicate: None,
            ty: IRType::Int,
            span: None,
        };

        assert_needs(IRExpr::Ctor {
            enum_name: "Result".to_owned(),
            ctor: "Ok".to_owned(),
            args: vec![("value".to_owned(), choose.clone())],
            span: None,
        });
        assert_needs(IRExpr::Saw {
            instance: None,
            system_name: "Orders".to_owned(),
            event_name: "submit".to_owned(),
            args: vec![None, Some(Box::new(choose.clone()))],
            span: None,
        });
        assert_needs(IRExpr::SetComp {
            var: "x".to_owned(),
            domain: IRType::Int,
            source: None,
            filter: Box::new(bool_lit(true)),
            projection: Some(Box::new(choose)),
            ty: IRType::Set {
                element: Box::new(IRType::Int),
            },
            span: None,
        });
    }

    #[test]
    fn encode_pure_property_expr_uses_pure_and_property_encoder_paths() {
        let ir = empty_ir();
        let vctx = VerifyContext::from_ir(&ir);
        let defs = DefEnv::from_ir(&ir);

        let pure = encode_pure_property_expr(&vctx, &defs, &bool_lit(true))
            .expect("pure bool should encode");
        assert_eq!(pure.as_bool(), Some(true));

        encode_pure_property_expr(
            &vctx,
            &defs,
            &IRExpr::Forall {
                var: "x".to_owned(),
                domain: IRType::Bool,
                body: Box::new(var("x", IRType::Bool)),
                span: None,
            },
        )
        .expect("finite property quantifier should encode");
    }

    #[test]
    fn check_lemma_block_covers_empty_true_false_and_encoding_error_results() {
        let ir = empty_ir();
        let vctx = VerifyContext::from_ir(&ir);
        let defs = DefEnv::from_ir(&ir);
        let config = VerifyConfig::default();

        let empty = check_lemma_block(&vctx, &defs, &lemma("empty", vec![]), &config);
        assert!(
            matches!(empty, VerificationResult::Proved { method, .. } if method == "lemma (empty body)")
        );

        let tautology =
            check_lemma_block(&vctx, &defs, &lemma("truth", vec![bool_lit(true)]), &config);
        assert!(
            matches!(tautology, VerificationResult::Proved { method, .. } if method == "lemma")
        );

        let counterexample = check_lemma_block(
            &vctx,
            &defs,
            &lemma("falsehood", vec![bool_lit(false)]),
            &config,
        );
        assert!(matches!(
            counterexample,
            VerificationResult::Counterexample { name, .. } if name == "falsehood"
        ));

        let encoding_error = check_lemma_block(
            &vctx,
            &defs,
            &lemma("unbound", vec![var("missing", IRType::Bool)]),
            &config,
        );
        assert!(matches!(
            encoding_error,
            VerificationResult::Unprovable { name, .. } if name == "unbound"
        ));
    }

    #[test]
    fn check_lemma_block_rejects_temporal_body_with_specific_hint() {
        let ir = empty_ir();
        let vctx = VerifyContext::from_ir(&ir);
        let defs = DefEnv::from_ir(&ir);
        let config = VerifyConfig::default();

        let result = check_lemma_block(
            &vctx,
            &defs,
            &lemma(
                "temporal",
                vec![IRExpr::Always {
                    body: Box::new(bool_lit(true)),
                    span: None,
                }],
            ),
            &config,
        );
        assert!(matches!(
            result,
            VerificationResult::Unprovable { hint, .. }
                if hint.contains(crate::messages::LEMMA_TEMPORAL_UNSUPPORTED)
        ));
    }

    #[test]
    fn theorem_and_lemma_reject_shared_unsupported_ir_corpus() {
        let ir = ir_with_system_entity();
        let vctx = VerifyContext::from_ir(&ir);
        let defs = DefEnv::from_ir(&ir);
        let config = VerifyConfig::default();

        for case in unsupported_corpus::property_position_unsupported_cases() {
            let lemma_result = check_lemma_block(
                &vctx,
                &defs,
                &lemma(case.name, vec![case.expr.clone()]),
                &config,
            );
            assert!(
                matches!(lemma_result, VerificationResult::Unprovable { .. }),
                "unsupported lemma corpus case `{}` must be unprovable, got: {lemma_result:?}",
                case.name
            );

            let theorem_result = check_theorem_block(
                &ir,
                &vctx,
                &defs,
                &scoped_theorem(case.name, vec![case.expr]),
                &config,
                None,
            );
            assert!(
                matches!(theorem_result, VerificationResult::Unprovable { .. }),
                "unsupported theorem corpus case `{}` must be unprovable, got: {theorem_result:?}",
                case.name
            );
        }
    }

    #[test]
    fn check_theorem_block_covers_by_file_admission_and_empty_scope_failure() {
        let ir = empty_ir();
        let vctx = VerifyContext::from_ir(&ir);
        let defs = DefEnv::from_ir(&ir);
        let config = VerifyConfig::default();

        let admitted = check_theorem_block(
            &ir,
            &vctx,
            &defs,
            &theorem(
                "external",
                vec![bool_lit(true)],
                Some("proofs/external.agda"),
            ),
            &config,
            None,
        );
        assert!(matches!(
            admitted,
            VerificationResult::Admitted { name, reason, evidence: Some(_), .. }
                if name == "external" && reason.contains("external proof artifact reference")
        ));

        let empty_scope = check_theorem_block(
            &ir,
            &vctx,
            &defs,
            &theorem("empty_scope", vec![bool_lit(true)], None),
            &config,
            None,
        );
        assert!(matches!(
            empty_scope,
            VerificationResult::Unprovable { name, hint, .. }
                if name == "empty_scope" && hint == crate::messages::VERIFY_EMPTY_SCOPE
        ));
    }

    #[test]
    fn check_theorem_block_covers_nonempty_scope_diagnostics_before_solver_paths() {
        let ir = ir_with_system_entity();
        let vctx = VerifyContext::from_ir(&ir);
        let defs = DefEnv::from_ir(&ir);
        let config = VerifyConfig::default();

        let past_time = check_theorem_block(
            &ir,
            &vctx,
            &defs,
            &scoped_theorem(
                "past_time",
                vec![IRExpr::Previously {
                    body: Box::new(bool_lit(true)),
                    span: None,
                }],
            ),
            &config,
            None,
        );
        assert!(matches!(
            past_time,
            VerificationResult::Unprovable { hint, .. }
                if hint.contains(crate::messages::THEOREM_PAST_TIME_UNSUPPORTED)
        ));

        let unsupported = check_theorem_block(
            &ir,
            &vctx,
            &defs,
            &scoped_theorem(
                "unsupported",
                vec![IRExpr::Block {
                    exprs: vec![bool_lit(true)],
                    span: None,
                }],
            ),
            &config,
            None,
        );
        assert!(matches!(
            unsupported,
            VerificationResult::Unprovable { hint, .. }
                if hint.contains("unsupported expression kind in theorem show: Block")
        ));

        let bounded_only_config = VerifyConfig {
            bounded_only: true,
            ..VerifyConfig::default()
        };
        let bounded_only = check_theorem_block(
            &ir,
            &vctx,
            &defs,
            &scoped_theorem("bounded_only", vec![bool_lit(true)]),
            &bounded_only_config,
            None,
        );
        assert!(matches!(
            bounded_only,
            VerificationResult::Unprovable { hint, .. } if hint.contains("--bounded-only")
        ));
    }
}

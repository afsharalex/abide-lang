//! Property encoding for BMC verification.
//!
//! This module handles the encoding of Abide property expressions (assertions,
//! invariants, quantified properties) into Z3 formulas for bounded model checking.
//!
//! Key components:
//! - `PropertyCtx`: context tracking quantifier-bound variables and system fields
//! - `encode_verify_properties`: top-level property encoding for verify blocks
//! - `encode_prop_expr` / `encode_prop_value`: recursive property expression encoding
//! - Aggregator encoding: `sum`, `product`, `min`, `max`, `count` over entity pools,
//!   fieldless enums, and Bool domains
//! - Thread-local state for precondition obligation tracking and path guards

use std::cell::RefCell;
use std::collections::HashMap;
use std::sync::atomic::{AtomicU64, Ordering};

use super::smt::{AbideSolver, Bool, Dynamic, Int, SatResult};

use crate::ir::types::{IRBinOp, IRExpr, IRSystem, IRType};

use super::collections;
use super::context::VerifyContext;
use super::defenv;
use super::encode::{
    bind_pattern_vars, build_domain_predicate, build_z3_quantifier, ctor_name_matches, encode_ite,
    encode_pattern_cond, make_z3_bound_var_ctx, unqualify_ctor_name, PureEncodingScope,
};
use super::harness::SlotPool;
use super::scope::VerifyStoreRange;
use super::smt::{self, SmtValue};
use super::walkers::dynamic_to_smt_value;

// ── Thread-local precondition obligation tracking ───────────────────

// Thread-local accumulator for call-site precondition obligations found
// during system-verification property encoding (encode_prop_expr /
// encode_prop_value). Each obligation is a Z3 Bool that represents
// `path_condition → precondition`. After encoding, these are checked
// as a conjunction: if any obligation is falsifiable, the property
// has a call-site precondition violation.
thread_local! {
    static PROP_PRECOND_OBLIGATIONS: RefCell<Vec<(Bool, String)>> =
        const { RefCell::new(Vec::new()) };
}

static PROP_CHOOSE_COUNTER: AtomicU64 = AtomicU64::new(0);

pub(super) fn clear_native_thread_state() {
    let _ = PROP_PRECOND_OBLIGATIONS.try_with(|items| items.borrow_mut().clear());
    let _ = PROP_PATH_GUARD.try_with(|items| items.borrow_mut().clear());
    let _ = PROP_DIV_OBLIGATIONS.try_with(|items| items.borrow_mut().clear());
    let _ = HARNESS_DIV_GUARD.try_with(|items| items.borrow_mut().clear());
}

/// Record a precondition obligation during property encoding.
/// `obligation` is `path_guard → precondition` (already guarded).
pub(super) fn record_prop_precondition_obligation(obligation: Bool, fn_name: String) {
    PROP_PRECOND_OBLIGATIONS.with(|v| {
        v.borrow_mut().push((obligation, fn_name));
    });
}

/// Take (and clear) all recorded precondition obligations.
pub(super) fn take_prop_precondition_obligations() -> Vec<(Bool, String)> {
    PROP_PRECOND_OBLIGATIONS.with(|v| std::mem::take(&mut *v.borrow_mut()))
}

/// Clear all recorded precondition obligations (call before encoding).
pub(super) fn clear_prop_precondition_obligations() {
    PROP_PRECOND_OBLIGATIONS.with(|v| v.borrow_mut().clear());
}

// Thread-local path guard stack. When encoding inside `A implies B`,
// the path guard for B is `A` (the call is only reachable when A is true).
// Nested implications accumulate: `A implies (B implies f(x))` has
// path guard `A ∧ B` for the `f(x)` call.
thread_local! {
    static PROP_PATH_GUARD: RefCell<Vec<Bool>> = const { RefCell::new(Vec::new()) };
}

fn push_path_guard(guard: Bool) {
    PROP_PATH_GUARD.with(|v| v.borrow_mut().push(guard));
}

fn pop_path_guard() {
    PROP_PATH_GUARD.with(|v| v.borrow_mut().pop());
}

pub(super) fn expr_type(expr: &IRExpr) -> Option<&IRType> {
    match expr {
        IRExpr::Lit { ty, .. }
        | IRExpr::Var { ty, .. }
        | IRExpr::BinOp { ty, .. }
        | IRExpr::UnOp { ty, .. }
        | IRExpr::App { ty, .. }
        | IRExpr::Field { ty, .. }
        | IRExpr::Choose { ty, .. }
        | IRExpr::MapUpdate { ty, .. }
        | IRExpr::Index { ty, .. }
        | IRExpr::SetLit { ty, .. }
        | IRExpr::SeqLit { ty, .. }
        | IRExpr::Tuple { ty, .. }
        | IRExpr::MapLit { ty, .. }
        | IRExpr::SetComp { ty, .. } => Some(ty),
        IRExpr::Prime { expr, .. } => expr_type(expr),
        IRExpr::Let { body, .. } => expr_type(body),
        IRExpr::Ctor { .. } => None,
        _ => None,
    }
}

fn finite_domain_values(vctx: &VerifyContext, domain: &IRType) -> Option<Vec<SmtValue>> {
    match domain {
        IRType::Bool => Some(vec![smt::bool_val(false), smt::bool_val(true)]),
        IRType::Enum { name, variants } if !smt::enum_has_payload(domain) => {
            vctx.variants.constructor_values(name, variants).ok()
        }
        _ => None,
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum PropertyQuantifierKind {
    Forall,
    Exists,
    One,
    Lone,
}

#[derive(Debug, Clone, Copy)]
struct PropertyQuantifierParts<'a> {
    kind: PropertyQuantifierKind,
    var: &'a str,
    domain: &'a IRType,
    body: &'a IRExpr,
}

fn property_quantifier_parts(expr: &IRExpr) -> Option<PropertyQuantifierParts<'_>> {
    match expr {
        IRExpr::Forall {
            var, domain, body, ..
        } => Some(PropertyQuantifierParts {
            kind: PropertyQuantifierKind::Forall,
            var,
            domain,
            body,
        }),
        IRExpr::Exists {
            var, domain, body, ..
        } => Some(PropertyQuantifierParts {
            kind: PropertyQuantifierKind::Exists,
            var,
            domain,
            body,
        }),
        IRExpr::One {
            var, domain, body, ..
        } => Some(PropertyQuantifierParts {
            kind: PropertyQuantifierKind::One,
            var,
            domain,
            body,
        }),
        IRExpr::Lone {
            var, domain, body, ..
        } => Some(PropertyQuantifierParts {
            kind: PropertyQuantifierKind::Lone,
            var,
            domain,
            body,
        }),
        _ => None,
    }
}

fn finite_domain_values_with_payloads(
    vctx: &VerifyContext,
    domain: &IRType,
) -> Option<Vec<SmtValue>> {
    finite_domain_values(vctx, domain).or_else(|| finite_payload_enum_values(vctx, domain))
}

fn ir_type_to_prop_sort(vctx: &VerifyContext, ty: &IRType) -> Result<smt::Sort, String> {
    Ok({
        match ty {
            IRType::Enum { name, .. } => vctx
                .adt_sorts
                .get(name)
                .map(|sort| Ok(sort.sort()))
                .unwrap_or_else(|| smt::ir_type_to_sort(ty))?,
            IRType::Refinement { base, .. } => ir_type_to_prop_sort(vctx, base)?,
            _ => smt::ir_type_to_sort(ty)?,
        }
    })
}

fn finite_payload_enum_values(vctx: &VerifyContext, domain: &IRType) -> Option<Vec<SmtValue>> {
    let IRType::Enum { name, variants } = domain else {
        return None;
    };
    if !smt::enum_has_payload(domain) {
        return None;
    }
    let dt = vctx.adt_sorts.get(name)?;
    let mut values = Vec::new();
    for variant in variants {
        let constructor = dt
            .variants
            .iter()
            .find(|candidate| smt::func_decl_name(&candidate.constructor) == variant.name)?;
        let field_values = enumerate_finite_smt_field_values(vctx, &variant.fields)?;
        for fields in field_values {
            let args: Vec<Dynamic> = fields.iter().map(SmtValue::to_dynamic).collect();
            let arg_refs: Vec<&Dynamic> = args.iter().collect();
            values.push(dynamic_to_smt_value(smt::func_decl_apply(
                &constructor.constructor,
                &arg_refs,
            )));
        }
    }
    Some(values)
}

fn enumerate_finite_smt_field_values(
    vctx: &VerifyContext,
    fields: &[crate::ir::types::IRVariantField],
) -> Option<Vec<Vec<SmtValue>>> {
    let mut out = vec![Vec::new()];
    for field in fields {
        let values = finite_domain_values_with_payloads(vctx, &field.ty)?;
        let mut next = Vec::new();
        for prefix in &out {
            for value in &values {
                let mut extended = prefix.clone();
                extended.push(value.clone());
                next.push(extended);
            }
        }
        out = next;
    }
    Some(out)
}

pub(super) fn clear_path_guard_stack() {
    PROP_PATH_GUARD.with(|v| v.borrow_mut().clear());
}

/// Get the current path guard (conjunction of all guards on the stack).
/// Returns `true` if the stack is empty (unconditional context).
pub(super) fn current_path_guard() -> Bool {
    PROP_PATH_GUARD.with(|v| {
        let guards = v.borrow();
        if guards.is_empty() {
            smt::bool_const(true)
        } else {
            let refs: Vec<&Bool> = guards.iter().collect();
            smt::bool_and(&refs)
        }
    })
}

// Well-definedness obligations for division/modulo. Each records the
// divisor term that must be non-zero, guarded by the path condition under which
// the division is actually evaluated. Unlike the precondition obligations
// above, these are discharged *reachability-aware* against the transition
// system (see `check_div_by_zero_reachable`), so an invariant-protected divisor
// is not falsely flagged.
thread_local! {
    static PROP_DIV_OBLIGATIONS: RefCell<Vec<(Bool, SmtValue)>> =
        const { RefCell::new(Vec::new()) };
}

/// Return whether this operator/divisor pair has an undefined zero-divisor case.
///
/// `int` and mathematical `real` `/` and `%` reject zero divisors. IEEE-754
/// `float` `/` is defined by infinities/NaN, but Abide's Euclidean `float` `%`
/// has the same nonzero-divisor requirement as the rest of `%`.
pub(in crate::verify) fn div_mod_requires_nonzero(op: &str, divisor: &SmtValue) -> bool {
    matches!(
        (op, divisor),
        ("OpDiv" | "OpMod", SmtValue::Int(_) | SmtValue::Real(_)) | ("OpMod", SmtValue::Float(_))
    )
}

/// Build the SMT condition that a divisor is zero.
pub(in crate::verify) fn divisor_zero_condition(divisor: &SmtValue) -> Option<Bool> {
    match divisor {
        SmtValue::Int(d) => Some(smt::int_eq(d, &smt::int_lit(0))),
        SmtValue::Real(d) => {
            let SmtValue::Real(zero) = smt::real_val(0, 1) else {
                return None;
            };
            Some(smt::real_eq(d, &zero))
        }
        SmtValue::Float(d) => {
            let SmtValue::Float(zero) = smt::float_lit(0.0) else {
                return None;
            };
            Some(smt::float_eq(d, &zero))
        }
        _ => None,
    }
}

/// Record a div/mod well-definedness obligation: under `guard`, the `divisor`
/// must be non-zero.
pub(super) fn record_prop_div_obligation(guard: Bool, divisor: SmtValue) {
    PROP_DIV_OBLIGATIONS.with(|v| v.borrow_mut().push((guard, divisor)));
}

/// Take (and clear) all recorded div/mod obligations.
pub(super) fn take_prop_div_obligations() -> Vec<(Bool, SmtValue)> {
    PROP_DIV_OBLIGATIONS.with(|v| std::mem::take(&mut *v.borrow_mut()))
}

/// Clear all recorded div/mod obligations (call before encoding).
pub(super) fn clear_prop_div_obligations() {
    PROP_DIV_OBLIGATIONS.with(|v| v.borrow_mut().clear());
}

// Path-guard stack for the harness (transition) encoder, mirroring
// `PROP_PATH_GUARD` for the property encoder. The harness pushes a
// command/action guard around its update-value encoding so a div/mod in a
// transition update (`x' = a / b`) records the right reachability guard
// (e.g. the command's `requires`), and is not falsely flagged when the command
// cannot fire with a zero divisor.
thread_local! {
    static HARNESS_DIV_GUARD: RefCell<Vec<Bool>> = const { RefCell::new(Vec::new()) };
}

pub(in crate::verify) fn push_harness_div_guard(guard: Bool) {
    HARNESS_DIV_GUARD.with(|v| v.borrow_mut().push(guard));
}

pub(in crate::verify) fn pop_harness_div_guard() {
    HARNESS_DIV_GUARD.with(|v| {
        v.borrow_mut().pop();
    });
}

/// The conjunction of the harness path-guard stack (or `true` when empty).
pub(in crate::verify) fn current_harness_div_guard() -> Bool {
    HARNESS_DIV_GUARD.with(|v| {
        let guards = v.borrow();
        if guards.is_empty() {
            smt::bool_const(true)
        } else {
            let refs: Vec<&Bool> = guards.iter().collect();
            smt::bool_and(&refs)
        }
    })
}

/// Record an integer div/mod obligation from the harness (transition) encoder,
/// guarded by the current harness path guard.
pub(in crate::verify) fn record_harness_div_obligation(divisor: SmtValue) {
    record_prop_div_obligation(current_harness_div_guard(), divisor);
}

/// Whether any div/mod obligation is currently recorded (peek, does not clear).
/// Used to gate the (more expensive) reachability discharge on actual div/mod
/// presence after a cheap single-step property encoding.
pub(super) fn prop_div_obligations_present() -> bool {
    PROP_DIV_OBLIGATIONS.with(|v| !v.borrow().is_empty())
}

/// Check accumulated precondition obligations. Returns the first
/// violation found (a function name whose precondition is falsifiable).
pub(super) fn check_prop_precondition_obligations() -> Option<String> {
    let obligations = take_prop_precondition_obligations();
    for (obligation, fn_name) in &obligations {
        let vc = AbideSolver::new();
        vc.assert(smt::bool_not(obligation));
        if vc.check() != SatResult::Unsat {
            if let Some(width) = crate::ir::word_constructor_width(fn_name) {
                return Some(format!("could not establish that the input to bv<{width}> fits at this property call site"));
            }
            return Some(format!(
                "precondition of '{fn_name}' may not hold at call site in property"
            ));
        }
    }
    None
}

// ── Property encoding context ────────────────────────────────────────

type CollectionReadObligations = std::rc::Rc<RefCell<Vec<super::call_domains::Obligation>>>;

/// Tracks quantifier-bound variables mapping `var_name` → (`entity_name`, `slot_index`).
///
/// When encoding nested multi-entity quantifiers like
/// `all s: Session | all u: User | u.status == @Locked and s.user_id == u.id`
/// the context accumulates bindings for each enclosing quantifier so that
/// field references from ANY bound entity can be resolved correctly.
#[derive(Clone)]
pub(super) struct PropertyCtx {
    /// Collected only when the caller has an independent solver for this trace prefix.
    collection_reads: Option<CollectionReadObligations>,
    /// Explicit scene system aliases; never inferred from an unknown receiver.
    pub(super) system_aliases: std::collections::BTreeMap<String, String>,
    /// Quantifier-bound variables: `var_name` → (`entity_name`, `slot_index`)
    pub(super) bindings: HashMap<String, (String, usize)>,
    /// Non-entity quantifier variables: `var_name` → `SmtValue`
    /// Used for enum/Int/Bool/Real domain quantifiers in verify/theorem properties.
    pub(super) locals: HashMap<String, SmtValue>,
    /// Store ranges from `compute_verify_scope`. Maps `store_name` →
    /// `VerifyStoreRange { entity_type, start_slot, min_active, slot_count }`.
    /// Available for future store-scoped quantifier iteration: when a
    /// quantifier has an `in store_name` filter, the encoding can
    /// restrict iteration to `start_slot..start_slot+slot_count` instead
    /// of the full entity pool. Currently preserved but not yet wired
    /// into the Forall/Exists encoding arms.
    pub(super) store_ranges: HashMap<String, VerifyStoreRange>,
    /// system field name → system name for flat state field resolution.
    /// Includes both flat fields ("screen" → "MailTui") and compound struct
    /// fields ("ui.screen" → "MailTui"). Also tracks struct base names.
    pub(super) system_fields: HashMap<String, String>,
    /// struct base names → system name (e.g., "ui" → "MailTui")
    pub(super) system_struct_bases: HashMap<String, String>,
}

fn property_ctx_with_locals(ctx: &PropertyCtx, locals: HashMap<String, SmtValue>) -> PropertyCtx {
    PropertyCtx {
        bindings: ctx.bindings.clone(),
        locals,
        store_ranges: ctx.store_ranges.clone(),
        system_fields: ctx.system_fields.clone(),
        system_struct_bases: ctx.system_struct_bases.clone(),
        system_aliases: ctx.system_aliases.clone(),
        collection_reads: ctx.collection_reads.clone(),
    }
}

#[derive(Clone, Copy)]
pub(super) struct PropertyEncodingCtx<'a> {
    pool: &'a SlotPool,
    vctx: &'a VerifyContext,
    defs: &'a defenv::DefEnv,
    property: &'a PropertyCtx,
    step: usize,
}

impl<'a> PropertyEncodingCtx<'a> {
    fn with_property<'b>(&'b self, property: &'b PropertyCtx) -> PropertyEncodingCtx<'b> {
        PropertyEncodingCtx {
            pool: self.pool,
            vctx: self.vctx,
            defs: self.defs,
            property,
            step: self.step,
        }
    }
}

#[derive(Clone, Copy)]
struct ProjectionMembership<'a> {
    bindings: &'a [crate::ir::types::LetBinding],
    body: &'a IRExpr,
    key: &'a SmtValue,
}

#[derive(Clone, Copy)]
struct MatchRelation<'a> {
    match_expr: &'a IRExpr,
    other: &'a IRExpr,
    op: &'a str,
    match_on_left: bool,
}

impl PropertyCtx {
    /// Use the same store partition and declaration order as initialization.
    /// Only the identity is fixed. Field reads still use the requested step.
    pub(super) fn for_verify(
        ranges: &HashMap<String, VerifyStoreRange>,
        systems: &[IRSystem],
        activations: &[crate::ir::types::IRActivation],
    ) -> Result<Self, String> {
        let initial = super::scope::allocate_initial_activations(ranges, activations)?;
        let mut ctx = Self::new()
            .with_store_ranges(ranges.clone())
            .with_system_fields(systems);
        ctx.bindings = initial.bindings;
        Ok(ctx)
    }

    pub(super) fn new() -> Self {
        Self {
            bindings: HashMap::new(),
            locals: HashMap::new(),
            store_ranges: HashMap::new(),
            system_fields: HashMap::new(),
            system_struct_bases: HashMap::new(),
            system_aliases: Default::default(),
            collection_reads: None,
        }
    }

    /// Check every read before the caller asserts the desired result. A SAT
    /// witness for that result could otherwise select a fabricated payload.
    pub(super) fn at_reached_state(
        &self,
        solver: &AbideSolver,
        encode: impl FnOnce(&Self) -> Result<Bool, String>,
    ) -> Result<Bool, String> {
        let reads = std::rc::Rc::new(RefCell::new(Vec::new()));
        let context = Self {
            collection_reads: Some(reads.clone()),
            ..self.clone()
        };
        let result = encode(&context)?;
        super::call_domains::violation(solver, &reads.borrow())?;
        Ok(result)
    }

    /// Set store ranges on this context. Returns self for chaining.
    pub(super) fn with_store_ranges(
        mut self,
        store_ranges: HashMap<String, VerifyStoreRange>,
    ) -> Self {
        self.store_ranges = store_ranges;
        self
    }

    /// Create a new context with an additional entity binding.
    pub(super) fn with_binding(&self, var: &str, entity: &str, slot: usize) -> Self {
        let mut bindings = self.bindings.clone();
        bindings.insert(var.to_owned(), (entity.to_owned(), slot));
        Self {
            bindings,
            locals: self.locals.clone(),
            store_ranges: self.store_ranges.clone(),
            system_fields: self.system_fields.clone(),
            system_struct_bases: self.system_struct_bases.clone(),
            system_aliases: self.system_aliases.clone(),
            collection_reads: self.collection_reads.clone(),
        }
    }

    /// Create a new context with all given bindings (var → (entity, slot))
    /// merged into the existing bindings.
    pub(super) fn with_given_bindings(&self, given: &HashMap<String, (String, usize)>) -> Self {
        let mut bindings = self.bindings.clone();
        for (var, (entity, slot)) in given {
            bindings.insert(var.clone(), (entity.clone(), *slot));
        }
        Self {
            bindings,
            locals: self.locals.clone(),
            store_ranges: self.store_ranges.clone(),
            system_fields: self.system_fields.clone(),
            system_struct_bases: self.system_struct_bases.clone(),
            system_aliases: self.system_aliases.clone(),
            collection_reads: self.collection_reads.clone(),
        }
    }

    /// Create a new context with a non-entity local variable binding.
    pub(super) fn with_local(&self, var: &str, val: SmtValue) -> Self {
        let mut locals = self.locals.clone();
        locals.insert(var.to_owned(), val);
        Self {
            bindings: self.bindings.clone(),
            locals,
            store_ranges: self.store_ranges.clone(),
            system_fields: self.system_fields.clone(),
            system_struct_bases: self.system_struct_bases.clone(),
            system_aliases: self.system_aliases.clone(),
            collection_reads: self.collection_reads.clone(),
        }
    }

    /// populate system field references from in-scope systems.
    /// If the same field name appears in multiple systems, marks it as
    /// ambiguous ("") so the resolver can report an error instead of
    /// silently picking one.
    pub(super) fn with_system_fields(mut self, systems: &[IRSystem]) -> Self {
        for sys in systems {
            for field in &sys.fields {
                self.system_fields.insert(
                    abide_core::operation::qualified_system_field_name(&sys.name, &field.name),
                    sys.name.clone(),
                );
                if let Some(existing) = self.system_fields.get(&field.name) {
                    if existing != &sys.name {
                        // Ambiguous: same field name in multiple systems
                        self.system_fields.insert(field.name.clone(), String::new());
                    }
                } else {
                    self.system_fields
                        .insert(field.name.clone(), sys.name.clone());
                }
                if field.name.contains('.') {
                    if let Some(base) = field.name.split('.').next() {
                        if let Some(existing) = self.system_struct_bases.get(base) {
                            if existing != &sys.name {
                                self.system_struct_bases
                                    .insert(base.to_owned(), String::new());
                            }
                        } else {
                            self.system_struct_bases
                                .insert(base.to_owned(), sys.name.clone());
                        }
                    }
                }
            }
        }
        self
    }
}

// ── Property encoding for BMC ───────────────────────────────────────

/// Bridges the `PropertyCtx` (which uses `locals` for non-entity bindings) to
/// `build_domain_predicate` (which needs a `HashMap<String, SmtValue>` env).
/// This ensures refinement type predicates and enum range guards are applied
/// correctly in verify/theorem property expressions.
pub(super) fn prop_domain_predicate(
    domain: &crate::ir::types::IRType,
    bound_var: &SmtValue,
    ctx: &PropertyCtx,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
) -> Result<Option<Bool>, String> {
    // Build a minimal env from PropertyCtx locals for the pure expression encoder
    let env: HashMap<String, SmtValue> = ctx.locals.clone();
    build_domain_predicate(
        domain,
        bound_var,
        PureEncodingScope {
            env: &env,
            vctx,
            defs,
            precheck: None,
        },
    )
}

/// At depth d the trace has d edges and d+1 states. A single assertion
/// containing a prime is evaluated as a whole at each edge's source.
pub(super) fn property_steps(
    expr: &IRExpr,
    start: usize,
    bound: usize,
) -> impl Iterator<Item = usize> {
    let edge = expr.contains_prime();
    (start..=bound).take_while(move |step| !edge || *step < bound)
}

pub(super) fn encode_step_properties_all_steps(
    pool: &SlotPool,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    step_properties: &[IRExpr],
    bound: usize,
    ctx: &PropertyCtx,
) -> Result<Bool, String> {
    let mut all_props = Vec::new();

    for property in step_properties {
        for step in property_steps(property, 0, bound) {
            let prop = encode_prop_expr_with_ctx(pool, vctx, defs, ctx, property, step)?;
            all_props.push(prop);
        }
    }

    if all_props.is_empty() {
        return Ok(smt::bool_const(true));
    }

    let refs: Vec<&Bool> = all_props.iter().collect();
    Ok(smt::bool_and(&refs))
}

/// Encode a property expression at a specific BMC step.
///
/// Entry point that creates an empty `PropertyCtx` and delegates to
/// `encode_prop_expr`, which handles nested multi-entity quantifiers.
pub(super) fn encode_property_at_step(
    pool: &SlotPool,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    expr: &IRExpr,
    step: usize,
    store_ranges: &HashMap<String, VerifyStoreRange>,
    systems: &[IRSystem],
) -> Result<Bool, String> {
    let ctx = PropertyCtx::new()
        .with_store_ranges(store_ranges.clone())
        .with_system_fields(systems);
    encode_prop_expr_with_ctx(pool, vctx, defs, &ctx, expr, step)
}

pub(super) fn encode_prop_expr_with_ctx(
    pool: &SlotPool,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    ctx: &PropertyCtx,
    expr: &IRExpr,
    step: usize,
) -> Result<Bool, String> {
    clear_path_guard_stack();
    // Recursively unwrap transparent `assert`/`assume` property wrappers
    // before encoding so a property like `assert (assume e)` — or a nested
    // `always (assert e)` — encodes as the bare property. This uses the same
    // recursive strip as the support gate (`strip_assert_assume`), so
    // validation and encoding agree on every wrapper position. The raw
    // `encode_prop_expr` still rejects a bare Assert/Assume, which the
    // per-context support corpus relies on.
    let unwrapped = super::strip_assert_assume(expr);
    let normalized = normalize_verifier_choose_expr(&unwrapped)?;
    let body = encode_prop_expr(pool, vctx, defs, ctx, &normalized, step)?;
    clear_path_guard_stack();
    Ok(body)
}

pub(super) fn encode_prop_value_with_ctx(
    pool: &SlotPool,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    ctx: &PropertyCtx,
    expr: &IRExpr,
    step: usize,
) -> Result<(SmtValue, Vec<Bool>), String> {
    clear_path_guard_stack();
    let value = encode_prop_value(pool, vctx, defs, ctx, expr, step)?;
    clear_path_guard_stack();
    Ok((value, Vec::new()))
}

// Only expand simple sequence predicates. In particular, leave unbounded
// map keys, nested quantifiers, choices and calls on the native route.
fn short_index_predicate(body: &IRExpr, var: &str) -> bool {
    fn visit(expr: &IRExpr, var: &str, indexed: &mut bool) -> bool {
        match expr {
            IRExpr::Lit { .. } | IRExpr::Var { .. } => true,
            IRExpr::Field { expr, .. } => visit(expr, var, indexed),
            IRExpr::Index { map, key, .. }
                if matches!(expr_type(map), Some(IRType::Seq { .. }))
                    && matches!(key.as_ref(),IRExpr::Var{name,..} if name==var) =>
            {
                *indexed = true;
                visit(map, var, indexed)
            }
            IRExpr::BinOp { left, right, .. } => {
                visit(left, var, indexed) && visit(right, var, indexed)
            }
            _ => false,
        }
    }
    let mut indexed = false;
    visit(body, var, &mut indexed) && indexed
}

fn encode_prop_quantifier_expr(
    pool: &SlotPool,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    ctx: &PropertyCtx,
    expr: &IRExpr,
    step: usize,
) -> Result<Option<Bool>, String> {
    let Some(parts) = property_quantifier_parts(expr) else {
        return Ok(None);
    };

    if parts.kind == PropertyQuantifierKind::Forall
        && *parts.domain == IRType::Int
        && super::active_solver_family() == super::SolverFamily::Z3
    {
        if let Some((range, body)) = super::explicit::guarded_integer_forall(parts.var, parts.body)
        {
            // The interval is extracted from the complete implication guard.
            // Eight limits expansion cost, never the quantified domain.
            if !range.is_empty()
                && range.clone().count() <= 8
                && short_index_predicate(body, parts.var)
            {
                let mut clauses = Vec::new();
                for i in range {
                    let inner = ctx.with_local(parts.var, smt::int_val(i));
                    clauses.push(encode_prop_expr(pool, vctx, defs, &inner, body, step)?);
                }
                return Ok(Some(smt::bool_and(&clauses.iter().collect::<Vec<_>>())));
            }
        }
    }
    let encoded = match parts.domain {
        IRType::Entity { name } => {
            encode_entity_quantifier_expr(pool, vctx, defs, ctx, parts, name, step)?
        }
        domain @ IRType::Enum { .. } if !smt::enum_has_payload(domain) => {
            encode_finite_enum_quantifier_expr(pool, vctx, defs, ctx, parts, step)?
        }
        _ => encode_native_quantifier_expr(pool, vctx, defs, ctx, parts, step)?,
    };
    Ok(Some(encoded))
}

fn encode_entity_quantifier_expr(
    pool: &SlotPool,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    ctx: &PropertyCtx,
    parts: PropertyQuantifierParts<'_>,
    entity_name: &str,
    step: usize,
) -> Result<Bool, String> {
    let guard_op = match parts.kind {
        PropertyQuantifierKind::Forall => "OpImplies",
        PropertyQuantifierKind::Exists
        | PropertyQuantifierKind::One
        | PropertyQuantifierKind::Lone => "OpAnd",
    };
    let n_slots = pool.slots_for(entity_name);
    let (slots, body) =
        narrow_entity_quantifier_slots(ctx, parts.var, entity_name, parts.body, guard_op, n_slots);

    let mut predicates = Vec::new();
    for slot in slots {
        let Some(SmtValue::Bool(active)) = pool.active_at(entity_name, slot, step) else {
            continue;
        };
        let inner_ctx = ctx.with_binding(parts.var, entity_name, slot);
        // At a reached state, a finite-map lookup in the quantified body is
        // evaluated only for an active slot. Scope these collected reads to
        // this slot, including reads in nested quantifiers.
        let slot_reads = ctx
            .collection_reads
            .as_ref()
            .map(|reads| (reads, reads.borrow().len()));
        let body_bool = encode_prop_expr(pool, vctx, defs, &inner_ctx, body, step)?;
        if let Some((reads, start)) = slot_reads {
            for (condition, _) in &mut reads.borrow_mut()[start..] {
                *condition = smt::bool_implies(active, condition);
            }
        }
        let pred = match parts.kind {
            PropertyQuantifierKind::Forall => smt::bool_implies(active, &body_bool),
            PropertyQuantifierKind::Exists
            | PropertyQuantifierKind::One
            | PropertyQuantifierKind::Lone => smt::bool_and(&[active, &body_bool]),
        };
        predicates.push(pred);
    }

    Ok(combine_finite_quantifier_predicates(parts.kind, predicates))
}

fn encode_finite_enum_quantifier_expr(
    pool: &SlotPool,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    ctx: &PropertyCtx,
    parts: PropertyQuantifierParts<'_>,
    step: usize,
) -> Result<Bool, String> {
    let IRType::Enum { name, variants } = parts.domain else {
        return Err("expected an enum quantifier domain".into());
    };
    let mut predicates = Vec::with_capacity(variants.len());
    for ctor in variants {
        let tag = vctx.variants.try_id_of(name, &ctor.name)?;
        let inner_ctx = ctx.with_local(parts.var, smt::int_val(tag));
        predicates.push(encode_prop_expr(
            pool, vctx, defs, &inner_ctx, parts.body, step,
        )?);
    }
    Ok(combine_finite_quantifier_predicates(parts.kind, predicates))
}

fn combine_finite_quantifier_predicates(
    kind: PropertyQuantifierKind,
    predicates: Vec<Bool>,
) -> Bool {
    match kind {
        PropertyQuantifierKind::Forall => bool_conjunction_or_true(predicates),
        PropertyQuantifierKind::Exists => bool_disjunction_or_false(predicates),
        PropertyQuantifierKind::One => bool_exactly_one(predicates),
        PropertyQuantifierKind::Lone => bool_at_most_one(predicates),
    }
}

fn bool_conjunction_or_true(predicates: Vec<Bool>) -> Bool {
    if predicates.is_empty() {
        return smt::bool_const(true);
    }
    let refs: Vec<&Bool> = predicates.iter().collect();
    smt::bool_and(&refs)
}

fn bool_disjunction_or_false(predicates: Vec<Bool>) -> Bool {
    if predicates.is_empty() {
        return smt::bool_const(false);
    }
    let refs: Vec<&Bool> = predicates.iter().collect();
    smt::bool_or(&refs)
}

fn bool_exactly_one(predicates: Vec<Bool>) -> Bool {
    if predicates.is_empty() {
        return smt::bool_const(false);
    }
    let at_least_one = {
        let refs: Vec<&Bool> = predicates.iter().collect();
        smt::bool_or(&refs)
    };
    let at_most_one = bool_at_most_one(predicates);
    smt::bool_and(&[&at_least_one, &at_most_one])
}

fn bool_at_most_one(predicates: Vec<Bool>) -> Bool {
    if predicates.len() <= 1 {
        return smt::bool_const(true);
    }
    let mut exclusions = Vec::new();
    for i in 0..predicates.len() {
        for j in (i + 1)..predicates.len() {
            exclusions.push(smt::bool_not(&smt::bool_and(&[
                &predicates[i],
                &predicates[j],
            ])));
        }
    }
    let refs: Vec<&Bool> = exclusions.iter().collect();
    smt::bool_and(&refs)
}

fn encode_native_quantifier_expr(
    pool: &SlotPool,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    ctx: &PropertyCtx,
    parts: PropertyQuantifierParts<'_>,
    step: usize,
) -> Result<Bool, String> {
    match parts.kind {
        PropertyQuantifierKind::Forall | PropertyQuantifierKind::Exists => {
            let universal = parts.kind == PropertyQuantifierKind::Forall;
            super::encode::quantify_value(universal, parts.var, parts.domain, vctx, |bound| {
                let inner = ctx.with_local(parts.var, bound.clone());
                let body = encode_prop_expr(pool, vctx, defs, &inner, parts.body, step)?;
                Ok(
                    match prop_domain_predicate(parts.domain, &bound, &inner, vctx, defs)? {
                        Some(guard) if universal => smt::bool_implies(&guard, &body),
                        Some(guard) => smt::bool_and(&[&guard, &body]),
                        None => body,
                    },
                )
            })
        }
        PropertyQuantifierKind::One => {
            let x_var = make_z3_bound_var_ctx(parts.var, parts.domain, Some(vctx))?;
            let x_ctx = ctx.with_local(parts.var, x_var.clone());
            let p_x = encode_prop_expr(pool, vctx, defs, &x_ctx, parts.body, step)?;
            let d_x = prop_domain_predicate(parts.domain, &x_var, &x_ctx, vctx, defs)?;
            let x_satisfies = match &d_x {
                Some(dp) => smt::bool_and(&[dp, &p_x]),
                None => p_x.clone(),
            };

            let y_name = format!("{}__unique", parts.var);
            let y_var = make_z3_bound_var_ctx(&y_name, parts.domain, Some(vctx))?;
            let y_ctx = ctx.with_local(parts.var, y_var.clone());
            let p_y = encode_prop_expr(pool, vctx, defs, &y_ctx, parts.body, step)?;
            let d_y = prop_domain_predicate(parts.domain, &y_var, &y_ctx, vctx, defs)?;
            let y_satisfies = match &d_y {
                Some(dp) => smt::bool_and(&[dp, &p_y]),
                None => p_y,
            };

            let y_eq_x = smt::smt_eq(&y_var, &x_var)?;
            let forall_unique = build_z3_quantifier(
                true,
                &y_var,
                &smt::bool_implies(&y_satisfies, &y_eq_x),
                &y_name,
                parts.domain,
            )?;
            let exists_body = smt::bool_and(&[&x_satisfies, &forall_unique]);
            build_z3_quantifier(false, &x_var, &exists_body, parts.var, parts.domain)
        }
        PropertyQuantifierKind::Lone => {
            let x_var = make_z3_bound_var_ctx(parts.var, parts.domain, Some(vctx))?;
            let x_ctx = ctx.with_local(parts.var, x_var.clone());
            let p_x = encode_prop_expr(pool, vctx, defs, &x_ctx, parts.body, step)?;
            let d_x = prop_domain_predicate(parts.domain, &x_var, &x_ctx, vctx, defs)?;

            let y_name = format!("{}__unique", parts.var);
            let y_var = make_z3_bound_var_ctx(&y_name, parts.domain, Some(vctx))?;
            let y_ctx = ctx.with_local(parts.var, y_var.clone());
            let p_y = encode_prop_expr(pool, vctx, defs, &y_ctx, parts.body, step)?;
            let d_y = prop_domain_predicate(parts.domain, &y_var, &y_ctx, vctx, defs)?;

            let mut antecedents = Vec::new();
            if let Some(dp) = &d_x {
                antecedents.push(dp.clone());
            }
            if let Some(dp) = &d_y {
                antecedents.push(dp.clone());
            }
            antecedents.push(p_x);
            antecedents.push(p_y);
            let antecedent_refs: Vec<&Bool> = antecedents.iter().collect();
            let lhs = smt::bool_and(&antecedent_refs);

            let x_eq_y = smt::smt_eq(&x_var, &y_var)?;
            let forall_body = smt::bool_implies(&lhs, &x_eq_y);
            let inner = build_z3_quantifier(true, &y_var, &forall_body, &y_name, parts.domain)?;
            build_z3_quantifier(true, &x_var, &inner, parts.var, parts.domain)
        }
    }
}

/// Encode a property expression with quantifier context.
///
/// Handles entity quantifiers (`all o: Order | P(o)`) by expanding
/// over all active slots. The `PropertyCtx` tracks bindings from all
/// enclosing quantifiers so that nested multi-entity references like
/// `s.user_id` and `u.status` resolve to their correct entity slots.
pub(super) fn encode_prop_expr(
    pool: &SlotPool,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    ctx: &PropertyCtx,
    expr: &IRExpr,
    step: usize,
) -> Result<Bool, String> {
    if let Some(value) = collections::finite_map_predicate(&vctx.variants, expr, |child| {
        encode_prop_value(pool, vctx, defs, ctx, child, step)
    })? {
        return Ok(value);
    }

    let enc = PropertyEncodingCtx {
        pool,
        vctx,
        defs,
        property: ctx,
        step,
    };
    if let Some(expanded) = expand_prop_expr(enc, expr)? {
        return encode_prop_expr(pool, vctx, defs, ctx, &expanded, step);
    }

    if let Some(encoded) = encode_prop_quantifier_expr(pool, vctx, defs, ctx, expr, step)? {
        return Ok(encoded);
    }

    match expr {
        IRExpr::Assert { .. } => Err(
            "Assert expression reached property encoder; assert is an imperative statement"
                .to_owned(),
        ),
        IRExpr::Assume { .. } => Err(
            "Assume expression reached property encoder; assume is an imperative statement"
                .to_owned(),
        ),
        IRExpr::Sorry { .. } => Err("Sorry expression reached property encoder".to_owned()),
        IRExpr::Todo { .. } => Err("Todo expression reached property encoder".to_owned()),
        IRExpr::Let { bindings, body, .. } => {
            encode_prop_let_expr(pool, vctx, defs, ctx, bindings, body, step)
        }
        IRExpr::IfElse {
            cond,
            then_body,
            else_body,
            ..
        } => {
            let cond_bool = encode_prop_expr(pool, vctx, defs, ctx, cond, step)?;
            // Each branch is only evaluated under its arm of the condition, so
            // guard obligations recorded inside it (e.g. div/mod well-definedness)
            // accordingly: `cond` for the then-branch, `not cond` for the else.
            push_path_guard(cond_bool.clone());
            let then_result = encode_prop_expr(pool, vctx, defs, ctx, then_body, step);
            pop_path_guard();
            let then_bool = then_result?;
            if let Some(else_body) = else_body {
                push_path_guard(smt::bool_not(&cond_bool));
                let else_result = encode_prop_expr(pool, vctx, defs, ctx, else_body, step);
                pop_path_guard();
                let else_bool = else_result?;
                Ok(smt::bool_ite(&cond_bool, &then_bool, &else_bool))
            } else {
                Ok(smt::bool_implies(&cond_bool, &then_bool))
            }
        }
        IRExpr::Match {
            scrutinee, arms, ..
        } => {
            let scrut = encode_prop_value(pool, vctx, defs, ctx, scrutinee, step)?;
            let result = encode_prop_match(pool, vctx, defs, ctx, &scrut, arms, step)?;
            result.to_bool()
        }
        // Boolean connectives — recurse
        IRExpr::BinOp {
            op, left, right, ..
        } if op == "OpAnd" || op == "OpOr" || op == "OpImplies" || op == "OpXor" => {
            let l = encode_prop_expr(pool, vctx, defs, ctx, left, step)?;
            // For implication, the RHS is only reachable when the LHS is true.
            // Push the LHS as a path guard so that precondition obligations
            // inside the RHS are guarded by it. Use a scope guard to ensure
            // pop happens even if encoding the RHS returns an error.
            let logical_op = IRBinOp::try_from(op.as_str())?;
            let rhs_guard = match logical_op {
                IRBinOp::OpAnd | IRBinOp::OpImplies => Some(l.clone()),
                IRBinOp::OpOr => Some(smt::bool_not(&l)),
                _ => None,
            };
            if let Some(guard) = &rhs_guard {
                push_path_guard(guard.clone());
            }
            let r_result = encode_prop_expr(pool, vctx, defs, ctx, right, step);
            if rhs_guard.is_some() {
                pop_path_guard();
            }
            let r = r_result?;
            match logical_op {
                IRBinOp::OpAnd => Ok(smt::bool_and(&[&l, &r])),
                IRBinOp::OpOr => Ok(smt::bool_or(&[&l, &r])),
                IRBinOp::OpImplies => Ok(smt::bool_implies(&l, &r)),
                IRBinOp::OpXor => Ok(smt::bool_xor(&l, &r)),
                _ => Err(format!("unsupported boolean operator: {op}")),
            }
        }
        IRExpr::UnOp { op, operand, .. } if op == "OpNot" => {
            let inner = encode_prop_expr(pool, vctx, defs, ctx, operand, step)?;
            Ok(smt::bool_not(&inner))
        }
        // `always P` at step n means P holds for every future state in the
        // bounded trace suffix n..=bound. Top-level always checks are still
        // supplied by the caller's universal step iteration; this suffix
        // expansion is what preserves nested always under implication,
        // quantifiers, matches, etc.
        IRExpr::Always { body, .. } => encode_prop_always_suffix(pool, vctx, defs, ctx, body, step),
        IRExpr::Eventually { .. } | IRExpr::Until { .. } => Err(
            "future-time temporal property reached single-step property encoder; route through lasso/Buchi temporal verification".to_owned(),
        ),
        // / — past-time temporal operators.
        //
        // At step `n`, each past-time operator unfolds into a finite
        // formula over states `[0, n]`. Generated constraints are
        // O(n) (or O(n²) for `since`), which is fine at typical BMC
        // bounds. Nesting works automatically: when these operators
        // appear under `always`/`forall`/etc., the surrounding
        // dispatch evaluates the body at every step `n`, and each
        // recursive evaluation references the appropriate prefix.
        //
        // **Stutter interaction ( open question 1):** the
        // BMC trace is the linear unfolding `[0, n]`. When a verify
        // block opts into stutter via `assume { stutter }`, stutter
        // steps appear in this prefix as identity transitions: the
        // state at step k+1 equals the state at step k. Past-time
        // predicates therefore evaluate to the same Boolean at a
        // stutter step as at the previous non-stutter step — they
        // are *observable* but the predicate value is unchanged. No
        // special-casing is required: `historically P` with k = K
        // and k = K+1 (stutter) both check `P` against the same
        // state assignment, so the conjunction is unaffected.
        IRExpr::Historically { body, .. } => {
            // historically P @ step n ≡ ⋀ k in [0, n]. P @ step k
            let mut conjuncts: Vec<Bool> = Vec::with_capacity(step + 1);
            for k in 0..=step {
                conjuncts.push(encode_prop_expr(pool, vctx, defs, ctx, body, k)?);
            }
            let refs: Vec<&Bool> = conjuncts.iter().collect();
            Ok(smt::bool_and(&refs))
        }
        IRExpr::Once { body, .. } => {
            // once P @ step n ≡ ⋁ k in [0, n]. P @ step k
            let mut disjuncts: Vec<Bool> = Vec::with_capacity(step + 1);
            for k in 0..=step {
                disjuncts.push(encode_prop_expr(pool, vctx, defs, ctx, body, k)?);
            }
            let refs: Vec<&Bool> = disjuncts.iter().collect();
            Ok(smt::bool_or(&refs))
        }
        IRExpr::Previously { body, .. } => {
            // previously P @ step n ≡ if n > 0 then P @ step (n-1) else false
            // ( false at trace position 0; Past-LTL convention)
            if step == 0 {
                Ok(smt::bool_const(false))
            } else {
                encode_prop_expr(pool, vctx, defs, ctx, body, step - 1)
            }
        }
        IRExpr::Since { left, right, .. } => {
            // P since Q @ step n ≡
            // ⋁ k in [0, n]. (Q @ k) ∧ ⋀ j in (k, n]. P @ j
            // ("Q became true at some past step k, and P held continuously
            // from k+1 up to and including the current step.")
            let mut disjuncts: Vec<Bool> = Vec::with_capacity(step + 1);
            for k in 0..=step {
                let q_at_k = encode_prop_expr(pool, vctx, defs, ctx, right, k)?;
                let mut p_between: Vec<Bool> = Vec::new();
                for j in (k + 1)..=step {
                    p_between.push(encode_prop_expr(pool, vctx, defs, ctx, left, j)?);
                }
                let p_conj = if p_between.is_empty() {
                    smt::bool_const(true)
                } else {
                    let p_refs: Vec<&Bool> = p_between.iter().collect();
                    smt::bool_and(&p_refs)
                };
                disjuncts.push(smt::bool_and(&[&q_at_k, &p_conj]));
            }
            let refs: Vec<&Bool> = disjuncts.iter().collect();
            Ok(smt::bool_or(&refs))
        }
        // / — `saw Sys::event(args)` past-time observation.
        //
        // At step `n`, `saw E::f(a1, a2,...) ≡ ⋁ k ∈ [0, n).
        // fire_E_f_k ∧ ⋀ i. match(a_i, param_i_k)`
        //
        // The shared command fire symbol is also used by scheduling and
        // extern call encoding; system/command boundaries remain unambiguous.
        // Ordinary command parameters come from `build_event_params`.
        // Extern observation parameters use the same qualified symbols as
        // boundary call encoding, so callees do not alias caller bindings or
        // parameters of other extern commands.
        //
        // Args that are `None` are wildcards (no constraint).
        // Args that are `Some(expr)` must equal the parameter value.
        //
        // **Stutter clarification ():** stutter steps have
        // `stutter_t{k} = true` and no fire indicator is true, so
        // `saw` is naturally silent across stutter steps.
        IRExpr::Saw { instance: Some(_), .. } => Err("bound operation histories require the process interpreter".into()),
        IRExpr::Saw {
            system_name,
            event_name,
            args,
            ..
        } => {
            let params = vctx
                .command_params
                .get(&(system_name.clone(), event_name.clone()))
                .ok_or_else(|| format!("saw: unknown event {system_name}::{event_name}"))?;

            let mut disjuncts: Vec<Bool> = Vec::with_capacity(step);
            for k in 0..step {
                // fire indicator for this event at step k
                let fire_bool = super::context::command_fire_symbol(system_name, event_name, k);

                let mut conjuncts: Vec<Bool> = vec![fire_bool];

                // For each non-wildcard arg, constrain equality with the
                // per-step parameter variable.
                for (i, arg_opt) in args.iter().enumerate() {
                    if let Some(arg_expr) = arg_opt {
                        if i < params.len() {
                            let p = &params[i];
                            let param_var = if vctx.extern_systems.contains(system_name) {
                                super::context::extern_parameter_symbol(
                                    system_name, event_name, p, k,
                                )
                            } else {
                                super::harness::step_param_symbol(p, k, vctx)?
                            };
                            // Encode the arg expression at the CURRENT step
                            // (not step k) — args reference the property's
                            // ambient scope, not the historical step.
                            let arg_val = encode_prop_value(pool, vctx, defs, ctx, arg_expr, step)?;
                            let eq = smt::smt_eq(&param_var, &arg_val)
                                .map_err(|e| format!("saw arg eq: {e}"))?;
                            conjuncts.push(eq);
                        }
                    }
                }

                let conj_refs: Vec<&Bool> = conjuncts.iter().collect();
                disjuncts.push(smt::bool_and(&conj_refs));
            }

            if disjuncts.is_empty() {
                Ok(smt::bool_const(false))
            } else {
                let refs: Vec<&Bool> = disjuncts.iter().collect();
                Ok(smt::bool_or(&refs))
            }
        }
        IRExpr::Index { map, key, .. } => {
            if let Some(member) =
                encode_setcomp_projection_membership(pool, vctx, defs, ctx, map, key, step)?
            {
                return Ok(member);
            }
            let val = encode_prop_value(pool, vctx, defs, ctx, expr, step)?;
            Ok(val.to_bool()?)
        }
        IRExpr::BinOp { op, .. } if op == "OpSeqContains" => {
            encode_prop_value(pool, vctx, defs, ctx, expr, step)?.to_bool()
        }
        IRExpr::BinOp {
            op, left, right, ..
        } if !logical_binop(op) && op != "OpMapHas" => {
            if let Some(encoded) = encode_match_relation_with_local_choose(
                PropertyEncodingCtx {
                    pool,
                    vctx,
                    defs,
                    property: ctx,
                    step,
                },
                MatchRelation {
                    match_expr: left,
                    other: right,
                    op,
                    match_on_left: true,
                },
            )? {
                return Ok(encoded);
            }
            if let Some(encoded) = encode_match_relation_with_local_choose(
                PropertyEncodingCtx {
                    pool,
                    vctx,
                    defs,
                    property: ctx,
                    step,
                },
                MatchRelation {
                    match_expr: right,
                    other: left,
                    op,
                    match_on_left: false,
                },
            )? {
                return Ok(encoded);
            }
            let enc = PropertyEncodingCtx {
                pool,
                vctx,
                defs,
                property: ctx,
                step,
            };
            let l = encode_prop_value_for_comparison(&enc, left, right)?;
            let r = encode_prop_value_for_comparison(&enc, right, left)?;
            Ok(smt::binop(op, &l, &r)?.to_bool()?)
        }
        IRExpr::BinOp {
            op, left, right, ..
        } if op == "OpMapHas" => {
            let map_val = encode_prop_value(pool, vctx, defs, ctx, left, step)?;
            let key_val = encode_prop_value(pool, vctx, defs, ctx, right, step)?;
            let Some(IRType::Map { value, .. }) = expr_type(left) else {
                return Err("Map::has requires a map-typed left operand".to_owned());
            };
            Ok(smt::map_has(&map_val, &key_val, value)?.to_bool()?)
        }
        // Comparison and other BinOps that produce Bool (OpEq, OpNEq, OpLt, etc.)
        IRExpr::BinOp {
            op, left, right, ..
        } => {
            let enc = PropertyEncodingCtx {
                pool,
                vctx,
                defs,
                property: ctx,
                step,
            };
            let l = encode_prop_value_for_comparison(&enc, left, right)?;
            let r = encode_prop_value_for_comparison(&enc, right, left)?;
            Ok(smt::binop(op, &l, &r)?.to_bool()?)
        }
        // Literals
        IRExpr::Lit {
            value: crate::ir::types::LitVal::Bool { value },
            ..
        } => Ok(smt::bool_const(*value)),
        // Everything else: encode as value and convert to Bool
        other => {
            let val = encode_prop_value(pool, vctx, defs, ctx, other, step)?;
            Ok(val.to_bool()?)
        }
    }
}

fn encode_prop_always_suffix(
    pool: &SlotPool,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    ctx: &PropertyCtx,
    body: &IRExpr,
    step: usize,
) -> Result<Bool, String> {
    if step > pool.bound {
        return Err(format!(
            "always suffix starts at step {step}, beyond bounded trace end {}",
            pool.bound
        ));
    }

    let mut conjuncts = Vec::with_capacity(pool.bound - step + 1);
    for future_step in property_steps(body, step, pool.bound) {
        conjuncts.push(encode_prop_expr(pool, vctx, defs, ctx, body, future_step)?);
    }
    if conjuncts.is_empty() {
        return Ok(smt::bool_const(true));
    }
    let refs: Vec<&Bool> = conjuncts.iter().collect();
    Ok(smt::bool_and(&refs))
}

fn encode_prop_let_expr(
    pool: &SlotPool,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    ctx: &PropertyCtx,
    bindings: &[crate::ir::types::LetBinding],
    body: &IRExpr,
    step: usize,
) -> Result<Bool, String> {
    let Some((binding, rest)) = bindings.split_first() else {
        return encode_prop_expr(pool, vctx, defs, ctx, body, step);
    };

    match &binding.expr {
        IRExpr::Choose {
            var,
            domain,
            predicate,
            ..
        } => match domain {
            crate::ir::types::IRType::Entity { name: entity_name } => {
                let mut disjuncts = Vec::new();
                for slot in 0..pool.slots_for(entity_name) {
                    let Some(SmtValue::Bool(active)) = pool.active_at(entity_name, slot, step)
                    else {
                        continue;
                    };
                    let pred_ctx = ctx.with_binding(var, entity_name, slot);
                    let pred_bool = if let Some(predicate) = predicate {
                        encode_prop_expr(pool, vctx, defs, &pred_ctx, predicate, step)?
                    } else {
                        smt::bool_const(true)
                    };
                    let rest_ctx = ctx.with_binding(&binding.name, entity_name, slot);
                    let rest_bool =
                        encode_prop_let_expr(pool, vctx, defs, &rest_ctx, rest, body, step)?;
                    disjuncts.push(smt::bool_and(&[active, &pred_bool, &rest_bool]));
                }
                if disjuncts.is_empty() {
                    return Ok(smt::bool_const(false));
                }
                let refs: Vec<&Bool> = disjuncts.iter().collect();
                Ok(smt::bool_or(&refs))
            }
            _ => {
                let fresh = format!(
                    "__abide_choose_{}_{}",
                    binding.name,
                    PROP_CHOOSE_COUNTER.fetch_add(1, Ordering::Relaxed)
                );
                let witness = make_z3_bound_var_ctx(&fresh, domain, Some(vctx))?;
                let pred_ctx = ctx.with_local(var, witness.clone());
                let mut conjuncts = Vec::new();
                if let Some(domain_pred) =
                    prop_domain_predicate(domain, &witness, &pred_ctx, vctx, defs)?
                {
                    conjuncts.push(domain_pred);
                }
                if let Some(predicate) = predicate {
                    conjuncts.push(encode_prop_expr(
                        pool, vctx, defs, &pred_ctx, predicate, step,
                    )?);
                }
                let rest_ctx = ctx.with_local(&binding.name, witness.clone());
                let rest_bool =
                    encode_prop_let_expr(pool, vctx, defs, &rest_ctx, rest, body, step)?;
                conjuncts.push(rest_bool);
                let refs: Vec<&Bool> = conjuncts.iter().collect();
                build_z3_quantifier(false, &witness, &smt::bool_and(&refs), &fresh, domain)
            }
        },
        _ => {
            let mut locals = ctx.locals.clone();
            let binding_ctx = property_ctx_with_locals(ctx, locals.clone());
            let val = encode_prop_value(pool, vctx, defs, &binding_ctx, &binding.expr, step)?;
            locals.insert(binding.name.clone(), val);
            let body_ctx = property_ctx_with_locals(ctx, locals);
            encode_prop_let_expr(pool, vctx, defs, &body_ctx, rest, body, step)
        }
    }
}

fn wrap_let_expr(bindings: Vec<crate::ir::types::LetBinding>, body: IRExpr) -> IRExpr {
    if bindings.is_empty() {
        body
    } else {
        IRExpr::Let {
            bindings,
            body: Box::new(body),
            span: None,
        }
    }
}

fn logical_binop(op: &str) -> bool {
    matches!(
        IRBinOp::try_from(op),
        Ok(IRBinOp::OpAnd | IRBinOp::OpOr | IRBinOp::OpImplies | IRBinOp::OpXor)
    )
}

fn bindings_contain_choose(bindings: &[crate::ir::types::LetBinding]) -> bool {
    bindings
        .iter()
        .any(|binding| matches!(binding.expr, IRExpr::Choose { .. }))
}

fn property_expr_mentions_var(expr: &IRExpr, target: &str) -> bool {
    match expr {
        IRExpr::Var { name, .. } => name == target,
        IRExpr::Lit { .. } | IRExpr::Sorry { .. } | IRExpr::Todo { .. } => false,
        IRExpr::Prime { expr, .. }
        | IRExpr::Assert { expr, .. }
        | IRExpr::Assume { expr, .. }
        | IRExpr::Field { expr, .. }
        | IRExpr::Card { expr, .. }
        | IRExpr::UnOp { operand: expr, .. } => property_expr_mentions_var(expr, target),
        IRExpr::BinOp { left, right, .. }
        | IRExpr::Until { left, right, .. }
        | IRExpr::Since { left, right, .. } => {
            property_expr_mentions_var(left, target) || property_expr_mentions_var(right, target)
        }
        IRExpr::App { func, arg, .. } => {
            property_expr_mentions_var(func, target)
                || arg
                    .as_deref()
                    .is_some_and(|a| property_expr_mentions_var(a, target))
        }
        IRExpr::Let { bindings, body, .. } => {
            bindings
                .iter()
                .any(|binding| property_expr_mentions_var(&binding.expr, target))
                || property_expr_mentions_var(body, target)
        }
        IRExpr::Choose { var, predicate, .. } => {
            var != target
                && predicate
                    .as_ref()
                    .is_some_and(|predicate| property_expr_mentions_var(predicate, target))
        }
        IRExpr::IfElse {
            cond,
            then_body,
            else_body,
            ..
        } => {
            property_expr_mentions_var(cond, target)
                || property_expr_mentions_var(then_body, target)
                || else_body
                    .as_ref()
                    .is_some_and(|body| property_expr_mentions_var(body, target))
        }
        IRExpr::Ctor { args, .. } => args
            .iter()
            .any(|(_, arg)| property_expr_mentions_var(arg, target)),
        IRExpr::MapUpdate {
            map, key, value, ..
        } => {
            property_expr_mentions_var(map, target)
                || property_expr_mentions_var(key, target)
                || property_expr_mentions_var(value, target)
        }
        IRExpr::Index { map, key, .. } => {
            property_expr_mentions_var(map, target) || property_expr_mentions_var(key, target)
        }
        IRExpr::SetLit {
            elements: items, ..
        }
        | IRExpr::SeqLit {
            elements: items, ..
        }
        | IRExpr::Tuple {
            elements: items, ..
        } => items
            .iter()
            .any(|item| property_expr_mentions_var(item, target)),
        IRExpr::MapLit { entries, .. } => entries.iter().any(|(key, value)| {
            property_expr_mentions_var(key, target) || property_expr_mentions_var(value, target)
        }),
        _ => true,
    }
}

fn bool_literal(value: bool) -> IRExpr {
    IRExpr::Lit {
        ty: IRType::Bool,
        value: crate::ir::types::LitVal::Bool { value },
        span: None,
    }
}

fn not_expr(expr: IRExpr) -> IRExpr {
    IRExpr::UnOp {
        op: "OpNot".to_owned(),
        operand: Box::new(expr),
        ty: IRType::Bool,
        span: None,
    }
}

fn implies_expr(left: IRExpr, right: IRExpr) -> IRExpr {
    IRExpr::BinOp {
        op: "OpImplies".to_owned(),
        left: Box::new(left),
        right: Box::new(right),
        ty: IRType::Bool,
        span: None,
    }
}

fn guard_branch_choose_bindings(
    bindings: Vec<crate::ir::types::LetBinding>,
    branch_guard: &IRExpr,
) -> Vec<crate::ir::types::LetBinding> {
    bindings
        .into_iter()
        .map(|binding| {
            let IRExpr::Choose {
                var,
                domain,
                predicate,
                ty,
                span,
            } = binding.expr
            else {
                return binding;
            };
            let predicate_body = predicate
                .map(|predicate| *predicate)
                .unwrap_or_else(|| bool_literal(true));
            crate::ir::types::LetBinding {
                name: binding.name,
                ty: binding.ty,
                expr: IRExpr::Choose {
                    var,
                    domain,
                    predicate: Some(Box::new(implies_expr(branch_guard.clone(), predicate_body))),
                    ty,
                    span,
                },
            }
        })
        .collect()
}

fn pattern_binds_vars(pattern: &crate::ir::types::IRPattern) -> bool {
    use crate::ir::types::IRPattern;
    match pattern {
        IRPattern::PVar { .. } => true,
        IRPattern::PCtor { fields, .. } => fields
            .iter()
            .any(|field| pattern_binds_vars(&field.pattern)),
        IRPattern::POr { left, right } => pattern_binds_vars(left) || pattern_binds_vars(right),
        IRPattern::PWild => false,
    }
}

fn collect_pattern_vars(pattern: &crate::ir::types::IRPattern, out: &mut Vec<String>) {
    use crate::ir::types::IRPattern;
    match pattern {
        IRPattern::PVar { name } => out.push(name.clone()),
        IRPattern::PCtor { fields, .. } => {
            for field in fields {
                collect_pattern_vars(&field.pattern, out);
            }
        }
        IRPattern::POr { left, right } => {
            collect_pattern_vars(left, out);
            collect_pattern_vars(right, out);
        }
        IRPattern::PWild => {}
    }
}

fn bindings_mention_any_pattern_var(
    bindings: &[crate::ir::types::LetBinding],
    pattern: &crate::ir::types::IRPattern,
) -> bool {
    let mut vars = Vec::new();
    collect_pattern_vars(pattern, &mut vars);
    bindings.iter().any(|binding| {
        vars.iter()
            .any(|var| property_expr_mentions_var(&binding.expr, var))
    })
}

fn match_arm_condition_expr(scrutinee: IRExpr, arm: &crate::ir::types::IRMatchArm) -> IRExpr {
    IRExpr::Match {
        scrutinee: Box::new(scrutinee),
        arms: vec![
            crate::ir::types::IRMatchArm {
                pattern: arm.pattern.clone(),
                guard: arm.guard.clone(),
                body: bool_literal(true),
            },
            crate::ir::types::IRMatchArm {
                pattern: crate::ir::types::IRPattern::PWild,
                guard: None,
                body: bool_literal(false),
            },
        ],
        span: None,
    }
}

pub(super) fn normalize_verifier_choose_expr(expr: &IRExpr) -> Result<IRExpr, String> {
    match expr {
        IRExpr::Let { bindings, body, .. } => {
            let mut flat_bindings = Vec::new();
            for binding in bindings {
                let (prefix, expr) = normalize_verifier_choose_term(&binding.expr)?;
                flat_bindings.extend(prefix);
                flat_bindings.push(crate::ir::types::LetBinding {
                    name: binding.name.clone(),
                    ty: binding.ty.clone(),
                    expr,
                });
            }
            let body = normalize_verifier_choose_expr(body)?;
            Ok(IRExpr::Let {
                bindings: flat_bindings,
                body: Box::new(body),
                span: None,
            })
        }
        IRExpr::BinOp {
            op,
            left,
            right,
            ty,
            ..
        } if logical_binop(op) => Ok(IRExpr::BinOp {
            op: op.clone(),
            left: Box::new(normalize_verifier_choose_expr(left)?),
            right: Box::new(normalize_verifier_choose_expr(right)?),
            ty: ty.clone(),
            span: None,
        }),
        IRExpr::UnOp {
            op, operand, ty, ..
        } if op == "OpNot" => Ok(IRExpr::UnOp {
            op: op.clone(),
            operand: Box::new(normalize_verifier_choose_expr(operand)?),
            ty: ty.clone(),
            span: None,
        }),
        IRExpr::IfElse {
            cond,
            then_body,
            else_body,
            ..
        } => Ok(IRExpr::IfElse {
            cond: Box::new(normalize_verifier_choose_expr(cond)?),
            then_body: Box::new(normalize_verifier_choose_expr(then_body)?),
            else_body: else_body
                .as_ref()
                .map(|body| normalize_verifier_choose_expr(body))
                .transpose()?
                .map(Box::new),
            span: None,
        }),
        IRExpr::Match {
            scrutinee, arms, ..
        } => {
            let (scrutinee_bindings, scrutinee_expr) = normalize_verifier_choose_term(scrutinee)?;
            let arms = arms
                .iter()
                .map(|arm| {
                    Ok(crate::ir::types::IRMatchArm {
                        pattern: arm.pattern.clone(),
                        guard: arm
                            .guard
                            .as_ref()
                            .map(normalize_verifier_choose_expr)
                            .transpose()?,
                        body: normalize_verifier_choose_expr(&arm.body)?,
                    })
                })
                .collect::<Result<Vec<_>, String>>()?;
            Ok(wrap_let_expr(
                scrutinee_bindings,
                IRExpr::Match {
                    scrutinee: Box::new(scrutinee_expr),
                    arms,
                    span: None,
                },
            ))
        }
        IRExpr::Forall {
            var, domain, body, ..
        } => Ok(IRExpr::Forall {
            var: var.clone(),
            domain: domain.clone(),
            body: Box::new(normalize_verifier_choose_expr(body)?),
            span: None,
        }),
        IRExpr::Exists {
            var, domain, body, ..
        } => Ok(IRExpr::Exists {
            var: var.clone(),
            domain: domain.clone(),
            body: Box::new(normalize_verifier_choose_expr(body)?),
            span: None,
        }),
        IRExpr::One {
            var, domain, body, ..
        } => Ok(IRExpr::One {
            var: var.clone(),
            domain: domain.clone(),
            body: Box::new(normalize_verifier_choose_expr(body)?),
            span: None,
        }),
        IRExpr::Lone {
            var, domain, body, ..
        } => Ok(IRExpr::Lone {
            var: var.clone(),
            domain: domain.clone(),
            body: Box::new(normalize_verifier_choose_expr(body)?),
            span: None,
        }),
        IRExpr::Always { body, .. } => Ok(IRExpr::Always {
            body: Box::new(normalize_verifier_choose_expr(body)?),
            span: None,
        }),
        IRExpr::Eventually { body, .. } => Ok(IRExpr::Eventually {
            body: Box::new(normalize_verifier_choose_expr(body)?),
            span: None,
        }),
        IRExpr::Historically { body, .. } => Ok(IRExpr::Historically {
            body: Box::new(normalize_verifier_choose_expr(body)?),
            span: None,
        }),
        IRExpr::Once { body, .. } => Ok(IRExpr::Once {
            body: Box::new(normalize_verifier_choose_expr(body)?),
            span: None,
        }),
        IRExpr::Previously { body, .. } => Ok(IRExpr::Previously {
            body: Box::new(normalize_verifier_choose_expr(body)?),
            span: None,
        }),
        IRExpr::Until { left, right, .. } => Ok(IRExpr::Until {
            left: Box::new(normalize_verifier_choose_expr(left)?),
            right: Box::new(normalize_verifier_choose_expr(right)?),
            span: None,
        }),
        IRExpr::Since { left, right, .. } => Ok(IRExpr::Since {
            left: Box::new(normalize_verifier_choose_expr(left)?),
            right: Box::new(normalize_verifier_choose_expr(right)?),
            span: None,
        }),
        IRExpr::Aggregate {
            kind,
            var,
            domain,
            body,
            in_filter,
            ..
        } => {
            let (bindings, body_expr) = normalize_verifier_choose_term(body)?;
            let agg = IRExpr::Aggregate {
                kind: *kind,
                var: var.clone(),
                domain: domain.clone(),
                body: Box::new(body_expr),
                in_filter: in_filter
                    .as_ref()
                    .map(|f| normalize_verifier_choose_expr(f))
                    .transpose()?
                    .map(Box::new),
                span: None,
            };
            Ok(wrap_let_expr(bindings, agg))
        }
        IRExpr::Saw {
            instance,
            system_name,
            event_name,
            args,
            ..
        } => {
            let mut bindings = Vec::new();
            let mut new_args = Vec::with_capacity(args.len());
            for arg in args {
                if let Some(arg) = arg {
                    let (arg_bindings, arg_expr) = normalize_verifier_choose_term(arg)?;
                    bindings.extend(arg_bindings);
                    new_args.push(Some(Box::new(arg_expr)));
                } else {
                    new_args.push(None);
                }
            }
            Ok(wrap_let_expr(
                bindings,
                IRExpr::Saw {
                    instance: instance.clone(),
                    system_name: system_name.clone(),
                    event_name: event_name.clone(),
                    args: new_args,
                    span: None,
                },
            ))
        }
        other => {
            let (bindings, expr) = normalize_verifier_choose_term(other)?;
            Ok(wrap_let_expr(bindings, expr))
        }
    }
}

fn normalize_verifier_choose_term(
    expr: &IRExpr,
) -> Result<(Vec<crate::ir::types::LetBinding>, IRExpr), String> {
    match expr {
        IRExpr::Choose { ty, .. } => {
            let name = format!(
                "__abide_prop_choose_{}",
                PROP_CHOOSE_COUNTER.fetch_add(1, Ordering::Relaxed)
            );
            Ok((
                vec![crate::ir::types::LetBinding {
                    name: name.clone(),
                    ty: ty.clone(),
                    expr: expr.clone(),
                }],
                IRExpr::Var {
                    name,
                    ty: ty.clone(),
                    span: None,
                },
            ))
        }
        IRExpr::Lit { .. }
        | IRExpr::Var { .. }
        | IRExpr::Prime { .. }
        | IRExpr::Sorry { .. }
        | IRExpr::Todo { .. } => Ok((Vec::new(), expr.clone())),
        IRExpr::Field {
            expr: base,
            field,
            ty,
            ..
        } => {
            let (bindings, base) = normalize_verifier_choose_term(base)?;
            Ok((
                bindings,
                IRExpr::Field {
                    expr: Box::new(base),
                    field: field.clone(),
                    ty: ty.clone(),
                    span: None,
                },
            ))
        }
        IRExpr::App {
            func,
            arg: Some(arg),
            ty,
            ..
        } => {
            let (mut bindings, func) = normalize_verifier_choose_term(func)?;
            let (arg_bindings, arg) = normalize_verifier_choose_term(arg)?;
            bindings.extend(arg_bindings);
            Ok((
                bindings,
                IRExpr::App {
                    func: Box::new(func),
                    arg: Some(Box::new(arg)),
                    ty: ty.clone(),
                    span: None,
                },
            ))
        }
        IRExpr::UnOp {
            op, operand, ty, ..
        } => {
            let (bindings, operand) = normalize_verifier_choose_term(operand)?;
            Ok((
                bindings,
                IRExpr::UnOp {
                    op: op.clone(),
                    operand: Box::new(operand),
                    ty: ty.clone(),
                    span: None,
                },
            ))
        }
        IRExpr::Card { expr, .. } => {
            let (bindings, expr) = normalize_verifier_choose_term(expr)?;
            Ok((
                bindings,
                IRExpr::Card {
                    expr: Box::new(expr),
                    span: None,
                },
            ))
        }
        IRExpr::BinOp {
            op,
            left,
            right,
            ty,
            ..
        } => {
            let (mut bindings, left) = normalize_verifier_choose_term(left)?;
            let (right_bindings, right) = normalize_verifier_choose_term(right)?;
            bindings.extend(right_bindings);
            Ok((
                bindings,
                IRExpr::BinOp {
                    op: op.clone(),
                    left: Box::new(left),
                    right: Box::new(right),
                    ty: ty.clone(),
                    span: None,
                },
            ))
        }
        IRExpr::Let { bindings, body, .. } => {
            let mut flat_bindings = Vec::new();
            for binding in bindings {
                let (prefix, expr) = normalize_verifier_choose_term(&binding.expr)?;
                flat_bindings.extend(prefix);
                flat_bindings.push(crate::ir::types::LetBinding {
                    name: binding.name.clone(),
                    ty: binding.ty.clone(),
                    expr,
                });
            }
            let (body_bindings, body_expr) = normalize_verifier_choose_term(body)?;
            flat_bindings.extend(body_bindings);
            Ok((flat_bindings, body_expr))
        }
        IRExpr::Ctor {
            enum_name,
            ctor,
            args,
            ..
        } => {
            let mut bindings = Vec::new();
            let mut new_args = Vec::with_capacity(args.len());
            for (field, arg) in args {
                let (arg_bindings, arg_expr) = normalize_verifier_choose_term(arg)?;
                bindings.extend(arg_bindings);
                new_args.push((field.clone(), arg_expr));
            }
            Ok((
                bindings,
                IRExpr::Ctor {
                    enum_name: enum_name.clone(),
                    ctor: ctor.clone(),
                    args: new_args,
                    span: None,
                },
            ))
        }
        IRExpr::Index { map, key, ty, .. } => {
            let (mut bindings, map) = normalize_verifier_choose_term(map)?;
            let (key_bindings, key) = normalize_verifier_choose_term(key)?;
            bindings.extend(key_bindings);
            Ok((
                bindings,
                IRExpr::Index {
                    map: Box::new(map),
                    key: Box::new(key),
                    ty: ty.clone(),
                    span: None,
                },
            ))
        }
        IRExpr::MapUpdate {
            map,
            key,
            value,
            ty,
            ..
        } => {
            let (mut bindings, map) = normalize_verifier_choose_term(map)?;
            let (key_bindings, key) = normalize_verifier_choose_term(key)?;
            let (value_bindings, value) = normalize_verifier_choose_term(value)?;
            bindings.extend(key_bindings);
            bindings.extend(value_bindings);
            Ok((
                bindings,
                IRExpr::MapUpdate {
                    map: Box::new(map),
                    key: Box::new(key),
                    value: Box::new(value),
                    ty: ty.clone(),
                    span: None,
                },
            ))
        }
        IRExpr::SetLit { elements, ty, .. } => {
            let mut bindings = Vec::new();
            let mut new_elements = Vec::with_capacity(elements.len());
            for element in elements {
                let (elt_bindings, elt) = normalize_verifier_choose_term(element)?;
                bindings.extend(elt_bindings);
                new_elements.push(elt);
            }
            Ok((
                bindings,
                IRExpr::SetLit {
                    elements: new_elements,
                    ty: ty.clone(),
                    span: None,
                },
            ))
        }
        IRExpr::SeqLit { elements, ty, .. } => {
            let mut bindings = Vec::new();
            let mut new_elements = Vec::with_capacity(elements.len());
            for element in elements {
                let (elt_bindings, elt) = normalize_verifier_choose_term(element)?;
                bindings.extend(elt_bindings);
                new_elements.push(elt);
            }
            Ok((
                bindings,
                IRExpr::SeqLit {
                    elements: new_elements,
                    ty: ty.clone(),
                    span: None,
                },
            ))
        }
        IRExpr::MapLit { entries, ty, .. } => {
            let mut bindings = Vec::new();
            let mut new_entries = Vec::with_capacity(entries.len());
            for (key, value) in entries {
                let (key_bindings, key) = normalize_verifier_choose_term(key)?;
                let (value_bindings, value) = normalize_verifier_choose_term(value)?;
                bindings.extend(key_bindings);
                bindings.extend(value_bindings);
                new_entries.push((key, value));
            }
            Ok((
                bindings,
                IRExpr::MapLit {
                    entries: new_entries,
                    ty: ty.clone(),
                    span: None,
                },
            ))
        }
        IRExpr::SetComp {
            var,
            domain,
            source,
            filter,
            projection,
            ty,
            ..
        } => {
            let (projection_bindings, projection) = projection
                .as_ref()
                .map(|expr| normalize_verifier_choose_term(expr))
                .transpose()?
                // abide-audit: allow-silent-fallback -- default branch is the documented absent or unresolved-type sentinel
                .map_or((Vec::new(), None), |(bindings, expr)| {
                    (bindings, Some(Box::new(expr)))
                });
            let hoist_projection_bindings = !projection_bindings.is_empty()
                && projection_bindings.iter().all(|binding| {
                    matches!(binding.expr, IRExpr::Choose { .. })
                        && !property_expr_mentions_var(&binding.expr, var)
                });
            let projection = projection.map(|expr| {
                if hoist_projection_bindings {
                    expr
                } else {
                    Box::new(wrap_let_expr(projection_bindings.clone(), *expr))
                }
            });
            let outer_bindings = if hoist_projection_bindings {
                projection_bindings
            } else {
                Vec::new()
            };
            Ok((
                outer_bindings,
                IRExpr::SetComp {
                    var: var.clone(),
                    domain: domain.clone(),
                    source: source
                        .as_ref()
                        .map(|source| normalize_verifier_choose_expr(source))
                        .transpose()?
                        .map(Box::new),
                    filter: Box::new(normalize_verifier_choose_expr(filter)?),
                    projection,
                    ty: ty.clone(),
                    span: None,
                },
            ))
        }
        IRExpr::IfElse {
            cond,
            then_body,
            else_body,
            ..
        } => {
            let cond = normalize_verifier_choose_expr(cond)?;
            let (then_bindings, then_body) = normalize_verifier_choose_term(then_body)?;
            let (else_bindings, else_body) = else_body
                .as_ref()
                .map(|body| normalize_verifier_choose_term(body))
                .transpose()?
                // abide-audit: allow-silent-fallback -- default branch is the documented absent or unresolved-type sentinel
                .map_or((Vec::new(), None), |(bindings, expr)| {
                    (bindings, Some(Box::new(expr)))
                });
            let mut bindings = guard_branch_choose_bindings(then_bindings, &cond);
            let else_guard = not_expr(cond.clone());
            bindings.extend(guard_branch_choose_bindings(else_bindings, &else_guard));
            Ok((
                bindings,
                IRExpr::IfElse {
                    cond: Box::new(cond),
                    then_body: Box::new(then_body),
                    else_body,
                    span: None,
                },
            ))
        }
        IRExpr::Match {
            scrutinee, arms, ..
        } => {
            let (scrutinee_bindings, scrutinee) = normalize_verifier_choose_term(scrutinee)?;
            let mut hoisted_bindings = scrutinee_bindings;
            let mut new_arms = Vec::with_capacity(arms.len());
            for arm in arms {
                let (body_bindings, body) = normalize_verifier_choose_term(&arm.body)?;
                let has_pattern_dependent_choose = bindings_contain_choose(&body_bindings)
                    && pattern_binds_vars(&arm.pattern)
                    && bindings_mention_any_pattern_var(&body_bindings, &arm.pattern);
                let body = if has_pattern_dependent_choose {
                    wrap_let_expr(body_bindings, body)
                } else {
                    let guard = match_arm_condition_expr(scrutinee.clone(), arm);
                    hoisted_bindings.extend(guard_branch_choose_bindings(body_bindings, &guard));
                    body
                };
                new_arms.push(crate::ir::types::IRMatchArm {
                    pattern: arm.pattern.clone(),
                    guard: arm
                        .guard
                        .as_ref()
                        .map(normalize_verifier_choose_expr)
                        .transpose()?,
                    body,
                });
            }
            Ok((
                hoisted_bindings,
                IRExpr::Match {
                    scrutinee: Box::new(scrutinee),
                    arms: new_arms,
                    span: None,
                },
            ))
        }
        other => Ok((Vec::new(), other.clone())),
    }
}

fn narrow_entity_quantifier_slots<'a>(
    ctx: &PropertyCtx,
    var: &str,
    entity_name: &str,
    body: &'a IRExpr,
    guard_op: &str,
    n_slots: usize,
) -> (std::ops::Range<usize>, &'a IRExpr) {
    if let Some((start_slot, slot_count, guarded_body)) =
        extract_store_scoped_quantifier_body(ctx, var, entity_name, body, guard_op)
    {
        let start = start_slot.min(n_slots);
        let end = start_slot.saturating_add(slot_count).min(n_slots);
        return (start..end, guarded_body);
    }
    (0..n_slots, body)
}

fn encode_prop_value_with_choose_constraints(
    pool: &SlotPool,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    ctx: &PropertyCtx,
    expr: &IRExpr,
    step: usize,
) -> Result<(SmtValue, Vec<Bool>), String> {
    let (bindings, body) = normalize_verifier_choose_term(expr)?;
    let normalized = wrap_let_expr(bindings, body);
    encode_prop_value_with_choose_witnesses(pool, vctx, defs, ctx, &normalized, step)
        .map(|encoded| (encoded.value, encoded.constraints))
}

struct ChooseEncodedValue {
    value: SmtValue,
    constraints: Vec<Bool>,
    witnesses: Vec<(String, SmtValue, IRType)>,
}

fn encode_prop_value_with_choose_witnesses(
    pool: &SlotPool,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    ctx: &PropertyCtx,
    expr: &IRExpr,
    step: usize,
) -> Result<ChooseEncodedValue, String> {
    let IRExpr::Let { bindings, body, .. } = expr else {
        return encode_prop_value(pool, vctx, defs, ctx, expr, step).map(|value| {
            ChooseEncodedValue {
                value,
                constraints: vec![],
                witnesses: vec![],
            }
        });
    };

    encode_prop_value_choose_bindings(pool, vctx, defs, ctx, bindings, body, step)
}

fn encode_prop_value_choose_bindings(
    pool: &SlotPool,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    ctx: &PropertyCtx,
    bindings: &[crate::ir::types::LetBinding],
    body: &IRExpr,
    step: usize,
) -> Result<ChooseEncodedValue, String> {
    let Some((binding, rest)) = bindings.split_first() else {
        return encode_prop_value(pool, vctx, defs, ctx, body, step).map(|value| {
            ChooseEncodedValue {
                value,
                constraints: vec![],
                witnesses: vec![],
            }
        });
    };

    match &binding.expr {
        IRExpr::Choose {
            var,
            domain: IRType::Entity { name: entity_name },
            predicate,
            ..
        } => {
            let mut branch_conds = Vec::new();
            let mut branch_values = Vec::new();
            let mut witnesses = Vec::new();
            for slot in 0..pool.slots_for(entity_name) {
                let Some(SmtValue::Bool(active)) = pool.active_at(entity_name, slot, step) else {
                    continue;
                };
                let choose_ctx = ctx.with_binding(var, entity_name, slot);
                let predicate_bool = if let Some(predicate) = predicate {
                    encode_prop_expr(pool, vctx, defs, &choose_ctx, predicate, step)?
                } else {
                    smt::bool_const(true)
                };
                let body_ctx = ctx.with_binding(&binding.name, entity_name, slot);
                let encoded = encode_prop_value_choose_bindings(
                    pool, vctx, defs, &body_ctx, rest, body, step,
                )?;
                witnesses.extend(encoded.witnesses);
                let mut cond_parts = vec![active.clone(), predicate_bool];
                cond_parts.extend(encoded.constraints);
                let refs: Vec<&Bool> = cond_parts.iter().collect();
                branch_conds.push(smt::bool_and(&refs));
                branch_values.push(encoded.value);
            }

            if branch_conds.is_empty() {
                return Ok(ChooseEncodedValue {
                    value: default_smt_value_for_expr(body)?,
                    constraints: vec![smt::bool_const(false)],
                    witnesses,
                });
            }

            let refs: Vec<&Bool> = branch_conds.iter().collect();
            let existence = smt::bool_or(&refs);
            let mut value = default_smt_value_for_expr(body)?;
            for (cond, branch_value) in branch_conds.iter().zip(branch_values.iter()).rev() {
                value = ite_value(cond, branch_value, &value);
            }
            Ok(ChooseEncodedValue {
                value,
                constraints: vec![existence],
                witnesses,
            })
        }
        IRExpr::Choose {
            var,
            domain,
            predicate,
            ..
        } => {
            let fresh = format!(
                "__abide_projection_choose_{}_{}",
                binding.name,
                PROP_CHOOSE_COUNTER.fetch_add(1, Ordering::Relaxed)
            );
            let witness = make_z3_bound_var_ctx(&fresh, domain, Some(vctx))?;
            let pred_ctx = ctx.with_local(var, witness.clone());
            let mut constraints = Vec::new();
            if let Some(domain_pred) =
                prop_domain_predicate(domain, &witness, &pred_ctx, vctx, defs)?
            {
                constraints.push(domain_pred);
            }
            if let Some(predicate) = predicate {
                constraints.push(encode_prop_expr(
                    pool, vctx, defs, &pred_ctx, predicate, step,
                )?);
            }
            let body_ctx = ctx.with_local(&binding.name, witness.clone());
            let mut encoded =
                encode_prop_value_choose_bindings(pool, vctx, defs, &body_ctx, rest, body, step)?;
            constraints.append(&mut encoded.constraints);
            encoded.constraints = constraints;
            encoded.witnesses.push((fresh, witness, domain.clone()));
            Ok(encoded)
        }
        _ => {
            if let IRExpr::Var { name, .. } = &binding.expr {
                if let Some((entity, slot)) = ctx.bindings.get(name) {
                    let body_ctx = ctx.with_binding(&binding.name, entity, *slot);
                    return encode_prop_value_choose_bindings(
                        pool, vctx, defs, &body_ctx, rest, body, step,
                    );
                }
            }
            let val = encode_prop_value(pool, vctx, defs, ctx, &binding.expr, step)?;
            let body_ctx = ctx.with_local(&binding.name, val);
            encode_prop_value_choose_bindings(pool, vctx, defs, &body_ctx, rest, body, step)
        }
    }
}

fn default_smt_value_for_expr(expr: &IRExpr) -> Result<SmtValue, String> {
    let Some(ty) = expr_type(expr) else {
        return Err(format!(
            "cannot infer default SMT value for expression: {expr:?}"
        ));
    };
    default_smt_value_for_type(ty)
}

fn default_smt_value_for_type(ty: &IRType) -> Result<SmtValue, String> {
    match ty {
        IRType::Bool => Ok(smt::bool_val(false)),
        IRType::Real => Ok(smt::real_val(0, 1)),
        IRType::Float => Ok(smt::float_lit(0.0)),
        IRType::Int | IRType::Identity | IRType::String | IRType::Enum { .. } => {
            Ok(smt::int_val(0))
        }
        IRType::Refinement { base, .. } => default_smt_value_for_type(base),
        other => Err(format!(
            "unsupported choose projection value type: {other:?}"
        )),
    }
}

fn projection_has_local_choose(expr: &IRExpr) -> bool {
    matches!(
        expr,
        IRExpr::Let { bindings, .. }
            if bindings.iter().any(|binding| matches!(binding.expr, IRExpr::Choose { .. }))
    )
}

fn match_arm_has_local_choose(expr: &IRExpr) -> bool {
    matches!(
        expr,
        IRExpr::Let { bindings, .. }
            if bindings.iter().any(|binding| matches!(binding.expr, IRExpr::Choose { .. }))
    )
}

fn encode_projection_membership_with_choose(
    pool: &SlotPool,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    ctx: &PropertyCtx,
    projection: &IRExpr,
    key: &SmtValue,
    step: usize,
) -> Result<Bool, String> {
    let IRExpr::Let { bindings, body, .. } = projection else {
        let value = encode_prop_value(pool, vctx, defs, ctx, projection, step)?;
        return smt::smt_eq(&value, key);
    };

    encode_projection_membership_bindings(
        PropertyEncodingCtx {
            pool,
            vctx,
            defs,
            property: ctx,
            step,
        },
        ProjectionMembership {
            bindings,
            body,
            key,
        },
    )
}

fn encode_projection_membership_bindings(
    enc: PropertyEncodingCtx<'_>,
    membership: ProjectionMembership<'_>,
) -> Result<Bool, String> {
    let pool = enc.pool;
    let vctx = enc.vctx;
    let defs = enc.defs;
    let ctx = enc.property;
    let step = enc.step;
    let ProjectionMembership {
        bindings,
        body,
        key,
    } = membership;
    let Some((binding, rest)) = bindings.split_first() else {
        let value = encode_prop_value(pool, vctx, defs, ctx, body, step)?;
        return smt::smt_eq(&value, key);
    };

    match &binding.expr {
        IRExpr::Choose {
            var,
            domain: IRType::Entity { name: entity_name },
            predicate,
            ..
        } => {
            let mut disjuncts = Vec::new();
            for slot in 0..pool.slots_for(entity_name) {
                let Some(SmtValue::Bool(active)) = pool.active_at(entity_name, slot, step) else {
                    continue;
                };
                let choose_ctx = ctx.with_binding(var, entity_name, slot);
                let predicate_bool = if let Some(predicate) = predicate {
                    encode_prop_expr(pool, vctx, defs, &choose_ctx, predicate, step)?
                } else {
                    smt::bool_const(true)
                };
                let body_ctx = ctx.with_binding(&binding.name, entity_name, slot);
                let rest_bool = encode_projection_membership_bindings(
                    enc.with_property(&body_ctx),
                    ProjectionMembership {
                        bindings: rest,
                        body,
                        key,
                    },
                )?;
                disjuncts.push(smt::bool_and(&[active, &predicate_bool, &rest_bool]));
            }
            if disjuncts.is_empty() {
                return Ok(smt::bool_const(false));
            }
            let refs: Vec<&Bool> = disjuncts.iter().collect();
            Ok(smt::bool_or(&refs))
        }
        IRExpr::Choose {
            var,
            domain,
            predicate,
            ..
        } => {
            let fresh = format!(
                "__abide_projection_member_choose_{}_{}",
                binding.name,
                PROP_CHOOSE_COUNTER.fetch_add(1, Ordering::Relaxed)
            );
            let witness = make_z3_bound_var_ctx(&fresh, domain, Some(vctx))?;
            let pred_ctx = ctx.with_local(var, witness.clone());
            let mut constraints = Vec::new();
            if let Some(domain_pred) =
                prop_domain_predicate(domain, &witness, &pred_ctx, vctx, defs)?
            {
                constraints.push(domain_pred);
            }
            if let Some(predicate) = predicate {
                constraints.push(encode_prop_expr(
                    pool, vctx, defs, &pred_ctx, predicate, step,
                )?);
            }
            let body_ctx = ctx.with_local(&binding.name, witness.clone());
            constraints.push(encode_projection_membership_bindings(
                enc.with_property(&body_ctx),
                ProjectionMembership {
                    bindings: rest,
                    body,
                    key,
                },
            )?);
            let refs: Vec<&Bool> = constraints.iter().collect();
            let member = smt::bool_and(&refs);
            build_z3_quantifier(false, &witness, &member, &fresh, domain)
        }
        _ => {
            if let IRExpr::Var { name, .. } = &binding.expr {
                if let Some((entity, slot)) = ctx.bindings.get(name) {
                    let body_ctx = ctx.with_binding(&binding.name, entity, *slot);
                    return encode_projection_membership_bindings(
                        enc.with_property(&body_ctx),
                        ProjectionMembership {
                            bindings: rest,
                            body,
                            key,
                        },
                    );
                }
            }
            let val = encode_prop_value(pool, vctx, defs, ctx, &binding.expr, step)?;
            let body_ctx = ctx.with_local(&binding.name, val);
            encode_projection_membership_bindings(
                enc.with_property(&body_ctx),
                ProjectionMembership {
                    bindings: rest,
                    body,
                    key,
                },
            )
        }
    }
}

fn encode_setcomp_projection_membership(
    pool: &SlotPool,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    ctx: &PropertyCtx,
    map: &IRExpr,
    key: &IRExpr,
    step: usize,
) -> Result<Option<Bool>, String> {
    let IRExpr::SetComp {
        var,
        source: Some(source),
        filter,
        projection: Some(projection),
        ..
    } = map
    else {
        return Ok(None);
    };
    if !projection_has_local_choose(projection) {
        return Ok(None);
    }
    let elements = match source.as_ref() {
        IRExpr::SetLit { elements, .. } | IRExpr::SeqLit { elements, .. } => elements,
        _ => return Ok(None),
    };
    let key_value = encode_prop_value(pool, vctx, defs, ctx, key, step)?;
    let mut disjuncts = Vec::new();
    for element_expr in elements {
        let value = encode_prop_value(pool, vctx, defs, ctx, element_expr, step)?;
        let inner_ctx = ctx.with_local(var, value);
        let filter_val = encode_prop_expr(pool, vctx, defs, &inner_ctx, filter, step)?;
        let member = encode_projection_membership_with_choose(
            pool, vctx, defs, &inner_ctx, projection, &key_value, step,
        )?;
        disjuncts.push(smt::bool_and(&[&filter_val, &member]));
    }
    if disjuncts.is_empty() {
        return Ok(Some(smt::bool_const(false)));
    }
    let refs: Vec<&Bool> = disjuncts.iter().collect();
    Ok(Some(smt::bool_or(&refs)))
}

fn encode_match_relation_with_local_choose(
    enc: PropertyEncodingCtx<'_>,
    relation: MatchRelation<'_>,
) -> Result<Option<Bool>, String> {
    let pool = enc.pool;
    let vctx = enc.vctx;
    let defs = enc.defs;
    let ctx = enc.property;
    let step = enc.step;
    let MatchRelation {
        match_expr,
        other,
        op,
        match_on_left,
    } = relation;
    let IRExpr::Match {
        scrutinee, arms, ..
    } = match_expr
    else {
        return Ok(None);
    };
    if !arms.iter().any(|arm| match_arm_has_local_choose(&arm.body)) {
        return Ok(None);
    }

    let scrut = encode_prop_value(pool, vctx, defs, ctx, scrutinee, step)?;
    let other_value = encode_prop_value(pool, vctx, defs, ctx, other, step)?;
    let mut disjuncts = Vec::new();

    for arm in arms {
        let arm_cond = encode_pattern_cond(&scrut, &arm.pattern, &ctx.locals, vctx)?;
        let mut arm_locals = ctx.locals.clone();
        bind_pattern_vars(&arm.pattern, &scrut, &mut arm_locals, vctx)?;
        let arm_ctx = property_ctx_with_locals(ctx, arm_locals);
        let full_cond = if let Some(guard) = &arm.guard {
            let guard_bool = encode_prop_expr(pool, vctx, defs, &arm_ctx, guard, step)?;
            smt::bool_and(&[&arm_cond, &guard_bool])
        } else {
            arm_cond
        };

        let encoded =
            encode_prop_value_with_choose_witnesses(pool, vctx, defs, &arm_ctx, &arm.body, step)?;
        let relation = if match_on_left {
            smt::binop(op, &encoded.value, &other_value)?.to_bool()?
        } else {
            smt::binop(op, &other_value, &encoded.value)?.to_bool()?
        };
        let mut conjuncts = vec![full_cond, relation];
        conjuncts.extend(encoded.constraints);
        let refs: Vec<&Bool> = conjuncts.iter().collect();
        let mut branch = smt::bool_and(&refs);
        for (fresh, witness, domain) in encoded.witnesses.into_iter().rev() {
            branch = build_z3_quantifier(false, &witness, &branch, &fresh, &domain)?;
        }
        disjuncts.push(branch);
    }

    if disjuncts.is_empty() {
        return Ok(Some(smt::bool_const(false)));
    }
    let refs: Vec<&Bool> = disjuncts.iter().collect();
    Ok(Some(smt::bool_or(&refs)))
}

fn extract_store_scoped_quantifier_body<'a>(
    ctx: &PropertyCtx,
    var: &str,
    entity_name: &str,
    body: &'a IRExpr,
    guard_op: &str,
) -> Option<(usize, usize, &'a IRExpr)> {
    let IRExpr::BinOp {
        op, left, right, ..
    } = body
    else {
        return None;
    };
    if op != guard_op {
        return None;
    }
    let (start_slot, slot_count) = extract_store_membership_range(ctx, var, entity_name, left)?;
    Some((start_slot, slot_count, right.as_ref()))
}

fn extract_store_membership_range(
    ctx: &PropertyCtx,
    var: &str,
    entity_name: &str,
    expr: &IRExpr,
) -> Option<(usize, usize)> {
    let IRExpr::Index { map, key, .. } = expr else {
        return None;
    };
    let IRExpr::Var {
        name: store_name, ..
    } = map.as_ref()
    else {
        return None;
    };
    let IRExpr::Var { name: key_var, .. } = key.as_ref() else {
        return None;
    };
    if key_var != var {
        return None;
    }
    let store_range = ctx.store_ranges.get(store_name)?;
    if store_range.entity_type != entity_name {
        return None;
    }
    Some((store_range.start_slot, store_range.slot_count))
}

/// Encode a value expression using the multi-entity quantifier context.
///
/// Resolves field references like `s.user_id` by looking up `"s"` in the
/// `PropertyCtx` bindings to find the bound entity and slot index,
/// then resolves via `pool.field_at(entity, slot, field, step)`.
pub(super) fn encode_prop_value(
    pool: &SlotPool,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    ctx: &PropertyCtx,
    expr: &IRExpr,
    step: usize,
) -> Result<SmtValue, String> {
    encode_prop_value_expr(
        PropertyEncodingCtx {
            pool,
            vctx,
            defs,
            property: ctx,
            step,
        },
        expr,
    )
}

fn encode_prop_value_expr(enc: PropertyEncodingCtx<'_>, expr: &IRExpr) -> Result<SmtValue, String> {
    if let Some(value) = collections::finite_map_predicate(&enc.vctx.variants, expr, |child| {
        encode_prop_value_expr(enc, child)
    })? {
        return Ok(SmtValue::Bool(value));
    }

    if let Some(expanded) = expand_prop_value_expr(enc, expr) {
        return encode_prop_value(
            enc.pool,
            enc.vctx,
            enc.defs,
            enc.property,
            &expanded,
            enc.step,
        );
    }
    if let Some(value) = encode_prop_constructor_field_or_call_value(enc, expr)? {
        return Ok(value);
    }
    match expr {
        IRExpr::Choose { .. } => {
            Err("choose is only supported through let-binding in verifier properties".to_owned())
        }
        IRExpr::Let { bindings, body, .. } => encode_prop_let_value(enc, bindings, body),
        IRExpr::IfElse {
            cond,
            then_body,
            else_body,
            ..
        } => encode_prop_if_value(enc, cond, then_body, else_body.as_deref()),
        IRExpr::Match {
            scrutinee, arms, ..
        } => encode_prop_match_value(enc, scrutinee, arms),
        IRExpr::Lit { value, .. } => encode_prop_lit_value(value),
        IRExpr::Field {
            expr: recv, field, ..
        } => encode_prop_field_value(enc, recv, field),
        IRExpr::Var { name, .. } => encode_prop_var_value(enc, name),
        IRExpr::BinOp {
            op, left, right, ..
        } => encode_prop_binop_value(enc, op, left, right),
        IRExpr::UnOp { op, operand, .. } => encode_prop_unop_value(enc, op, operand),
        IRExpr::Prime { expr, .. } => encode_prop_value(
            enc.pool,
            enc.vctx,
            enc.defs,
            enc.property,
            expr,
            enc.step + 1,
        ),
        IRExpr::Forall { .. }
        | IRExpr::Exists { .. }
        | IRExpr::One { .. }
        | IRExpr::Lone { .. } => Ok(SmtValue::Bool(encode_prop_expr(
            enc.pool,
            enc.vctx,
            enc.defs,
            enc.property,
            expr,
            enc.step,
        )?)),
        IRExpr::Always { body, .. } => Ok(SmtValue::Bool(encode_prop_always_suffix(
            enc.pool,
            enc.vctx,
            enc.defs,
            enc.property,
            body,
            enc.step,
        )?)),
        IRExpr::Eventually { .. } | IRExpr::Until { .. } => Err(
            "future-time temporal value reached single-step property encoder; route through lasso/Buchi temporal verification".to_owned(),
        ),
        IRExpr::MapUpdate {
            map, key, value, ..
        } => encode_prop_map_update_value(enc, map, key, value),
        IRExpr::Index { map, key, ty, .. } => encode_prop_index_value(enc, map, key, ty),
        IRExpr::MapLit { entries, ty, .. } => encode_prop_map_lit_value(enc, entries, ty),
        IRExpr::SetLit { elements, ty, .. } => encode_prop_set_lit_value(enc, elements, ty),
        IRExpr::SeqLit { elements, ty, .. } => encode_prop_seq_lit_value(enc, elements, ty),
        IRExpr::Tuple { elements, ty, .. } => encode_prop_tuple_value(enc, elements, ty),
        IRExpr::SetComp { .. } => encode_prop_set_comp_value(enc, expr),
        IRExpr::Aggregate { .. } => encode_prop_aggregate_value(enc, expr),
        IRExpr::Card { expr: inner, .. } => {
            encode_card(enc.pool, enc.vctx, enc.defs, enc.property, inner, enc.step)
        }
        IRExpr::App { func, .. } => encode_unexpanded_app_error(func, expr),
        _ => Err(format!("unsupported expression reached encoding: {expr:?}")),
    }
}

fn expand_prop_expr(enc: PropertyEncodingCtx<'_>, expr: &IRExpr) -> Result<Option<IRExpr>, String> {
    Ok(match expr {
        IRExpr::Var { name, .. } if !enc.property.bindings.contains_key(name) => {
            enc.defs.expand_var(name)
        }
        IRExpr::App { .. } => {
            record_prop_app_preconditions(enc, expr)?;
            let expanded = enc.defs.expand_state_app(expr);
            if expanded.is_none() {
                if let Some(reason) = enc.defs.recursion_refusal(expr) {
                    return Err(reason.to_owned());
                }
            }
            expanded
        }
        _ => None,
    })
}

fn expand_prop_value_expr(enc: PropertyEncodingCtx<'_>, expr: &IRExpr) -> Option<IRExpr> {
    match expr {
        IRExpr::Var { name, .. } if !enc.property.bindings.contains_key(name) => {
            enc.defs.expand_var(name)
        }
        IRExpr::App { .. } => None,
        _ => None,
    }
}

fn record_prop_app_preconditions(
    enc: PropertyEncodingCtx<'_>,
    expr: &IRExpr,
) -> Result<(), String> {
    let Some((fn_name, args)) = defenv::decompose_app_chain_public(expr) else {
        return Ok(());
    };
    for arg in &args {
        if enc.defs.needs_strict_evaluation(arg) {
            encode_prop_value(enc.pool, enc.vctx, enc.defs, enc.property, arg, enc.step)?;
        }
    }
    // Applications outside the definition table (such as built-ins) are
    // checked by their own encoders. A known declaration must bind all formals.
    if enc.defs.get(&fn_name).is_none() {
        return Ok(());
    }
    let preconditions = enc.defs.call_preconditions(expr).ok_or_else(|| {
        format!("cannot instantiate preconditions for application of `{fn_name}`")
    })?;
    let path_guard = current_path_guard();
    for pre in preconditions {
        let condition =
            encode_prop_expr(enc.pool, enc.vctx, enc.defs, enc.property, &pre, enc.step)?;
        record_prop_precondition_obligation(
            smt::bool_implies(&path_guard, &condition),
            fn_name.clone(),
        );
    }
    Ok(())
}

fn encode_prop_constructor_field_or_call_value(
    enc: PropertyEncodingCtx<'_>,
    expr: &IRExpr,
) -> Result<Option<SmtValue>, String> {
    match expr {
        IRExpr::Field {
            expr: recv, field, ..
        } => {
            let flattened_system_field = matches!(recv.as_ref(), IRExpr::Var { name, .. } if enc.property.system_struct_bases.contains_key(name) && !enc.property.locals.contains_key(name));
            if let Some(ty @ (IRType::Record { .. } | IRType::Tuple { .. })) =
                expr_type(recv).filter(|_| !flattened_system_field)
            {
                let value =
                    encode_prop_value(enc.pool, enc.vctx, enc.defs, enc.property, recv, enc.step)?;
                return smt::product_field(&value, ty, field).map(Some);
            }
            encode_prop_payload_field_value(enc, recv, field)
        }
        IRExpr::Ctor {
            enum_name,
            ctor,
            args,
            ..
        } => Ok(Some(encode_prop_ctor_value(enc, enum_name, ctor, args)?)),
        IRExpr::App { func, .. } => {
            record_prop_app_preconditions(enc, expr)?;
            if let Some(expanded) = enc.defs.expand_state_app(expr) {
                return Ok(Some(encode_prop_value(
                    enc.pool,
                    enc.vctx,
                    enc.defs,
                    enc.property,
                    &expanded,
                    enc.step,
                )?));
            }
            if let Some(reason) = enc.defs.recursion_refusal(expr) {
                return Err(reason.to_owned());
            }
            encode_unexpanded_app_error(func, expr).map(Some)
        }
        _ => Ok(None),
    }
}

fn encode_prop_let_value(
    enc: PropertyEncodingCtx<'_>,
    bindings: &[crate::ir::types::LetBinding],
    body: &IRExpr,
) -> Result<SmtValue, String> {
    let mut locals = enc.property.locals.clone();
    for binding in bindings {
        let binding_ctx = property_ctx_with_locals(enc.property, locals.clone());
        let val = encode_prop_value(
            enc.pool,
            enc.vctx,
            enc.defs,
            &binding_ctx,
            &binding.expr,
            enc.step,
        )?;
        locals.insert(binding.name.clone(), val);
    }
    let body_ctx = property_ctx_with_locals(enc.property, locals);
    encode_prop_value(enc.pool, enc.vctx, enc.defs, &body_ctx, body, enc.step)
}

fn encode_prop_if_value(
    enc: PropertyEncodingCtx<'_>,
    cond: &IRExpr,
    then_body: &IRExpr,
    else_body: Option<&IRExpr>,
) -> Result<SmtValue, String> {
    let cond_bool = encode_prop_expr(enc.pool, enc.vctx, enc.defs, enc.property, cond, enc.step)?;
    // Each branch's value is only evaluated under its arm of the condition, so
    // guard obligations recorded inside it (div/mod well-definedness) under
    // `cond` (then) / `not cond` (else).
    push_path_guard(cond_bool.clone());
    let then_result = encode_prop_value(
        enc.pool,
        enc.vctx,
        enc.defs,
        enc.property,
        then_body,
        enc.step,
    );
    pop_path_guard();
    let then_val = then_result?;
    if let Some(else_body) = else_body {
        push_path_guard(smt::bool_not(&cond_bool));
        let else_result = encode_prop_value(
            enc.pool,
            enc.vctx,
            enc.defs,
            enc.property,
            else_body,
            enc.step,
        );
        pop_path_guard();
        let else_val = else_result?;
        encode_ite(&cond_bool, &then_val, &else_val)
    } else {
        let then_bool = then_val.to_bool()?;
        Ok(SmtValue::Bool(smt::bool_implies(&cond_bool, &then_bool)))
    }
}

fn encode_prop_match_value(
    enc: PropertyEncodingCtx<'_>,
    scrutinee: &IRExpr,
    arms: &[crate::ir::types::IRMatchArm],
) -> Result<SmtValue, String> {
    let scrut = encode_prop_value(
        enc.pool,
        enc.vctx,
        enc.defs,
        enc.property,
        scrutinee,
        enc.step,
    )?;
    encode_prop_match(
        enc.pool,
        enc.vctx,
        enc.defs,
        enc.property,
        &scrut,
        arms,
        enc.step,
    )
}

fn encode_prop_lit_value(value: &crate::ir::types::LitVal) -> Result<SmtValue, String> {
    match value {
        crate::ir::types::LitVal::Int { value } => Ok(smt::int_val(*value)),
        crate::ir::types::LitVal::BigInt { value } => Ok(smt::big_int_val(value)),
        crate::ir::types::LitVal::Bool { value } => Ok(smt::bool_val(*value)),
        crate::ir::types::LitVal::Real { value } => Ok(smt::real_literal(*value)),
        // `float` is IEEE-754 binary64, a distinct sort from `real` (DDR-059).
        crate::ir::types::LitVal::Float { value } => Ok(smt::float_lit(*value)),
        crate::ir::types::LitVal::Str { value } => Ok(smt::int_val(
            crate::verify::literal::string_literal_id(value),
        )),
    }
}

fn encode_prop_payload_field_value(
    enc: PropertyEncodingCtx<'_>,
    recv: &IRExpr,
    field: &str,
) -> Result<Option<SmtValue>, String> {
    if let Some(static_projection) = encode_static_payload_field_value(enc, recv, field)? {
        return Ok(Some(static_projection));
    }
    let Some(accessor) = payload_accessor_for_field(enc.vctx, expr_type(recv), field)? else {
        return Ok(None);
    };
    let recv_value = encode_prop_value(enc.pool, enc.vctx, enc.defs, enc.property, recv, enc.step)?;
    let recv_dynamic = recv_value.to_dynamic();
    Ok(Some(dynamic_to_smt_value(smt::func_decl_apply(
        accessor,
        &[&recv_dynamic],
    ))))
}

fn encode_static_payload_field_value(
    enc: PropertyEncodingCtx<'_>,
    recv: &IRExpr,
    field: &str,
) -> Result<Option<SmtValue>, String> {
    let IRExpr::Ctor { args, .. } = recv else {
        return Ok(None);
    };
    let Some((_, arg_expr)) = args.iter().find(|(arg_name, _)| arg_name == field) else {
        return Ok(None);
    };
    encode_prop_value(
        enc.pool,
        enc.vctx,
        enc.defs,
        enc.property,
        arg_expr,
        enc.step,
    )
    .map(Some)
}

fn payload_accessor_for_field<'a>(
    vctx: &'a VerifyContext,
    receiver_ty: Option<&IRType>,
    field: &str,
) -> Result<Option<&'a smt::FuncDecl>, String> {
    let Some(IRType::Enum { name, variants }) = receiver_ty else {
        return Ok(None);
    };
    let Some(dt) = vctx.adt_sorts.get(name) else {
        return Ok(None);
    };
    let mut found = None;
    for ir_variant in variants {
        let Some(field_index) = ir_variant
            .fields
            .iter()
            .position(|candidate| candidate.name == field)
        else {
            continue;
        };
        let Some(smt_variant) = dt.variants.iter().find(|candidate| {
            ctor_name_matches_for_payload_accessor(&candidate.name, name, &ir_variant.name)
        }) else {
            continue;
        };
        let Some(accessor) = smt_variant.accessors.get(field_index) else {
            return Err(format!(
                "payload field projection `{name}.{field}` has no accessor for constructor `{}`",
                ir_variant.name
            ));
        };
        if found.replace(accessor).is_some() {
            return Err(format!(
                "payload field projection `{name}.{field}` is ambiguous across constructors"
            ));
        }
    }
    Ok(found)
}

fn ctor_name_matches_for_payload_accessor(candidate: &str, enum_name: &str, ctor: &str) -> bool {
    candidate == ctor
        || candidate == format!("{enum_name}::{ctor}")
        || format!("{enum_name}::{candidate}") == ctor
}

fn encode_prop_field_value(
    enc: PropertyEncodingCtx<'_>,
    recv: &IRExpr,
    field: &str,
) -> Result<SmtValue, String> {
    if let Some(value) = encode_prop_payload_field_value(enc, recv, field)? {
        return Ok(value);
    }
    if let IRExpr::Var { name, .. } = recv {
        if let Some((entity, slot)) = enc.property.bindings.get(name) {
            if let Some(val) = enc.pool.field_at(entity, *slot, field, enc.step) {
                return Ok(val.clone());
            }
            return Err(format!(
                "field not found: {entity}.{field} (var={name}, slot={slot}, step={step})",
                step = enc.step,
            ));
        }
        if !enc.property.locals.contains_key(name) {
            if let Some(system) = enc.property.system_aliases.get(name) {
                return enc
                    .pool
                    .system_field_at(system, field, enc.step)
                    .cloned()
                    .ok_or_else(|| {
                        format!(
                            "system field not found: {system}.{field} (alias={name}, step={})",
                            enc.step
                        )
                    });
            }
        }
        if let Some(sys_name) = enc.property.system_struct_bases.get(name.as_str()) {
            if sys_name.is_empty() {
                return Err(format!(
                    "ambiguous system struct field `{name}`: exists in multiple in-scope systems"
                ));
            }
            let compound = format!("{name}.{field}");
            if let Some(val) = enc.pool.system_field_at(sys_name, &compound, enc.step) {
                return Ok(val.clone());
            }
            return Err(format!(
                "system struct field not found: {sys_name}.{compound} (step={})",
                enc.step,
            ));
        }
        return Err(format!(
            "unbound field receiver `{name}` for field `{field}` (step={})",
            enc.step,
        ));
    }
    // An explicit receiver is part of the expression's meaning. Only bare
    // variables use implicit field lookup (encode_prop_var_value); a missing
    // or unsupported receiver must never borrow another entity's field.
    Err(format!(
        "unsupported field receiver for field `{field}` (step={step})",
        step = enc.step,
    ))
}

fn encode_prop_var_value(enc: PropertyEncodingCtx<'_>, name: &str) -> Result<SmtValue, String> {
    if let Some(val) = enc.property.locals.get(name) {
        return Ok(val.clone());
    }
    let matches = prop_entity_field_matches(enc, name);
    if !matches.is_empty() {
        return match matches.len() {
            1 => Ok(matches.into_iter().next().unwrap().2),
            _ => Err(format!(
                "ambiguous variable {name}: matches fields in entities {:?} (step={step})",
                matches
                    .iter()
                    .map(|(var, entity, _)| format!("{var}:{entity}"))
                    .collect::<Vec<_>>(),
                step = enc.step,
            )),
        };
    }
    if let Some(sys_name) = enc.property.system_fields.get(name) {
        if sys_name.is_empty() {
            return Err(format!(
                "ambiguous system field `{name}`: exists in multiple in-scope systems"
            ));
        }
        let field = name.rsplit_once("::").map_or(name, |(_, field)| field);
        if let Some(val) = enc.pool.system_field_at(sys_name, field, enc.step) {
            return Ok(val.clone());
        }
    }
    Err(format!(
        "variable not found: {name} (bindings: {:?}, step={step})",
        enc.property.bindings.keys().collect::<Vec<_>>(),
        step = enc.step,
    ))
}

fn prop_entity_field_matches(
    enc: PropertyEncodingCtx<'_>,
    name: &str,
) -> Vec<(String, String, SmtValue)> {
    let mut matches = Vec::new();
    for (var, (entity, slot)) in &enc.property.bindings {
        if let Some(val) = enc.pool.field_at(entity, *slot, name, enc.step) {
            matches.push((var.clone(), entity.clone(), val.clone()));
        }
    }
    matches
}

fn encode_prop_ctor_value(
    enc: PropertyEncodingCtx<'_>,
    enum_name: &str,
    ctor: &str,
    args: &[(String, IRExpr)],
) -> Result<SmtValue, String> {
    if let Some(value) = encode_prop_adt_ctor_value(enc, enum_name, ctor, args)? {
        return Ok(value);
    }
    let id = enc
        .vctx
        .variants
        .try_id_of(enum_name, unqualify_ctor_name(ctor))?;
    Ok(smt::int_val(id))
}

fn encode_prop_adt_ctor_value(
    enc: PropertyEncodingCtx<'_>,
    enum_name: &str,
    ctor: &str,
    args: &[(String, IRExpr)],
) -> Result<Option<SmtValue>, String> {
    let Some(dt) = enc.vctx.adt_sorts.get(enum_name) else {
        return Ok(None);
    };
    for variant in &dt.variants {
        if !ctor_name_matches(enum_name, &smt::func_decl_name(&variant.constructor), ctor) {
            continue;
        }
        if args.is_empty() {
            let result = smt::func_decl_apply(&variant.constructor, &[]);
            return Ok(Some(dynamic_to_smt_value(result)));
        }
        let args_map: HashMap<&str, &IRExpr> = args
            .iter()
            .map(|(name, expr)| (name.as_str(), expr))
            .collect();
        let mut z3_args: Vec<Dynamic> = Vec::new();
        for decl_name in variant.accessors.iter().map(smt::func_decl_name) {
            if let Some(field_expr) = args_map.get(decl_name.as_str()) {
                let val = encode_prop_value(
                    enc.pool,
                    enc.vctx,
                    enc.defs,
                    enc.property,
                    field_expr,
                    enc.step,
                )?;
                z3_args.push(val.to_dynamic());
            }
        }
        let arg_refs: Vec<&Dynamic> = z3_args.iter().collect();
        let result = smt::func_decl_apply(&variant.constructor, &arg_refs);
        return Ok(Some(dynamic_to_smt_value(result)));
    }
    Ok(None)
}

fn encode_prop_binop_value(
    enc: PropertyEncodingCtx<'_>,
    op: &str,
    left: &IRExpr,
    right: &IRExpr,
) -> Result<SmtValue, String> {
    match op {
        "OpSeqPrefix" | "OpSeqSuffix" | "OpSeqContains" => {
            let l = encode_prop_value(enc.pool, enc.vctx, enc.defs, enc.property, left, enc.step)?;
            let r = encode_prop_value(enc.pool, enc.vctx, enc.defs, enc.property, right, enc.step)?;
            collections::encode_sequence_operation(op, &l, &r, expr_type(left), |valid| {
                let obligation = smt::bool_implies(&current_path_guard(), &valid);
                let name = super::call_domains::SLICE_DOMAIN.to_owned();
                if let Some(reads) = &enc.property.collection_reads {
                    reads
                        .borrow_mut()
                        .push(super::call_domains::named((obligation, name)));
                    Ok(())
                } else {
                    super::call_domains::violation(
                        &AbideSolver::new(),
                        &[super::call_domains::named((obligation, name))],
                    )
                }
            })
        }
        "OpSeqConcat" => encode_prop_seq_concat_value(enc, left, right),
        "OpMapHas" => encode_prop_map_has_value(enc, left, right),
        "OpMapMerge" => encode_prop_map_merge_value(enc, left, right),
        _ => {
            let l = encode_prop_value_for_comparison(&enc, left, right)?;
            let r = encode_prop_value_for_comparison(&enc, right, left)?;
            // Some numeric division/modulo operations are undefined when the
            // divisor is zero.
            // Record a well-definedness obligation (discharged reachability-aware)
            // so a reachable div-by-zero surfaces rather than being absorbed by
            // the solver's total arithmetic, matching the concrete evaluators.
            if div_mod_requires_nonzero(op, &r) {
                record_prop_div_obligation(current_path_guard(), r.clone());
            }
            Ok(smt::binop(op, &l, &r)?)
        }
    }
}

fn encode_prop_value_for_comparison(
    enc: &PropertyEncodingCtx<'_>,
    expr: &IRExpr,
    other: &IRExpr,
) -> Result<SmtValue, String> {
    if let (
        IRExpr::Ctor {
            enum_name,
            ctor,
            args,
            ..
        },
        Some(IRType::Enum { name, variants }),
    ) = (expr, slot_field_expr_type(enc.property, other))
    {
        let ctor_name = unqualify_ctor_name(ctor);
        if args.is_empty()
            && variants.iter().all(|variant| variant.fields.is_empty())
            && enum_name == name
            && variants
                .iter()
                .any(|variant| variant.name == ctor_name && variant.fields.is_empty())
        {
            return enc
                .vctx
                .variants
                .try_id_of(name, ctor_name)
                .map(smt::int_val);
        }
    }

    encode_prop_value(enc.pool, enc.vctx, enc.defs, enc.property, expr, enc.step)
}

fn slot_field_expr_type<'a>(ctx: &PropertyCtx, expr: &'a IRExpr) -> Option<&'a IRType> {
    let IRExpr::Field { expr: base, ty, .. } = expr else {
        return None;
    };
    let IRExpr::Var { name, .. } = base.as_ref() else {
        return None;
    };
    ctx.bindings.contains_key(name).then_some(ty)
}

fn encode_prop_seq_concat_value(
    enc: PropertyEncodingCtx<'_>,
    left: &IRExpr,
    right: &IRExpr,
) -> Result<SmtValue, String> {
    let l = encode_prop_value(enc.pool, enc.vctx, enc.defs, enc.property, left, enc.step)?;
    let r = encode_prop_value(enc.pool, enc.vctx, enc.defs, enc.property, right, enc.step)?;
    let Some(IRType::Seq { element }) = expr_type(left) else {
        return Err("Seq::concat requires sequence operands".to_string());
    };
    smt::seq_concat(&l, &r, element)
}

fn encode_prop_map_has_value(
    enc: PropertyEncodingCtx<'_>,
    left: &IRExpr,
    right: &IRExpr,
) -> Result<SmtValue, String> {
    let map_val = encode_prop_value(enc.pool, enc.vctx, enc.defs, enc.property, left, enc.step)?;
    let key_val = encode_prop_value(enc.pool, enc.vctx, enc.defs, enc.property, right, enc.step)?;
    let Some(IRType::Map { value, .. }) = expr_type(left) else {
        return Err("Map::has requires a map-typed left operand".to_owned());
    };
    smt::map_has(&map_val, &key_val, value)
}

fn encode_prop_map_merge_value(
    enc: PropertyEncodingCtx<'_>,
    left: &IRExpr,
    right: &IRExpr,
) -> Result<SmtValue, String> {
    let left_val = encode_prop_value(enc.pool, enc.vctx, enc.defs, enc.property, left, enc.step)?;
    let right_val = encode_prop_value(enc.pool, enc.vctx, enc.defs, enc.property, right, enc.step)?;
    let Some(IRType::Map { key, value }) = expr_type(left) else {
        return Err("Map::merge requires map operands".to_owned());
    };
    smt::map_merge(&left_val, &right_val, key, value)
}

fn encode_prop_unop_value(
    enc: PropertyEncodingCtx<'_>,
    op: &str,
    operand: &IRExpr,
) -> Result<SmtValue, String> {
    match op {
        "OpSeqHead" => encode_prop_seq_head_value(enc, op, operand),
        "OpSeqTail" => encode_prop_seq_tail_value(enc, op, operand),
        "OpSeqLength" => encode_prop_seq_length_value(enc, operand),
        "OpSeqEmpty" => encode_prop_seq_empty_value(enc, operand),
        "OpMapDomain" => encode_prop_map_domain_value(enc, operand),
        "OpMapRange" => encode_prop_map_range_value(enc, operand),
        _ => {
            let value = encode_prop_value(
                enc.pool,
                enc.vctx,
                enc.defs,
                enc.property,
                operand,
                enc.step,
            )?;
            Ok(smt::unop(op, &value)?)
        }
    }
}

fn encode_prop_seq_head_value(
    enc: PropertyEncodingCtx<'_>,
    op: &str,
    operand: &IRExpr,
) -> Result<SmtValue, String> {
    let value = encode_prop_value(
        enc.pool,
        enc.vctx,
        enc.defs,
        enc.property,
        operand,
        enc.step,
    )?;
    let Some(IRType::Seq { element }) = expr_type(operand) else {
        return smt::unop(op, &value);
    };
    smt::seq_head(&value, element)
}

fn encode_prop_seq_tail_value(
    enc: PropertyEncodingCtx<'_>,
    op: &str,
    operand: &IRExpr,
) -> Result<SmtValue, String> {
    if let IRExpr::SeqLit { elements, ty, .. } = operand {
        let tail = IRExpr::SeqLit {
            elements: elements.iter().skip(1).cloned().collect(),
            ty: ty.clone(),
            span: None,
        };
        return encode_prop_value(enc.pool, enc.vctx, enc.defs, enc.property, &tail, enc.step);
    }
    let value = encode_prop_value(
        enc.pool,
        enc.vctx,
        enc.defs,
        enc.property,
        operand,
        enc.step,
    )?;
    let Some(IRType::Seq { element }) = expr_type(operand) else {
        return smt::unop(op, &value);
    };
    smt::seq_tail(&value, element)
}

fn encode_prop_seq_length_value(
    enc: PropertyEncodingCtx<'_>,
    operand: &IRExpr,
) -> Result<SmtValue, String> {
    if let Some(IRType::Seq { element }) = expr_type(operand) {
        let value = encode_prop_value(
            enc.pool,
            enc.vctx,
            enc.defs,
            enc.property,
            operand,
            enc.step,
        )?;
        smt::seq_length(&value, element)
    } else {
        encode_card(
            enc.pool,
            enc.vctx,
            enc.defs,
            enc.property,
            operand,
            enc.step,
        )
    }
}

fn encode_prop_seq_empty_value(
    enc: PropertyEncodingCtx<'_>,
    operand: &IRExpr,
) -> Result<SmtValue, String> {
    let len = encode_prop_seq_length_value(enc, operand)?;
    Ok(SmtValue::Bool(smt::smt_eq(&len, &smt::int_val(0))?))
}

fn encode_prop_map_domain_value(
    enc: PropertyEncodingCtx<'_>,
    operand: &IRExpr,
) -> Result<SmtValue, String> {
    if let IRExpr::MapLit { entries, .. } = operand {
        let set_lit = IRExpr::SetLit {
            elements: entries.iter().map(|(key, _)| key.clone()).collect(),
            ty: IRType::Set {
                element: Box::new(match expr_type(operand) {
                    Some(IRType::Map { key, .. }) => key.as_ref().clone(),
                    _ => IRType::Int,
                }),
            },
            span: None,
        };
        return encode_prop_value(
            enc.pool,
            enc.vctx,
            enc.defs,
            enc.property,
            &set_lit,
            enc.step,
        );
    }
    let map_val = encode_prop_value(
        enc.pool,
        enc.vctx,
        enc.defs,
        enc.property,
        operand,
        enc.step,
    )?;
    let Some(IRType::Map { key, value }) = expr_type(operand) else {
        return Err("Map::domain requires a map operand".to_owned());
    };
    smt::map_domain(&map_val, key, value)
}

fn encode_prop_map_range_value(
    enc: PropertyEncodingCtx<'_>,
    operand: &IRExpr,
) -> Result<SmtValue, String> {
    if let IRExpr::MapLit { entries, .. } = operand {
        let set_lit = IRExpr::SetLit {
            elements: entries.iter().map(|(_, value)| value.clone()).collect(),
            ty: IRType::Set {
                element: Box::new(match expr_type(operand) {
                    Some(IRType::Map { value, .. }) => value.as_ref().clone(),
                    _ => IRType::Int,
                }),
            },
            span: None,
        };
        return encode_prop_value(
            enc.pool,
            enc.vctx,
            enc.defs,
            enc.property,
            &set_lit,
            enc.step,
        );
    }
    let map_val = encode_prop_value(
        enc.pool,
        enc.vctx,
        enc.defs,
        enc.property,
        operand,
        enc.step,
    )?;
    let Some(IRType::Map { key, value }) = expr_type(operand) else {
        return Err("Map::range requires a map operand".to_owned());
    };
    smt::map_range(&map_val, key, value)
}

fn encode_prop_map_update_value(
    enc: PropertyEncodingCtx<'_>,
    map: &IRExpr,
    key: &IRExpr,
    value: &IRExpr,
) -> Result<SmtValue, String> {
    let arr = encode_prop_value(enc.pool, enc.vctx, enc.defs, enc.property, map, enc.step)?;
    let k = encode_prop_value(enc.pool, enc.vctx, enc.defs, enc.property, key, enc.step)?;
    let v = encode_prop_value(enc.pool, enc.vctx, enc.defs, enc.property, value, enc.step)?;
    collections::encode_collection_update_guarded(
        &arr,
        &k,
        &v,
        expr_type(map),
        &[current_path_guard()],
    )
}

fn lookup_operand(expr: &IRExpr) -> String {
    use crate::ir::types::LitVal;
    match expr {
        IRExpr::Var { name, .. } => name.clone(),
        IRExpr::Field { expr, field, .. } => format!("{}.{field}", lookup_operand(expr)),
        IRExpr::MapLit { .. } => "map literal".into(),
        IRExpr::Lit {
            value: LitVal::Str { value },
            ..
        } => format!("{value:?}"),
        IRExpr::Lit {
            value: LitVal::Int { value },
            ..
        } => value.to_string(),
        IRExpr::Lit {
            value: LitVal::Bool { value },
            ..
        } => value.to_string(),
        _ => "expression".into(),
    }
}

fn encode_prop_index_value(
    enc: PropertyEncodingCtx<'_>,
    map: &IRExpr,
    key: &IRExpr,
    ty: &IRType,
) -> Result<SmtValue, String> {
    if let Some(membership) = encode_prop_store_membership_index(enc, map, key)? {
        return Ok(SmtValue::Bool(membership));
    }
    let arr = encode_prop_value(enc.pool, enc.vctx, enc.defs, enc.property, map, enc.step)?;
    let k = encode_prop_value(enc.pool, enc.vctx, enc.defs, enc.property, key, enc.step)?;
    if let Some(IRType::Map { value, .. }) = expr_type(map) {
        let present = smt::map_has(&arr, &k, value)?.to_bool()?;
        let obligation = smt::bool_implies(&current_path_guard(), &present);
        let name = super::call_domains::MAP_KEY_DOMAIN.to_owned();
        if let Some(reads) = &enc.property.collection_reads {
            let lookup = format!(
                "{}{}[{}] at state {}",
                super::call_domains::MAP_READ_AT,
                lookup_operand(map),
                lookup_operand(key),
                enc.step
            );
            reads
                .borrow_mut()
                .push(super::call_domains::named((obligation, lookup)));
        } else {
            super::call_domains::violation(
                &AbideSolver::new(),
                &[super::call_domains::named((obligation, name))],
            )?;
        }
    }
    collections::encode_collection_index(&arr, &k, expr_type(map), ty)
}

fn encode_prop_store_membership_index(
    enc: PropertyEncodingCtx<'_>,
    map: &IRExpr,
    key: &IRExpr,
) -> Result<Option<Bool>, String> {
    let IRExpr::Var {
        name: store_name, ..
    } = map
    else {
        return Ok(None);
    };
    let Some(range) = enc.property.store_ranges.get(store_name) else {
        return Ok(None);
    };
    let IRExpr::Var { name: key_var, .. } = key else {
        return Ok(None);
    };
    let Some((entity_name, slot)) = enc.property.bindings.get(key_var) else {
        return Ok(None);
    };
    if entity_name != &range.entity_type {
        return Err(format!(
            "store `{store_name}` contains `{}`, but membership key `{key_var}` is `{entity_name}`",
            range.entity_type
        ));
    }
    let in_range =
        *slot >= range.start_slot && *slot < range.start_slot.saturating_add(range.slot_count);
    if !in_range {
        return Ok(Some(smt::bool_const(false)));
    }
    match enc.pool.active_at(entity_name, *slot, enc.step) {
        Some(SmtValue::Bool(active)) => Ok(Some(active.clone())),
        Some(other) => Err(format!(
            "store membership expected bool active flag for `{entity_name}` slot {slot}, got {other:?}"
        )),
        None => Ok(Some(smt::bool_const(false))),
    }
}

fn encode_prop_map_lit_value(
    enc: PropertyEncodingCtx<'_>,
    entries: &[(IRExpr, IRExpr)],
    ty: &IRType,
) -> Result<SmtValue, String> {
    collections::encode_map_literal(entries, ty, |expr| {
        encode_prop_value(enc.pool, enc.vctx, enc.defs, enc.property, expr, enc.step)
    })
}

fn encode_prop_set_lit_value(
    enc: PropertyEncodingCtx<'_>,
    elements: &[IRExpr],
    ty: &IRType,
) -> Result<SmtValue, String> {
    let elem_ty = match ty {
        IRType::Set { element } => element.as_ref(),
        _ => return Err(format!("SetLit with non-Set type: {ty:?}")),
    };
    let elem_sort = ir_type_to_prop_sort(enc.vctx, elem_ty)?;
    let false_val = smt::bool_val(false).to_dynamic();
    let true_val = smt::bool_val(true).to_dynamic();
    let mut arr = smt::const_array(&elem_sort, &false_val);
    for elem in elements {
        let encoded =
            encode_prop_value(enc.pool, enc.vctx, enc.defs, enc.property, elem, enc.step)?;
        arr = arr.store(&encoded.to_dynamic(), &true_val);
    }
    Ok(SmtValue::Array(arr))
}

fn encode_prop_seq_lit_value(
    enc: PropertyEncodingCtx<'_>,
    elements: &[IRExpr],
    ty: &IRType,
) -> Result<SmtValue, String> {
    collections::encode_seq_literal(elements, ty, |elem| {
        encode_prop_value(enc.pool, enc.vctx, enc.defs, enc.property, elem, enc.step)
    })
}

fn encode_prop_tuple_value(
    enc: PropertyEncodingCtx<'_>,
    elements: &[IRExpr],
    ty: &IRType,
) -> Result<SmtValue, String> {
    let encoded = elements
        .iter()
        .map(|elem| encode_prop_value(enc.pool, enc.vctx, enc.defs, enc.property, elem, enc.step))
        .collect::<Result<Vec<_>, _>>()?;
    smt::product_value(ty, encoded)
}

fn encode_prop_set_comp_value(
    enc: PropertyEncodingCtx<'_>,
    expr: &IRExpr,
) -> Result<SmtValue, String> {
    match expr {
        IRExpr::SetComp {
            var,
            domain,
            source: Some(source),
            filter,
            projection,
            ty,
            ..
        } => encode_prop_sourced_set_comp_value(
            enc,
            var,
            domain,
            source,
            filter,
            projection.as_deref(),
            ty,
        ),
        IRExpr::SetComp {
            var,
            domain: IRType::Entity { name: entity_name },
            filter,
            projection,
            ty,
            ..
        } => encode_prop_entity_set_comp_value(
            enc,
            var,
            entity_name,
            filter,
            projection.as_deref(),
            ty,
        ),
        IRExpr::SetComp {
            var,
            domain,
            source: None,
            filter,
            projection,
            ty,
            ..
        } if finite_domain_values_with_payloads(enc.vctx, domain).is_some() => {
            encode_prop_finite_set_comp_value(enc, var, domain, filter, projection.as_deref(), ty)
        }
        IRExpr::SetComp { domain, .. } => Err(format!(
            "unsupported SetComp domain in verifier property encoding: {domain:?}"
        )),
        _ => unreachable!("set-comp dispatcher called with non-SetComp expression"),
    }
}

fn encode_prop_sourced_set_comp_value(
    enc: PropertyEncodingCtx<'_>,
    var: &str,
    domain: &IRType,
    source: &IRExpr,
    filter: &IRExpr,
    projection: Option<&IRExpr>,
    ty: &IRType,
) -> Result<SmtValue, String> {
    if let Some((entity_name, start_slot, slot_count)) =
        store_source_range(enc.property, domain, source)
    {
        return encode_prop_store_sourced_entity_set_comp_value(
            enc,
            StoreSourcedSetComp {
                var,
                entity_name: &entity_name,
                start_slot,
                slot_count,
                filter,
                projection,
                ty,
            },
        );
    }

    let elements = finite_sourced_set_comp_elements(source)?;
    let mut arr = empty_set_comp_array(enc.vctx, ty)?;
    let true_val = smt::bool_val(true).to_dynamic();
    for element_expr in &elements {
        let value = encode_prop_value(
            enc.pool,
            enc.vctx,
            enc.defs,
            enc.property,
            element_expr,
            enc.step,
        )?;
        let inner_ctx = enc.property.with_local(var, value.clone());
        let filter_val =
            encode_prop_expr(enc.pool, enc.vctx, enc.defs, &inner_ctx, filter, enc.step)?;
        let (key, constraints) = encode_set_comp_key(
            enc.with_property(&inner_ctx),
            projection,
            value.to_dynamic(),
        )?;
        let cond = set_comp_condition(filter_val, constraints);
        let stored = arr.store(&key, &true_val);
        arr = smt::array_ite(&cond, &stored, &arr);
    }
    Ok(SmtValue::Array(arr))
}

fn finite_sourced_set_comp_elements(source: &IRExpr) -> Result<Vec<IRExpr>, String> {
    match source {
        IRExpr::SetLit { elements, .. } | IRExpr::SeqLit { elements, .. } => Ok(elements.clone()),
        IRExpr::UnOp { op, operand, .. } if op == "OpMapDomain" => match operand.as_ref() {
            IRExpr::MapLit { entries, .. } => {
                Ok(entries.iter().map(|(key, _)| key.clone()).collect())
            }
            _ => Err(
                "sourced SetComp over Map::domain currently requires a finite Map literal source"
                    .to_owned(),
            ),
        },
        _ => Err(
            "sourced SetComp in verifier properties currently requires a finite Set, Seq, or Map::domain literal source"
                .to_owned(),
        ),
    }
}

fn store_source_range(
    ctx: &PropertyCtx,
    domain: &IRType,
    source: &IRExpr,
) -> Option<(String, usize, usize)> {
    let IRType::Entity {
        name: domain_entity,
    } = domain
    else {
        return None;
    };
    let IRExpr::Var {
        name: store_name, ..
    } = source
    else {
        return None;
    };
    let store_range = ctx.store_ranges.get(store_name)?;
    if store_range.entity_type != *domain_entity {
        return None;
    }
    Some((
        store_range.entity_type.clone(),
        store_range.start_slot,
        store_range.slot_count,
    ))
}

struct StoreSourcedSetComp<'a> {
    var: &'a str,
    entity_name: &'a str,
    start_slot: usize,
    slot_count: usize,
    filter: &'a IRExpr,
    projection: Option<&'a IRExpr>,
    ty: &'a IRType,
}

fn encode_prop_store_sourced_entity_set_comp_value(
    enc: PropertyEncodingCtx<'_>,
    comp: StoreSourcedSetComp<'_>,
) -> Result<SmtValue, String> {
    let result_elem_sort = entity_set_comp_sort(enc.vctx, comp.projection, comp.ty)?;
    let false_val = smt::bool_val(false).to_dynamic();
    let true_val = smt::bool_val(true).to_dynamic();
    let mut arr = smt::const_array(&result_elem_sort, &false_val);
    for slot in comp.start_slot..comp.start_slot.saturating_add(comp.slot_count) {
        let Some(SmtValue::Bool(active)) = enc.pool.active_at(comp.entity_name, slot, enc.step)
        else {
            continue;
        };
        let inner_ctx = enc.property.with_binding(comp.var, comp.entity_name, slot);
        let filter_val = encode_prop_expr(
            enc.pool,
            enc.vctx,
            enc.defs,
            &inner_ctx,
            comp.filter,
            enc.step,
        )?;
        // abide-audit: allow-silent-fallback -- bounded count or slot conversion intentionally collapses invalid capacity to zero
        let fallback = smt::int_val(i64::try_from(slot).unwrap_or(0)).to_dynamic();
        let (key, constraints) =
            encode_set_comp_key(enc.with_property(&inner_ctx), comp.projection, fallback)?;
        let mut cond_parts = vec![active.clone(), filter_val];
        cond_parts.extend(constraints);
        let cond = bool_and_values(&cond_parts);
        let stored = arr.store(&key, &true_val);
        arr = smt::array_ite(&cond, &stored, &arr);
    }
    Ok(SmtValue::Array(arr))
}

fn encode_prop_entity_set_comp_value(
    enc: PropertyEncodingCtx<'_>,
    var: &str,
    entity_name: &str,
    filter: &IRExpr,
    projection: Option<&IRExpr>,
    ty: &IRType,
) -> Result<SmtValue, String> {
    let result_elem_sort = entity_set_comp_sort(enc.vctx, projection, ty)?;
    let false_val = smt::bool_val(false).to_dynamic();
    let true_val = smt::bool_val(true).to_dynamic();
    let mut arr = smt::const_array(&result_elem_sort, &false_val);
    for slot in 0..enc.pool.slots_for(entity_name) {
        let Some(SmtValue::Bool(active)) = enc.pool.active_at(entity_name, slot, enc.step) else {
            continue;
        };
        let inner_ctx = enc.property.with_binding(var, entity_name, slot);
        let filter_val =
            encode_prop_expr(enc.pool, enc.vctx, enc.defs, &inner_ctx, filter, enc.step)?;
        // abide-audit: allow-silent-fallback -- bounded count or slot conversion intentionally collapses invalid capacity to zero
        let fallback = smt::int_val(i64::try_from(slot).unwrap_or(0)).to_dynamic();
        let (key, constraints) =
            encode_set_comp_key(enc.with_property(&inner_ctx), projection, fallback)?;
        let mut cond_parts = vec![active.clone(), filter_val];
        cond_parts.extend(constraints);
        let cond = bool_and_values(&cond_parts);
        let stored = arr.store(&key, &true_val);
        arr = smt::array_ite(&cond, &stored, &arr);
    }
    Ok(SmtValue::Array(arr))
}

fn encode_prop_finite_set_comp_value(
    enc: PropertyEncodingCtx<'_>,
    var: &str,
    domain: &IRType,
    filter: &IRExpr,
    projection: Option<&IRExpr>,
    ty: &IRType,
) -> Result<SmtValue, String> {
    let mut arr = empty_set_comp_array(enc.vctx, ty)?;
    let true_val = smt::bool_val(true).to_dynamic();
    let values = finite_domain_values_with_payloads(enc.vctx, domain)
        .ok_or_else(|| format!("cannot enumerate {domain:?}"))?;
    for value in values {
        let inner_ctx = enc.property.with_local(var, value.clone());
        let filter_val =
            encode_prop_expr(enc.pool, enc.vctx, enc.defs, &inner_ctx, filter, enc.step)?;
        let (key, constraints) = encode_set_comp_key(
            enc.with_property(&inner_ctx),
            projection,
            value.to_dynamic(),
        )?;
        let cond = set_comp_condition(filter_val, constraints);
        let stored = arr.store(&key, &true_val);
        arr = smt::array_ite(&cond, &stored, &arr);
    }
    Ok(SmtValue::Array(arr))
}

fn empty_set_comp_array(vctx: &VerifyContext, ty: &IRType) -> Result<smt::Array, String> {
    let IRType::Set { element } = ty else {
        return Err(format!("SetComp with non-Set result type: {ty:?}"));
    };
    let result_elem_sort = ir_type_to_prop_sort(vctx, element)?;
    let false_val = smt::bool_val(false).to_dynamic();
    Ok(smt::const_array(&result_elem_sort, &false_val))
}

fn entity_set_comp_sort(
    vctx: &VerifyContext,
    projection: Option<&IRExpr>,
    ty: &IRType,
) -> Result<smt::Sort, String> {
    match (projection, ty) {
        (Some(_), IRType::Set { element }) => Ok(ir_type_to_prop_sort(vctx, element)?),
        (Some(_), _) => Err(format!(
            "projection SetComp with non-Set result type: {ty:?}"
        )),
        (None, _) => Ok(smt::sort_int()),
    }
}

fn encode_set_comp_key(
    enc: PropertyEncodingCtx<'_>,
    projection: Option<&IRExpr>,
    fallback: Dynamic,
) -> Result<(Dynamic, Vec<Bool>), String> {
    let Some(proj_expr) = projection else {
        return Ok((fallback, Vec::new()));
    };
    let (key, constraints) = encode_prop_value_with_choose_constraints(
        enc.pool,
        enc.vctx,
        enc.defs,
        enc.property,
        proj_expr,
        enc.step,
    )?;
    Ok((key.to_dynamic(), constraints))
}

fn set_comp_condition(filter_val: Bool, projection_constraints: Vec<Bool>) -> Bool {
    if projection_constraints.is_empty() {
        filter_val
    } else {
        let mut conjuncts = vec![filter_val];
        conjuncts.extend(projection_constraints);
        bool_and_values(&conjuncts)
    }
}

fn bool_and_values(values: &[Bool]) -> Bool {
    let refs: Vec<&Bool> = values.iter().collect();
    smt::bool_and(&refs)
}

/// Values arrive in domain order. Skip excluded entries entirely, since doing
/// arithmetic with a substitute identity can change the sign of zero.
pub(super) fn fold_float_aggregate(
    kind: crate::ir::types::IRAggKind,
    items: &[(Bool, SmtValue)],
    all_present: bool,
    var: &str,
    body: &IRExpr,
    resolves_to_float: impl Fn(&str) -> bool,
) -> Result<Option<SmtValue>, String> {
    use crate::ir::types::IRAggKind::{Count, Max, Min, Product, Sum};
    if kind == Count {
        return Ok(None);
    }
    if items.is_empty() {
        // Unqualified fields sometimes carry a placeholder type. Never guess
        // the identity of a compound expression from a float input alone.
        let direct =
            matches!(body, IRExpr::Var { name, .. } if name != var && resolves_to_float(name));
        if !direct && !matches!(expr_type(body), Some(IRType::Float)) {
            if super::float_route::expr_uses_float(body)
                || defenv::free_vars(body)
                    .iter()
                    .any(|name| name != var && resolves_to_float(name))
            {
                return Err(
                    "cannot determine float aggregate result type on an empty domain".into(),
                );
            }
            return Ok(None);
        }
    } else if !items
        .iter()
        .any(|(_, value)| matches!(value, SmtValue::Float(_)))
    {
        return Ok(None);
    }
    let (mut acc, rest) = match kind {
        Sum => (smt::float_lit(0.0), items),
        Product => (smt::float_lit(1.0), items),
        Min | Max => {
            let Some(((_, first), rest)) = items.split_first().filter(|_| all_present) else {
                return Err(format!(
                    "float {kind:?} requires a statically nonempty unfiltered domain"
                ));
            };
            (first.clone(), rest)
        }
        Count => return Ok(None),
    };
    for (include, next) in rest {
        let (SmtValue::Float(a), SmtValue::Float(b)) = (&acc, next) else {
            return Err("expected binary64 operands throughout float aggregate".into());
        };
        let value = match kind {
            Sum => smt::float_add(a, b),
            Product => smt::float_mul(a, b),
            Min | Max => {
                // IEEE minimum/maximum propagate either NaN. On equal zeros
                // use structural equality to prefer -0 for min and +0 for max.
                let minimum = kind == Min;
                let better = if minimum {
                    smt::float_lt(b, a)
                } else {
                    smt::float_gt(b, a)
                };
                let nan = smt::bool_not(&smt::float_eq(b, b));
                let zero = smt::float_lit(if minimum { -0.0 } else { 0.0 });
                let tie = smt::bool_and(&[&smt::float_eq(a, b), &smt::smt_eq(next, &zero)?]);
                smt::float_ite(&smt::bool_or(&[&better, &nan, &tie]), b, a)
            }
            Count => return Ok(None),
        };
        acc = SmtValue::Float(smt::float_ite(include, &value, a));
    }
    Ok(Some(acc))
}

fn encode_prop_aggregate_value(
    enc: PropertyEncodingCtx<'_>,
    expr: &IRExpr,
) -> Result<SmtValue, String> {
    match expr {
        IRExpr::Aggregate {
            kind,
            var,
            domain: IRType::Entity { name: entity_name },
            body,
            in_filter,
            ..
        } => encode_aggregate_entity(
            enc,
            *kind,
            var,
            entity_name,
            body,
            in_filter.as_deref(),
            enc.pool.slots_for(entity_name),
        ),
        IRExpr::Aggregate {
            kind,
            var,
            domain,
            body,
            in_filter,
            ..
        } if matches!(domain, IRType::Enum { .. }) && !smt::enum_has_payload(domain) => {
            let values = finite_domain_values(enc.vctx, domain)
                .ok_or_else(|| format!("missing enum constructors for {domain:?}"))?;
            encode_aggregate_finite_values(enc, *kind, var, body, in_filter.as_deref(), &values)
        }
        IRExpr::Aggregate {
            kind,
            var,
            domain: domain @ IRType::Enum { name, .. },
            body,
            in_filter,
            ..
        } if smt::enum_has_payload(domain) => {
            let Some(values) = finite_payload_enum_values(enc.vctx, domain) else {
                return Err(format!(
                    "{kind:?} aggregator over ADT enum `{name}` is not supported — \
                     constructor fields must themselves have finite Bool/enum domains"
                ));
            };
            encode_aggregate_finite_values(enc, *kind, var, body, in_filter.as_deref(), &values)
        }
        IRExpr::Aggregate {
            kind,
            var,
            domain: IRType::Bool,
            body,
            in_filter,
            ..
        } => encode_aggregate_bool(enc, *kind, var, body, in_filter.as_deref()),
        IRExpr::Aggregate { kind, domain, .. } => Err(format!(
            "{kind:?} aggregator over `{domain:?}` domain is not supported — \
             aggregators require a bounded domain (entity pool, fieldless \
             enum, or Bool)"
        )),
        _ => unreachable!("aggregate dispatcher called with non-Aggregate expression"),
    }
}

fn encode_unexpanded_app_error(func: &IRExpr, expr: &IRExpr) -> Result<SmtValue, String> {
    if let IRExpr::Var { name, .. } = func {
        return Err(format!(
            "function `{name}` reached encoding without expansion \
             (should have been caught by pre-validation)"
        ));
    }
    Err(format!(
        "unsupported App expression reached encoding: {expr:?}"
    ))
}

fn encode_prop_match(
    pool: &SlotPool,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    ctx: &PropertyCtx,
    scrut: &SmtValue,
    arms: &[crate::ir::types::IRMatchArm],
    step: usize,
) -> Result<SmtValue, String> {
    if arms.is_empty() {
        return Err("empty match expression".to_owned());
    }

    let mut result: Option<SmtValue> = None;
    for arm in arms.iter().rev() {
        let arm_cond = encode_pattern_cond(scrut, &arm.pattern, &ctx.locals, vctx)?;
        let mut arm_locals = ctx.locals.clone();
        bind_pattern_vars(&arm.pattern, scrut, &mut arm_locals, vctx)?;
        let arm_ctx = property_ctx_with_locals(ctx, arm_locals);

        let full_cond = if let Some(guard) = &arm.guard {
            let guard_bool = encode_prop_expr(pool, vctx, defs, &arm_ctx, guard, step)?;
            smt::bool_and(&[&arm_cond, &guard_bool])
        } else {
            arm_cond.clone()
        };

        // The arm body is only evaluated when the scrutinee matches this arm, so
        // guard obligations recorded inside it (div/mod well-definedness) by the
        // arm discriminator.
        push_path_guard(full_cond.clone());
        let body_result = encode_prop_value(pool, vctx, defs, &arm_ctx, &arm.body, step);
        pop_path_guard();
        let body_val = body_result?;
        result = Some(match result {
            Some(else_val) => encode_ite(&full_cond, &body_val, &else_val)?,
            None => body_val,
        });
    }

    result.ok_or_else(|| "empty match".to_owned())
}

/// Encode cardinality (`#expr`) as a Z3 Int.
///
/// - **Literals** (`SetLit`, `SeqLit`, `MapLit`): compile-time constant.
/// - **Entity set comprehension** `#{ x: E where P(x) }`: exact bounded sum
///   `Σ ite(active[i] ∧ P(i), 1, 0)` over entity slots. This is the primary
///   use case in Abide specs (e.g., `#{ o: Order where o.status == @Pending } > 0`).
/// - **Projection comprehension** `#{ f(x) | x: E where P(x) }`: bounded sum
///   that counts matching slots (may overcount if projection collapses duplicates —
///   sound as upper bound for `> 0` checks, not exact for `== N`).
/// - **Other**: panics (should be caught by `find_unsupported_scene_expr`).
///   encode an aggregate over entity pool slots.
pub(super) fn encode_aggregate_entity(
    enc: PropertyEncodingCtx<'_>,
    kind: crate::ir::types::IRAggKind,
    var: &str,
    entity_name: &str,
    body: &IRExpr,
    in_filter: Option<&IRExpr>,
    n_slots: usize,
) -> Result<SmtValue, String> {
    use crate::ir::types::IRAggKind;

    // Collect per-slot (active_flag, body_value) pairs.
    // When `in_filter` is present, AND the membership predicate with
    // the active flag so only elements in the collection contribute.
    let mut slot_data: Vec<(Bool, SmtValue)> = Vec::new();
    for slot in 0..n_slots {
        let active = enc.pool.active_at(entity_name, slot, enc.step);
        let inner_ctx = enc.property.with_binding(var, entity_name, slot);
        if let Some(SmtValue::Bool(act)) = active {
            // Combine active flag with optional membership filter.
            let effective_active = if let Some(filter_expr) = in_filter {
                let membership = encode_prop_expr(
                    enc.pool,
                    enc.vctx,
                    enc.defs,
                    &inner_ctx,
                    filter_expr,
                    enc.step,
                )?;
                smt::bool_and(&[&act.clone(), &membership])
            } else {
                act.clone()
            };

            if kind == IRAggKind::Count {
                let pred =
                    encode_prop_expr(enc.pool, enc.vctx, enc.defs, &inner_ctx, body, enc.step)?;
                slot_data.push((smt::bool_and(&[&effective_active, &pred]), smt::int_val(1)));
            } else {
                let val =
                    encode_prop_value(enc.pool, enc.vctx, enc.defs, &inner_ctx, body, enc.step)?;
                slot_data.push((effective_active, val));
            }
        }
    }

    if let Some(value) = fold_float_aggregate(kind, &slot_data, false, var, body, |name| {
        matches!(encode_prop_var_value(enc, name), Ok(SmtValue::Float(_)))
    })? {
        return Ok(value);
    }
    match kind {
        IRAggKind::Sum | IRAggKind::Count => {
            // Seed type: from first slot's body value, or from IR body type when no slots.
            let zero = slot_data
                .first()
                .map_or_else(|| agg_zero_from_ir(body), |(_, v)| agg_zero(v));
            let mut acc = zero;
            for (cond, val) in &slot_data {
                let z = agg_zero(val);
                let contrib = smt::binop("OpAdd", &acc, &ite_value(cond, val, &z))?;
                acc = contrib;
            }
            Ok(acc)
        }
        IRAggKind::Product => {
            let one = slot_data
                .first()
                .map_or_else(|| agg_one_from_ir(body), |(_, v)| agg_one(v));
            let mut acc = one;
            for (cond, val) in &slot_data {
                let o = agg_one(val);
                let contrib = smt::binop("OpMul", &acc, &ite_value(cond, val, &o))?;
                acc = contrib;
            }
            Ok(acc)
        }
        IRAggKind::Min | IRAggKind::Max => {
            if slot_data.is_empty() {
                return Err(format!(
                    "{kind:?} over empty entity pool (no slots allocated)"
                ));
            }
            // Build: for each slot, compute ite(active, body, acc) where
            // we chain from the LAST active slot backwards. The result is
            // correct when at least one slot is active; when none are,
            // we return a fresh unconstrained variable (min/max over empty
            // is undefined per ).
            //
            // Track the disjunction of all active flags. If no slot is
            // active at runtime, the result is unconstrained — properties
            // referencing it are neither provable nor disprovable, which
            // matches the "undefined" semantics.
            let is_min = kind == IRAggKind::Min;
            let op = if is_min { "OpLt" } else { "OpGt" };

            // Start with the first slot's value (guarded by its active flag).
            let mut acc = slot_data[0].1.clone();
            let mut any_active = slot_data[0].0.clone();

            for (cond, val) in slot_data.iter().skip(1) {
                let better = smt::binop(op, val, &acc)?.to_bool()?;
                let take = smt::bool_and(&[cond, &better]);
                // If this slot is active and better, take it; if this slot
                // is active but not better, keep acc; if inactive, keep acc.
                acc = ite_value(&take, val, &acc);
                // But if acc was from an inactive slot, any newly active
                // slot should override it unconditionally.
                let first_active = smt::bool_and(&[cond, &smt::bool_not(&any_active)]);
                acc = ite_value(&first_active, val, &acc);
                any_active = smt::bool_or(&[&any_active, cond]);
            }

            // When no slot is active, produce a fresh unconstrained
            // variable matching the body's type so the aggregate is truly
            // undefined (not a sentinel). The name includes entity, var,
            // kind, and step for uniqueness across multiple aggregates.
            let undef_name = format!(
                "__agg_{kind}_{entity_name}_{var}_undef_t{step}",
                kind = if is_min { "min" } else { "max" },
                step = enc.step,
            );
            let undef = match &acc {
                SmtValue::Real(_) => smt::real_var(&undef_name),
                _ => smt::int_var(&undef_name),
            };
            acc = ite_value(&any_active, &acc, &undef);

            Ok(acc)
        }
    }
}

/// encode an aggregate over fieldless-enum variant indices.
/// encode an aggregate over the Bool domain {false, true}.
///
/// Binds the variable as `SmtValue::Bool` (not Int) so that body
/// expressions referencing the variable see a proper Bool value.
pub(super) fn encode_aggregate_bool(
    enc: PropertyEncodingCtx<'_>,
    kind: crate::ir::types::IRAggKind,
    var: &str,
    body: &IRExpr,
    in_filter: Option<&IRExpr>,
) -> Result<SmtValue, String> {
    use crate::ir::types::IRAggKind;

    let bool_vals = [smt::bool_val(false), smt::bool_val(true)];

    // Collect (membership_flag, body_value) pairs, filtering via in_filter.
    // For count, body_value is always int_val(1) and the flag includes the predicate.
    let mut slot_data: Vec<(Bool, SmtValue)> = Vec::new();
    for bv in &bool_vals {
        let inner_ctx = enc.property.with_local(var, bv.clone());
        let mut flag = smt::bool_const(true);
        if let Some(filter_expr) = in_filter {
            let membership = encode_prop_expr(
                enc.pool,
                enc.vctx,
                enc.defs,
                &inner_ctx,
                filter_expr,
                enc.step,
            )?;
            flag = membership;
        }
        if kind == IRAggKind::Count {
            let pred = encode_prop_expr(enc.pool, enc.vctx, enc.defs, &inner_ctx, body, enc.step)?;
            slot_data.push((smt::bool_and(&[&flag, &pred]), smt::int_val(1)));
        } else {
            let val = encode_prop_value(enc.pool, enc.vctx, enc.defs, &inner_ctx, body, enc.step)?;
            slot_data.push((flag, val));
        }
    }

    // Reuse the same fold logic as entity pools.
    if let Some(value) =
        fold_float_aggregate(kind, &slot_data, in_filter.is_none(), var, body, |name| {
            matches!(encode_prop_var_value(enc, name), Ok(SmtValue::Float(_)))
        })?
    {
        return Ok(value);
    }
    match kind {
        IRAggKind::Sum | IRAggKind::Count => {
            let zero = slot_data
                .first()
                .map_or_else(|| agg_zero_from_ir(body), |(_, v)| agg_zero(v));
            let mut acc = zero;
            for (cond, val) in &slot_data {
                let z = agg_zero(val);
                acc = smt::binop("OpAdd", &acc, &ite_value(cond, val, &z))?;
            }
            Ok(acc)
        }
        IRAggKind::Product => {
            let one = slot_data
                .first()
                .map_or_else(|| agg_one_from_ir(body), |(_, v)| agg_one(v));
            let mut acc = one;
            for (cond, val) in &slot_data {
                let o = agg_one(val);
                acc = smt::binop("OpMul", &acc, &ite_value(cond, val, &o))?;
            }
            Ok(acc)
        }
        IRAggKind::Min | IRAggKind::Max => {
            if slot_data.is_empty() {
                return Err(format!("{kind:?} over empty Bool domain"));
            }
            let is_min = kind == IRAggKind::Min;
            let op = if is_min { "OpLt" } else { "OpGt" };
            let mut acc = slot_data[0].1.clone();
            let mut any_active = slot_data[0].0.clone();
            for (cond, val) in slot_data.iter().skip(1) {
                let better = smt::binop(op, val, &acc)?.to_bool()?;
                let take = smt::bool_and(&[cond, &better]);
                acc = ite_value(&take, val, &acc);
                let first_active = smt::bool_and(&[cond, &smt::bool_not(&any_active)]);
                acc = ite_value(&first_active, val, &acc);
                any_active = smt::bool_or(&[&any_active, cond]);
            }
            let undef_name = format!(
                "__agg_{}_bool_{var}_undef_t{step}",
                if is_min { "min" } else { "max" },
                step = enc.step,
            );
            let undef = if ir_expr_is_real(body) {
                smt::real_var(&undef_name)
            } else {
                smt::int_var(&undef_name)
            };
            acc = ite_value(&any_active, &acc, &undef);
            Ok(acc)
        }
    }
}

fn encode_aggregate_finite_values(
    enc: PropertyEncodingCtx<'_>,
    kind: crate::ir::types::IRAggKind,
    var: &str,
    body: &IRExpr,
    in_filter: Option<&IRExpr>,
    values: &[SmtValue],
) -> Result<SmtValue, String> {
    use crate::ir::types::IRAggKind;

    let mut slot_data: Vec<(Bool, SmtValue)> = Vec::new();
    for value in values {
        let inner_ctx = enc.property.with_local(var, value.clone());
        let mut flag = smt::bool_const(true);
        if let Some(filter_expr) = in_filter {
            flag = encode_prop_expr(
                enc.pool,
                enc.vctx,
                enc.defs,
                &inner_ctx,
                filter_expr,
                enc.step,
            )?;
        }
        if kind == IRAggKind::Count {
            let pred = encode_prop_expr(enc.pool, enc.vctx, enc.defs, &inner_ctx, body, enc.step)?;
            slot_data.push((smt::bool_and(&[&flag, &pred]), smt::int_val(1)));
        } else {
            let val = encode_prop_value(enc.pool, enc.vctx, enc.defs, &inner_ctx, body, enc.step)?;
            slot_data.push((flag, val));
        }
    }

    if let Some(value) =
        fold_float_aggregate(kind, &slot_data, in_filter.is_none(), var, body, |name| {
            matches!(encode_prop_var_value(enc, name), Ok(SmtValue::Float(_)))
        })?
    {
        return Ok(value);
    }
    match kind {
        IRAggKind::Sum | IRAggKind::Count => {
            let zero = slot_data
                .first()
                .map_or_else(|| agg_zero_from_ir(body), |(_, v)| agg_zero(v));
            let mut acc = zero;
            for (cond, val) in &slot_data {
                let z = agg_zero(val);
                acc = smt::binop("OpAdd", &acc, &ite_value(cond, val, &z))?;
            }
            Ok(acc)
        }
        IRAggKind::Product => {
            let one = slot_data
                .first()
                .map_or_else(|| agg_one_from_ir(body), |(_, v)| agg_one(v));
            let mut acc = one;
            for (cond, val) in &slot_data {
                let o = agg_one(val);
                acc = smt::binop("OpMul", &acc, &ite_value(cond, val, &o))?;
            }
            Ok(acc)
        }
        IRAggKind::Min | IRAggKind::Max => {
            if slot_data.is_empty() {
                return Err(format!("{kind:?} over empty finite domain"));
            }
            let is_min = kind == IRAggKind::Min;
            let op = if is_min { "OpLt" } else { "OpGt" };
            let mut acc = slot_data[0].1.clone();
            let mut any_active = slot_data[0].0.clone();
            for (cond, val) in slot_data.iter().skip(1) {
                let better = smt::binop(op, val, &acc)?.to_bool()?;
                let take = smt::bool_and(&[cond, &better]);
                acc = ite_value(&take, val, &acc);
                let first_active = smt::bool_and(&[cond, &smt::bool_not(&any_active)]);
                acc = ite_value(&first_active, val, &acc);
                any_active = smt::bool_or(&[&any_active, cond]);
            }
            let undef_name = format!(
                "__agg_{}_finite_{var}_undef_t{step}",
                if is_min { "min" } else { "max" },
                step = enc.step,
            );
            let undef = if ir_expr_is_real(body) {
                smt::real_var(&undef_name)
            } else {
                smt::int_var(&undef_name)
            };
            Ok(ite_value(&any_active, &acc, &undef))
        }
    }
}

/// Return the additive identity (0) matching the type of `sample`.
pub(super) fn agg_zero(sample: &SmtValue) -> SmtValue {
    match sample {
        SmtValue::Real(_) => smt::real_val(0, 1),
        _ => smt::int_val(0),
    }
}

/// Return the multiplicative identity (1) matching the type of `sample`.
pub(super) fn agg_one(sample: &SmtValue) -> SmtValue {
    match sample {
        SmtValue::Real(_) => smt::real_val(1, 1),
        _ => smt::int_val(1),
    }
}

/// Typed zero for an aggregate, inferred from the IR body expression.
pub(super) fn agg_zero_from_ir(body: &IRExpr) -> SmtValue {
    if ir_expr_is_real(body) {
        smt::real_val(0, 1)
    } else {
        smt::int_val(0)
    }
}

/// Typed one for an aggregate, inferred from the IR body expression.
pub(super) fn agg_one_from_ir(body: &IRExpr) -> SmtValue {
    if ir_expr_is_real(body) {
        smt::real_val(1, 1)
    } else {
        smt::int_val(1)
    }
}

/// Check if an IR expression produces a Real type by inspecting
/// the type annotation on its outermost node (when available).
pub(super) fn ir_expr_is_real(expr: &IRExpr) -> bool {
    use crate::ir::types::IRType;
    matches!(
        expr,
        IRExpr::Lit {
            ty: IRType::Real,
            ..
        } | IRExpr::Var {
            ty: IRType::Real,
            ..
        } | IRExpr::BinOp {
            ty: IRType::Real,
            ..
        } | IRExpr::UnOp {
            ty: IRType::Real,
            ..
        } | IRExpr::Field {
            ty: IRType::Real,
            ..
        }
    )
}

pub(super) fn ite_value(cond: &Bool, then_val: &SmtValue, else_val: &SmtValue) -> SmtValue {
    match (then_val, else_val) {
        (SmtValue::Int(t), SmtValue::Int(e)) => SmtValue::Int(smt::int_ite(cond, t, e)),
        (SmtValue::Real(t), SmtValue::Real(e)) => SmtValue::Real(smt::real_ite(cond, t, e)),
        (SmtValue::Float(t), SmtValue::Float(e)) => SmtValue::Float(smt::float_ite(cond, t, e)),
        (SmtValue::Bool(t), SmtValue::Bool(e)) => SmtValue::Bool(smt::bool_ite(cond, t, e)),
        // Mixed types should not occur after type checking.
        _ => panic!("ite_value: mismatched SmtValue types"),
    }
}

pub(super) fn encode_card(
    pool: &SlotPool,
    vctx: &VerifyContext,
    defs: &defenv::DefEnv,
    ctx: &PropertyCtx,
    inner: &IRExpr,
    step: usize,
) -> Result<SmtValue, String> {
    if let Some(count) = collections::finite_literal_cardinality(inner) {
        return collections::count_value(count);
    }

    match inner {
        IRExpr::SetLit { .. } | IRExpr::SeqLit { .. } | IRExpr::MapLit { .. } => {
            collections::encode_literal_count(inner, |expr| {
                encode_prop_value(pool, vctx, defs, ctx, expr, step)
            })
        }
        IRExpr::SetComp {
            var,
            source: Some(source),
            filter,
            projection,
            ..
        } => {
            let elements = finite_sourced_set_comp_elements(source)?;
            collections::encode_unique_projected_cardinality(elements.iter(), |element_expr| {
                let value = encode_prop_value(pool, vctx, defs, ctx, element_expr, step)?;
                let inner_ctx = ctx.with_local(var, value.clone());
                let filter_val = encode_prop_expr(pool, vctx, defs, &inner_ctx, filter, step)?;
                let (key, projection_constraints) = if let Some(projection) = projection {
                    encode_prop_value_with_choose_constraints(
                        pool, vctx, defs, &inner_ctx, projection, step,
                    )?
                } else {
                    (value, vec![])
                };
                Ok((set_comp_condition(filter_val, projection_constraints), key))
            })
        }
        IRExpr::SetComp {
            var,
            domain,
            source: None,
            filter,
            projection,
            ..
        } if finite_domain_values_with_payloads(vctx, domain).is_some() => {
            collections::encode_unique_projected_cardinality(
                finite_domain_values_with_payloads(vctx, domain)
                    .ok_or_else(|| format!("cannot enumerate {domain:?}"))?,
                |value| {
                    let inner_ctx = ctx.with_local(var, value.clone());
                    let filter_val = encode_prop_expr(pool, vctx, defs, &inner_ctx, filter, step)?;
                    let (key, projection_constraints) = if let Some(projection) = projection {
                        encode_prop_value_with_choose_constraints(
                            pool, vctx, defs, &inner_ctx, projection, step,
                        )?
                    } else {
                        (value, vec![])
                    };
                    Ok((set_comp_condition(filter_val, projection_constraints), key))
                },
            )
        }
        // Entity-domain set comprehension: bounded sum over slots
        IRExpr::SetComp {
            var,
            domain: IRType::Entity { name: entity_name },
            filter,
            projection,
            ..
        } => {
            let n_slots = pool.slots_for(entity_name);
            let mut sum_terms: Vec<Int> = Vec::new();
            let mut prior_keys: Vec<(SmtValue, Bool)> = Vec::new();
            let one = smt::int_lit(1);
            let zero = smt::int_lit(0);

            for slot in 0..n_slots {
                let is_active = match pool.active_at(entity_name, slot, step) {
                    Some(SmtValue::Bool(act)) => act.clone(),
                    _ => continue,
                };
                let inner_ctx = ctx.with_binding(var, entity_name, slot);
                let filter_val = encode_prop_expr(pool, vctx, defs, &inner_ctx, filter, step)?;
                let (key, projection_constraints) = if let Some(projection) = projection {
                    encode_prop_value_with_choose_constraints(
                        pool, vctx, defs, &inner_ctx, projection, step,
                    )?
                } else {
                    // abide-audit: allow-silent-fallback -- bounded count or slot conversion intentionally collapses invalid capacity to zero
                    (smt::int_val(i64::try_from(slot).unwrap_or(0)), vec![])
                };
                let mut cond_parts = vec![is_active, filter_val];
                cond_parts.extend(projection_constraints);
                let refs: Vec<&Bool> = cond_parts.iter().collect();
                let include_raw = smt::bool_and(&refs);
                let mut include_once = include_raw.clone();
                for (prior_key, prior_filter) in &prior_keys {
                    let same_key = smt::smt_eq(&key, prior_key)?;
                    let prior_included_same_key = smt::bool_and(&[prior_filter, &same_key]);
                    include_once =
                        smt::bool_and(&[&include_once, &smt::bool_not(&prior_included_same_key)]);
                }
                sum_terms.push(smt::int_ite(&include_once, &one, &zero));
                prior_keys.push((key, include_raw));
            }

            if sum_terms.is_empty() {
                return Ok(smt::int_val(0));
            }
            let refs: Vec<&Int> = sum_terms.iter().collect();
            Ok(SmtValue::Int(smt::int_add(&refs)))
        }
        _ => {
            if let Some(IRType::Seq { element }) = expr_type(inner) {
                let seq = encode_prop_value(pool, vctx, defs, ctx, inner, step)?;
                smt::seq_length(&seq, element)
            } else {
                Err(format!("unsupported cardinality expression: {inner:?}"))
            }
        }
    }
}

#[cfg(test)]
#[allow(clippy::needless_borrows_for_generic_args)]
mod tests {
    use super::*;
    use crate::ir::types::{
        IREntity, IRField, IRFunction, IRMatchArm, IRPattern, IRProgram, IRSystem, IRType,
        IRTypeEntry, IRVariant, IRVariantField, LitVal,
    };
    use crate::verify::harness::create_slot_pool;
    use crate::verify::unsupported_corpus;

    fn empty_ir() -> IRProgram {
        IRProgram {
            interfaces: vec![],
            types: vec![],
            constants: vec![],
            functions: vec![],
            entities: vec![],
            systems: vec![],
            verifies: vec![],
            theorems: vec![],
            axioms: vec![],
            lemmas: vec![],
            scenes: vec![],
        }
    }

    fn empty_pool() -> SlotPool {
        let scopes = HashMap::new();
        create_slot_pool(&[], &scopes, 0).expect("empty test pool")
    }

    #[test]
    fn sequence_membership_has_boolean_semantics_in_assertions_and_guards() {
        let ir = empty_ir();
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let pool = empty_pool();
        let member = IRExpr::BinOp {
            op: "OpSeqContains".into(),
            left: Box::new(IRExpr::SeqLit {
                elements: vec![bool_literal(true)],
                ty: IRType::Seq {
                    element: Box::new(IRType::Bool),
                },
                span: None,
            }),
            right: Box::new(bool_literal(true)),
            ty: IRType::Bool,
            span: None,
        };
        let assertion =
            encode_property_at_step(&pool, &vctx, &defs, &member, 0, &HashMap::new(), &[]);
        let guard = crate::verify::harness::try_encode_guard_expr(
            &pool,
            &vctx,
            &member,
            &HashMap::new(),
            &HashMap::new(),
            0,
        );
        assert!(
            assertion.is_ok() && guard.is_ok(),
            "{assertion:?} {guard:?}"
        );
        for value in [assertion.unwrap(), guard.unwrap()] {
            let solver = AbideSolver::new();
            solver.assert(smt::bool_not(&value));
            assert_eq!(solver.check(), smt::SatResult::Unsat);
        }
    }

    #[test]
    fn inactive_entity_quantifier_does_not_evaluate_its_map_read() {
        let entity = make_order_entity();
        let ir = empty_ir();
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let pool =
            create_slot_pool(&[entity], &HashMap::from([("Order".to_owned(), 1)]), 0).unwrap();
        let property = IRExpr::Forall {
            var: "o".to_owned(),
            domain: IRType::Entity {
                name: "Order".to_owned(),
            },
            body: Box::new(IRExpr::Index {
                map: Box::new(IRExpr::MapLit {
                    entries: vec![],
                    ty: IRType::Map {
                        key: Box::new(IRType::Bool),
                        value: Box::new(IRType::Bool),
                    },
                    span: None,
                }),
                key: Box::new(bool_literal(true)),
                ty: IRType::Bool,
                span: None,
            }),
            span: None,
        };
        let active = pool.active_at("Order", 0, 0).unwrap().to_bool().unwrap();
        let check = |active_slot| {
            let solver = AbideSolver::new();
            solver.assert(if active_slot {
                active.clone()
            } else {
                smt::bool_not(&active)
            });
            PropertyCtx::new().at_reached_state(&solver, |ctx| {
                encode_prop_expr(&pool, &vctx, &defs, ctx, &property, 0)
            })
        };
        check(false).expect("the quantified domain is empty");
        let error = check(true).unwrap_err();
        assert!(error.starts_with(super::super::call_domains::ABSENT_MAP_KEY));
        assert!(error.contains("map literal[true] at state 0"), "{error}");
    }

    fn make_order_entity() -> IREntity {
        IREntity {
            name: "Order".to_owned(),
            fields: vec![IRField {
                is_identity: false,
                name: "status".to_owned(),
                ty: IRType::Int,
                default: None,
                initial_constraint: None,
            }],
            transitions: vec![],
            derived_fields: vec![],
            invariants: vec![],
            fsm_decls: vec![],
        }
    }

    #[test]
    fn property_field_receivers_do_not_fall_back_to_another_binding() {
        let entity = make_order_entity();
        let ir = IRProgram {
            entities: vec![entity.clone()],
            ..empty_ir()
        };
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let pool = create_slot_pool(&[entity], &HashMap::from([("Order".to_owned(), 2)]), 0)
            .expect("valid test encoding");
        let ctx = PropertyCtx::new().with_binding("known", "Order", 1);
        let receiver = |name: &str| IRExpr::Var {
            name: name.to_owned(),
            ty: IRType::Entity {
                name: "Order".to_owned(),
            },
            span: None,
        };
        let project = |recv| IRExpr::Field {
            expr: Box::new(recv),
            field: "status".to_owned(),
            ty: IRType::Int,
            span: None,
        };
        let unknown = project(receiver("outsider"));
        let err = encode_prop_value_with_ctx(&pool, &vctx, &defs, &ctx, &unknown, 0)
            .expect_err("outsider.status must not become known.status");
        assert!(err.contains("outsider"), "{err}");

        let computed = project(IRExpr::IfElse {
            cond: Box::new(IRExpr::Lit {
                value: LitVal::Bool { value: true },
                ty: IRType::Bool,
                span: None,
            }),
            then_body: Box::new(receiver("known")),
            else_body: Some(Box::new(receiver("outsider"))),
            span: None,
        });
        let err = encode_prop_value_with_ctx(&pool, &vctx, &defs, &ctx, &computed, 0)
            .expect_err("computed receiver must not be ignored");
        assert!(err.contains("unsupported field receiver"), "{err}");

        // Explicit known receivers and ordinary implicit field access still
        // select the intended slot, even when another slot has the same field.
        for expr in [
            project(receiver("known")),
            IRExpr::Var {
                name: "status".to_owned(),
                ty: IRType::Int,
                span: None,
            },
        ] {
            let (value, obligations) =
                encode_prop_value_with_ctx(&pool, &vctx, &defs, &ctx, &expr, 0)
                    .expect("supported field access");
            let solver = AbideSolver::new();
            for obligation in obligations {
                solver.assert(&obligation);
            }
            solver.assert(
                &smt::smt_eq(
                    pool.field_at("Order", 0, "status", 0).unwrap(),
                    &smt::int_val(3),
                )
                .unwrap(),
            );
            solver.assert(
                &smt::smt_eq(
                    pool.field_at("Order", 1, "status", 0).unwrap(),
                    &smt::int_val(7),
                )
                .unwrap(),
            );
            solver.assert(&smt::bool_not(
                &smt::smt_eq(&value, &smt::int_val(7)).unwrap(),
            ));
            assert_eq!(solver.check(), SatResult::Unsat);
        }
    }

    #[test]
    fn precondition_obligation_tracking_reports_violations() {
        clear_prop_precondition_obligations();
        record_prop_precondition_obligation(smt::bool_const(true), "ok".to_owned());
        assert_eq!(check_prop_precondition_obligations(), None);

        clear_prop_precondition_obligations();
        record_prop_precondition_obligation(smt::bool_const(false), "bad".to_owned());
        let err = check_prop_precondition_obligations().expect("expected violation");
        assert!(err.contains("bad"));
        assert!(take_prop_precondition_obligations().is_empty());
    }

    #[test]
    fn property_literal_encoding_distinguishes_string_literals() {
        let good = encode_prop_lit_value(&LitVal::Str {
            value: "good".to_owned(),
        })
        .expect("good string literal");
        let bad = encode_prop_lit_value(&LitVal::Str {
            value: "bad".to_owned(),
        })
        .expect("bad string literal");

        assert_eq!(
            good.as_int().expect("good string int").as_i64(),
            Some(crate::verify::literal::string_literal_id("good"))
        );
        assert_eq!(
            bad.as_int().expect("bad string int").as_i64(),
            Some(crate::verify::literal::string_literal_id("bad"))
        );
        assert_ne!(
            good.as_int().expect("good string int").as_i64(),
            bad.as_int().expect("bad string int").as_i64()
        );
    }

    #[test]
    fn property_ctx_builders_preserve_and_extend_bindings() {
        let mut ranges = HashMap::new();
        ranges.insert(
            "orders".to_owned(),
            crate::verify::scope::VerifyStoreRange {
                entity_type: "Order".to_owned(),
                start_slot: 2,
                min_active: 0,
                slot_count: 3,
            },
        );
        let mut given = HashMap::new();
        given.insert("g".to_owned(), ("Order".to_owned(), 4usize));

        let systems = vec![
            IRSystem {
                name: "UI".to_owned(),
                store_params: vec![],
                fields: vec![
                    IRField {
                        is_identity: false,
                        name: "screen".to_owned(),
                        ty: IRType::Int,
                        default: None,
                        initial_constraint: None,
                    },
                    IRField {
                        is_identity: false,
                        name: "ui.screen".to_owned(),
                        ty: IRType::Int,
                        default: None,
                        initial_constraint: None,
                    },
                ],
                entities: vec![],
                commands: vec![],
                actions: vec![],
                fsm_decls: vec![],
                derived_fields: vec![],
                invariants: vec![],
                queries: vec![],
                preds: vec![],
                let_bindings: vec![],
                procs: vec![],
            },
            IRSystem {
                name: "Other".to_owned(),
                store_params: vec![],
                fields: vec![IRField {
                    is_identity: false,
                    name: "screen".to_owned(),
                    ty: IRType::Int,
                    default: None,
                    initial_constraint: None,
                }],
                entities: vec![],
                commands: vec![],
                actions: vec![],
                fsm_decls: vec![],
                derived_fields: vec![],
                invariants: vec![],
                queries: vec![],
                preds: vec![],
                let_bindings: vec![],
                procs: vec![],
            },
        ];

        let ctx = PropertyCtx::new()
            .with_store_ranges(ranges)
            .with_binding("o", "Order", 1)
            .with_given_bindings(&given)
            .with_local("n", smt::int_val(7))
            .with_system_fields(&systems);

        assert_eq!(ctx.bindings.get("o"), Some(&("Order".to_owned(), 1)));
        assert_eq!(ctx.bindings.get("g"), Some(&("Order".to_owned(), 4)));
        assert!(matches!(ctx.locals.get("n"), Some(SmtValue::Int(_))));
        assert_eq!(ctx.store_ranges["orders"].start_slot, 2);
        for owner in ["UI", "Other"] {
            assert_eq!(
                ctx.system_fields
                    .get(&format!("{owner}::screen"))
                    .map(String::as_str),
                Some(owner)
            );
        }
        assert!(!ctx.system_fields.contains_key("Other::ui.screen"));
        assert_eq!(
            ctx.system_fields.get("screen").map(String::as_str),
            Some("")
        );
        assert_eq!(
            ctx.system_fields.get("ui.screen").map(String::as_str),
            Some("UI")
        );
        assert_eq!(
            ctx.system_struct_bases.get("ui").map(String::as_str),
            Some("UI")
        );
    }

    #[test]
    fn property_encoder_rejects_future_temporal_fallbacks() {
        let ir = empty_ir();
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let pool = empty_pool();
        let ctx = PropertyCtx::new();
        let true_expr = IRExpr::Lit {
            ty: IRType::Bool,
            value: LitVal::Bool { value: true },
            span: None,
        };
        let eventually = IRExpr::Eventually {
            body: Box::new(true_expr.clone()),
            span: None,
        };
        let until = IRExpr::Until {
            left: Box::new(true_expr.clone()),
            right: Box::new(true_expr),
            span: None,
        };

        let eventual_err = encode_prop_expr(&pool, &vctx, &defs, &ctx, &eventually, 0)
            .expect_err("eventually must not be weakened in property fallback");
        assert!(
            eventual_err.contains("future-time temporal"),
            "{eventual_err}"
        );
        let until_err = encode_prop_expr(&pool, &vctx, &defs, &ctx, &until, 0)
            .expect_err("until must not be weakened in property fallback");
        assert!(until_err.contains("future-time temporal"), "{until_err}");
    }

    #[test]
    fn property_encoder_rejects_shared_unsupported_ir_corpus() {
        let ir = empty_ir();
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let pool = empty_pool();
        let ctx = PropertyCtx::new();

        for case in unsupported_corpus::pure_expression_rejection_cases() {
            encode_prop_expr(&pool, &vctx, &defs, &ctx, &case.expr, 0).expect_err(
                "unsupported property corpus case must not encode to a successful SMT bool",
            );
        }
    }

    #[test]
    fn primed_property_uses_each_transition_once_without_terminal_padding() {
        for depth in [0, 1, 3] {
            let ir = super::super::tests::lower_source_file("edges.ab", &format!(
                "system S {{ n:int = 0; command inc() = {{ n' = n + 1; }} }}
                verify v [depth: {depth}] {{ assume {{ let s = S {{}}; no stutter; }} assert always n' == n+1; }}"
            ));
            let vctx = VerifyContext::from_ir(&ir);
            let defs = defenv::DefEnv::from_ir(&ir);
            let systems = &ir.systems;
            let pool =
                crate::verify::create_slot_pool_with_systems(&[], &HashMap::new(), depth, systems)
                    .unwrap();
            let claim = &ir.verifies[0].asserts[0];
            let IRExpr::Always { body, .. } = claim else {
                panic!("{claim:?}")
            };
            let ranges = HashMap::new();
            let all = encode_step_properties_all_steps(
                &pool,
                &vctx,
                &defs,
                std::slice::from_ref(body.as_ref()),
                depth,
                &PropertyCtx::for_verify(&ranges, systems, &[]).unwrap(),
            )
            .unwrap();
            let suffix =
                encode_property_at_step(&pool, &vctx, &defs, claim, 0, &ranges, systems).unwrap();
            for encoded in [all, suffix] {
                for bad_edge in 0..=depth {
                    let solver = AbideSolver::new();
                    for t in 0..=depth {
                        let n = pool.system_field_at("S", "n", t).unwrap();
                        solver.assert(
                            smt::smt_eq(
                                n,
                                &smt::int_val(
                                    i64::try_from(t + usize::from(t > bad_edge)).unwrap(),
                                ),
                            )
                            .unwrap(),
                        );
                    }
                    if bad_edge == depth {
                        solver.assert(smt::bool_not(&encoded));
                    } else {
                        solver.assert(&encoded);
                    }
                    assert_eq!(
                        solver.check(),
                        SatResult::Unsat,
                        "depth {depth}, edge {bad_edge}"
                    );
                }
            }
        }
    }

    #[test]
    fn property_encoder_expands_nested_always_over_bounded_suffix() {
        let entity = IREntity {
            name: "Flag".to_owned(),
            fields: vec![IRField {
                is_identity: false,
                name: "ok".to_owned(),
                ty: IRType::Bool,
                default: None,
                initial_constraint: None,
            }],
            transitions: vec![],
            derived_fields: vec![],
            invariants: vec![],
            fsm_decls: vec![],
        };
        let ir = IRProgram {
            entities: vec![entity.clone()],
            ..empty_ir()
        };
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let pool = create_slot_pool(
            std::slice::from_ref(&entity),
            &HashMap::from([("Flag".to_owned(), 1_usize)]),
            1,
        )
        .expect("valid test encoding");
        let ctx = PropertyCtx::new().with_binding("flag", "Flag", 0);
        let nested_always = IRExpr::Always {
            body: Box::new(IRExpr::Var {
                name: "ok".to_owned(),
                ty: IRType::Bool,
                span: None,
            }),
            span: None,
        };

        let encoded = encode_prop_expr(&pool, &vctx, &defs, &ctx, &nested_always, 0)
            .expect("nested always suffix");
        let ok_0 = pool
            .field_at("Flag", 0, "ok", 0)
            .and_then(|value| value.as_bool().ok())
            .expect("ok at step 0");
        let ok_1 = pool
            .field_at("Flag", 0, "ok", 1)
            .and_then(|value| value.as_bool().ok())
            .expect("ok at step 1");
        let solver = AbideSolver::new();
        solver.assert(&encoded);
        solver.assert(ok_0);
        solver.assert(smt::bool_not(ok_1));

        assert_eq!(
            solver.check(),
            SatResult::Unsat,
            "nested always at step 0 must constrain all future bounded steps"
        );
    }

    #[test]
    fn float_aggregate_encoders_keep_empty_identities_and_ieee_results() {
        use crate::ir::types::IRAggKind;
        use crate::verify::encode::{encode_pure_aggregate, PureEncodingScope};
        let ir = empty_ir();
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let ctx = PropertyCtx::new();
        let pool = empty_pool();
        let env = HashMap::new();
        let enc = PropertyEncodingCtx {
            pool: &pool,
            vctx: &vctx,
            defs: &defs,
            property: &ctx,
            step: 0,
        };
        let scope = PureEncodingScope {
            env: &env,
            vctx: &vctx,
            defs: &defs,
            precheck: None,
        };
        let empty_enum = IRType::Enum {
            name: "Empty".to_owned(),
            variants: vec![],
        };
        for kind in [
            IRAggKind::Sum,
            IRAggKind::Product,
            IRAggKind::Min,
            IRAggKind::Max,
        ] {
            for value in [0.1 + 0.2, f64::NAN, -0.0] {
                let body = IRExpr::Lit {
                    ty: IRType::Float,
                    value: LitVal::Float { value },
                    span: None,
                };
                let results = [
                    encode_aggregate_entity(enc, kind, "x", "Empty", &body, None, 0),
                    encode_aggregate_finite_values(enc, kind, "x", &body, None, &[]),
                    encode_aggregate_bool(enc, kind, "x", &body, None),
                    encode_pure_aggregate(kind, "x", &empty_enum, &body, None, scope),
                    encode_pure_aggregate(kind, "x", &IRType::Bool, &body, None, scope),
                ];
                for (index, result) in results.into_iter().enumerate() {
                    let empty = matches!(index, 0 | 1 | 3);
                    let expected = match kind {
                        IRAggKind::Sum if empty => 0.0,
                        IRAggKind::Product if empty => 1.0,
                        IRAggKind::Sum => 0.0 + value + value,
                        IRAggKind::Product => value * value,
                        _ if empty => {
                            assert!(
                                matches!(&result, Err(reason) if reason.contains("nonempty")),
                                "{result:?}"
                            );
                            continue;
                        }
                        _ => value,
                    };
                    let actual = result.unwrap();
                    assert!(matches!(&actual, SmtValue::Float(_)));
                    let solver = AbideSolver::new();
                    solver.assert(smt::bool_not(
                        &smt::smt_eq(&actual, &smt::float_lit(expected)).unwrap(),
                    ));
                    assert_eq!(solver.check(), SatResult::Unsat, "{kind:?} {index} {value}");
                }
            }
        }
    }

    #[test]
    fn float_aggregate_uses_resolved_binding_with_placeholder_ir_type() {
        use crate::ir::types::IRAggKind;
        use crate::verify::encode::{encode_pure_aggregate, PureEncodingScope};
        let ir = empty_ir();
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let ctx = PropertyCtx::new().with_local("x", smt::float_var("aggregate_x"));
        let pool = empty_pool();
        let env = HashMap::from([("x".to_owned(), smt::float_var("aggregate_x"))]);
        let body = IRExpr::Var {
            name: "x".to_owned(),
            ty: IRType::Int,
            span: None,
        };
        let empty_enum = IRType::Enum {
            name: "Empty".to_owned(),
            variants: vec![],
        };
        let enc = PropertyEncodingCtx {
            pool: &pool,
            vctx: &vctx,
            defs: &defs,
            property: &ctx,
            step: 0,
        };
        let scope = PureEncodingScope {
            env: &env,
            vctx: &vctx,
            defs: &defs,
            precheck: None,
        };
        for result in [
            encode_aggregate_finite_values(enc, IRAggKind::Sum, "b", &body, None, &[]),
            encode_pure_aggregate(IRAggKind::Sum, "b", &empty_enum, &body, None, scope),
        ] {
            let actual = result.unwrap();
            assert!(matches!(&actual, SmtValue::Float(_)));
            let solver = AbideSolver::new();
            solver.assert(smt::bool_not(
                &smt::smt_eq(&actual, &smt::float_lit(0.0)).unwrap(),
            ));
            assert_eq!(solver.check(), SatResult::Unsat);
        }
    }

    #[test]
    fn aggregate_helpers_cover_numeric_shapes() {
        assert!(matches!(agg_zero(&smt::int_val(3)), SmtValue::Int(_)));
        assert!(matches!(agg_one(&smt::int_val(3)), SmtValue::Int(_)));
        assert!(matches!(agg_zero(&smt::real_val(3, 1)), SmtValue::Real(_)));
        assert!(matches!(agg_one(&smt::real_val(3, 1)), SmtValue::Real(_)));

        let int_expr = IRExpr::Lit {
            ty: IRType::Int,
            value: LitVal::Int { value: 1 },
            span: None,
        };
        let real_expr = IRExpr::Lit {
            ty: IRType::Real,
            value: LitVal::Real {
                value: "1.0".parse().unwrap(),
            },
            span: None,
        };
        assert!(!ir_expr_is_real(&int_expr));
        assert!(ir_expr_is_real(&real_expr));
        assert!(matches!(agg_zero_from_ir(&int_expr), SmtValue::Int(_)));
        assert!(matches!(agg_one_from_ir(&int_expr), SmtValue::Int(_)));
        assert!(matches!(agg_zero_from_ir(&real_expr), SmtValue::Real(_)));
        assert!(matches!(agg_one_from_ir(&real_expr), SmtValue::Real(_)));

        let cond = smt::bool_const(true);
        assert!(matches!(
            ite_value(&cond, &smt::int_val(1), &smt::int_val(2)),
            SmtValue::Int(_)
        ));
        assert!(matches!(
            ite_value(&cond, &smt::bool_val(true), &smt::bool_val(false)),
            SmtValue::Bool(_)
        ));
        assert!(matches!(
            ite_value(&cond, &smt::real_val(1, 1), &smt::real_val(2, 1)),
            SmtValue::Real(_)
        ));

        let ir = empty_ir();
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let ctx = PropertyCtx::new();
        let pool = empty_pool();
        let bool_var = IRExpr::Var {
            name: "b".to_owned(),
            ty: IRType::Bool,
            span: None,
        };
        let bool_count = encode_aggregate_bool(
            PropertyEncodingCtx {
                pool: &pool,
                vctx: &vctx,
                defs: &defs,
                property: &ctx,
                step: 0,
            },
            crate::ir::types::IRAggKind::Count,
            "b",
            &bool_var,
            None,
        )
        .expect("bool count");
        let solver = AbideSolver::new();
        solver.assert(&smt::bool_not(&smt::int_eq(
            bool_count.as_int().expect("count int"),
            &smt::int_lit(1),
        )));
        assert_eq!(solver.check(), SatResult::Unsat);

        let bool_max_body = IRExpr::IfElse {
            cond: Box::new(bool_var),
            then_body: Box::new(IRExpr::Lit {
                ty: IRType::Int,
                value: LitVal::Int { value: 2 },
                span: None,
            }),
            else_body: Some(Box::new(IRExpr::Lit {
                ty: IRType::Int,
                value: LitVal::Int { value: 1 },
                span: None,
            })),
            span: None,
        };
        let bool_max = encode_aggregate_bool(
            PropertyEncodingCtx {
                pool: &pool,
                vctx: &vctx,
                defs: &defs,
                property: &ctx,
                step: 0,
            },
            crate::ir::types::IRAggKind::Max,
            "b",
            &bool_max_body,
            None,
        )
        .expect("bool max");
        let solver = AbideSolver::new();
        solver.assert(&smt::bool_not(&smt::int_eq(
            bool_max.as_int().expect("max int"),
            &smt::int_lit(2),
        )));
        assert_eq!(solver.check(), SatResult::Unsat);
    }

    #[test]
    fn encode_prop_expr_with_ctx_supports_finite_payload_enum_aggregates() {
        let decision_ty = IRType::Enum {
            name: "Decision".to_owned(),
            variants: vec![
                IRVariant {
                    name: "Accept".to_owned(),
                    fields: vec![IRVariantField {
                        name: "allowed".to_owned(),
                        ty: IRType::Bool,
                    }],
                },
                IRVariant::simple("Reject"),
            ],
        };
        let ir = IRProgram {
            interfaces: vec![],
            types: vec![IRTypeEntry {
                name: "Decision".to_owned(),
                ty: decision_ty.clone(),
            }],
            ..empty_ir()
        };
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let ctx = PropertyCtx::new();
        let pool = empty_pool();
        let property = IRExpr::BinOp {
            op: "OpEq".to_owned(),
            left: Box::new(IRExpr::Aggregate {
                kind: crate::ir::types::IRAggKind::Count,
                var: "d".to_owned(),
                domain: decision_ty.clone(),
                body: Box::new(IRExpr::BinOp {
                    op: "OpEq".to_owned(),
                    left: Box::new(IRExpr::Var {
                        name: "d".to_owned(),
                        ty: decision_ty.clone(),
                        span: None,
                    }),
                    right: Box::new(IRExpr::Ctor {
                        enum_name: "Decision".to_owned(),
                        ctor: "Reject".to_owned(),
                        args: vec![],
                        span: None,
                    }),
                    ty: IRType::Bool,
                    span: None,
                }),
                in_filter: None,
                span: None,
            }),
            right: Box::new(IRExpr::Lit {
                ty: IRType::Int,
                value: LitVal::Int { value: 1 },
                span: None,
            }),
            ty: IRType::Bool,
            span: None,
        };

        let encoded = encode_prop_expr_with_ctx(&pool, &vctx, &defs, &ctx, &property, 0)
            .expect("finite payload enum aggregate should encode");
        let solver = AbideSolver::new();
        solver.assert(smt::bool_not(&encoded));
        assert_eq!(solver.check(), SatResult::Unsat);
    }

    #[test]
    fn encode_prop_expr_with_ctx_supports_finite_payload_enum_setcomp_values_and_cardinality() {
        let decision_ty = IRType::Enum {
            name: "Decision".to_owned(),
            variants: vec![
                IRVariant {
                    name: "Accept".to_owned(),
                    fields: vec![IRVariantField {
                        name: "allowed".to_owned(),
                        ty: IRType::Bool,
                    }],
                },
                IRVariant::simple("Reject"),
            ],
        };
        let ir = IRProgram {
            interfaces: vec![],
            types: vec![IRTypeEntry {
                name: "Decision".to_owned(),
                ty: decision_ty.clone(),
            }],
            ..empty_ir()
        };
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let ctx = PropertyCtx::new();
        let pool = empty_pool();
        let reject = IRExpr::Ctor {
            enum_name: "Decision".to_owned(),
            ctor: "Reject".to_owned(),
            args: vec![],
            span: None,
        };
        let reject_set = IRExpr::SetComp {
            var: "d".to_owned(),
            domain: decision_ty.clone(),
            source: None,
            filter: Box::new(IRExpr::BinOp {
                op: "OpEq".to_owned(),
                left: Box::new(IRExpr::Var {
                    name: "d".to_owned(),
                    ty: decision_ty.clone(),
                    span: None,
                }),
                right: Box::new(reject.clone()),
                ty: IRType::Bool,
                span: None,
            }),
            projection: None,
            ty: IRType::Set {
                element: Box::new(decision_ty),
            },
            span: None,
        };
        let member_property = IRExpr::Index {
            map: Box::new(reject_set.clone()),
            key: Box::new(reject),
            ty: IRType::Bool,
            span: None,
        };
        let card_property = IRExpr::BinOp {
            op: "OpEq".to_owned(),
            left: Box::new(IRExpr::Card {
                expr: Box::new(reject_set),
                span: None,
            }),
            right: Box::new(IRExpr::Lit {
                ty: IRType::Int,
                value: LitVal::Int { value: 1 },
                span: None,
            }),
            ty: IRType::Bool,
            span: None,
        };

        for property in [member_property, card_property] {
            let encoded = encode_prop_expr_with_ctx(&pool, &vctx, &defs, &ctx, &property, 0)
                .expect("finite payload enum set-comprehension should encode");
            let solver = AbideSolver::new();
            solver.assert(smt::bool_not(&encoded));
            assert_eq!(solver.check(), SatResult::Unsat);
        }
    }

    #[test]
    fn encode_prop_constructor_field_or_call_helper_covers_dispatch_family() {
        let decision_ty = IRType::Enum {
            name: "Decision".to_owned(),
            variants: vec![
                IRVariant {
                    name: "Accept".to_owned(),
                    fields: vec![IRVariantField {
                        name: "allowed".to_owned(),
                        ty: IRType::Bool,
                    }],
                },
                IRVariant::simple("Reject"),
            ],
        };
        let mode_ty = IRType::Enum {
            name: "Mode".to_owned(),
            variants: vec![IRVariant::simple("Idle"), IRVariant::simple("Busy")],
        };
        let call_expr = IRExpr::App {
            func: Box::new(IRExpr::Var {
                name: "needs_true".to_owned(),
                ty: IRType::Bool,
                span: None,
            }),
            arg: Some(Box::new(bool_literal(true))),
            ty: IRType::Bool,
            span: None,
        };
        let ir = IRProgram {
            interfaces: vec![],
            types: vec![
                IRTypeEntry {
                    name: "Decision".to_owned(),
                    ty: decision_ty.clone(),
                },
                IRTypeEntry {
                    name: "Mode".to_owned(),
                    ty: mode_ty.clone(),
                },
            ],
            functions: vec![IRFunction {
                name: "needs_true".to_owned(),
                ty: IRType::Fn {
                    param: Box::new(IRType::Bool),
                    result: Box::new(IRType::Bool),
                },
                body: IRExpr::Lam {
                    param: "x".to_owned(),
                    param_type: IRType::Bool,
                    body: Box::new(bool_literal(true)),
                    span: None,
                },
                is_nullary_fn: false,
                is_atomic_computation: false,
                prop_target: None,
                requires: vec![IRExpr::Var {
                    name: "x".to_owned(),
                    ty: IRType::Bool,
                    span: None,
                }],
                ensures: vec![],
                decreases: None,
                span: None,
                file: None,
            }],
            ..empty_ir()
        };
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let pool = empty_pool();
        let ctx = PropertyCtx::new();
        let enc = PropertyEncodingCtx {
            pool: &pool,
            vctx: &vctx,
            defs: &defs,
            property: &ctx,
            step: 0,
        };

        let idle = IRExpr::Ctor {
            enum_name: "Mode".to_owned(),
            ctor: "Idle".to_owned(),
            args: vec![],
            span: None,
        };
        let idle_value =
            encode_prop_constructor_field_or_call_value(enc, &idle).expect("fieldless ctor");
        assert!(matches!(idle_value, Some(SmtValue::Int(_))));

        let accept_true = IRExpr::Ctor {
            enum_name: "Decision".to_owned(),
            ctor: "Accept".to_owned(),
            args: vec![("allowed".to_owned(), bool_literal(true))],
            span: None,
        };
        let accept_value = encode_prop_constructor_field_or_call_value(enc, &accept_true)
            .expect("payload ctor")
            .expect("payload ctor value");
        assert!(matches!(accept_value, SmtValue::Dynamic(_)));

        let static_projection = IRExpr::Field {
            expr: Box::new(accept_true.clone()),
            field: "allowed".to_owned(),
            ty: IRType::Bool,
            span: None,
        };
        let static_allowed = encode_prop_constructor_field_or_call_value(enc, &static_projection)
            .expect("static payload field")
            .expect("static field value")
            .to_bool()
            .expect("bool");
        let solver = AbideSolver::new();
        solver.assert(smt::bool_not(&static_allowed));
        assert_eq!(solver.check(), SatResult::Unsat);

        let dynamic_ctx = ctx.with_local("d", accept_value);
        let dynamic_enc = enc.with_property(&dynamic_ctx);
        let dynamic_projection = IRExpr::Field {
            expr: Box::new(IRExpr::Var {
                name: "d".to_owned(),
                ty: decision_ty,
                span: None,
            }),
            field: "allowed".to_owned(),
            ty: IRType::Bool,
            span: None,
        };
        assert!(
            encode_prop_constructor_field_or_call_value(dynamic_enc, &dynamic_projection)
                .expect("dynamic payload field")
                .is_some()
        );

        clear_prop_precondition_obligations();
        assert!(encode_prop_constructor_field_or_call_value(enc, &call_expr)
            .expect("call expansion")
            .is_some());
        assert_eq!(check_prop_precondition_obligations(), None);
    }

    #[test]
    fn encode_prop_value_rejects_unsupported_setcomp_domain_instead_of_empty_set() {
        let ir = empty_ir();
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let ctx = PropertyCtx::new();
        let pool = empty_pool();
        let real_set = IRExpr::SetComp {
            var: "x".to_owned(),
            domain: IRType::Real,
            source: None,
            filter: Box::new(IRExpr::Lit {
                ty: IRType::Bool,
                value: LitVal::Bool { value: true },
                span: None,
            }),
            projection: None,
            ty: IRType::Set {
                element: Box::new(IRType::Real),
            },
            span: None,
        };

        let err = encode_prop_value_with_ctx(&pool, &vctx, &defs, &ctx, &real_set, 0)
            .expect_err("unsupported set-comprehension domains must not encode as empty sets");
        assert!(
            err.contains("unsupported SetComp domain"),
            "diagnostic should name the unsupported SetComp domain, got: {err}"
        );
    }

    #[test]
    fn prop_domain_predicate_and_encode_card_cover_literal_cases() {
        let ir = empty_ir();
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let ctx = PropertyCtx::new();
        let pool = empty_pool();

        let refinement = IRType::Refinement {
            base: Box::new(IRType::Int),
            predicate: Box::new(IRExpr::BinOp {
                op: "OpGe".to_owned(),
                left: Box::new(IRExpr::Var {
                    name: "$".to_owned(),
                    ty: IRType::Int,
                    span: None,
                }),
                right: Box::new(IRExpr::Lit {
                    ty: IRType::Int,
                    value: LitVal::Int { value: 0 },
                    span: None,
                }),
                ty: IRType::Bool,
                span: None,
            }),
        };
        let pred = prop_domain_predicate(&refinement, &smt::int_val(0), &ctx, &vctx, &defs)
            .expect("refinement predicate")
            .expect("expected guard");
        let solver = AbideSolver::new();
        solver.assert(&smt::bool_not(&pred));
        assert_eq!(solver.check(), SatResult::Unsat);

        let set_card = encode_card(
            &pool,
            &vctx,
            &defs,
            &ctx,
            &IRExpr::SetLit {
                elements: vec![
                    IRExpr::Lit {
                        ty: IRType::Int,
                        value: LitVal::Int { value: 1 },
                        span: None,
                    },
                    IRExpr::Lit {
                        ty: IRType::Int,
                        value: LitVal::Int { value: 1 },
                        span: None,
                    },
                ],
                ty: IRType::Set {
                    element: Box::new(IRType::Int),
                },
                span: None,
            },
            0,
        )
        .expect("set card");
        let seq_card = encode_card(
            &pool,
            &vctx,
            &defs,
            &ctx,
            &IRExpr::SeqLit {
                elements: vec![
                    IRExpr::Lit {
                        ty: IRType::Int,
                        value: LitVal::Int { value: 1 },
                        span: None,
                    },
                    IRExpr::Lit {
                        ty: IRType::Int,
                        value: LitVal::Int { value: 2 },
                        span: None,
                    },
                ],
                ty: IRType::Seq {
                    element: Box::new(IRType::Int),
                },
                span: None,
            },
            0,
        )
        .expect("seq card");
        let map_card = encode_card(
            &pool,
            &vctx,
            &defs,
            &ctx,
            &IRExpr::MapLit {
                entries: vec![
                    (
                        IRExpr::Lit {
                            ty: IRType::Int,
                            value: LitVal::Int { value: 1 },
                            span: None,
                        },
                        IRExpr::Lit {
                            ty: IRType::Bool,
                            value: LitVal::Bool { value: true },
                            span: None,
                        },
                    ),
                    (
                        IRExpr::Lit {
                            ty: IRType::Int,
                            value: LitVal::Int { value: 1 },
                            span: None,
                        },
                        IRExpr::Lit {
                            ty: IRType::Bool,
                            value: LitVal::Bool { value: false },
                            span: None,
                        },
                    ),
                ],
                ty: IRType::Map {
                    key: Box::new(IRType::Int),
                    value: Box::new(IRType::Bool),
                },
                span: None,
            },
            0,
        )
        .expect("map card");

        let solver = AbideSolver::new();
        solver.assert(&smt::bool_not(&smt::int_eq(
            set_card.as_int().expect("set int"),
            &smt::int_lit(1),
        )));
        assert_eq!(solver.check(), SatResult::Unsat);

        let solver = AbideSolver::new();
        solver.assert(&smt::bool_not(&smt::int_eq(
            seq_card.as_int().expect("seq int"),
            &smt::int_lit(2),
        )));
        assert_eq!(solver.check(), SatResult::Unsat);

        let solver = AbideSolver::new();
        solver.assert(&smt::bool_not(&smt::int_eq(
            map_card.as_int().expect("map int"),
            &smt::int_lit(1),
        )));
        assert_eq!(solver.check(), SatResult::Unsat);
    }

    #[test]
    fn encode_card_covers_finite_set_algebra() {
        let ir = empty_ir();
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let ctx = PropertyCtx::new();
        let pool = empty_pool();
        let int_lit = |value| IRExpr::Lit {
            ty: IRType::Int,
            value: LitVal::Int { value },
            span: None,
        };
        let set_lit = |values: Vec<i64>| IRExpr::SetLit {
            elements: values.into_iter().map(int_lit).collect(),
            ty: IRType::Set {
                element: Box::new(IRType::Int),
            },
            span: None,
        };
        let bin = |op: &str, left: IRExpr, right: IRExpr| IRExpr::BinOp {
            op: op.to_owned(),
            left: Box::new(left),
            right: Box::new(right),
            ty: IRType::Set {
                element: Box::new(IRType::Int),
            },
            span: None,
        };

        let cases = [
            (
                bin("OpDiamond", set_lit(vec![1, 2]), set_lit(vec![2, 3])),
                3,
            ),
            (
                bin(
                    "OpSetIntersect",
                    set_lit(vec![1, 2, 3]),
                    set_lit(vec![2, 3, 4]),
                ),
                2,
            ),
            (
                bin("OpSetDiff", set_lit(vec![1, 2, 3]), set_lit(vec![2])),
                2,
            ),
        ];

        for (expr, expected) in cases {
            let card = encode_card(&pool, &vctx, &defs, &ctx, &expr, 0).expect("set algebra card");
            let solver = AbideSolver::new();
            solver.assert(&smt::bool_not(&smt::int_eq(
                card.as_int().expect("card int"),
                &smt::int_lit(expected),
            )));
            assert_eq!(solver.check(), SatResult::Unsat);
        }
    }

    #[test]
    fn encode_card_counts_tuple_projection_from_finite_map_domain_source() {
        let ir = empty_ir();
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let ctx = PropertyCtx::new();
        let pool = empty_pool();
        let int_lit = |value| IRExpr::Lit {
            ty: IRType::Int,
            value: LitVal::Int { value },
            span: None,
        };
        let map_ty = IRType::Map {
            key: Box::new(IRType::Int),
            value: Box::new(IRType::Int),
        };
        let tuple_ty = IRType::Tuple {
            elements: vec![IRType::Int, IRType::Int],
        };
        let map_lit = IRExpr::MapLit {
            entries: vec![(int_lit(1), int_lit(10)), (int_lit(2), int_lit(20))],
            ty: map_ty,
            span: None,
        };
        let entry_var = IRExpr::Var {
            name: "entry".to_owned(),
            ty: IRType::Int,
            span: None,
        };
        let set_comp = IRExpr::SetComp {
            var: "entry".to_owned(),
            domain: IRType::Int,
            source: Some(Box::new(IRExpr::UnOp {
                op: "OpMapDomain".to_owned(),
                operand: Box::new(map_lit.clone()),
                ty: IRType::Set {
                    element: Box::new(IRType::Int),
                },
                span: None,
            })),
            filter: Box::new(bool_literal(true)),
            projection: Some(Box::new(IRExpr::Tuple {
                elements: vec![
                    entry_var.clone(),
                    IRExpr::Index {
                        map: Box::new(map_lit),
                        key: Box::new(entry_var),
                        ty: IRType::Int,
                        span: None,
                    },
                ],
                ty: tuple_ty.clone(),
                span: None,
            })),
            ty: IRType::Set {
                element: Box::new(tuple_ty),
            },
            span: None,
        };

        let card = encode_card(&pool, &vctx, &defs, &ctx, &set_comp, 0).expect("tuple set card");
        let solver = AbideSolver::new();
        solver.assert(&smt::bool_not(&smt::int_eq(
            card.as_int().expect("card int"),
            &smt::int_lit(2),
        )));
        assert_eq!(solver.check(), SatResult::Unsat);
    }

    #[test]
    fn encode_prop_expr_covers_entity_quantifier_branches() {
        let entity = make_order_entity();
        let ir = IRProgram {
            interfaces: vec![],
            entities: vec![entity.clone()],
            ..empty_ir()
        };
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let mut scopes = HashMap::new();
        scopes.insert("Order".to_owned(), 2usize);
        let pool = create_slot_pool(&[entity], &scopes, 0).expect("valid test encoding");
        let ctx = PropertyCtx::new();

        let eq_one = |name: &str| IRExpr::BinOp {
            op: "OpEq".to_owned(),
            left: Box::new(IRExpr::Field {
                expr: Box::new(IRExpr::Var {
                    name: name.to_owned(),
                    ty: IRType::Entity {
                        name: "Order".to_owned(),
                    },
                    span: None,
                }),
                field: "status".to_owned(),
                ty: IRType::Int,
                span: None,
            }),
            right: Box::new(IRExpr::Lit {
                ty: IRType::Int,
                value: LitVal::Int { value: 1 },
                span: None,
            }),
            ty: IRType::Bool,
            span: None,
        };

        let forall_expr = IRExpr::Forall {
            var: "o".to_owned(),
            domain: IRType::Entity {
                name: "Order".to_owned(),
            },
            body: Box::new(IRExpr::BinOp {
                op: "OpGe".to_owned(),
                left: Box::new(IRExpr::Field {
                    expr: Box::new(IRExpr::Var {
                        name: "o".to_owned(),
                        ty: IRType::Entity {
                            name: "Order".to_owned(),
                        },
                        span: None,
                    }),
                    field: "status".to_owned(),
                    ty: IRType::Int,
                    span: None,
                }),
                right: Box::new(IRExpr::Lit {
                    ty: IRType::Int,
                    value: LitVal::Int { value: 0 },
                    span: None,
                }),
                ty: IRType::Bool,
                span: None,
            }),
            span: None,
        };
        let forall =
            encode_prop_expr(&pool, &vctx, &defs, &ctx, &forall_expr, 0).expect("forall entity");
        let solver = AbideSolver::new();
        solver.assert(forall);
        solver.assert(
            pool.active_at("Order", 0, 0)
                .expect("active0")
                .to_bool()
                .expect("bool"),
        );
        solver.assert(
            pool.active_at("Order", 1, 0)
                .expect("active1")
                .to_bool()
                .expect("bool"),
        );
        solver.assert(&smt::int_eq(
            pool.field_at("Order", 0, "status", 0)
                .expect("status0")
                .as_int()
                .expect("int"),
            &smt::int_lit(1),
        ));
        solver.assert(&smt::int_eq(
            pool.field_at("Order", 1, "status", 0)
                .expect("status1")
                .as_int()
                .expect("int"),
            &smt::int_lit(0),
        ));
        assert_eq!(solver.check(), SatResult::Sat);

        let exists_expr = IRExpr::Exists {
            var: "o".to_owned(),
            domain: IRType::Entity {
                name: "Order".to_owned(),
            },
            body: Box::new(eq_one("o")),
            span: None,
        };
        assert!(encode_prop_expr(&pool, &vctx, &defs, &ctx, &exists_expr, 0).is_ok());

        let one_expr = IRExpr::One {
            var: "o".to_owned(),
            domain: IRType::Entity {
                name: "Order".to_owned(),
            },
            body: Box::new(eq_one("o")),
            span: None,
        };
        assert!(encode_prop_expr(&pool, &vctx, &defs, &ctx, &one_expr, 0).is_ok());

        let lone_expr = IRExpr::Lone {
            var: "o".to_owned(),
            domain: IRType::Entity {
                name: "Order".to_owned(),
            },
            body: Box::new(eq_one("o")),
            span: None,
        };
        assert!(encode_prop_expr(&pool, &vctx, &defs, &ctx, &lone_expr, 0).is_ok());
    }

    #[test]
    fn encode_prop_expr_with_ctx_supports_choose_in_value_ifelse_branches() {
        let ir = empty_ir();
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let pool = empty_pool();
        let ctx = PropertyCtx::new();
        let int_ty = IRType::Int;
        let choose_one = IRExpr::Choose {
            var: "candidate".to_owned(),
            domain: int_ty.clone(),
            predicate: Some(Box::new(IRExpr::BinOp {
                op: "OpEq".to_owned(),
                left: Box::new(IRExpr::Var {
                    name: "candidate".to_owned(),
                    ty: int_ty.clone(),
                    span: None,
                }),
                right: Box::new(IRExpr::Lit {
                    ty: int_ty.clone(),
                    value: LitVal::Int { value: 1 },
                    span: None,
                }),
                ty: IRType::Bool,
                span: None,
            })),
            ty: int_ty.clone(),
            span: None,
        };
        let property = IRExpr::BinOp {
            op: "OpEq".to_owned(),
            left: Box::new(IRExpr::IfElse {
                cond: Box::new(IRExpr::Lit {
                    ty: IRType::Bool,
                    value: LitVal::Bool { value: true },
                    span: None,
                }),
                then_body: Box::new(choose_one),
                else_body: Some(Box::new(IRExpr::Lit {
                    ty: int_ty.clone(),
                    value: LitVal::Int { value: 0 },
                    span: None,
                })),
                span: None,
            }),
            right: Box::new(IRExpr::Lit {
                ty: int_ty,
                value: LitVal::Int { value: 1 },
                span: None,
            }),
            ty: IRType::Bool,
            span: None,
        };

        let encoded = encode_prop_expr_with_ctx(&pool, &vctx, &defs, &ctx, &property, 0)
            .expect("choose in value if/else branch should encode");
        let solver = AbideSolver::new();
        solver.assert(smt::bool_not(&encoded));
        assert_eq!(solver.check(), SatResult::Unsat);
    }

    #[test]
    fn normalize_verifier_choose_hoists_value_ifelse_branch_choices() {
        let int_ty = IRType::Int;
        let expr = IRExpr::IfElse {
            cond: Box::new(IRExpr::Lit {
                ty: IRType::Bool,
                value: LitVal::Bool { value: true },
                span: None,
            }),
            then_body: Box::new(IRExpr::Choose {
                var: "candidate".to_owned(),
                domain: int_ty.clone(),
                predicate: None,
                ty: int_ty.clone(),
                span: None,
            }),
            else_body: Some(Box::new(IRExpr::Lit {
                ty: int_ty,
                value: LitVal::Int { value: 0 },
                span: None,
            })),
            span: None,
        };

        let (bindings, normalized) =
            normalize_verifier_choose_term(&expr).expect("if/else choose normalization");
        assert_eq!(bindings.len(), 1);
        assert!(matches!(bindings[0].expr, IRExpr::Choose { .. }));
        assert!(matches!(normalized, IRExpr::IfElse { .. }));
    }

    #[test]
    fn encode_prop_expr_with_ctx_supports_choose_in_value_match_arms() {
        let outcome_ty = IRTypeEntry {
            name: "DecisionOutcome".to_owned(),
            ty: IRType::Enum {
                name: "DecisionOutcome".to_owned(),
                variants: vec![IRVariant::simple("Open"), IRVariant::simple("Closed")],
            },
        };
        let ir = IRProgram {
            interfaces: vec![],
            types: vec![outcome_ty.clone()],
            ..empty_ir()
        };
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let pool = empty_pool();
        let ctx = PropertyCtx::new();
        let int_ty = IRType::Int;
        let choose_one = IRExpr::Choose {
            var: "candidate".to_owned(),
            domain: int_ty.clone(),
            predicate: Some(Box::new(IRExpr::BinOp {
                op: "OpEq".to_owned(),
                left: Box::new(IRExpr::Var {
                    name: "candidate".to_owned(),
                    ty: int_ty.clone(),
                    span: None,
                }),
                right: Box::new(IRExpr::Lit {
                    ty: int_ty.clone(),
                    value: LitVal::Int { value: 1 },
                    span: None,
                }),
                ty: IRType::Bool,
                span: None,
            })),
            ty: int_ty.clone(),
            span: None,
        };
        let property = IRExpr::BinOp {
            op: "OpEq".to_owned(),
            left: Box::new(IRExpr::Match {
                scrutinee: Box::new(IRExpr::Ctor {
                    enum_name: "DecisionOutcome".to_owned(),
                    ctor: "Open".to_owned(),
                    args: vec![],
                    span: None,
                }),
                arms: vec![
                    IRMatchArm {
                        pattern: IRPattern::PCtor {
                            name: "Open".to_owned(),
                            fields: vec![],
                        },
                        guard: None,
                        body: choose_one,
                    },
                    IRMatchArm {
                        pattern: IRPattern::PWild,
                        guard: None,
                        body: IRExpr::Lit {
                            ty: int_ty.clone(),
                            value: LitVal::Int { value: 0 },
                            span: None,
                        },
                    },
                ],
                span: None,
            }),
            right: Box::new(IRExpr::Lit {
                ty: int_ty,
                value: LitVal::Int { value: 1 },
                span: None,
            }),
            ty: IRType::Bool,
            span: None,
        };

        let encoded = encode_prop_expr_with_ctx(&pool, &vctx, &defs, &ctx, &property, 0)
            .expect("choose in value match arm should encode");
        let solver = AbideSolver::new();
        solver.assert(smt::bool_not(&encoded));
        assert_eq!(solver.check(), SatResult::Unsat);
    }

    #[test]
    fn normalize_verifier_choose_hoists_value_match_arm_choices() {
        let int_ty = IRType::Int;
        let expr = IRExpr::Match {
            scrutinee: Box::new(IRExpr::Ctor {
                enum_name: "DecisionOutcome".to_owned(),
                ctor: "Open".to_owned(),
                args: vec![],
                span: None,
            }),
            arms: vec![IRMatchArm {
                pattern: IRPattern::PCtor {
                    name: "Open".to_owned(),
                    fields: vec![],
                },
                guard: None,
                body: IRExpr::Choose {
                    var: "candidate".to_owned(),
                    domain: int_ty.clone(),
                    predicate: None,
                    ty: int_ty,
                    span: None,
                },
            }],
            span: None,
        };

        let (bindings, normalized) =
            normalize_verifier_choose_term(&expr).expect("match choose normalization");
        assert_eq!(bindings.len(), 1);
        assert!(matches!(bindings[0].expr, IRExpr::Choose { .. }));
        assert!(matches!(normalized, IRExpr::Match { .. }));
    }

    #[test]
    fn encode_prop_expr_with_ctx_supports_independent_choose_in_binding_match_arms() {
        let ir = empty_ir();
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let pool = empty_pool();
        let ctx = PropertyCtx::new();
        let int_ty = IRType::Int;
        let match_expr = IRExpr::Match {
            scrutinee: Box::new(IRExpr::Lit {
                ty: int_ty.clone(),
                value: LitVal::Int { value: 0 },
                span: None,
            }),
            arms: vec![IRMatchArm {
                pattern: IRPattern::PVar {
                    name: "scrutinee_value".to_owned(),
                },
                guard: None,
                body: IRExpr::Choose {
                    var: "candidate".to_owned(),
                    domain: int_ty.clone(),
                    predicate: Some(Box::new(IRExpr::BinOp {
                        op: "OpEq".to_owned(),
                        left: Box::new(IRExpr::Var {
                            name: "candidate".to_owned(),
                            ty: int_ty.clone(),
                            span: None,
                        }),
                        right: Box::new(IRExpr::Lit {
                            ty: int_ty.clone(),
                            value: LitVal::Int { value: 1 },
                            span: None,
                        }),
                        ty: IRType::Bool,
                        span: None,
                    })),
                    ty: int_ty.clone(),
                    span: None,
                },
            }],
            span: None,
        };
        let property = IRExpr::BinOp {
            op: "OpEq".to_owned(),
            left: Box::new(match_expr),
            right: Box::new(IRExpr::Lit {
                ty: int_ty,
                value: LitVal::Int { value: 1 },
                span: None,
            }),
            ty: IRType::Bool,
            span: None,
        };

        let encoded = encode_prop_expr_with_ctx(&pool, &vctx, &defs, &ctx, &property, 0)
            .expect("independent choose in binding match arm should encode");
        let solver = AbideSolver::new();
        solver.assert(smt::bool_not(&encoded));
        assert_eq!(solver.check(), SatResult::Unsat);
    }

    #[test]
    fn encode_prop_expr_with_ctx_supports_dependent_choose_in_binding_match_arms() {
        let ir = empty_ir();
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let pool = empty_pool();
        let ctx = PropertyCtx::new();
        let int_ty = IRType::Int;
        let match_expr = IRExpr::Match {
            scrutinee: Box::new(IRExpr::Lit {
                ty: int_ty.clone(),
                value: LitVal::Int { value: 1 },
                span: None,
            }),
            arms: vec![IRMatchArm {
                pattern: IRPattern::PVar {
                    name: "scrutinee_value".to_owned(),
                },
                guard: None,
                body: IRExpr::Choose {
                    var: "candidate".to_owned(),
                    domain: int_ty.clone(),
                    predicate: Some(Box::new(IRExpr::BinOp {
                        op: "OpEq".to_owned(),
                        left: Box::new(IRExpr::Var {
                            name: "candidate".to_owned(),
                            ty: int_ty.clone(),
                            span: None,
                        }),
                        right: Box::new(IRExpr::BinOp {
                            op: "OpAdd".to_owned(),
                            left: Box::new(IRExpr::Var {
                                name: "scrutinee_value".to_owned(),
                                ty: int_ty.clone(),
                                span: None,
                            }),
                            right: Box::new(IRExpr::Lit {
                                ty: int_ty.clone(),
                                value: LitVal::Int { value: 1 },
                                span: None,
                            }),
                            ty: int_ty.clone(),
                            span: None,
                        }),
                        ty: IRType::Bool,
                        span: None,
                    })),
                    ty: int_ty.clone(),
                    span: None,
                },
            }],
            span: None,
        };
        let property = IRExpr::BinOp {
            op: "OpEq".to_owned(),
            left: Box::new(match_expr),
            right: Box::new(IRExpr::Lit {
                ty: int_ty,
                value: LitVal::Int { value: 2 },
                span: None,
            }),
            ty: IRType::Bool,
            span: None,
        };

        let encoded = encode_prop_expr_with_ctx(&pool, &vctx, &defs, &ctx, &property, 0)
            .expect("dependent choose in binding match arm should encode");
        let solver = AbideSolver::new();
        solver.assert(smt::bool_not(&encoded));
        assert_eq!(solver.check(), SatResult::Unsat);
    }

    #[test]
    fn normalize_verifier_choose_hoists_independent_binding_match_arm_choices() {
        let int_ty = IRType::Int;
        let expr = IRExpr::Match {
            scrutinee: Box::new(IRExpr::Lit {
                ty: int_ty.clone(),
                value: LitVal::Int { value: 0 },
                span: None,
            }),
            arms: vec![IRMatchArm {
                pattern: IRPattern::PVar {
                    name: "scrutinee_value".to_owned(),
                },
                guard: None,
                body: IRExpr::Choose {
                    var: "candidate".to_owned(),
                    domain: int_ty.clone(),
                    predicate: None,
                    ty: int_ty,
                    span: None,
                },
            }],
            span: None,
        };

        let (bindings, normalized) =
            normalize_verifier_choose_term(&expr).expect("binding match arm choose");
        assert_eq!(bindings.len(), 1);
        assert!(matches!(bindings[0].expr, IRExpr::Choose { .. }));
        assert!(matches!(normalized, IRExpr::Match { .. }));
    }

    #[test]
    fn encode_prop_expr_with_ctx_supports_independent_choose_in_setcomp_projection() {
        let ir = empty_ir();
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let pool = empty_pool();
        let ctx = PropertyCtx::new();
        let int_ty = IRType::Int;
        let set_int_ty = IRType::Set {
            element: Box::new(int_ty.clone()),
        };
        let set_comp = IRExpr::SetComp {
            var: "x".to_owned(),
            domain: int_ty.clone(),
            source: Some(Box::new(IRExpr::SetLit {
                elements: vec![IRExpr::Lit {
                    ty: int_ty.clone(),
                    value: LitVal::Int { value: 0 },
                    span: None,
                }],
                ty: set_int_ty.clone(),
                span: None,
            })),
            filter: Box::new(IRExpr::Lit {
                ty: IRType::Bool,
                value: LitVal::Bool { value: true },
                span: None,
            }),
            projection: Some(Box::new(IRExpr::Choose {
                var: "candidate".to_owned(),
                domain: int_ty.clone(),
                predicate: Some(Box::new(IRExpr::BinOp {
                    op: "OpEq".to_owned(),
                    left: Box::new(IRExpr::Var {
                        name: "candidate".to_owned(),
                        ty: int_ty.clone(),
                        span: None,
                    }),
                    right: Box::new(IRExpr::Lit {
                        ty: int_ty.clone(),
                        value: LitVal::Int { value: 1 },
                        span: None,
                    }),
                    ty: IRType::Bool,
                    span: None,
                })),
                ty: int_ty.clone(),
                span: None,
            })),
            ty: set_int_ty,
            span: None,
        };
        let property = IRExpr::Index {
            map: Box::new(set_comp),
            key: Box::new(IRExpr::Lit {
                ty: int_ty,
                value: LitVal::Int { value: 1 },
                span: None,
            }),
            ty: IRType::Bool,
            span: None,
        };

        let encoded = encode_prop_expr_with_ctx(&pool, &vctx, &defs, &ctx, &property, 0)
            .expect("independent choose in set-comprehension projection should encode");
        let solver = AbideSolver::new();
        solver.assert(smt::bool_not(&encoded));
        assert_eq!(solver.check(), SatResult::Unsat);
    }

    #[test]
    fn encode_prop_expr_with_ctx_supports_dependent_choose_in_setcomp_projection() {
        let ir = empty_ir();
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let pool = empty_pool();
        let ctx = PropertyCtx::new();
        let int_ty = IRType::Int;
        let set_int_ty = IRType::Set {
            element: Box::new(int_ty.clone()),
        };
        let set_comp = IRExpr::SetComp {
            var: "x".to_owned(),
            domain: int_ty.clone(),
            source: Some(Box::new(IRExpr::SetLit {
                elements: vec![IRExpr::Lit {
                    ty: int_ty.clone(),
                    value: LitVal::Int { value: 1 },
                    span: None,
                }],
                ty: set_int_ty.clone(),
                span: None,
            })),
            filter: Box::new(IRExpr::Lit {
                ty: IRType::Bool,
                value: LitVal::Bool { value: true },
                span: None,
            }),
            projection: Some(Box::new(IRExpr::Choose {
                var: "candidate".to_owned(),
                domain: int_ty.clone(),
                predicate: Some(Box::new(IRExpr::BinOp {
                    op: "OpEq".to_owned(),
                    left: Box::new(IRExpr::Var {
                        name: "candidate".to_owned(),
                        ty: int_ty.clone(),
                        span: None,
                    }),
                    right: Box::new(IRExpr::BinOp {
                        op: "OpAdd".to_owned(),
                        left: Box::new(IRExpr::Var {
                            name: "x".to_owned(),
                            ty: int_ty.clone(),
                            span: None,
                        }),
                        right: Box::new(IRExpr::Lit {
                            ty: int_ty.clone(),
                            value: LitVal::Int { value: 1 },
                            span: None,
                        }),
                        ty: int_ty.clone(),
                        span: None,
                    }),
                    ty: IRType::Bool,
                    span: None,
                })),
                ty: int_ty.clone(),
                span: None,
            })),
            ty: set_int_ty,
            span: None,
        };
        let property = IRExpr::Index {
            map: Box::new(set_comp),
            key: Box::new(IRExpr::Lit {
                ty: int_ty,
                value: LitVal::Int { value: 2 },
                span: None,
            }),
            ty: IRType::Bool,
            span: None,
        };

        let encoded = encode_prop_expr_with_ctx(&pool, &vctx, &defs, &ctx, &property, 0)
            .expect("dependent choose in set-comprehension projection should encode");
        let solver = AbideSolver::new();
        solver.assert(smt::bool_not(&encoded));
        assert_eq!(solver.check(), SatResult::Unsat);
    }

    #[test]
    fn encode_prop_expr_with_ctx_supports_entity_choose_in_setcomp_projection() {
        let order = make_order_entity();
        let scopes = HashMap::from([("Order".to_owned(), 1usize)]);
        let pool = create_slot_pool(&[order], &scopes, 0).expect("valid test encoding");
        let ir = empty_ir();
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let ctx = PropertyCtx::new();
        let int_ty = IRType::Int;
        let set_int_ty = IRType::Set {
            element: Box::new(int_ty.clone()),
        };
        let set_comp = IRExpr::SetComp {
            var: "x".to_owned(),
            domain: int_ty.clone(),
            source: Some(Box::new(IRExpr::SetLit {
                elements: vec![IRExpr::Lit {
                    ty: int_ty.clone(),
                    value: LitVal::Int { value: 1 },
                    span: None,
                }],
                ty: set_int_ty.clone(),
                span: None,
            })),
            filter: Box::new(IRExpr::Lit {
                ty: IRType::Bool,
                value: LitVal::Bool { value: true },
                span: None,
            }),
            projection: Some(Box::new(IRExpr::Let {
                bindings: vec![crate::ir::types::LetBinding {
                    name: "picked".to_owned(),
                    ty: IRType::Entity {
                        name: "Order".to_owned(),
                    },
                    expr: IRExpr::Choose {
                        var: "candidate".to_owned(),
                        domain: IRType::Entity {
                            name: "Order".to_owned(),
                        },
                        predicate: Some(Box::new(IRExpr::BinOp {
                            op: "OpEq".to_owned(),
                            left: Box::new(IRExpr::Field {
                                expr: Box::new(IRExpr::Var {
                                    name: "candidate".to_owned(),
                                    ty: IRType::Entity {
                                        name: "Order".to_owned(),
                                    },
                                    span: None,
                                }),
                                field: "status".to_owned(),
                                ty: int_ty.clone(),
                                span: None,
                            }),
                            right: Box::new(IRExpr::Lit {
                                ty: int_ty.clone(),
                                value: LitVal::Int { value: 7 },
                                span: None,
                            }),
                            ty: IRType::Bool,
                            span: None,
                        })),
                        ty: IRType::Entity {
                            name: "Order".to_owned(),
                        },
                        span: None,
                    },
                }],
                body: Box::new(IRExpr::Field {
                    expr: Box::new(IRExpr::Var {
                        name: "picked".to_owned(),
                        ty: IRType::Entity {
                            name: "Order".to_owned(),
                        },
                        span: None,
                    }),
                    field: "status".to_owned(),
                    ty: int_ty.clone(),
                    span: None,
                }),
                span: None,
            })),
            ty: set_int_ty,
            span: None,
        };
        let property = IRExpr::Index {
            map: Box::new(set_comp),
            key: Box::new(IRExpr::Lit {
                ty: int_ty,
                value: LitVal::Int { value: 7 },
                span: None,
            }),
            ty: IRType::Bool,
            span: None,
        };

        let encoded = encode_prop_expr_with_ctx(&pool, &vctx, &defs, &ctx, &property, 0)
            .expect("entity choose in set-comprehension projection should encode");
        let solver = AbideSolver::new();
        if let Some(SmtValue::Bool(active)) = pool.active_at("Order", 0, 0) {
            solver.assert(active);
        }
        if let Some(SmtValue::Int(status)) = pool.field_at("Order", 0, "status", 0) {
            solver.assert(smt::int_eq(status, &smt::int_lit(7)));
        }
        solver.assert(smt::bool_not(&encoded));
        assert_eq!(solver.check(), SatResult::Unsat);
    }

    #[test]
    fn encode_prop_expr_with_ctx_counts_entity_choose_projection_cardinality() {
        let order = make_order_entity();
        let scopes = HashMap::from([("Order".to_owned(), 1usize)]);
        let pool = create_slot_pool(&[order], &scopes, 0).expect("valid test encoding");
        let ir = empty_ir();
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let ctx = PropertyCtx::new();
        let int_ty = IRType::Int;
        let set_int_ty = IRType::Set {
            element: Box::new(int_ty.clone()),
        };
        let card = IRExpr::Card {
            expr: Box::new(IRExpr::SetComp {
                var: "x".to_owned(),
                domain: int_ty.clone(),
                source: Some(Box::new(IRExpr::SetLit {
                    elements: vec![IRExpr::Lit {
                        ty: int_ty.clone(),
                        value: LitVal::Int { value: 1 },
                        span: None,
                    }],
                    ty: set_int_ty.clone(),
                    span: None,
                })),
                filter: Box::new(IRExpr::Lit {
                    ty: IRType::Bool,
                    value: LitVal::Bool { value: true },
                    span: None,
                }),
                projection: Some(Box::new(IRExpr::Let {
                    bindings: vec![crate::ir::types::LetBinding {
                        name: "picked".to_owned(),
                        ty: IRType::Entity {
                            name: "Order".to_owned(),
                        },
                        expr: IRExpr::Choose {
                            var: "candidate".to_owned(),
                            domain: IRType::Entity {
                                name: "Order".to_owned(),
                            },
                            predicate: Some(Box::new(IRExpr::BinOp {
                                op: "OpEq".to_owned(),
                                left: Box::new(IRExpr::Field {
                                    expr: Box::new(IRExpr::Var {
                                        name: "candidate".to_owned(),
                                        ty: IRType::Entity {
                                            name: "Order".to_owned(),
                                        },
                                        span: None,
                                    }),
                                    field: "status".to_owned(),
                                    ty: int_ty.clone(),
                                    span: None,
                                }),
                                right: Box::new(IRExpr::Lit {
                                    ty: int_ty.clone(),
                                    value: LitVal::Int { value: 7 },
                                    span: None,
                                }),
                                ty: IRType::Bool,
                                span: None,
                            })),
                            ty: IRType::Entity {
                                name: "Order".to_owned(),
                            },
                            span: None,
                        },
                    }],
                    body: Box::new(IRExpr::Field {
                        expr: Box::new(IRExpr::Var {
                            name: "picked".to_owned(),
                            ty: IRType::Entity {
                                name: "Order".to_owned(),
                            },
                            span: None,
                        }),
                        field: "status".to_owned(),
                        ty: int_ty.clone(),
                        span: None,
                    }),
                    span: None,
                })),
                ty: set_int_ty,
                span: None,
            }),
            span: None,
        };
        let property = IRExpr::BinOp {
            op: "OpEq".to_owned(),
            left: Box::new(card),
            right: Box::new(IRExpr::Lit {
                ty: int_ty.clone(),
                value: LitVal::Int { value: 1 },
                span: None,
            }),
            ty: IRType::Bool,
            span: None,
        };

        let encoded = encode_prop_expr_with_ctx(&pool, &vctx, &defs, &ctx, &property, 0)
            .expect("entity choose projection cardinality should encode");
        let solver = AbideSolver::new();
        if let Some(SmtValue::Bool(active)) = pool.active_at("Order", 0, 0) {
            solver.assert(active);
        }
        if let Some(SmtValue::Int(status)) = pool.field_at("Order", 0, "status", 0) {
            solver.assert(smt::int_eq(status, &smt::int_lit(7)));
        }
        solver.assert(smt::bool_not(&encoded));
        assert_eq!(solver.check(), SatResult::Unsat);
    }

    #[test]
    fn encode_prop_expr_with_ctx_supports_bool_setcomp_cardinality() {
        let ir = empty_ir();
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let pool = empty_pool();
        let ctx = PropertyCtx::new();
        let bool_set_ty = IRType::Set {
            element: Box::new(IRType::Bool),
        };
        let card = IRExpr::Card {
            expr: Box::new(IRExpr::SetComp {
                var: "b".to_owned(),
                domain: IRType::Bool,
                source: None,
                filter: Box::new(IRExpr::Var {
                    name: "b".to_owned(),
                    ty: IRType::Bool,
                    span: None,
                }),
                projection: None,
                ty: bool_set_ty,
                span: None,
            }),
            span: None,
        };
        let property = IRExpr::BinOp {
            op: "OpEq".to_owned(),
            left: Box::new(card),
            right: Box::new(IRExpr::Lit {
                ty: IRType::Int,
                value: LitVal::Int { value: 1 },
                span: None,
            }),
            ty: IRType::Bool,
            span: None,
        };

        let encoded = encode_prop_expr_with_ctx(&pool, &vctx, &defs, &ctx, &property, 0)
            .expect("Bool set-comprehension cardinality should encode");
        let solver = AbideSolver::new();
        solver.assert(smt::bool_not(&encoded));
        assert_eq!(solver.check(), SatResult::Unsat);
    }

    #[test]
    fn encode_prop_expr_with_ctx_supports_fieldless_enum_setcomp_cardinality() {
        let enum_ty = IRType::Enum {
            name: "State".to_owned(),
            variants: vec![IRVariant::simple("Open"), IRVariant::simple("Closed")],
        };
        let mut ir = empty_ir();
        ir.types.push(IRTypeEntry {
            name: "State".to_owned(),
            ty: enum_ty.clone(),
        });
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let pool = empty_pool();
        let ctx = PropertyCtx::new();
        let enum_set_ty = IRType::Set {
            element: Box::new(enum_ty.clone()),
        };
        let card = IRExpr::Card {
            expr: Box::new(IRExpr::SetComp {
                var: "state".to_owned(),
                domain: enum_ty,
                source: None,
                filter: Box::new(IRExpr::BinOp {
                    op: "OpEq".to_owned(),
                    left: Box::new(IRExpr::Var {
                        name: "state".to_owned(),
                        ty: IRType::Enum {
                            name: "State".to_owned(),
                            variants: vec![IRVariant::simple("Open"), IRVariant::simple("Closed")],
                        },
                        span: None,
                    }),
                    right: Box::new(IRExpr::Ctor {
                        enum_name: "State".to_owned(),
                        ctor: "Open".to_owned(),
                        args: vec![],
                        span: None,
                    }),
                    ty: IRType::Bool,
                    span: None,
                }),
                projection: None,
                ty: enum_set_ty,
                span: None,
            }),
            span: None,
        };
        let property = IRExpr::BinOp {
            op: "OpEq".to_owned(),
            left: Box::new(card),
            right: Box::new(IRExpr::Lit {
                ty: IRType::Int,
                value: LitVal::Int { value: 1 },
                span: None,
            }),
            ty: IRType::Bool,
            span: None,
        };

        let encoded = encode_prop_expr_with_ctx(&pool, &vctx, &defs, &ctx, &property, 0)
            .expect("fieldless enum set-comprehension cardinality should encode");
        let solver = AbideSolver::new();
        solver.assert(smt::bool_not(&encoded));
        assert_eq!(solver.check(), SatResult::Unsat);
    }

    #[test]
    fn encode_prop_expr_with_ctx_supports_finite_domain_setcomp_values() {
        let enum_ty = IRType::Enum {
            name: "State".to_owned(),
            variants: vec![IRVariant::simple("Open"), IRVariant::simple("Closed")],
        };
        let mut ir = empty_ir();
        ir.types.push(IRTypeEntry {
            name: "State".to_owned(),
            ty: enum_ty.clone(),
        });
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let pool = empty_pool();
        let ctx = PropertyCtx::new();

        let bool_set = IRExpr::SetComp {
            var: "b".to_owned(),
            domain: IRType::Bool,
            source: None,
            filter: Box::new(IRExpr::Lit {
                ty: IRType::Bool,
                value: LitVal::Bool { value: true },
                span: None,
            }),
            projection: Some(Box::new(IRExpr::Lit {
                ty: IRType::Bool,
                value: LitVal::Bool { value: true },
                span: None,
            })),
            ty: IRType::Set {
                element: Box::new(IRType::Bool),
            },
            span: None,
        };
        let true_member = IRExpr::Index {
            map: Box::new(bool_set),
            key: Box::new(IRExpr::Lit {
                ty: IRType::Bool,
                value: LitVal::Bool { value: true },
                span: None,
            }),
            ty: IRType::Bool,
            span: None,
        };

        let enum_set = IRExpr::SetComp {
            var: "state".to_owned(),
            domain: enum_ty.clone(),
            source: None,
            filter: Box::new(IRExpr::BinOp {
                op: "OpEq".to_owned(),
                left: Box::new(IRExpr::Var {
                    name: "state".to_owned(),
                    ty: enum_ty.clone(),
                    span: None,
                }),
                right: Box::new(IRExpr::Ctor {
                    enum_name: "State".to_owned(),
                    ctor: "Open".to_owned(),
                    args: vec![],
                    span: None,
                }),
                ty: IRType::Bool,
                span: None,
            }),
            projection: None,
            ty: IRType::Set {
                element: Box::new(enum_ty),
            },
            span: None,
        };
        let open_member = IRExpr::Index {
            map: Box::new(enum_set),
            key: Box::new(IRExpr::Ctor {
                enum_name: "State".to_owned(),
                ctor: "Open".to_owned(),
                args: vec![],
                span: None,
            }),
            ty: IRType::Bool,
            span: None,
        };

        for property in [true_member, open_member] {
            let encoded = encode_prop_expr_with_ctx(&pool, &vctx, &defs, &ctx, &property, 0)
                .expect("finite-domain set-comprehension value should encode");
            let solver = AbideSolver::new();
            solver.assert(smt::bool_not(&encoded));
            assert_eq!(solver.check(), SatResult::Unsat);
        }
    }

    #[test]
    fn encode_prop_expr_with_ctx_counts_projected_finite_domain_setcomp_cardinality() {
        let enum_ty = IRType::Enum {
            name: "State".to_owned(),
            variants: vec![IRVariant::simple("Open"), IRVariant::simple("Closed")],
        };
        let mut ir = empty_ir();
        ir.types.push(IRTypeEntry {
            name: "State".to_owned(),
            ty: enum_ty.clone(),
        });
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let pool = empty_pool();
        let ctx = PropertyCtx::new();

        let bool_card = IRExpr::Card {
            expr: Box::new(IRExpr::SetComp {
                var: "b".to_owned(),
                domain: IRType::Bool,
                source: None,
                filter: Box::new(IRExpr::Lit {
                    ty: IRType::Bool,
                    value: LitVal::Bool { value: true },
                    span: None,
                }),
                projection: Some(Box::new(IRExpr::Lit {
                    ty: IRType::Bool,
                    value: LitVal::Bool { value: true },
                    span: None,
                })),
                ty: IRType::Set {
                    element: Box::new(IRType::Bool),
                },
                span: None,
            }),
            span: None,
        };
        let bool_property = IRExpr::BinOp {
            op: "OpEq".to_owned(),
            left: Box::new(bool_card),
            right: Box::new(IRExpr::Lit {
                ty: IRType::Int,
                value: LitVal::Int { value: 1 },
                span: None,
            }),
            ty: IRType::Bool,
            span: None,
        };

        let enum_card = IRExpr::Card {
            expr: Box::new(IRExpr::SetComp {
                var: "state".to_owned(),
                domain: enum_ty.clone(),
                source: None,
                filter: Box::new(IRExpr::Lit {
                    ty: IRType::Bool,
                    value: LitVal::Bool { value: true },
                    span: None,
                }),
                projection: Some(Box::new(IRExpr::BinOp {
                    op: "OpEq".to_owned(),
                    left: Box::new(IRExpr::Var {
                        name: "state".to_owned(),
                        ty: enum_ty,
                        span: None,
                    }),
                    right: Box::new(IRExpr::Ctor {
                        enum_name: "State".to_owned(),
                        ctor: "Open".to_owned(),
                        args: vec![],
                        span: None,
                    }),
                    ty: IRType::Bool,
                    span: None,
                })),
                ty: IRType::Set {
                    element: Box::new(IRType::Bool),
                },
                span: None,
            }),
            span: None,
        };
        let enum_property = IRExpr::BinOp {
            op: "OpEq".to_owned(),
            left: Box::new(enum_card),
            right: Box::new(IRExpr::Lit {
                ty: IRType::Int,
                value: LitVal::Int { value: 2 },
                span: None,
            }),
            ty: IRType::Bool,
            span: None,
        };

        for property in [bool_property, enum_property] {
            let encoded = encode_prop_expr_with_ctx(&pool, &vctx, &defs, &ctx, &property, 0)
                .expect("projected finite-domain set-comprehension cardinality should encode");
            let solver = AbideSolver::new();
            solver.assert(smt::bool_not(&encoded));
            assert_eq!(solver.check(), SatResult::Unsat);
        }
    }

    #[test]
    fn encode_card_counts_distinct_entity_projection_values() {
        let entity = make_order_entity();
        let ir = IRProgram {
            interfaces: vec![],
            entities: vec![entity.clone()],
            ..empty_ir()
        };
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let mut scopes = HashMap::new();
        scopes.insert("Order".to_owned(), 2usize);
        let pool = create_slot_pool(&[entity], &scopes, 0).expect("valid test encoding");
        let ctx = PropertyCtx::new();
        let projected = IRExpr::SetComp {
            var: "o".to_owned(),
            domain: IRType::Entity {
                name: "Order".to_owned(),
            },
            source: None,
            filter: Box::new(IRExpr::Lit {
                ty: IRType::Bool,
                value: LitVal::Bool { value: true },
                span: None,
            }),
            projection: Some(Box::new(IRExpr::Field {
                expr: Box::new(IRExpr::Var {
                    name: "o".to_owned(),
                    ty: IRType::Entity {
                        name: "Order".to_owned(),
                    },
                    span: None,
                }),
                field: "status".to_owned(),
                ty: IRType::Int,
                span: None,
            })),
            ty: IRType::Set {
                element: Box::new(IRType::Int),
            },
            span: None,
        };

        let count = encode_card(&pool, &vctx, &defs, &ctx, &projected, 0)
            .expect("entity projection cardinality should encode");
        let solver = AbideSolver::new();
        solver.assert(pool.active_at("Order", 0, 0).unwrap().to_bool().unwrap());
        solver.assert(pool.active_at("Order", 1, 0).unwrap().to_bool().unwrap());
        solver.assert(
            smt::smt_eq(
                pool.field_at("Order", 0, "status", 0).unwrap(),
                &smt::int_val(7),
            )
            .unwrap(),
        );
        solver.assert(
            smt::smt_eq(
                pool.field_at("Order", 1, "status", 0).unwrap(),
                &smt::int_val(7),
            )
            .unwrap(),
        );
        solver.assert(smt::bool_not(
            &smt::smt_eq(&count, &smt::int_val(1)).unwrap(),
        ));
        assert_eq!(solver.check(), SatResult::Unsat);
    }

    #[test]
    fn encode_prop_expr_with_ctx_supports_finite_sourced_setcomp_cardinality() {
        let ir = empty_ir();
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let pool = empty_pool();
        let ctx = PropertyCtx::new();
        let int_ty = IRType::Int;
        let set_int_ty = IRType::Set {
            element: Box::new(int_ty.clone()),
        };
        let card = IRExpr::Card {
            expr: Box::new(IRExpr::SetComp {
                var: "x".to_owned(),
                domain: int_ty.clone(),
                source: Some(Box::new(IRExpr::SetLit {
                    elements: vec![
                        IRExpr::Lit {
                            ty: int_ty.clone(),
                            value: LitVal::Int { value: 1 },
                            span: None,
                        },
                        IRExpr::Lit {
                            ty: int_ty.clone(),
                            value: LitVal::Int { value: 2 },
                            span: None,
                        },
                        IRExpr::Lit {
                            ty: int_ty.clone(),
                            value: LitVal::Int { value: 2 },
                            span: None,
                        },
                    ],
                    ty: set_int_ty.clone(),
                    span: None,
                })),
                filter: Box::new(IRExpr::BinOp {
                    op: "OpGt".to_owned(),
                    left: Box::new(IRExpr::Var {
                        name: "x".to_owned(),
                        ty: int_ty.clone(),
                        span: None,
                    }),
                    right: Box::new(IRExpr::Lit {
                        ty: int_ty.clone(),
                        value: LitVal::Int { value: 1 },
                        span: None,
                    }),
                    ty: IRType::Bool,
                    span: None,
                }),
                projection: None,
                ty: set_int_ty,
                span: None,
            }),
            span: None,
        };
        let property = IRExpr::BinOp {
            op: "OpEq".to_owned(),
            left: Box::new(card),
            right: Box::new(IRExpr::Lit {
                ty: IRType::Int,
                value: LitVal::Int { value: 1 },
                span: None,
            }),
            ty: IRType::Bool,
            span: None,
        };

        let encoded = encode_prop_expr_with_ctx(&pool, &vctx, &defs, &ctx, &property, 0)
            .expect("finite sourced set-comprehension cardinality should encode");
        let solver = AbideSolver::new();
        solver.assert(smt::bool_not(&encoded));
        assert_eq!(solver.check(), SatResult::Unsat);
    }

    #[test]
    fn encode_prop_expr_with_ctx_supports_store_sourced_projected_setcomp_values() {
        let entity = make_order_entity();
        let ir = IRProgram {
            interfaces: vec![],
            entities: vec![entity.clone()],
            ..empty_ir()
        };
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let mut scopes = HashMap::new();
        scopes.insert("Order".to_owned(), 2usize);
        let pool = create_slot_pool(&[entity], &scopes, 0).expect("valid test encoding");
        let mut ranges = HashMap::new();
        ranges.insert(
            "orders".to_owned(),
            crate::verify::scope::VerifyStoreRange {
                entity_type: "Order".to_owned(),
                start_slot: 0,
                min_active: 0,
                slot_count: 2,
            },
        );
        let ctx = PropertyCtx::new().with_store_ranges(ranges);

        let order_ty = IRType::Entity {
            name: "Order".to_owned(),
        };
        let set_int_ty = IRType::Set {
            element: Box::new(IRType::Int),
        };
        let status_set = IRExpr::SetComp {
            var: "o".to_owned(),
            domain: order_ty.clone(),
            source: Some(Box::new(IRExpr::Var {
                name: "orders".to_owned(),
                ty: IRType::Set {
                    element: Box::new(order_ty.clone()),
                },
                span: None,
            })),
            filter: Box::new(IRExpr::Lit {
                ty: IRType::Bool,
                value: LitVal::Bool { value: true },
                span: None,
            }),
            projection: Some(Box::new(IRExpr::Field {
                expr: Box::new(IRExpr::Var {
                    name: "o".to_owned(),
                    ty: order_ty,
                    span: None,
                }),
                field: "status".to_owned(),
                ty: IRType::Int,
                span: None,
            })),
            ty: set_int_ty,
            span: None,
        };
        let property = IRExpr::Index {
            map: Box::new(status_set),
            key: Box::new(IRExpr::Lit {
                ty: IRType::Int,
                value: LitVal::Int { value: 7 },
                span: None,
            }),
            ty: IRType::Bool,
            span: None,
        };

        let encoded = encode_prop_expr_with_ctx(&pool, &vctx, &defs, &ctx, &property, 0)
            .expect("store-sourced projection set-comprehension should encode");
        let solver = AbideSolver::new();
        solver.assert(pool.active_at("Order", 0, 0).unwrap().to_bool().unwrap());
        solver.assert(pool.active_at("Order", 1, 0).unwrap().to_bool().unwrap());
        solver.assert(
            smt::smt_eq(
                pool.field_at("Order", 0, "status", 0).unwrap(),
                &smt::int_val(7),
            )
            .unwrap(),
        );
        solver.assert(
            smt::smt_eq(
                pool.field_at("Order", 1, "status", 0).unwrap(),
                &smt::int_val(3),
            )
            .unwrap(),
        );
        solver.assert(smt::bool_not(&encoded));
        assert_eq!(solver.check(), SatResult::Unsat);
    }

    #[test]
    fn normalize_verifier_choose_hoists_independent_setcomp_projection_choices() {
        let int_ty = IRType::Int;
        let set_int_ty = IRType::Set {
            element: Box::new(int_ty.clone()),
        };
        let expr = IRExpr::SetComp {
            var: "x".to_owned(),
            domain: int_ty.clone(),
            source: Some(Box::new(IRExpr::SetLit {
                elements: vec![IRExpr::Lit {
                    ty: int_ty.clone(),
                    value: LitVal::Int { value: 0 },
                    span: None,
                }],
                ty: set_int_ty.clone(),
                span: None,
            })),
            filter: Box::new(IRExpr::Lit {
                ty: IRType::Bool,
                value: LitVal::Bool { value: true },
                span: None,
            }),
            projection: Some(Box::new(IRExpr::Choose {
                var: "candidate".to_owned(),
                domain: int_ty.clone(),
                predicate: None,
                ty: int_ty,
                span: None,
            })),
            ty: set_int_ty,
            span: None,
        };

        let (bindings, normalized) =
            normalize_verifier_choose_term(&expr).expect("setcomp projection choose");
        assert_eq!(bindings.len(), 1);
        assert!(matches!(bindings[0].expr, IRExpr::Choose { .. }));
        assert!(matches!(normalized, IRExpr::SetComp { .. }));
    }

    #[test]
    fn encode_prop_expr_respects_store_scoped_entity_quantifiers() {
        let entity = make_order_entity();
        let ir = IRProgram {
            interfaces: vec![],
            entities: vec![entity.clone()],
            ..empty_ir()
        };
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let mut scopes = HashMap::new();
        scopes.insert("Order".to_owned(), 2usize);
        let pool = create_slot_pool(&[entity], &scopes, 0).expect("valid test encoding");
        let mut ranges = HashMap::new();
        ranges.insert(
            "pending".to_owned(),
            crate::verify::scope::VerifyStoreRange {
                entity_type: "Order".to_owned(),
                start_slot: 0,
                min_active: 0,
                slot_count: 1,
            },
        );
        ranges.insert(
            "archived".to_owned(),
            crate::verify::scope::VerifyStoreRange {
                entity_type: "Order".to_owned(),
                start_slot: 1,
                min_active: 0,
                slot_count: 1,
            },
        );
        let ctx = PropertyCtx::new().with_store_ranges(ranges);

        let order_var = |name: &str| IRExpr::Var {
            name: name.to_owned(),
            ty: IRType::Entity {
                name: "Order".to_owned(),
            },
            span: None,
        };
        let membership = |store_name: &str, var: &str| IRExpr::Index {
            map: Box::new(IRExpr::Var {
                name: store_name.to_owned(),
                ty: IRType::Map {
                    key: Box::new(IRType::Int),
                    value: Box::new(IRType::Bool),
                },
                span: None,
            }),
            key: Box::new(order_var(var)),
            ty: IRType::Bool,
            span: None,
        };
        let status_is_one = |var: &str| IRExpr::BinOp {
            op: "OpEq".to_owned(),
            left: Box::new(IRExpr::Field {
                expr: Box::new(order_var(var)),
                field: "status".to_owned(),
                ty: IRType::Int,
                span: None,
            }),
            right: Box::new(IRExpr::Lit {
                ty: IRType::Int,
                value: LitVal::Int { value: 1 },
                span: None,
            }),
            ty: IRType::Bool,
            span: None,
        };

        let forall_pending = IRExpr::Forall {
            var: "o".to_owned(),
            domain: IRType::Entity {
                name: "Order".to_owned(),
            },
            body: Box::new(IRExpr::BinOp {
                op: "OpImplies".to_owned(),
                left: Box::new(membership("pending", "o")),
                right: Box::new(status_is_one("o")),
                ty: IRType::Bool,
                span: None,
            }),
            span: None,
        };
        let exists_pending = IRExpr::Exists {
            var: "o".to_owned(),
            domain: IRType::Entity {
                name: "Order".to_owned(),
            },
            body: Box::new(IRExpr::BinOp {
                op: "OpAnd".to_owned(),
                left: Box::new(membership("pending", "o")),
                right: Box::new(status_is_one("o")),
                ty: IRType::Bool,
                span: None,
            }),
            span: None,
        };
        let one_pending = IRExpr::One {
            var: "o".to_owned(),
            domain: IRType::Entity {
                name: "Order".to_owned(),
            },
            body: Box::new(IRExpr::BinOp {
                op: "OpAnd".to_owned(),
                left: Box::new(membership("pending", "o")),
                right: Box::new(status_is_one("o")),
                ty: IRType::Bool,
                span: None,
            }),
            span: None,
        };
        let lone_pending = IRExpr::Lone {
            var: "o".to_owned(),
            domain: IRType::Entity {
                name: "Order".to_owned(),
            },
            body: Box::new(IRExpr::BinOp {
                op: "OpAnd".to_owned(),
                left: Box::new(membership("pending", "o")),
                right: Box::new(status_is_one("o")),
                ty: IRType::Bool,
                span: None,
            }),
            span: None,
        };

        let forall = encode_prop_expr(&pool, &vctx, &defs, &ctx, &forall_pending, 0)
            .expect("store-scoped forall");
        let exists = encode_prop_expr(&pool, &vctx, &defs, &ctx, &exists_pending, 0)
            .expect("store-scoped exists");
        let one =
            encode_prop_expr(&pool, &vctx, &defs, &ctx, &one_pending, 0).expect("store-scoped one");
        let lone = encode_prop_expr(&pool, &vctx, &defs, &ctx, &lone_pending, 0)
            .expect("store-scoped lone");
        let slot_0_ctx = ctx.with_binding("o", "Order", 0);
        let pending_membership = encode_prop_expr(
            &pool,
            &vctx,
            &defs,
            &slot_0_ctx,
            &membership("pending", "o"),
            0,
        )
        .expect("direct pending membership");
        let archived_membership = encode_prop_expr(
            &pool,
            &vctx,
            &defs,
            &slot_0_ctx,
            &membership("archived", "o"),
            0,
        )
        .expect("direct archived membership");

        let solver = AbideSolver::new();
        solver.assert(
            pool.active_at("Order", 0, 0)
                .expect("active0")
                .to_bool()
                .expect("bool"),
        );
        solver.assert(
            pool.active_at("Order", 1, 0)
                .expect("active1")
                .to_bool()
                .expect("bool"),
        );
        solver.assert(&smt::int_eq(
            pool.field_at("Order", 0, "status", 0)
                .expect("status0")
                .as_int()
                .expect("int"),
            &smt::int_lit(1),
        ));
        solver.assert(&smt::int_eq(
            pool.field_at("Order", 1, "status", 0)
                .expect("status1")
                .as_int()
                .expect("int"),
            &smt::int_lit(1),
        ));

        solver.assert(&smt::bool_not(&forall));
        assert_eq!(solver.check(), SatResult::Unsat);

        let solver = AbideSolver::new();
        solver.assert(
            pool.active_at("Order", 0, 0)
                .expect("active0")
                .to_bool()
                .expect("bool"),
        );
        solver.assert(&smt::int_eq(
            pool.field_at("Order", 0, "status", 0)
                .expect("status0")
                .as_int()
                .expect("int"),
            &smt::int_lit(0),
        ));
        solver.assert(&smt::bool_not(&forall));
        assert_eq!(solver.check(), SatResult::Sat);

        let solver = AbideSolver::new();
        solver.assert(
            pool.active_at("Order", 0, 0)
                .expect("active0")
                .to_bool()
                .expect("bool"),
        );
        solver.assert(
            pool.active_at("Order", 1, 0)
                .expect("active1")
                .to_bool()
                .expect("bool"),
        );
        solver.assert(&smt::int_eq(
            pool.field_at("Order", 0, "status", 0)
                .expect("status0")
                .as_int()
                .expect("int"),
            &smt::int_lit(1),
        ));
        solver.assert(&smt::int_eq(
            pool.field_at("Order", 1, "status", 0)
                .expect("status1")
                .as_int()
                .expect("int"),
            &smt::int_lit(1),
        ));
        solver.assert(&smt::bool_not(&exists));
        assert_eq!(solver.check(), SatResult::Unsat);

        let solver = AbideSolver::new();
        solver.assert(
            pool.active_at("Order", 0, 0)
                .expect("active0")
                .to_bool()
                .expect("bool"),
        );
        solver.assert(
            pool.active_at("Order", 1, 0)
                .expect("active1")
                .to_bool()
                .expect("bool"),
        );
        solver.assert(&smt::int_eq(
            pool.field_at("Order", 0, "status", 0)
                .expect("status0")
                .as_int()
                .expect("int"),
            &smt::int_lit(1),
        ));
        solver.assert(&smt::int_eq(
            pool.field_at("Order", 1, "status", 0)
                .expect("status1")
                .as_int()
                .expect("int"),
            &smt::int_lit(1),
        ));
        solver.assert(&smt::bool_not(&one));
        assert_eq!(solver.check(), SatResult::Unsat);

        let solver = AbideSolver::new();
        solver.assert(
            pool.active_at("Order", 0, 0)
                .expect("active0")
                .to_bool()
                .expect("bool"),
        );
        solver.assert(
            pool.active_at("Order", 1, 0)
                .expect("active1")
                .to_bool()
                .expect("bool"),
        );
        solver.assert(&smt::int_eq(
            pool.field_at("Order", 0, "status", 0)
                .expect("status0")
                .as_int()
                .expect("int"),
            &smt::int_lit(1),
        ));
        solver.assert(&smt::int_eq(
            pool.field_at("Order", 1, "status", 0)
                .expect("status1")
                .as_int()
                .expect("int"),
            &smt::int_lit(1),
        ));
        solver.assert(&smt::bool_not(&lone));
        assert_eq!(solver.check(), SatResult::Unsat);

        let solver = AbideSolver::new();
        solver.assert(
            pool.active_at("Order", 0, 0)
                .expect("active0")
                .to_bool()
                .expect("bool"),
        );
        solver.assert(&smt::bool_not(&pending_membership));
        assert_eq!(solver.check(), SatResult::Unsat);

        let solver = AbideSolver::new();
        solver.assert(
            pool.active_at("Order", 0, 0)
                .expect("active0")
                .to_bool()
                .expect("bool"),
        );
        solver.assert(&archived_membership);
        assert_eq!(solver.check(), SatResult::Unsat);
    }

    #[test]
    fn encode_prop_expr_store_scoped_forall_distinguishes_enum_constructors() {
        let status_ty = IRType::Enum {
            name: "Status".to_owned(),
            variants: vec![IRVariant::simple("Pending"), IRVariant::simple("Confirmed")],
        };
        let entity = IREntity {
            name: "Order".to_owned(),
            fields: vec![IRField {
                is_identity: false,
                name: "status".to_owned(),
                ty: status_ty.clone(),
                default: None,
                initial_constraint: None,
            }],
            transitions: vec![],
            derived_fields: vec![],
            invariants: vec![],
            fsm_decls: vec![],
        };
        let ir = IRProgram {
            entities: vec![entity.clone()],
            ..empty_ir()
        };
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let pool = create_slot_pool(
            std::slice::from_ref(&entity),
            &HashMap::from([("Order".to_owned(), 1_usize)]),
            0,
        )
        .expect("valid test encoding");
        let ctx = PropertyCtx::new().with_store_ranges(HashMap::from([(
            "orders".to_owned(),
            crate::verify::scope::VerifyStoreRange {
                entity_type: "Order".to_owned(),
                start_slot: 0,
                min_active: 1,
                slot_count: 1,
            },
        )]));
        let order_var = IRExpr::Var {
            name: "o".to_owned(),
            ty: IRType::Entity {
                name: "Order".to_owned(),
            },
            span: None,
        };
        let membership = IRExpr::Index {
            map: Box::new(IRExpr::Var {
                name: "orders".to_owned(),
                ty: IRType::Set {
                    element: Box::new(IRType::Entity {
                        name: "Order".to_owned(),
                    }),
                },
                span: None,
            }),
            key: Box::new(order_var.clone()),
            ty: IRType::Bool,
            span: None,
        };
        let status_confirmed = IRExpr::BinOp {
            op: "OpEq".to_owned(),
            left: Box::new(IRExpr::Field {
                expr: Box::new(order_var),
                field: "status".to_owned(),
                ty: status_ty,
                span: None,
            }),
            right: Box::new(IRExpr::Ctor {
                enum_name: "Status".to_owned(),
                ctor: "Confirmed".to_owned(),
                args: vec![],
                span: None,
            }),
            ty: IRType::Bool,
            span: None,
        };
        let forall_confirmed = IRExpr::Forall {
            var: "o".to_owned(),
            domain: IRType::Entity {
                name: "Order".to_owned(),
            },
            body: Box::new(IRExpr::BinOp {
                op: "OpImplies".to_owned(),
                left: Box::new(membership),
                right: Box::new(status_confirmed),
                ty: IRType::Bool,
                span: None,
            }),
            span: None,
        };
        let encoded = encode_prop_expr(&pool, &vctx, &defs, &ctx, &forall_confirmed, 0)
            .expect("store-scoped enum forall should encode");
        let pending_id = vctx.variants.id_of("Status", "Pending");
        let solver = AbideSolver::new();
        solver.assert(
            pool.active_at("Order", 0, 0)
                .expect("active")
                .to_bool()
                .expect("bool"),
        );
        solver.assert(&smt::int_eq(
            pool.field_at("Order", 0, "status", 0)
                .expect("status")
                .as_int()
                .expect("int"),
            &smt::int_lit(pending_id),
        ));
        solver.assert(&smt::bool_not(&encoded));
        assert_eq!(solver.check(), SatResult::Sat);
    }

    #[test]
    fn finite_enumeration_uses_registered_tags_even_in_nested_domains() {
        let ir = crate::verify::tests::lower_source_file("colors.ab",
            "enum Earlier = Other { n:int } | Last; enum Color = Red | Blue; enum Boxed = Wrap { color:Color }; fn shades():Color { @Blue }");
        let vctx = VerifyContext::from_ir(&ir);
        let domain = &vctx.enum_types["Color"];
        let values = finite_domain_values_with_payloads(&vctx, domain).unwrap();
        let blue = vctx.variants.try_id_of("Color", "Blue").unwrap();
        let IRType::Enum { variants, .. } = &vctx.enum_types["Boxed"] else {
            panic!("expected Boxed enum");
        };
        let fields = enumerate_finite_smt_field_values(&vctx, &variants[0].fields).unwrap();
        assert_eq!(fields.len(), 2);
        assert!(blue >= 2);
        assert_eq!(values.len(), 2);
        let solver = smt::AbideSolver::new();
        solver.assert(smt::bool_not(
            &smt::smt_eq(&values[1], &smt::int_val(blue)).unwrap(),
        ));
        assert_eq!(solver.check(), SatResult::Unsat);
        let solver = smt::AbideSolver::new();
        solver.assert(smt::bool_not(
            &smt::smt_eq(&fields[1][0], &smt::int_val(blue)).unwrap(),
        ));
        assert_eq!(solver.check(), SatResult::Unsat);
    }

    #[test]
    fn quantified_keys_include_constructors_with_nonzero_tags() {
        let ir = crate::verify::tests::lower_source_file(
            "colors.ab",
            "enum Color = Red | Blue; fn has_blue(): bool { exists k: Color | k == @Blue }",
        );
        let mut vctx = VerifyContext::from_ir(&ir);
        let mut variants = crate::verify::context::VariantMap::new();
        variants.register_enum("Other", &["First".into(), "Second".into()]);
        variants.register_enum("Color", &["Red".into(), "Blue".into()]);
        vctx.variants = variants;
        let property = encode_prop_expr(
            &empty_pool(),
            &vctx,
            &defenv::DefEnv::from_ir(&ir),
            &PropertyCtx::new(),
            &ir.functions[0].body,
            0,
        )
        .unwrap();
        let solver = smt::AbideSolver::new();
        solver.assert(smt::bool_not(&property));
        assert_eq!(solver.check(), SatResult::Unsat);
    }

    #[test]
    fn encode_prop_quantifier_helper_recognizes_quantifier_families() {
        let entity = make_order_entity();
        let enum_domain = IRType::Enum {
            name: "Status".to_owned(),
            variants: vec![IRVariant::simple("Pending"), IRVariant::simple("Done")],
        };
        let ir = IRProgram {
            interfaces: vec![],
            types: vec![IRTypeEntry {
                name: "Status".to_owned(),
                ty: enum_domain.clone(),
            }],
            entities: vec![entity.clone()],
            ..empty_ir()
        };
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let mut scopes = HashMap::new();
        scopes.insert("Order".to_owned(), 2usize);
        let pool = create_slot_pool(&[entity], &scopes, 0).expect("valid test encoding");
        let ctx = PropertyCtx::new();

        let make_quantifier = |kind: &str, var: &str, domain: IRType| match kind {
            "forall" => IRExpr::Forall {
                var: var.to_owned(),
                domain,
                body: Box::new(bool_literal(true)),
                span: None,
            },
            "exists" => IRExpr::Exists {
                var: var.to_owned(),
                domain,
                body: Box::new(bool_literal(true)),
                span: None,
            },
            "one" => IRExpr::One {
                var: var.to_owned(),
                domain,
                body: Box::new(bool_literal(true)),
                span: None,
            },
            "lone" => IRExpr::Lone {
                var: var.to_owned(),
                domain,
                body: Box::new(bool_literal(true)),
                span: None,
            },
            other => panic!("unknown quantifier kind: {other}"),
        };

        for kind in ["forall", "exists", "one", "lone"] {
            let entity_expr = make_quantifier(
                kind,
                "o",
                IRType::Entity {
                    name: "Order".to_owned(),
                },
            );
            assert!(
                encode_prop_quantifier_expr(&pool, &vctx, &defs, &ctx, &entity_expr, 0)
                    .expect("entity quantifier")
                    .is_some()
            );

            let enum_expr = make_quantifier(kind, "s", enum_domain.clone());
            assert!(
                encode_prop_quantifier_expr(&pool, &vctx, &defs, &ctx, &enum_expr, 0)
                    .expect("fieldless enum quantifier")
                    .is_some()
            );

            let native_expr = make_quantifier(kind, "b", IRType::Bool);
            assert!(
                encode_prop_quantifier_expr(&pool, &vctx, &defs, &ctx, &native_expr, 0)
                    .expect("native quantifier")
                    .is_some()
            );
        }

        assert!(
            encode_prop_quantifier_expr(&pool, &vctx, &defs, &ctx, &bool_literal(true), 0)
                .expect("non-quantifier")
                .is_none()
        );
    }

    #[test]
    fn encode_prop_expr_covers_non_entity_quantifier_branches() {
        let ir = IRProgram {
            interfaces: vec![],
            types: vec![crate::ir::types::IRTypeEntry {
                name: "Status".to_owned(),
                ty: IRType::Enum {
                    name: "Status".to_owned(),
                    variants: vec![IRVariant::simple("Pending"), IRVariant::simple("Done")],
                },
            }],
            ..empty_ir()
        };
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let pool = empty_pool();
        let ctx = PropertyCtx::new();
        let enum_domain = IRType::Enum {
            name: "Status".to_owned(),
            variants: vec![IRVariant::simple("Pending"), IRVariant::simple("Done")],
        };

        let bool_forall = IRExpr::Forall {
            var: "b".to_owned(),
            domain: IRType::Bool,
            body: Box::new(IRExpr::BinOp {
                op: "OpOr".to_owned(),
                left: Box::new(IRExpr::Var {
                    name: "b".to_owned(),
                    ty: IRType::Bool,
                    span: None,
                }),
                right: Box::new(IRExpr::UnOp {
                    op: "OpNot".to_owned(),
                    operand: Box::new(IRExpr::Var {
                        name: "b".to_owned(),
                        ty: IRType::Bool,
                        span: None,
                    }),
                    ty: IRType::Bool,
                    span: None,
                }),
                ty: IRType::Bool,
                span: None,
            }),
            span: None,
        };
        assert!(encode_prop_expr(&pool, &vctx, &defs, &ctx, &bool_forall, 0).is_ok());

        let enum_exists = IRExpr::Exists {
            var: "s".to_owned(),
            domain: enum_domain.clone(),
            body: Box::new(IRExpr::BinOp {
                op: "OpEq".to_owned(),
                left: Box::new(IRExpr::Var {
                    name: "s".to_owned(),
                    ty: IRType::Int,
                    span: None,
                }),
                right: Box::new(IRExpr::Lit {
                    ty: IRType::Int,
                    value: LitVal::Int { value: 0 },
                    span: None,
                }),
                ty: IRType::Bool,
                span: None,
            }),
            span: None,
        };
        assert!(encode_prop_expr(&pool, &vctx, &defs, &ctx, &enum_exists, 0).is_ok());

        let enum_one = IRExpr::One {
            var: "s".to_owned(),
            domain: enum_domain.clone(),
            body: Box::new(IRExpr::BinOp {
                op: "OpEq".to_owned(),
                left: Box::new(IRExpr::Var {
                    name: "s".to_owned(),
                    ty: IRType::Int,
                    span: None,
                }),
                right: Box::new(IRExpr::Lit {
                    ty: IRType::Int,
                    value: LitVal::Int { value: 0 },
                    span: None,
                }),
                ty: IRType::Bool,
                span: None,
            }),
            span: None,
        };
        assert!(encode_prop_expr(&pool, &vctx, &defs, &ctx, &enum_one, 0).is_ok());

        let enum_lone = IRExpr::Lone {
            var: "s".to_owned(),
            domain: enum_domain,
            body: Box::new(IRExpr::BinOp {
                op: "OpEq".to_owned(),
                left: Box::new(IRExpr::Var {
                    name: "s".to_owned(),
                    ty: IRType::Int,
                    span: None,
                }),
                right: Box::new(IRExpr::Lit {
                    ty: IRType::Int,
                    value: LitVal::Int { value: 0 },
                    span: None,
                }),
                ty: IRType::Bool,
                span: None,
            }),
            span: None,
        };
        assert!(encode_prop_expr(&pool, &vctx, &defs, &ctx, &enum_lone, 0).is_ok());
    }

    #[test]
    fn encode_prop_expr_with_ctx_enforces_scalar_choose_predicates() {
        let ir = empty_ir();
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let pool = empty_pool();
        let ctx = PropertyCtx::new();
        let expr = IRExpr::Let {
            bindings: vec![crate::ir::types::LetBinding {
                name: "n".to_owned(),
                ty: IRType::Int,
                expr: IRExpr::Choose {
                    var: "n".to_owned(),
                    domain: IRType::Int,
                    predicate: Some(Box::new(IRExpr::BinOp {
                        op: "OpEq".to_owned(),
                        left: Box::new(IRExpr::Var {
                            name: "n".to_owned(),
                            ty: IRType::Int,
                            span: None,
                        }),
                        right: Box::new(IRExpr::Lit {
                            ty: IRType::Int,
                            value: LitVal::Int { value: 1 },
                            span: None,
                        }),
                        ty: IRType::Bool,
                        span: None,
                    })),
                    ty: IRType::Int,
                    span: None,
                },
            }],
            body: Box::new(IRExpr::BinOp {
                op: "OpEq".to_owned(),
                left: Box::new(IRExpr::Var {
                    name: "n".to_owned(),
                    ty: IRType::Int,
                    span: None,
                }),
                right: Box::new(IRExpr::Lit {
                    ty: IRType::Int,
                    value: LitVal::Int { value: 1 },
                    span: None,
                }),
                ty: IRType::Bool,
                span: None,
            }),
            span: None,
        };

        let encoded =
            encode_prop_expr_with_ctx(&pool, &vctx, &defs, &ctx, &expr, 0).expect("encode choose");
        let solver = AbideSolver::new();
        solver.assert(&smt::bool_not(&encoded));
        assert_eq!(solver.check(), SatResult::Unsat);
    }

    #[test]
    fn path_guard_stack_and_expr_type_cover_local_helper_branches() {
        clear_path_guard_stack();
        push_path_guard(smt::bool_const(true));
        push_path_guard(smt::bool_const(false));
        let guard = current_path_guard();
        let solver = AbideSolver::new();
        solver.assert(&guard);
        assert_eq!(solver.check(), SatResult::Unsat);
        pop_path_guard();
        pop_path_guard();

        let prime = IRExpr::Prime {
            expr: Box::new(IRExpr::Lit {
                ty: IRType::Int,
                value: crate::ir::types::LitVal::Int { value: 1 },
                span: None,
            }),
            span: None,
        };
        assert_eq!(expr_type(&prime), Some(&IRType::Int));

        let let_expr = IRExpr::Let {
            bindings: vec![],
            body: Box::new(IRExpr::Lit {
                ty: IRType::Bool,
                value: crate::ir::types::LitVal::Bool { value: true },
                span: None,
            }),
            span: None,
        };
        assert_eq!(expr_type(&let_expr), Some(&IRType::Bool));
        assert!(expr_type(&IRExpr::Ctor {
            enum_name: "Status".to_owned(),
            ctor: "Open".to_owned(),
            args: vec![],
            span: None,
        })
        .is_none());
    }
}

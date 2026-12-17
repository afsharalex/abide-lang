//! Solver backend trait and Z3 implementation.
//!
//! This is the ONLY file in verify/ that imports from `z3::` directly.
//! All other files use type aliases and helper functions from `smt.rs`,
//! which dispatches to the active backend defined here.
//!
//! To add a second solver (e.g., CVC5):
//! 1. Implement `SolverBackend` for a `CVC5Backend` struct
//! 2. Change the type aliases in this file to point to CVC5Backend
//! 3. All verify/ code automatically uses the new backend

pub(super) mod cvc5_native;
mod errors;
use cvc5_native::{value as cvc5_value, Manager as Cvc5TermManager};
pub(crate) use errors::{checked, pending_error, FailureScope};
pub use errors::{BackendError, BackendResult};

/// Query the linked Z3 and CVC5 libraries for the CLI version report.
///
/// # Errors
/// Returns the backend error if the native solver cannot be constructed.
pub fn native_versions() -> BackendResult<(&'static str, String)> {
    let manager = Cvc5TermManager::new();
    let solver = manager.solver()?;
    Ok((z3::full_version(), solver.version()))
}

#[cfg(test)]
pub(crate) mod failure_probe;
#[cfg(test)]
mod failure_tests;

use std::borrow::Borrow;
use std::cell::{Cell, RefCell};
use std::fmt;

use std::collections::BTreeMap;
use std::rc::Rc;
use std::sync::atomic::{AtomicU64, Ordering};

// ── Z3 imports (the ONLY place in verify/ that touches z3::) ─────────
use z3::ast::RoundingMode as Z3RoundingMode;
use z3::ast::{
    Array as Z3Array, Ast as Z3Ast, Bool as Z3Bool, Dynamic as Z3Dynamic, Float as Z3Float,
    Int as Z3Int, Real as Z3Real, Seq as Z3Seq,
};
use z3::datatype_builder::create_datatypes as z3_create_datatypes;
use z3::{
    DatatypeAccessor as Z3DatatypeAccessor, DatatypeBuilder as Z3DatatypeBuilder,
    Fixedpoint as Z3Fixedpoint, FuncDecl as Z3FuncDecl, Model as Z3Model, Params as Z3Params,
    SatResult as Z3SatResult, Solver as Z3Solver, Sort as Z3Sort,
};

// ── Public re-exports for downstream consumers ──────────────────────
// These allow files that import from smt.rs (or directly from solver)
// to access z3 trait/type names without their own `use z3::` imports.
pub use z3::ast::Ast;

use cvc5::{
    unknown_explanation_to_string as cvc5_unknown_to_string, Kind as Cvc5Kind,
    Solver as Cvc5Solver, Sort as NativeCvc5Sort, Term as NativeCvc5Term,
};

// Error-carrying values preserve the existing batched SMT facade without
// constructing placeholder terms. Consumers must propagate or record Err.
type Cvc5Term = BackendResult<NativeCvc5Term>;
type Cvc5Sort = BackendResult<NativeCvc5Sort>;

// ── Solver-independent result type ──────────────────────────────────

/// Solver-independent satisfiability result.
///
/// `Unknown` carries the solver's reason string so timeout vs.
/// undecidable can be distinguished downstream.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SatResult {
    /// Solver found a model.
    Sat,
    /// Solver proved unsatisfiability.
    Unsat,
    /// Solver did not conclude. Carries the solver's reason string.
    Unknown(String),
    /// A backend API operation failed; this is not a solver verdict.
    Error(BackendError),
}

/// Result of a CHC (Constrained Horn Clause) satisfiability check.
/// Used by IC3/PDR and any other CHC-based verification strategy.
#[derive(Debug, Clone)]
pub enum ChcResult {
    /// Property holds — error state is unreachable.
    Proved,
    /// Property violated — error state is reachable.
    /// The answer string is the solver's derivation/counterexample in
    /// S-expression format (parseable for trace extraction).
    Counterexample(String),
    /// Solver could not determine result.
    Unknown(String),
}

/// Solver call limits applied at the actual backend check/query boundary.
///
/// A zero timeout means "no explicit limit". Callers should prefer passing a
/// clamped verifier budget here over setting a solver option separately.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SolverLimits {
    timeout_ms: u64,
}

impl SolverLimits {
    pub const NONE: Self = Self { timeout_ms: 0 };

    pub const fn from_timeout_ms(timeout_ms: u64) -> Self {
        Self { timeout_ms }
    }

    pub const fn timeout_ms(self) -> Option<u64> {
        if self.timeout_ms == 0 {
            None
        } else {
            Some(self.timeout_ms)
        }
    }
}

/// Backend-neutral view of a datatype constructor branch.
#[derive(Clone, Debug)]
pub struct DatatypeVariant<F> {
    pub name: String,
    pub constructor: F,
    pub tester: F,
    pub accessors: Vec<F>,
}

/// Backend-neutral datatype sort metadata consumed by the verifier.
#[derive(Debug)]
pub struct SolverDatatypeSort<S, F> {
    pub sort: S,
    pub variants: Vec<DatatypeVariant<F>>,
}

/// The only sort of a one-element datatype group.
fn single_datatype<D>(family: SolverFamily, mut group: Vec<D>) -> BackendResult<D> {
    match (group.pop(), group.is_empty()) {
        (Some(datatype), true) => Ok(datatype),
        _ => Err(BackendError {
            backend: family,
            operation: "datatype",
            message: "expected exactly one datatype sort".to_owned(),
        }),
    }
}

#[derive(Clone)]
pub struct Cvc5Context {
    // Rust drops fields in declaration order: release cached terms before
    // releasing the manager that owns them.
    named_constants: Rc<RefCell<BTreeMap<String, Vec<NativeCvc5Term>>>>,
    array_definitions: Rc<RefCell<BTreeMap<u64, Cvc5ArrayDefinition>>>,
    tm: Cvc5TermManager,
}

#[derive(Clone)]
struct Cvc5ArrayDefinition {
    captures: Vec<NativeCvc5Term>,
    index: NativeCvc5Term,
    body: NativeCvc5Term,
}

impl Cvc5Context {
    /// Match Z3's named-constant semantics. CVC5's mk_const is always fresh,
    /// even for identical names. Compare actual sorts, not their display text:
    /// distinct datatype/uninterpreted sorts can have the same printed name.
    fn named_constant(&self, name: &str, sort: NativeCvc5Sort) -> Cvc5Term {
        let mut constants = self.named_constants.borrow_mut();
        let overloads = constants.entry(name.to_owned()).or_default();
        if let Some(term) = overloads.iter().find(|term| term.sort() == sort) {
            return Ok(term.clone());
        }
        let term = self.tm.mk_const(sort, name)?;
        overloads.push(term.clone());
        Ok(term)
    }
}

impl fmt::Debug for Cvc5Context {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Cvc5Context").finish_non_exhaustive()
    }
}

#[derive(Clone)]
pub struct Cvc5Model {
    solver: Rc<RefCell<Cvc5Solver>>,
    context: Cvc5Context,
}

impl Cvc5Model {
    fn eval_term(&self, term: &Cvc5Term) -> BackendResult<Option<NativeCvc5Term>> {
        let term = cvc5_normalize_arrays(&self.context, cvc5_value(term)?)?;
        if cvc5_contains_array_definition(&self.context, &term)? {
            return Ok(None);
        }
        checked(SolverFamily::Cvc5, "model_read", || {
            cvc5_native::native("get_value", self.solver.as_ref().borrow().get_value(term))
                .map(Some)
        })
    }
}

impl fmt::Debug for Cvc5Model {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Cvc5Model").finish_non_exhaustive()
    }
}

#[derive(Clone, Default)]
pub struct Cvc5Params {
    values: BTreeMap<String, String>,
}

impl fmt::Debug for Cvc5Params {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Cvc5Params")
            .field("values", &self.values)
            .finish()
    }
}

#[derive(Clone)]
pub struct Cvc5DatatypeBuilder {
    tm: Cvc5TermManager,
    name: String,
    variants: Vec<(String, Vec<(String, Cvc5DatatypeAccessor)>)>,
}

/// The codomain of a CVC5 datatype selector: a finished sort, or a datatype
/// of the group under construction, named before its sort exists.
#[derive(Clone, Debug)]
pub enum Cvc5DatatypeAccessor {
    Sort(Cvc5Sort),
    Datatype(String),
}

impl fmt::Debug for Cvc5DatatypeBuilder {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Cvc5DatatypeBuilder")
            .field("name", &self.name)
            .field("variants", &self.variants)
            .finish()
    }
}

/// Concrete solver backend families supported by the verifier.
///
/// This stays separate from CLI-facing selection because the runtime
/// dispatcher will eventually support modes like `auto` and `both`
/// that are not themselves backend implementations.
#[repr(u8)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SolverFamily {
    Z3,
    Cvc5,
}

thread_local! {
    static ACTIVE_SOLVER_FAMILY: RefCell<SolverFamily> = const { RefCell::new(SolverFamily::Z3) };
}

pub fn active_solver_family() -> SolverFamily {
    ACTIVE_SOLVER_FAMILY.with(|family| *family.borrow())
}

pub fn is_solver_family_available(family: SolverFamily) -> bool {
    match family {
        SolverFamily::Z3 => true,
        SolverFamily::Cvc5 => true,
    }
}

pub fn set_active_solver_family(family: SolverFamily) -> Result<(), String> {
    if !is_solver_family_available(family) {
        return Err(match family {
            SolverFamily::Z3 => "z3 backend is not available".to_owned(),
            SolverFamily::Cvc5 => "cvc5 backend is not available".to_owned(),
        });
    }
    ACTIVE_SOLVER_FAMILY.with(|active| *active.borrow_mut() = family);
    Ok(())
}

/// High-level verifier task classes used for backend routing.
///
/// The goal is not to mirror every call site one-to-one. This is a
/// coarse classification the router can use to prefer a solver with
/// the right theory support or proof engine for a given request.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum VerificationTask {
    Satisfiability,
    BoundedModelCheck,
    Property,
    Scene,
    FunctionVc,
    Theorem,
    Liveness,
    Chc,
}

/// Backend capability profile used by the future multi-solver router.
///
/// This is intentionally descriptive rather than prescriptive: a
/// backend may support a feature natively, via a shim, or not at all.
/// The router can then prefer the strongest native backend while
/// still allowing a fallback encoding when appropriate.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SolverCapabilities {
    pub arrays: bool,
    pub datatypes: bool,
    pub quantifiers: bool,
    pub models: bool,
    pub incremental: bool,
    pub chc: bool,
    pub native_sequences: bool,
    pub native_bags: bool,
    pub unsat_cores: bool,
}

impl SolverCapabilities {
    pub const fn supports(self, task: VerificationTask) -> bool {
        match task {
            VerificationTask::Satisfiability
            | VerificationTask::BoundedModelCheck
            | VerificationTask::Property
            | VerificationTask::Scene
            | VerificationTask::FunctionVc
            | VerificationTask::Theorem
            | VerificationTask::Liveness => {
                self.arrays && self.quantifiers && self.models && self.incremental
            }
            VerificationTask::Chc => self.chc,
        }
    }
}

/// Fine-grained theory/features requested by an encoding path.
///
/// The current Z3 backend satisfies the baseline profile. CVC5 can
/// later advertise stronger native support for sequences and bags
/// without forcing the front-end encoding to guess blindly.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct BackendRequirements {
    pub sequences: bool,
    pub bags: bool,
    pub unsat_cores: bool,
    pub chc: bool,
}

impl BackendRequirements {
    pub const fn for_task(task: VerificationTask) -> Self {
        Self {
            sequences: false,
            bags: false,
            unsat_cores: false,
            chc: matches!(task, VerificationTask::Chc),
        }
    }
}

/// Routing score used to prefer one backend over another for a task.
///
/// Higher is better. Negative values mean "do not select".
pub fn backend_score(
    family: SolverFamily,
    capabilities: SolverCapabilities,
    task: VerificationTask,
    requirements: BackendRequirements,
) -> i32 {
    if !capabilities.supports(task) {
        return -1;
    }
    if requirements.chc && !capabilities.chc {
        return -1;
    }
    if requirements.unsat_cores && !capabilities.unsat_cores {
        return -1;
    }

    let mut score = 0;

    if requirements.bags {
        score += if capabilities.native_bags { 100 } else { -20 };
    }
    if requirements.sequences {
        score += if capabilities.native_sequences {
            40
        } else {
            -10
        };
    }

    // Z3 remains the preferred CHC backend until a second CHC path is
    // implemented and validated to the same standard.
    if task == VerificationTask::Chc && family == SolverFamily::Z3 {
        score += 50;
    }

    score
}

// ── SolverBackend trait ─────────────────────────────────────────────

/// Abstraction over an SMT solver backend.
///
/// Associated types represent the concrete AST node kinds, sorts,
/// function declarations, models, and ADT construction types.
///
/// This trait does NOT need to be object-safe (`dyn SolverBackend`).
/// All dispatch is compile-time via type aliases.
pub trait SolverBackend: Sized {
    /// Which concrete backend family this implementation belongs to.
    fn family() -> SolverFamily;

    /// Native capabilities available on this backend.
    fn capabilities() -> SolverCapabilities;

    /// Backend-owned term construction context.
    ///
    /// Z3 does not require one, so it uses `()`. CVC5 will use this for
    /// its `TermManager`-style API.
    type Context: Clone + fmt::Debug;

    /// Create or obtain a backend context suitable for term construction.
    fn context_new() -> Self::Context;

    // ── Associated AST types ────────────────────────────────────────
    /// Boolean AST node.
    type Bool: Clone + fmt::Debug;
    /// Integer AST node.
    type Int: Clone + fmt::Debug;
    /// Real AST node.
    type Real: Clone + fmt::Debug;
    /// IEEE-754 binary64 floating-point AST node (DDR-059). Distinct from
    /// [`Self::Real`]: `real` denotes mathematical reals, `float` is binary64 with
    /// rounding, NaN, infinities, and signed zero. Only the Z3 backend supports
    /// it; the `float_*` methods default to `unimplemented!` so other backends
    /// need not implement floating point (float obligations route to Z3).
    type Float: Clone + fmt::Debug;
    /// Dynamically-typed AST node (uninterpreted / generic).
    type Dynamic: Clone + fmt::Debug;
    /// Array AST node.
    type Array: Clone + fmt::Debug;

    // ── Sort / type ─────────────────────────────────────────────────
    type Sort: Clone + fmt::Debug + PartialEq;

    // ── Function declarations ───────────────────────────────────────
    type FuncDecl: fmt::Debug;

    // ── Model (counterexample extraction) ───────────────────────────
    type Model: fmt::Debug;

    // ── ADT construction ────────────────────────────────────────────
    type DatatypeSort: fmt::Debug;
    type DatatypeAccessor: fmt::Debug;
    type DatatypeBuilder: fmt::Debug;

    // ── CHC solving (IC3/PDR) ──────────────────────────────────────
    // No Fixedpoint associated type — CHC solving is exposed as a
    // single high-level method. Z3 uses Spacer internally; CVC5 would
    // use its own CHC solver.

    // ── Params ──────────────────────────────────────────────────────
    type Params: fmt::Debug;

    // ── Solver lifecycle ────────────────────────────────────────────
    fn solver_new(ctx: &Self::Context) -> BackendResult<Self>;
    fn solver_assert(&self, c: &Self::Bool) -> BackendResult<()>;
    fn solver_check(&self) -> BackendResult<SatResult>;
    fn solver_check_with_limits(&self, limits: SolverLimits) -> BackendResult<SatResult> {
        if let Some(timeout_ms) = limits.timeout_ms() {
            self.solver_set_timeout(timeout_ms)?;
        }
        self.solver_check()
    }
    fn solver_push(&self) -> BackendResult<()>;
    fn solver_pop(&self) -> BackendResult<()>;
    fn solver_set_timeout(&self, ms: u64) -> BackendResult<()>;
    fn solver_get_model(&self) -> BackendResult<Option<Self::Model>>;

    // ── Bool operations ─────────────────────────────────────────────
    fn bool_const(ctx: &Self::Context, val: bool) -> Self::Bool;
    fn bool_var(ctx: &Self::Context, name: &str) -> Self::Bool;
    fn bool_and(ctx: &Self::Context, args: &[&Self::Bool]) -> Self::Bool;
    fn bool_or(ctx: &Self::Context, args: &[&Self::Bool]) -> Self::Bool;
    fn bool_not(ctx: &Self::Context, b: &Self::Bool) -> Self::Bool;
    fn bool_implies(ctx: &Self::Context, a: &Self::Bool, b: &Self::Bool) -> Self::Bool;
    fn bool_xor(ctx: &Self::Context, a: &Self::Bool, b: &Self::Bool) -> Self::Bool;
    fn bool_eq(ctx: &Self::Context, a: &Self::Bool, b: &Self::Bool) -> Self::Bool;
    fn bool_ite(
        ctx: &Self::Context,
        cond: &Self::Bool,
        t: &Self::Bool,
        e: &Self::Bool,
    ) -> Self::Bool;

    // ── Int operations ──────────────────────────────────────────────
    fn int_lit(ctx: &Self::Context, n: i64) -> Self::Int;
    fn exact_int_val(ctx: &Self::Context, value: &abide_core::integer::LargeInt) -> Self::Int;
    fn int_var(ctx: &Self::Context, name: &str) -> Self::Int;
    fn int_add(ctx: &Self::Context, args: &[&Self::Int]) -> Self::Int;
    /// Left-fold subtraction; one operand is unchanged. Use `int_neg` to negate.
    fn int_sub(ctx: &Self::Context, args: &[&Self::Int]) -> Self::Int;
    fn int_mul(ctx: &Self::Context, args: &[&Self::Int]) -> Self::Int;
    fn int_div(ctx: &Self::Context, a: &Self::Int, b: &Self::Int) -> Self::Int;
    fn int_modulo(ctx: &Self::Context, a: &Self::Int, b: &Self::Int) -> Self::Int;
    fn int_neg(ctx: &Self::Context, a: &Self::Int) -> Self::Int;
    fn int_eq(ctx: &Self::Context, a: &Self::Int, b: &Self::Int) -> Self::Bool;
    fn int_lt(ctx: &Self::Context, a: &Self::Int, b: &Self::Int) -> Self::Bool;
    fn int_le(ctx: &Self::Context, a: &Self::Int, b: &Self::Int) -> Self::Bool;
    fn int_gt(ctx: &Self::Context, a: &Self::Int, b: &Self::Int) -> Self::Bool;
    fn int_ge(ctx: &Self::Context, a: &Self::Int, b: &Self::Int) -> Self::Bool;
    fn int_ite(ctx: &Self::Context, cond: &Self::Bool, t: &Self::Int, e: &Self::Int) -> Self::Int;
    fn int_to_real(ctx: &Self::Context, a: &Self::Int) -> Self::Real;
    /// Floor of a real toward negative infinity (SMT-LIB `to_int`). Used to
    /// build Euclidean real modulo.
    fn real_to_int(ctx: &Self::Context, a: &Self::Real) -> Self::Int;

    // ── Real operations ─────────────────────────────────────────────
    fn real_val(ctx: &Self::Context, num: i64, den: i64) -> Self::Real;
    fn exact_real_val(ctx: &Self::Context, value: abide_core::real::Real) -> Self::Real;
    fn real_var(ctx: &Self::Context, name: &str) -> Self::Real;
    fn real_add(ctx: &Self::Context, args: &[&Self::Real]) -> Self::Real;
    /// Left-fold subtraction; one operand is unchanged. Use subtraction from zero to negate.
    fn real_sub(ctx: &Self::Context, args: &[&Self::Real]) -> Self::Real;
    fn real_mul(ctx: &Self::Context, args: &[&Self::Real]) -> Self::Real;
    fn real_div(ctx: &Self::Context, a: &Self::Real, b: &Self::Real) -> Self::Real;
    fn real_eq(ctx: &Self::Context, a: &Self::Real, b: &Self::Real) -> Self::Bool;
    fn real_lt(ctx: &Self::Context, a: &Self::Real, b: &Self::Real) -> Self::Bool;
    fn real_le(ctx: &Self::Context, a: &Self::Real, b: &Self::Real) -> Self::Bool;
    fn real_gt(ctx: &Self::Context, a: &Self::Real, b: &Self::Real) -> Self::Bool;
    fn real_ge(ctx: &Self::Context, a: &Self::Real, b: &Self::Real) -> Self::Bool;
    fn real_ite(
        ctx: &Self::Context,
        cond: &Self::Bool,
        t: &Self::Real,
        e: &Self::Real,
    ) -> Self::Real;

    // ── IEEE-754 binary64 floating point (DDR-059) ──────────────────
    // Arithmetic uses round-nearest-ties-to-even. Comparisons follow IEEE
    // semantics (e.g. `NaN` is unordered, `+0.0 == -0.0`). Default bodies
    // panic so only the Z3 backend need implement these; float-bearing
    // obligations are routed to Z3.
    #[doc(hidden)]
    fn float_unsupported() -> ! {
        unimplemented!("IEEE-754 floating point is only supported by the Z3 backend")
    }
    fn float_lit(_ctx: &Self::Context, _value: f64) -> Self::Float {
        Self::float_unsupported()
    }
    fn float_var(_ctx: &Self::Context, _name: &str) -> Self::Float {
        Self::float_unsupported()
    }
    fn float_add(_ctx: &Self::Context, _a: &Self::Float, _b: &Self::Float) -> Self::Float {
        Self::float_unsupported()
    }
    fn float_sub(_ctx: &Self::Context, _a: &Self::Float, _b: &Self::Float) -> Self::Float {
        Self::float_unsupported()
    }
    fn float_mul(_ctx: &Self::Context, _a: &Self::Float, _b: &Self::Float) -> Self::Float {
        Self::float_unsupported()
    }
    fn float_div(_ctx: &Self::Context, _a: &Self::Float, _b: &Self::Float) -> Self::Float {
        Self::float_unsupported()
    }
    /// Exact IEEE remainder with a nearest-integer quotient. This primitive
    /// is adjusted to Euclidean remainder by the backend-neutral SMT layer.
    fn float_ieee_rem(_ctx: &Self::Context, _a: &Self::Float, _b: &Self::Float) -> Self::Float {
        Self::float_unsupported()
    }
    /// IEEE-754 magnitude (`Z3_mk_fpa_abs`), used to build the Euclidean
    /// `float` `%` operator from primitives.
    fn float_abs(_ctx: &Self::Context, _a: &Self::Float) -> Self::Float {
        Self::float_unsupported()
    }
    /// Round toward negative infinity to an integral `float`
    /// (`Z3_mk_fpa_round_to_integral` with RTN).
    fn float_floor(_ctx: &Self::Context, _a: &Self::Float) -> Self::Float {
        Self::float_unsupported()
    }
    fn float_neg(_ctx: &Self::Context, _a: &Self::Float) -> Self::Float {
        Self::float_unsupported()
    }
    fn float_eq(_ctx: &Self::Context, _a: &Self::Float, _b: &Self::Float) -> Self::Bool {
        Self::float_unsupported()
    }
    fn float_lt(_ctx: &Self::Context, _a: &Self::Float, _b: &Self::Float) -> Self::Bool {
        Self::float_unsupported()
    }
    fn float_le(_ctx: &Self::Context, _a: &Self::Float, _b: &Self::Float) -> Self::Bool {
        Self::float_unsupported()
    }
    fn float_gt(_ctx: &Self::Context, _a: &Self::Float, _b: &Self::Float) -> Self::Bool {
        Self::float_unsupported()
    }
    fn float_ge(_ctx: &Self::Context, _a: &Self::Float, _b: &Self::Float) -> Self::Bool {
        Self::float_unsupported()
    }
    fn float_ite(
        _ctx: &Self::Context,
        _cond: &Self::Bool,
        _t: &Self::Float,
        _e: &Self::Float,
    ) -> Self::Float {
        Self::float_unsupported()
    }
    fn float_sort(_ctx: &Self::Context) -> Self::Sort {
        Self::float_unsupported()
    }
    fn dynamic_from_float(_ctx: &Self::Context, _f: &Self::Float) -> Self::Dynamic {
        Self::float_unsupported()
    }
    fn dynamic_as_float(_ctx: &Self::Context, _d: &Self::Dynamic) -> Option<Self::Float> {
        None
    }
    /// Read the `f64` value of a (model-evaluated) float numeral.
    fn float_as_f64(_ctx: &Self::Context, _f: &Self::Float) -> f64 {
        Self::float_unsupported()
    }

    // ── Sort operations ─────────────────────────────────────────────
    fn int_sort(ctx: &Self::Context) -> Self::Sort;
    fn bool_sort(ctx: &Self::Context) -> Self::Sort;
    fn real_sort(ctx: &Self::Context) -> Self::Sort;
    fn array_sort(ctx: &Self::Context, domain: &Self::Sort, range: &Self::Sort) -> Self::Sort;
    fn sort_array_domain(ctx: &Self::Context, s: &Self::Sort) -> Option<Self::Sort>;
    fn sort_array_range(ctx: &Self::Context, s: &Self::Sort) -> Option<Self::Sort>;
    fn sort_to_string(ctx: &Self::Context, s: &Self::Sort) -> String;

    // ── Dynamic operations ──────────────────────────────────────────
    fn dynamic_fresh(ctx: &Self::Context, prefix: &str, sort: &Self::Sort) -> Self::Dynamic;
    fn dynamic_const(ctx: &Self::Context, name: &str, sort: &Self::Sort) -> Self::Dynamic;
    fn dynamic_bound_var(ctx: &Self::Context, name: &str, sort: &Self::Sort) -> Self::Dynamic;
    fn dynamic_from_bool(ctx: &Self::Context, b: &Self::Bool) -> Self::Dynamic;
    fn dynamic_from_int(ctx: &Self::Context, i: &Self::Int) -> Self::Dynamic;
    fn dynamic_from_real(ctx: &Self::Context, r: &Self::Real) -> Self::Dynamic;
    fn dynamic_from_array(ctx: &Self::Context, a: &Self::Array) -> Self::Dynamic;
    fn dynamic_as_bool(ctx: &Self::Context, d: &Self::Dynamic) -> Option<Self::Bool>;
    fn dynamic_as_int(ctx: &Self::Context, d: &Self::Dynamic) -> Option<Self::Int>;
    fn dynamic_as_real(ctx: &Self::Context, d: &Self::Dynamic) -> Option<Self::Real>;
    fn dynamic_as_array(ctx: &Self::Context, d: &Self::Dynamic) -> Option<Self::Array>;
    fn dynamic_eq(ctx: &Self::Context, a: &Self::Dynamic, b: &Self::Dynamic) -> Self::Bool;
    fn dynamic_ite(
        ctx: &Self::Context,
        cond: &Self::Bool,
        t: &Self::Dynamic,
        e: &Self::Dynamic,
    ) -> Self::Dynamic;
    fn dynamic_get_sort(ctx: &Self::Context, d: &Self::Dynamic) -> Self::Sort;

    // ── Array operations ────────────────────────────────────────────
    // Native sequences keep equality, length and indexing consistent in all contexts.
    fn seq_sort(ctx: &Self::Context, element: &Self::Sort) -> Self::Sort;
    fn seq_empty(ctx: &Self::Context, element: &Self::Sort) -> Self::Dynamic;
    fn seq_unit(ctx: &Self::Context, element: &Self::Dynamic) -> Self::Dynamic;
    fn seq_concat(
        ctx: &Self::Context,
        left: &Self::Dynamic,
        right: &Self::Dynamic,
    ) -> Self::Dynamic;
    fn seq_length(ctx: &Self::Context, seq: &Self::Dynamic) -> Self::Int;
    fn seq_nth(ctx: &Self::Context, seq: &Self::Dynamic, index: &Self::Int) -> Self::Dynamic;
    fn seq_extract(
        ctx: &Self::Context,
        seq: &Self::Dynamic,
        offset: &Self::Int,
        length: &Self::Int,
    ) -> Self::Dynamic;
    fn array_new_const(
        ctx: &Self::Context,
        name: &str,
        domain: &Self::Sort,
        range: &Self::Sort,
    ) -> Self::Array;
    fn array_const_array(
        ctx: &Self::Context,
        domain: &Self::Sort,
        default: &Self::Dynamic,
    ) -> Self::Array;
    fn array_select(ctx: &Self::Context, a: &Self::Array, index: &Self::Dynamic) -> Self::Dynamic;
    fn array_store(
        ctx: &Self::Context,
        a: &Self::Array,
        index: &Self::Dynamic,
        value: &Self::Dynamic,
    ) -> Self::Array;
    fn array_eq(ctx: &Self::Context, a: &Self::Array, b: Self::Array) -> Self::Bool;
    fn array_ite(
        ctx: &Self::Context,
        cond: &Self::Bool,
        t: &Self::Array,
        e: &Self::Array,
    ) -> Self::Array;
    fn array_get_sort(ctx: &Self::Context, a: &Self::Array) -> Self::Sort;

    // ── Quantifiers ─────────────────────────────────────────────────
    fn forall(ctx: &Self::Context, bound: &[&Self::Dynamic], body: &Self::Bool) -> Self::Bool;
    fn exists(ctx: &Self::Context, bound: &[&Self::Dynamic], body: &Self::Bool) -> Self::Bool;
    fn lambda(ctx: &Self::Context, bound: &[&Self::Dynamic], body: &Self::Dynamic) -> Self::Array;

    // ── Function declarations ───────────────────────────────────────
    fn func_decl_new(
        ctx: &Self::Context,
        name: &str,
        domain: &[&Self::Sort],
        range: &Self::Sort,
    ) -> Self::FuncDecl;
    fn func_decl_apply(
        ctx: &Self::Context,
        f: &Self::FuncDecl,
        args: &[&Self::Dynamic],
    ) -> Self::Dynamic;
    fn func_decl_name(ctx: &Self::Context, f: &Self::FuncDecl) -> String;

    // ── ADT construction ────────────────────────────────────────────
    fn datatype_builder_new(ctx: &Self::Context, name: &str) -> Self::DatatypeBuilder;
    fn datatype_builder_variant(
        ctx: &Self::Context,
        builder: Self::DatatypeBuilder,
        name: &str,
        fields: Vec<(&str, Self::DatatypeAccessor)>,
    ) -> Self::DatatypeBuilder;
    fn datatype_builder_finish(
        ctx: &Self::Context,
        builder: Self::DatatypeBuilder,
    ) -> BackendResult<Self::DatatypeSort>;
    fn datatype_accessor_sort(ctx: &Self::Context, sort: Self::Sort) -> Self::DatatypeAccessor;
    /// A field whose sort is a datatype of the group being built, named
    /// before its sort exists. This is how a datatype refers to itself or to
    /// a mutually recursive sibling.
    fn datatype_accessor_datatype(ctx: &Self::Context, name: &str) -> Self::DatatypeAccessor;
    /// A placeholder for the sort of a datatype of the group being built,
    /// for a nested occurrence such as the element of a sequence field. It is
    /// valid only inside the accessor sorts of that group, before it is
    /// finished.
    fn datatype_forward_sort(ctx: &Self::Context, name: &str) -> Self::Sort;
    /// Finish datatypes that may refer to one another. The result has one
    /// sort per builder, in the order given.
    fn datatype_builder_finish_group(
        ctx: &Self::Context,
        builders: Vec<Self::DatatypeBuilder>,
    ) -> BackendResult<Vec<Self::DatatypeSort>>;

    // ── Params ──────────────────────────────────────────────────────
    fn params_new() -> Self::Params;
    fn params_set_bool(params: &mut Self::Params, key: &str, val: bool);
    fn params_set_u32(params: &mut Self::Params, key: &str, val: u32);
    fn params_set_symbol(params: &mut Self::Params, key: &str, val: &str);

    // ── Model operations ────────────────────────────────────────────
    fn model_eval_bool(model: &Self::Model, b: &Self::Bool) -> BackendResult<Option<bool>>;
    fn model_eval_int(model: &Self::Model, i: &Self::Int) -> BackendResult<Option<i64>>;
    fn model_eval_dynamic(model: &Self::Model, d: &Self::Dynamic) -> BackendResult<Option<String>>;
}

// ── Z3 backend ──────────────────────────────────────────────────────

/// Z3 backend implementing the `SolverBackend` trait.
///
/// Wraps a `z3::Solver` and delegates all operations to the z3 crate.
pub struct Z3Backend {
    solver: Z3Solver,
    timeout_ms: Cell<u64>,
}

impl fmt::Debug for Z3Backend {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Z3Backend").finish_non_exhaustive()
    }
}

impl SolverBackend for Z3Backend {
    fn family() -> SolverFamily {
        SolverFamily::Z3
    }

    fn capabilities() -> SolverCapabilities {
        SolverCapabilities {
            arrays: true,
            datatypes: true,
            quantifiers: true,
            models: true,
            incremental: true,
            chc: true,
            native_sequences: false,
            native_bags: false,
            unsat_cores: false,
        }
    }

    type Context = ();

    fn context_new() -> Self::Context {}

    type Bool = Z3Bool;
    type Int = Z3Int;
    type Real = Z3Real;
    type Float = Z3Float;
    type Dynamic = Z3Dynamic;
    type Array = Z3Array;
    type Sort = Z3Sort;
    type FuncDecl = Z3FuncDecl;
    type Model = Z3Model;
    type DatatypeSort = SolverDatatypeSort<Z3Sort, Z3FuncDecl>;
    type DatatypeAccessor = Z3DatatypeAccessor;
    type DatatypeBuilder = Z3DatatypeBuilder;
    type Params = Z3Params;

    // ── Solver lifecycle ────────────────────────────────────────────

    fn solver_new(_ctx: &Self::Context) -> BackendResult<Self> {
        Ok(Self {
            solver: Z3Solver::new(),
            timeout_ms: Cell::new(0),
        })
    }

    fn solver_assert(&self, c: &Z3Bool) -> BackendResult<()> {
        self.solver.try_assert(c).map_err(|error| BackendError {
            backend: SolverFamily::Z3,
            operation: "assert",
            message: error.to_string(),
        })
    }

    fn solver_check(&self) -> BackendResult<SatResult> {
        self.solver_check_with_limits(SolverLimits::from_timeout_ms(self.timeout_ms.get()))
    }

    fn solver_check_with_limits(&self, limits: SolverLimits) -> BackendResult<SatResult> {
        if let Some(timeout_ms) = limits.timeout_ms() {
            self.solver_set_timeout(timeout_ms)?;
        }
        // Z3 scopes the configured timeout to this check. A second watchdog
        // calling Z3_interrupt can instead cancel a later scope push on this context.
        Ok(match self.solver.check() {
            Z3SatResult::Sat => SatResult::Sat,
            Z3SatResult::Unsat => SatResult::Unsat,
            Z3SatResult::Unknown => {
                // abide-audit: allow-silent-fallback -- empty collection/string is the documented neutral value for this path
                SatResult::Unknown(self.solver.get_reason_unknown().unwrap_or_default())
            }
        })
    }

    fn solver_push(&self) -> BackendResult<()> {
        self.solver.try_push().map_err(|error| BackendError {
            backend: SolverFamily::Z3,
            operation: "push",
            message: error.to_string(),
        })
    }

    fn solver_pop(&self) -> BackendResult<()> {
        self.solver.pop(1).map_err(|error| BackendError {
            backend: SolverFamily::Z3,
            operation: "pop",
            message: error.to_string(),
        })
    }

    fn solver_set_timeout(&self, ms: u64) -> BackendResult<()> {
        let mut params = Z3Params::new();
        params.set_u32("timeout", ms.min(u64::from(u32::MAX)) as u32);
        self.solver
            .set_params(&params)
            .map_err(|error| BackendError {
                backend: SolverFamily::Z3,
                operation: "timeout",
                message: error.to_string(),
            })?;
        self.timeout_ms.set(ms);
        Ok(())
    }

    fn solver_get_model(&self) -> BackendResult<Option<Z3Model>> {
        Ok(self.solver.get_model())
    }

    // ── Bool operations ─────────────────────────────────────────────

    fn bool_const(_ctx: &Self::Context, val: bool) -> Z3Bool {
        Z3Bool::from_bool(val)
    }

    fn bool_var(_ctx: &Self::Context, name: &str) -> Z3Bool {
        Z3Bool::new_const(name)
    }

    fn bool_and(_ctx: &Self::Context, args: &[&Z3Bool]) -> Z3Bool {
        Z3Bool::and(args)
    }

    fn bool_or(_ctx: &Self::Context, args: &[&Z3Bool]) -> Z3Bool {
        Z3Bool::or(args)
    }

    fn bool_not(_ctx: &Self::Context, b: &Z3Bool) -> Z3Bool {
        b.not()
    }

    fn bool_implies(_ctx: &Self::Context, a: &Z3Bool, b: &Z3Bool) -> Z3Bool {
        a.implies(b)
    }

    fn bool_xor(_ctx: &Self::Context, a: &Z3Bool, b: &Z3Bool) -> Z3Bool {
        Z3Bool::xor(a, b)
    }

    fn bool_eq(_ctx: &Self::Context, a: &Z3Bool, b: &Z3Bool) -> Z3Bool {
        a.eq(b.clone())
    }

    fn bool_ite(_ctx: &Self::Context, cond: &Z3Bool, t: &Z3Bool, e: &Z3Bool) -> Z3Bool {
        cond.ite(t, e)
    }

    // ── Int operations ──────────────────────────────────────────────

    fn int_lit(_ctx: &Self::Context, n: i64) -> Z3Int {
        Z3Int::from_i64(n)
    }

    fn exact_int_val(_ctx: &Self::Context, value: &abide_core::integer::LargeInt) -> Z3Int {
        value
            .to_string()
            .parse()
            .expect("validated integer numeral")
    }

    fn int_var(_ctx: &Self::Context, name: &str) -> Z3Int {
        Z3Int::new_const(name)
    }

    fn int_add(_ctx: &Self::Context, args: &[&Z3Int]) -> Z3Int {
        match args {
            [] => Z3Int::from_i64(0),
            [only] => (*only).clone(),
            _ => Z3Int::add(args),
        }
    }

    fn int_sub(_ctx: &Self::Context, args: &[&Z3Int]) -> Z3Int {
        assert!(
            !args.is_empty(),
            "subtraction requires at least one operand"
        );
        Z3Int::sub(args)
    }

    fn int_mul(_ctx: &Self::Context, args: &[&Z3Int]) -> Z3Int {
        match args {
            [] => Z3Int::from_i64(1),
            [only] => (*only).clone(),
            _ => Z3Int::mul(args),
        }
    }

    fn int_div(_ctx: &Self::Context, a: &Z3Int, b: &Z3Int) -> Z3Int {
        a.div(b)
    }

    fn int_modulo(_ctx: &Self::Context, a: &Z3Int, b: &Z3Int) -> Z3Int {
        a.modulo(b)
    }

    fn int_neg(_ctx: &Self::Context, a: &Z3Int) -> Z3Int {
        Z3Int::unary_minus(a)
    }

    fn int_eq(_ctx: &Self::Context, a: &Z3Int, b: &Z3Int) -> Z3Bool {
        a.eq(b)
    }

    fn int_lt(_ctx: &Self::Context, a: &Z3Int, b: &Z3Int) -> Z3Bool {
        a.lt(b)
    }

    fn int_le(_ctx: &Self::Context, a: &Z3Int, b: &Z3Int) -> Z3Bool {
        a.le(b)
    }

    fn int_gt(_ctx: &Self::Context, a: &Z3Int, b: &Z3Int) -> Z3Bool {
        a.gt(b)
    }

    fn int_ge(_ctx: &Self::Context, a: &Z3Int, b: &Z3Int) -> Z3Bool {
        a.ge(b)
    }

    fn int_ite(_ctx: &Self::Context, cond: &Z3Bool, t: &Z3Int, e: &Z3Int) -> Z3Int {
        cond.ite(t, e)
    }

    fn real_to_int(_ctx: &Self::Context, a: &Z3Real) -> Z3Int {
        a.to_int()
    }

    fn int_to_real(_ctx: &Self::Context, a: &Z3Int) -> Z3Real {
        a.to_real()
    }

    // ── Real operations ─────────────────────────────────────────────

    fn real_val(_ctx: &Self::Context, num: i64, den: i64) -> Z3Real {
        Z3Real::from_rational(num, den)
    }

    fn exact_real_val(_ctx: &Self::Context, value: abide_core::real::Real) -> Z3Real {
        let (num, den) = value.parts();
        Z3Real::from_rational_str(&num.to_string(), &den.to_string())
            .expect("checked rational forms a valid Z3 real literal")
    }

    fn real_var(_ctx: &Self::Context, name: &str) -> Z3Real {
        Z3Real::new_const(name)
    }

    fn real_add(_ctx: &Self::Context, args: &[&Z3Real]) -> Z3Real {
        match args {
            [] => Z3Real::from_rational(0, 1),
            [only] => (*only).clone(),
            _ => Z3Real::add(args),
        }
    }

    fn real_sub(_ctx: &Self::Context, args: &[&Z3Real]) -> Z3Real {
        assert!(
            !args.is_empty(),
            "subtraction requires at least one operand"
        );
        Z3Real::sub(args)
    }

    fn real_mul(_ctx: &Self::Context, args: &[&Z3Real]) -> Z3Real {
        match args {
            [] => Z3Real::from_rational(1, 1),
            [only] => (*only).clone(),
            _ => Z3Real::mul(args),
        }
    }

    fn real_div(_ctx: &Self::Context, a: &Z3Real, b: &Z3Real) -> Z3Real {
        Z3Real::div(a, b)
    }

    fn real_eq(_ctx: &Self::Context, a: &Z3Real, b: &Z3Real) -> Z3Bool {
        a.eq(b.clone())
    }

    fn real_lt(_ctx: &Self::Context, a: &Z3Real, b: &Z3Real) -> Z3Bool {
        Z3Real::lt(a, b)
    }

    fn real_le(_ctx: &Self::Context, a: &Z3Real, b: &Z3Real) -> Z3Bool {
        Z3Real::le(a, b)
    }

    fn real_gt(_ctx: &Self::Context, a: &Z3Real, b: &Z3Real) -> Z3Bool {
        Z3Real::gt(a, b)
    }

    fn real_ge(_ctx: &Self::Context, a: &Z3Real, b: &Z3Real) -> Z3Bool {
        Z3Real::ge(a, b)
    }

    fn real_ite(_ctx: &Self::Context, cond: &Z3Bool, t: &Z3Real, e: &Z3Real) -> Z3Real {
        cond.ite(t, e)
    }

    // ── IEEE-754 binary64 floating point (DDR-059) ──────────────────
    fn float_lit(_ctx: &Self::Context, value: f64) -> Z3Float {
        Z3Float::from_f64(value)
    }

    fn float_var(_ctx: &Self::Context, name: &str) -> Z3Float {
        Z3Float::new_const_double(name)
    }

    fn float_add(_ctx: &Self::Context, a: &Z3Float, b: &Z3Float) -> Z3Float {
        a.add_with_rounding_mode(b.clone(), &Z3RoundingMode::round_nearest_ties_to_even())
    }

    fn float_sub(_ctx: &Self::Context, a: &Z3Float, b: &Z3Float) -> Z3Float {
        a.sub_with_rounding_mode(b.clone(), &Z3RoundingMode::round_nearest_ties_to_even())
    }

    fn float_mul(_ctx: &Self::Context, a: &Z3Float, b: &Z3Float) -> Z3Float {
        a.mul_with_rounding_mode(b.clone(), &Z3RoundingMode::round_nearest_ties_to_even())
    }

    fn float_div(_ctx: &Self::Context, a: &Z3Float, b: &Z3Float) -> Z3Float {
        a.div_with_rounding_mode(b.clone(), &Z3RoundingMode::round_nearest_ties_to_even())
    }

    fn float_ieee_rem(_ctx: &Self::Context, a: &Z3Float, b: &Z3Float) -> Z3Float {
        a.rem(b.clone())
    }

    fn float_abs(_ctx: &Self::Context, a: &Z3Float) -> Z3Float {
        a.unary_abs()
    }

    fn float_floor(_ctx: &Self::Context, a: &Z3Float) -> Z3Float {
        a.round_to_integral_with_rounding_mode(&Z3RoundingMode::round_towards_negative())
    }

    fn float_neg(_ctx: &Self::Context, a: &Z3Float) -> Z3Float {
        a.unary_neg()
    }

    fn float_eq(_ctx: &Self::Context, a: &Z3Float, b: &Z3Float) -> Z3Bool {
        // IEEE-754 equality (`Z3_mk_fpa_eq`), not structural Ast equality:
        // `NaN != NaN` and `+0.0 == -0.0`, matching the simulator's host f64.
        a.eq_fpa(b.clone())
    }

    fn float_lt(_ctx: &Self::Context, a: &Z3Float, b: &Z3Float) -> Z3Bool {
        a.lt(b.clone())
    }

    fn float_le(_ctx: &Self::Context, a: &Z3Float, b: &Z3Float) -> Z3Bool {
        a.le(b.clone())
    }

    fn float_gt(_ctx: &Self::Context, a: &Z3Float, b: &Z3Float) -> Z3Bool {
        a.gt(b.clone())
    }

    fn float_ge(_ctx: &Self::Context, a: &Z3Float, b: &Z3Float) -> Z3Bool {
        a.ge(b.clone())
    }

    fn float_ite(_ctx: &Self::Context, cond: &Z3Bool, t: &Z3Float, e: &Z3Float) -> Z3Float {
        cond.ite(t, e)
    }

    fn float_sort(_ctx: &Self::Context) -> Z3Sort {
        Z3Sort::double()
    }

    // ── Sort operations ─────────────────────────────────────────────

    fn int_sort(_ctx: &Self::Context) -> Z3Sort {
        Z3Sort::int()
    }

    fn bool_sort(_ctx: &Self::Context) -> Z3Sort {
        Z3Sort::bool()
    }

    fn real_sort(_ctx: &Self::Context) -> Z3Sort {
        Z3Sort::real()
    }

    fn array_sort(_ctx: &Self::Context, domain: &Z3Sort, range: &Z3Sort) -> Z3Sort {
        Z3Sort::array(domain, range)
    }

    fn sort_array_domain(_ctx: &Self::Context, s: &Z3Sort) -> Option<Z3Sort> {
        s.array_domain()
    }

    fn sort_array_range(_ctx: &Self::Context, s: &Z3Sort) -> Option<Z3Sort> {
        s.array_range()
    }

    fn sort_to_string(_ctx: &Self::Context, s: &Z3Sort) -> String {
        s.to_string()
    }

    // ── Dynamic operations ──────────────────────────────────────────

    fn dynamic_fresh(_ctx: &Self::Context, prefix: &str, sort: &Z3Sort) -> Z3Dynamic {
        Z3Dynamic::fresh_const(prefix, sort)
    }

    fn dynamic_const(_ctx: &Self::Context, name: &str, sort: &Z3Sort) -> Z3Dynamic {
        Z3Dynamic::new_const(name, sort)
    }

    fn dynamic_bound_var(_ctx: &Self::Context, name: &str, sort: &Self::Sort) -> Self::Dynamic {
        Z3Dynamic::new_const(name, sort)
    }

    fn dynamic_from_bool(_ctx: &Self::Context, b: &Z3Bool) -> Z3Dynamic {
        Z3Dynamic::from_ast(b)
    }

    fn dynamic_from_int(_ctx: &Self::Context, i: &Z3Int) -> Z3Dynamic {
        Z3Dynamic::from_ast(i)
    }

    fn dynamic_from_real(_ctx: &Self::Context, r: &Z3Real) -> Z3Dynamic {
        Z3Dynamic::from_ast(r)
    }

    fn dynamic_from_float(_ctx: &Self::Context, f: &Z3Float) -> Z3Dynamic {
        Z3Dynamic::from_ast(f)
    }

    fn dynamic_as_float(_ctx: &Self::Context, d: &Z3Dynamic) -> Option<Z3Float> {
        d.as_float()
    }

    fn float_as_f64(_ctx: &Self::Context, f: &Z3Float) -> f64 {
        f.as_f64()
    }

    fn dynamic_from_array(_ctx: &Self::Context, a: &Z3Array) -> Z3Dynamic {
        Z3Dynamic::from_ast(a)
    }

    fn dynamic_as_bool(_ctx: &Self::Context, d: &Z3Dynamic) -> Option<Z3Bool> {
        d.as_bool()
    }

    fn dynamic_as_int(_ctx: &Self::Context, d: &Z3Dynamic) -> Option<Z3Int> {
        d.as_int()
    }

    fn dynamic_as_real(_ctx: &Self::Context, d: &Z3Dynamic) -> Option<Z3Real> {
        d.as_real()
    }

    fn dynamic_as_array(_ctx: &Self::Context, d: &Z3Dynamic) -> Option<Z3Array> {
        d.as_array()
    }

    fn dynamic_eq(_ctx: &Self::Context, a: &Z3Dynamic, b: &Z3Dynamic) -> Z3Bool {
        a.eq(b.clone())
    }

    fn dynamic_ite(_ctx: &Self::Context, cond: &Z3Bool, t: &Z3Dynamic, e: &Z3Dynamic) -> Z3Dynamic {
        cond.ite(t, e)
    }

    fn dynamic_get_sort(_ctx: &Self::Context, d: &Z3Dynamic) -> Z3Sort {
        Z3Ast::get_sort(d)
    }

    // ── Array operations ────────────────────────────────────────────

    // Native sequences keep equality, length and indexing consistent in all contexts.
    fn seq_sort(_ctx: &Self::Context, element: &Self::Sort) -> Self::Sort {
        Z3Sort::seq(element)
    }
    fn seq_empty(_ctx: &Self::Context, element: &Self::Sort) -> Self::Dynamic {
        Z3Dynamic::from_ast(&Z3Seq::empty(element))
    }
    fn seq_unit(_ctx: &Self::Context, element: &Self::Dynamic) -> Self::Dynamic {
        Z3Dynamic::from_ast(&Z3Seq::unit(element))
    }
    fn seq_concat(
        _ctx: &Self::Context,
        left: &Self::Dynamic,
        right: &Self::Dynamic,
    ) -> Self::Dynamic {
        Z3Dynamic::from_ast(&Z3Seq::concat(&[
            &left.as_seq().expect("sequence"),
            &right.as_seq().expect("sequence"),
        ]))
    }
    fn seq_length(_ctx: &Self::Context, seq: &Self::Dynamic) -> Self::Int {
        seq.as_seq().expect("sequence").length()
    }
    fn seq_nth(_ctx: &Self::Context, seq: &Self::Dynamic, index: &Self::Int) -> Self::Dynamic {
        seq.as_seq().expect("sequence").nth(index)
    }
    fn seq_extract(
        _ctx: &Self::Context,
        seq: &Self::Dynamic,
        offset: &Self::Int,
        length: &Self::Int,
    ) -> Self::Dynamic {
        Z3Dynamic::from_ast(&seq.as_seq().expect("sequence").extract(offset, length))
    }
    fn array_new_const(
        _ctx: &Self::Context,
        name: &str,
        domain: &Z3Sort,
        range: &Z3Sort,
    ) -> Z3Array {
        Z3Array::new_const(name, domain, range)
    }

    fn array_const_array(_ctx: &Self::Context, domain: &Z3Sort, default: &Z3Dynamic) -> Z3Array {
        Z3Array::const_array(domain, default)
    }

    fn array_select(_ctx: &Self::Context, a: &Z3Array, index: &Z3Dynamic) -> Z3Dynamic {
        a.select(index)
    }

    fn array_store(
        _ctx: &Self::Context,
        a: &Z3Array,
        index: &Z3Dynamic,
        value: &Z3Dynamic,
    ) -> Z3Array {
        a.store(index, value)
    }

    fn array_eq(_ctx: &Self::Context, a: &Z3Array, b: Z3Array) -> Z3Bool {
        a.eq(b)
    }

    fn array_ite(_ctx: &Self::Context, cond: &Z3Bool, t: &Z3Array, e: &Z3Array) -> Z3Array {
        cond.ite(t, e)
    }

    fn array_get_sort(_ctx: &Self::Context, a: &Z3Array) -> Z3Sort {
        Z3Ast::get_sort(a)
    }

    // ── Quantifiers ─────────────────────────────────────────────────

    fn forall(_ctx: &Self::Context, bound: &[&Z3Dynamic], body: &Z3Bool) -> Z3Bool {
        let ast_refs: Vec<&dyn Z3Ast> = bound.iter().map(|d| *d as &dyn Z3Ast).collect();
        z3::ast::forall_const(&ast_refs, &[], body)
    }

    fn exists(_ctx: &Self::Context, bound: &[&Z3Dynamic], body: &Z3Bool) -> Z3Bool {
        let ast_refs: Vec<&dyn Z3Ast> = bound.iter().map(|d| *d as &dyn Z3Ast).collect();
        z3::ast::exists_const(&ast_refs, &[], body)
    }

    fn lambda(_ctx: &Self::Context, bound: &[&Z3Dynamic], body: &Z3Dynamic) -> Z3Array {
        let ast_refs: Vec<&dyn Z3Ast> = bound.iter().map(|d| *d as &dyn Z3Ast).collect();
        z3::ast::lambda_const(&ast_refs, body)
    }

    // ── Function declarations ───────────────────────────────────────

    fn func_decl_new(
        _ctx: &Self::Context,
        name: &str,
        domain: &[&Z3Sort],
        range: &Z3Sort,
    ) -> Z3FuncDecl {
        Z3FuncDecl::new(name, domain, range)
    }

    fn func_decl_apply(_ctx: &Self::Context, f: &Z3FuncDecl, args: &[&Z3Dynamic]) -> Z3Dynamic {
        let ast_refs: Vec<&dyn Z3Ast> = args.iter().map(|d| *d as &dyn Z3Ast).collect();
        f.apply(&ast_refs)
    }

    fn func_decl_name(_ctx: &Self::Context, f: &Z3FuncDecl) -> String {
        f.name()
    }

    // ── ADT construction ────────────────────────────────────────────

    fn datatype_builder_new(_ctx: &Self::Context, name: &str) -> Z3DatatypeBuilder {
        Z3DatatypeBuilder::new(name)
    }

    fn datatype_builder_variant(
        _ctx: &Self::Context,
        builder: Z3DatatypeBuilder,
        name: &str,
        fields: Vec<(&str, Z3DatatypeAccessor)>,
    ) -> Z3DatatypeBuilder {
        builder.variant(name, fields)
    }

    fn datatype_builder_finish(
        ctx: &Self::Context,
        builder: Z3DatatypeBuilder,
    ) -> BackendResult<SolverDatatypeSort<Z3Sort, Z3FuncDecl>> {
        single_datatype(
            SolverFamily::Z3,
            Self::datatype_builder_finish_group(ctx, vec![builder])?,
        )
    }

    fn datatype_builder_finish_group(
        _ctx: &Self::Context,
        builders: Vec<Z3DatatypeBuilder>,
    ) -> BackendResult<Vec<SolverDatatypeSort<Z3Sort, Z3FuncDecl>>> {
        if builders.is_empty() {
            return Ok(Vec::new());
        }
        let datatypes = z3_create_datatypes(builders).map_err(|error| BackendError {
            backend: SolverFamily::Z3,
            operation: "datatype",
            message: error.to_string(),
        })?;
        Ok(datatypes
            .into_iter()
            .map(|dt| SolverDatatypeSort {
                sort: dt.sort,
                variants: dt
                    .variants
                    .into_iter()
                    .map(|variant| DatatypeVariant {
                        name: variant.constructor.name(),
                        constructor: variant.constructor,
                        tester: variant.tester,
                        accessors: variant.accessors,
                    })
                    .collect(),
            })
            .collect())
    }

    fn datatype_accessor_sort(_ctx: &Self::Context, sort: Z3Sort) -> Z3DatatypeAccessor {
        Z3DatatypeAccessor::Sort(sort)
    }

    fn datatype_accessor_datatype(_ctx: &Self::Context, name: &str) -> Z3DatatypeAccessor {
        Z3DatatypeAccessor::datatype(name)
    }

    fn datatype_forward_sort(_ctx: &Self::Context, name: &str) -> Z3Sort {
        Z3Sort::datatype_forward(name.into())
    }

    // ── Params ──────────────────────────────────────────────────────

    fn params_new() -> Z3Params {
        Z3Params::new()
    }

    fn params_set_bool(params: &mut Z3Params, key: &str, val: bool) {
        params.set_bool(key, val);
    }

    fn params_set_u32(params: &mut Z3Params, key: &str, val: u32) {
        params.set_u32(key, val);
    }

    fn params_set_symbol(params: &mut Z3Params, key: &str, val: &str) {
        params.set_symbol(key, val);
    }

    // ── Model operations ────────────────────────────────────────────

    fn model_eval_bool(model: &Z3Model, b: &Z3Bool) -> BackendResult<Option<bool>> {
        Ok(model.eval(b, true).and_then(|v| v.as_bool()))
    }

    fn model_eval_int(model: &Z3Model, i: &Z3Int) -> BackendResult<Option<i64>> {
        Ok(model.eval(i, true).and_then(|v| v.as_i64()))
    }

    fn model_eval_dynamic(model: &Z3Model, d: &Z3Dynamic) -> BackendResult<Option<String>> {
        Ok(model.eval(d, true).map(|v| format!("{v}")))
    }
}

// ── CVC5 backend ────────────────────────────────────────────────────

thread_local! {
    static CVC5_CONTEXT: RefCell<Option<Cvc5Context>> = const { RefCell::new(None) };
}

static CVC5_FRESH_COUNTER: AtomicU64 = AtomicU64::new(0);

extern "C" fn clear_cvc5_thread_state() {
    // CVC5's C API resets a native TLS error string even in handle destructors.
    // Release all Abide-owned native TLS values before that string dies. Rust
    // TLS slots may already have been destroyed on some platforms; try_with
    // then reports there is no remaining cache to drain. No proof is active
    // during thread teardown, and in-run cache/symbol identity is unchanged.
    super::call_domains::clear_native_thread_state();
    super::fn_verify::clear_native_thread_state();
    super::property::clear_native_thread_state();
    super::recursive::clear_native_thread_state();
    super::smt::clear_native_thread_state();
    let _ = CVC5_CONTEXT.try_with(|cell| cell.borrow_mut().take());
}

fn cvc5_context() -> Cvc5Context {
    CVC5_CONTEXT.with(|cell| {
        cell.borrow_mut()
            .get_or_insert_with(|| {
                // The native constructor initializes CVC5's TLS error state.
                // Register afterward, while this Rust TLS slot is still live,
                // so the C++ guard runs before native error-state destruction.
                let tm = Cvc5TermManager::new();
                abide_native_lifecycle::register_once(clear_cvc5_thread_state);
                Cvc5Context {
                    tm,
                    named_constants: Rc::default(),
                    array_definitions: Rc::default(),
                }
            })
            .clone()
    })
}

/// Follow only edges that preserve a child unconditionally. A store
/// preserves its last payload, but can completely erase an earlier one.
fn cvc5_proper_child(root: &NativeCvc5Term, child: &NativeCvc5Term) -> BackendResult<bool> {
    if root.kind() != Cvc5Kind::ApplyConstructor || root.sort() != child.sort() {
        return Ok(false);
    }
    let mut pending = vec![root.clone()];
    let mut seen = std::collections::HashSet::new();
    while let Some(node) = pending.pop() {
        if !seen.insert(node.id()) {
            continue;
        }
        let start = match node.kind() {
            Cvc5Kind::ApplyConstructor => 1,
            Cvc5Kind::SeqUnit | Cvc5Kind::SeqConcat => 0,
            Cvc5Kind::Store => 2,
            _ => continue,
        };
        for i in start..node.num_children() {
            let arg = node.child(i)?;
            if arg == *child {
                return Ok(true);
            }
            pending.push(arg);
        }
    }
    Ok(false)
}

fn cvc5_apply_kind(term: &NativeCvc5Term) -> Cvc5Kind {
    let sort = term.sort();
    if sort.is_dt_constructor() {
        Cvc5Kind::ApplyConstructor
    } else if sort.is_dt_selector() {
        Cvc5Kind::ApplySelector
    } else if sort.is_dt_tester() {
        Cvc5Kind::ApplyTester
    } else {
        Cvc5Kind::ApplyUf
    }
}

fn cvc5_apply_term(ctx: &Cvc5Context, func: &NativeCvc5Term, args: &[&NativeCvc5Term]) -> Cvc5Term {
    let mut children = Vec::with_capacity(args.len() + 1);
    children.push(func.clone());
    children.extend(args.iter().map(|arg| (*arg).clone()));
    ctx.tm.mk_term(cvc5_apply_kind(func), &children)
}

fn cvc5_free_terms(
    body: &NativeCvc5Term,
    excluded: &[&NativeCvc5Term],
    constants: bool,
) -> BackendResult<Vec<NativeCvc5Term>> {
    fn visit(
        term: &NativeCvc5Term,
        bound: &std::collections::HashSet<u64>,
        constants: bool,
        out: &mut BTreeMap<u64, NativeCvc5Term>,
    ) -> BackendResult<()> {
        if bound.contains(&term.id()) {
            return Ok(());
        }
        if matches!(
            term.kind(),
            Cvc5Kind::Forall | Cvc5Kind::Exists | Cvc5Kind::Lambda | Cvc5Kind::Witness
        ) {
            let mut inner = bound.clone();
            let variables = term.child(0)?;
            for i in 0..variables.num_children() {
                inner.insert(variables.child(i)?.id());
            }
            for i in 1..term.num_children() {
                visit(&term.child(i)?, &inner, constants, out)?;
            }
            return Ok(());
        }
        if term.kind() == Cvc5Kind::Variable || (constants && term.kind() == Cvc5Kind::Constant) {
            let sort = term.sort();
            if !sort.is_fun()
                && !sort.is_dt_constructor()
                && !sort.is_dt_selector()
                && !sort.is_dt_tester()
                && !sort.is_dt_updater()
            {
                out.insert(term.id(), term.clone());
            }
        }
        for i in 0..term.num_children() {
            visit(&term.child(i)?, bound, constants, out)?;
        }
        Ok(())
    }
    let excluded = excluded.iter().map(|t| t.id()).collect();
    let mut terms = BTreeMap::new();
    visit(body, &excluded, constants, &mut terms)?;
    Ok(terms.into_values().collect())
}

fn cvc5_array_definition(
    ctx: &Cvc5Context,
    array: &NativeCvc5Term,
) -> BackendResult<Option<(Cvc5ArrayDefinition, Vec<NativeCvc5Term>)>> {
    if !array.sort().is_array() {
        return Ok(None);
    }
    let (symbol, actuals) = if array.kind() == Cvc5Kind::ApplyUf {
        (
            array.child(0)?,
            (1..array.num_children())
                .map(|i| array.child(i))
                .collect::<cvc5::Result<Vec<_>>>()?,
        )
    } else {
        (array.clone(), Vec::new())
    };
    Ok(ctx
        .array_definitions
        .as_ref()
        .borrow()
        .get(&symbol.id())
        .cloned()
        .map(|d| (d, actuals)))
}

fn cvc5_array_body(
    definition: &Cvc5ArrayDefinition,
    actuals: &[NativeCvc5Term],
    index: &NativeCvc5Term,
) -> Cvc5Term {
    if definition.captures.len() != actuals.len() {
        return Err(cvc5_native::error(
            "array_definition",
            "captured argument count mismatch",
        ));
    }
    let mut originals = definition.captures.clone();
    originals.push(definition.index.clone());
    let mut replacements = actuals.to_vec();
    replacements.push(index.clone());
    Ok(definition
        .body
        .substitute_terms(&originals, &replacements)?)
}

fn cvc5_contains_array_definition(ctx: &Cvc5Context, term: &NativeCvc5Term) -> BackendResult<bool> {
    let mut pending = vec![term.clone()];
    let mut visited = std::collections::HashSet::new();
    while let Some(term) = pending.pop() {
        if !visited.insert(term.id()) {
            continue;
        }
        if cvc5_array_definition(ctx, &term)?.is_some() {
            return Ok(true);
        }
        for i in 0..term.num_children() {
            pending.push(term.child(i)?);
        }
    }
    Ok(false)
}

/// Exact array laws remove quantified definitions from ordinary reads and
/// extensional comparisons. Real array sorts and scoped axioms remain intact.
fn cvc5_normalize_arrays(ctx: &Cvc5Context, term: &NativeCvc5Term) -> Cvc5Term {
    fn normalize(
        ctx: &Cvc5Context,
        term: &NativeCvc5Term,
        cache: &mut BTreeMap<u64, NativeCvc5Term>,
    ) -> Cvc5Term {
        if let Some(result) = cache.get(&term.id()) {
            return Ok(result.clone());
        }
        let children = (0..term.num_children())
            .map(|i| term.child(i))
            .collect::<cvc5::Result<Vec<_>>>()?;
        let normalized = children
            .iter()
            .map(|child| normalize(ctx, child, cache))
            .collect::<BackendResult<Vec<_>>>()?;
        let mut result = if children == normalized {
            term.clone()
        } else {
            term.substitute_terms(&children, &normalized)?
        };
        if result.kind() == Cvc5Kind::Select {
            let array = result.child(0)?;
            let index = result.child(1)?;
            if let Some((definition, actuals)) = cvc5_array_definition(ctx, &array)? {
                result = normalize(ctx, &cvc5_array_body(&definition, &actuals, &index)?, cache)?;
            } else if cvc5_contains_array_definition(ctx, &array)? {
                let expression = match array.kind() {
                    Cvc5Kind::Store => {
                        let condition = ctx
                            .tm
                            .mk_term(Cvc5Kind::Equal, &[index.clone(), array.child(1)?])?;
                        let otherwise = ctx
                            .tm
                            .mk_term(Cvc5Kind::Select, &[array.child(0)?, index])?;
                        Some(
                            ctx.tm
                                .mk_term(Cvc5Kind::Ite, &[condition, array.child(2)?, otherwise])?,
                        )
                    }
                    Cvc5Kind::Ite => {
                        let yes = ctx
                            .tm
                            .mk_term(Cvc5Kind::Select, &[array.child(1)?, index.clone()])?;
                        let no = ctx
                            .tm
                            .mk_term(Cvc5Kind::Select, &[array.child(2)?, index])?;
                        Some(ctx.tm.mk_term(Cvc5Kind::Ite, &[array.child(0)?, yes, no])?)
                    }
                    _ => None,
                };
                if let Some(expression) = expression {
                    result = normalize(ctx, &expression, cache)?;
                }
            }
        } else if result.kind() == Cvc5Kind::Equal
            && result.child(0)?.sort().is_array()
            && cvc5_contains_array_definition(ctx, &result)?
        {
            let index_sort = result.child(0)?.sort().array_index_sort()?;
            let index = ctx.tm.mk_anonymous_var(index_sort)?;
            let left = ctx
                .tm
                .mk_term(Cvc5Kind::Select, &[result.child(0)?, index.clone()])?;
            let right = ctx
                .tm
                .mk_term(Cvc5Kind::Select, &[result.child(1)?, index.clone()])?;
            let equality = normalize(
                ctx,
                &ctx.tm.mk_term(Cvc5Kind::Equal, &[left, right])?,
                cache,
            )?;
            result = cvc5_binder(ctx, Cvc5Kind::Forall, &[&index], &equality)?;
        }
        cache.insert(term.id(), result.clone());
        Ok(result)
    }
    if ctx.array_definitions.as_ref().borrow().is_empty() {
        return Ok(term.clone());
    }
    normalize(ctx, term, &mut BTreeMap::new())
}

/// Bind constants exactly as the Z3 facade does, substituting fresh variables.
fn cvc5_binder(
    ctx: &Cvc5Context,
    kind: Cvc5Kind,
    bound: &[&NativeCvc5Term],
    body: &NativeCvc5Term,
) -> Cvc5Term {
    if bound.is_empty() && kind != Cvc5Kind::Lambda {
        return Ok(body.clone());
    }
    let mut originals = Vec::new();
    let mut replacements = Vec::new();
    let mut variables = Vec::new();
    for term in bound {
        variables.push(match term.kind() {
            Cvc5Kind::Variable => (*term).clone(),
            Cvc5Kind::Constant => {
                let variable = ctx.tm.mk_anonymous_var(term.sort())?;
                originals.push((*term).clone());
                replacements.push(variable.clone());
                variable
            }
            other => {
                return Err(cvc5_native::error(
                    "binder",
                    format!("cannot bind term of kind {other:?}"),
                ))
            }
        });
    }
    let body = if originals.is_empty() {
        body.clone()
    } else {
        body.substitute_terms(&originals, &replacements)?
    };
    let variables = ctx.tm.mk_term(Cvc5Kind::VariableList, &variables)?;
    ctx.tm.mk_term(kind, &[variables, body])
}

fn cvc5_bool_term(ctx: &Cvc5Context, kind: Cvc5Kind, args: &[NativeCvc5Term]) -> Cvc5Term {
    match (kind, args) {
        (Cvc5Kind::And, []) => return ctx.tm.mk_boolean(true),
        (Cvc5Kind::Or, []) => return ctx.tm.mk_boolean(false),
        (Cvc5Kind::And | Cvc5Kind::Or, [only]) => return Ok(only.clone()),
        _ => {}
    }
    ctx.tm.mk_term(kind, args)
}

fn cvc5_int_value(term: &NativeCvc5Term) -> BackendResult<Option<i64>> {
    Ok(if term.is_int64_value() {
        Some(term.int64_value()?)
    } else if term.is_int32_value() {
        Some(i64::from(term.int32_value()?))
    } else if term.is_integer_value() {
        term.integer_value()?.parse().ok()
    } else {
        None
    })
}

fn cvc5_bool_value(term: &NativeCvc5Term) -> BackendResult<Option<bool>> {
    Ok(if term.is_boolean_value() {
        Some(term.boolean_value()?)
    } else {
        None
    })
}

fn cvc5_text<T: fmt::Display>(value: &BackendResult<T>) -> String {
    match value {
        Ok(value) => value.to_string(),
        Err(error) => {
            errors::record(error);
            format!("[backend failure: {error}]")
        }
    }
}

fn display_cvc5<T: fmt::Display>(
    value: &BackendResult<T>,
    f: &mut fmt::Formatter<'_>,
) -> fmt::Result {
    // Diagnostic formatting only. The failure scope prevents this text from
    // escaping as a successful model/witness or reusable proof fact.
    f.write_str(&cvc5_text(value))
}

fn cvc5_optional<T>(result: BackendResult<Option<T>>) -> Option<T> {
    match result {
        Ok(value) => value,
        Err(error) => {
            errors::record(&error);
            None
        }
    }
}

/// CVC5 backend implementing the `SolverBackend` trait.
pub struct Cvc5Backend {
    nested: Option<RefCell<NestedAssertions>>,
    solver: Rc<RefCell<Cvc5Solver>>,
    timeout_ms: Cell<u64>,
    context: Cvc5Context,
}

fn cvc5_solver(ctx: &Cvc5Context) -> BackendResult<Cvc5Solver> {
    let mut solver = ctx.tm.solver()?;
    cvc5_native::native("set_logic", solver.set_logic("ALL"))?;
    cvc5_native::native("set_option", solver.set_option("produce-models", "true"))?;
    cvc5_native::native("set_option", solver.set_option("incremental", "true"))?;
    // Collection defaults use constant arrays (STORE_ALL). CVC5 requires
    // its extended array support for these terms under quantification.
    cvc5_native::native("set_option", solver.set_option("arrays-exp", "true"))?;
    Ok(solver)
}

// Native push can preprocess a prefix before the assertion that discharges
// it. Buffer exactly the active scopes in programs with nested collections.
#[derive(Default)]
struct NestedAssertions {
    facts: Vec<NativeCvc5Term>,
    levels: Vec<usize>,
    model: Option<Rc<RefCell<Cvc5Solver>>>,
}

impl Cvc5Backend {
    fn nested_check(&self, assertions: &mut NestedAssertions) -> BackendResult<SatResult> {
        assertions.model = None;
        let ctx = &self.context;
        let mut native = cvc5_solver(ctx)?;
        let timeout = self.timeout_ms.get().to_string();
        cvc5_native::native("timeout", native.set_option("tlimit-per", &timeout))?;
        let formula = cvc5_bool_term(ctx, Cvc5Kind::And, &assertions.facts)?;
        let query = cvc5_native::native("simplify", native.simplify(formula, false))?;
        cvc5_native::native("assert", native.assert_formula(query.clone()))?;
        match native.check_sat() {
            Ok(r) if r.is_unsat() => Ok(SatResult::Unsat),
            Ok(r) if r.is_sat() => {
                assertions.model = Some(Rc::new(RefCell::new(native)));
                Ok(SatResult::Sat)
            }
            Ok(r) => Ok(SatResult::Unknown(cvc5_unknown_to_string(
                r.unknown_explanation(),
            ))),
            Err(e)
                if e.message()
                    .starts_with("Cannot handle nested-recursive datatype") =>
            {
                prove_nested(ctx, &query, &timeout)
            }
            Err(e) => Err(cvc5_native::error("check", e)),
        }
    }
}

/// Follow a projection back to its root. Selectors are total in SMT, so
/// acyclicity applies only under every constructor tester (including Some
/// for a map read) and every sequence bound along this path.
fn projection_guard(
    ctx: &Cvc5Context,
    root: &NativeCvc5Term,
    child: &NativeCvc5Term,
) -> BackendResult<Option<NativeCvc5Term>> {
    let mut guards = Vec::new();
    let mut node = child.clone();
    while node != *root {
        node = match node.kind() {
            Cvc5Kind::ApplySelector => {
                let field = node.child(0)?;
                let parent = node.child(1)?;
                let dt = parent.sort().datatype()?;
                let mut tester = None;
                for idx in 0..dt.num_constructors() {
                    let ctor = dt.constructor(idx)?;
                    for pos in 0..ctor.num_selectors() {
                        if ctor.selector(pos)?.term() == field {
                            tester = Some(ctor.tester_term());
                        }
                    }
                }
                let Some(tester) = tester else {
                    return Ok(None);
                };
                guards.push(
                    ctx.tm
                        .mk_term(Cvc5Kind::ApplyTester, &[tester, parent.clone()])?,
                );
                parent
            }
            Cvc5Kind::Select => node.child(0)?,
            Cvc5Kind::SeqNth => {
                let seq = node.child(0)?;
                let index = node.child(1)?;
                let len = ctx
                    .tm
                    .mk_term(Cvc5Kind::SeqLength, std::slice::from_ref(&seq))?;
                guards.push(
                    ctx.tm
                        .mk_term(Cvc5Kind::Geq, &[index.clone(), ctx.tm.mk_integer(0)?])?,
                );
                guards.push(ctx.tm.mk_term(Cvc5Kind::Lt, &[index, len])?);
                seq
            }
            _ => return Ok(None),
        };
    }
    if guards.is_empty() {
        return Ok(None);
    }
    Ok(Some(cvc5_bool_term(ctx, Cvc5Kind::And, &guards)?))
}

/// Retain instances of closed, single-binder universal facts at observed
/// indices. Keeping the implication is essential under negation and inside
/// a conditional: the quantified clause itself need not hold.
fn observed_instances(ctx: &Cvc5Context, formula: &NativeCvc5Term) -> Cvc5Term {
    let mut reads = BTreeMap::new();
    let mut facts = vec![formula.clone()];
    let mut universals = Vec::new();
    let mut seen = std::collections::HashSet::new();
    let mut pending = vec![formula.clone()];
    while let Some(node) = pending.pop() {
        if !seen.insert(node.id()) {
            continue;
        }
        match node.kind() {
            Cvc5Kind::Equal if node.child(0)?.sort().is_dt() => {
                let a = node.child(0)?;
                let b = node.child(1)?;
                for (root, child) in [(&a, &b), (&b, &a)] {
                    if let Some(guard) = projection_guard(ctx, root, child)? {
                        let different =
                            ctx.tm.mk_term(Cvc5Kind::Not, std::slice::from_ref(&node))?;
                        facts.push(ctx.tm.mk_term(Cvc5Kind::Implies, &[guard, different])?);
                    }
                }
            }
            Cvc5Kind::Forall => {
                if node.child(0)?.num_children() == 1
                    && cvc5_free_terms(&node, &[], false)?.is_empty()
                {
                    universals.push(node);
                }
                continue;
            }
            Cvc5Kind::Exists | Cvc5Kind::Lambda | Cvc5Kind::Witness => continue,
            Cvc5Kind::SeqNth | Cvc5Kind::Select => {
                let index = node.child(1)?;
                if cvc5_free_terms(&index, &[], false)?.is_empty() {
                    reads.insert(index.id(), index);
                }
            }
            _ => {}
        }
        for i in 0..node.num_children() {
            pending.push(node.child(i)?);
        }
    }
    for quantifier in universals {
        let bound = quantifier.child(0)?.child(0)?;
        for index in reads.values().filter(|v| v.sort() == bound.sort()) {
            // Limiting redundant instances affects only this optional proof.
            if facts.len() > 64 {
                return cvc5_bool_term(ctx, Cvc5Kind::And, &facts);
            }
            let instance = quantifier
                .child(1)?
                .substitute_term(bound.clone(), index.clone())?;
            facts.push(
                ctx.tm
                    .mk_term(Cvc5Kind::Implies, &[quantifier.clone(), instance])?,
            );
        }
    }
    cvc5_bool_term(ctx, Cvc5Kind::And, &facts)
}

pub(super) const NESTED_INCONCLUSIVE: &str =
    "CVC5 cannot decide this nested recursive collection obligation";

/// Relax ground observations to independent scalar variables. Every
/// concrete interpretation extends to a model of the relaxation. Thus only
/// UNSAT transfers. Never request or expose a model from this solver.
fn prove_nested(
    ctx: &Cvc5Context,
    formula: &NativeCvc5Term,
    timeout: &str,
) -> BackendResult<SatResult> {
    let formula = observed_instances(ctx, formula)?;
    let mut tests: BTreeMap<u64, Vec<NativeCvc5Term>> = BTreeMap::new();
    let mut pending = vec![formula.clone()];
    let mut visited = std::collections::HashSet::new();
    let mut originals = Vec::new();
    let mut replacements = Vec::new();
    let mut bounds = Vec::new();
    while let Some(term) = pending.pop() {
        if !visited.insert(term.id()) {
            continue;
        }
        let kind = term.kind();
        let scalar = term.sort().is_integer() || term.sort().is_boolean() || term.sort().is_real();
        if scalar
            && (matches!(
                kind,
                Cvc5Kind::ApplyTester
                    | Cvc5Kind::ApplySelector
                    | Cvc5Kind::ApplyUf
                    | Cvc5Kind::SeqLength
                    | Cvc5Kind::Forall
                    | Cvc5Kind::Exists
            ) || (kind == Cvc5Kind::Equal && term.child(0)?.sort().is_dt()))
            && cvc5_free_terms(&term, &[], false)?.is_empty()
        {
            let value = ctx.tm.mk_anonymous_const(term.sort())?;
            // At most one distinct constructor tester holds of a term.
            if kind == Cvc5Kind::ApplyTester {
                let others = tests.entry(term.child(1)?.id()).or_default();
                for other in others.iter() {
                    let both = ctx
                        .tm
                        .mk_term(Cvc5Kind::And, &[value.clone(), other.clone()])?;
                    bounds.push(ctx.tm.mk_term(Cvc5Kind::Not, &[both])?);
                }
                others.push(value.clone());
            }
            if kind == Cvc5Kind::SeqLength {
                bounds.push(
                    ctx.tm
                        .mk_term(Cvc5Kind::Geq, &[value.clone(), ctx.tm.mk_integer(0)?])?,
                );
            }
            originals.push(term);
            replacements.push(value);
            continue;
        }
        for i in 0..term.num_children() {
            pending.push(term.child(i)?);
        }
    }
    let relaxed = formula.substitute_terms(&originals, &replacements)?;
    let mut solver = cvc5_solver(ctx)?;
    cvc5_native::native("timeout", solver.set_option("tlimit-per", timeout))?;
    for fact in bounds {
        cvc5_native::native("assert", solver.assert_formula(fact))?;
    }
    cvc5_native::native("assert", solver.assert_formula(relaxed))?;
    match solver.check_sat() {
        Ok(r) if r.is_unsat() => Ok(SatResult::Unsat),
        Err(e)
            if !e
                .message()
                .starts_with("Cannot handle nested-recursive datatype") =>
        {
            Err(cvc5_native::error("check", e))
        }
        _ => Ok(SatResult::Unknown(NESTED_INCONCLUSIVE.to_owned())),
    }
}

impl fmt::Debug for Cvc5Backend {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Cvc5Backend").finish_non_exhaustive()
    }
}

impl SolverBackend for Cvc5Backend {
    fn family() -> SolverFamily {
        SolverFamily::Cvc5
    }

    fn capabilities() -> SolverCapabilities {
        SolverCapabilities {
            arrays: true,
            datatypes: true,
            quantifiers: true,
            models: true,
            incremental: true,
            chc: false,
            native_sequences: true,
            native_bags: true,
            unsat_cores: true,
        }
    }

    type Context = Cvc5Context;
    fn context_new() -> Self::Context {
        cvc5_context()
    }

    type Bool = Cvc5Term;
    type Int = Cvc5Term;
    // cvc5 can build FP sorts/constants but not FP arithmetic kinds, so float
    // obligations route to Z3; the default `unimplemented!` float_* methods are
    // never reached. `Float` is set to `Cvc5Term` only to satisfy the trait.
    type Float = Cvc5Term;
    type Real = Cvc5Term;
    type Dynamic = Cvc5Term;
    type Array = Cvc5Term;
    type Sort = Cvc5Sort;
    type FuncDecl = Cvc5Term;
    type Model = Cvc5Model;
    type DatatypeSort = SolverDatatypeSort<Cvc5Sort, Cvc5Term>;
    type DatatypeAccessor = Cvc5DatatypeAccessor;
    type DatatypeBuilder = Cvc5DatatypeBuilder;
    type Params = Cvc5Params;

    fn solver_new(ctx: &Self::Context) -> BackendResult<Self> {
        let solver = cvc5_solver(ctx)?;
        Ok(Self {
            nested: super::smt::uses_nested_collections().then(RefCell::default),
            solver: Rc::new(RefCell::new(solver)),
            timeout_ms: Cell::new(0),
            context: ctx.clone(),
        })
    }

    fn solver_assert(&self, c: &Self::Bool) -> BackendResult<()> {
        // Definitions are asserted in the same push/pop scope as each use.
        // Discover transitively, and instantiate captured arguments at the use
        // site: an enclosing quantifier may have substituted those arguments.
        let c = cvc5_normalize_arrays(&self.context, cvc5_value(c)?)?;
        let mut pending = vec![c.clone()];
        let mut visited = std::collections::HashSet::new();
        let mut definitions = Vec::new();
        while let Some(term) = pending.pop() {
            if !visited.insert(term.id()) {
                continue;
            }
            if let Some((definition, actuals)) = cvc5_array_definition(&self.context, &term)? {
                let index = self.context.tm.mk_anonymous_var(definition.index.sort())?;
                let body = cvc5_array_body(&definition, &actuals, &index)?;
                let select = self
                    .context
                    .tm
                    .mk_term(Cvc5Kind::Select, &[term.clone(), index.clone()])?;
                let equality = self.context.tm.mk_term(Cvc5Kind::Equal, &[select, body])?;
                let free = cvc5_free_terms(&equality, &[], false)?;
                let refs: Vec<_> = free.iter().collect();
                let axiom = cvc5_binder(&self.context, Cvc5Kind::Forall, &refs, &equality)?;
                pending.push(axiom.clone());
                definitions.push(axiom);
            }
            for i in 0..term.num_children() {
                pending.push(term.child(i)?);
            }
        }
        if let Some(frames) = &self.nested {
            let mut frames = frames.borrow_mut();
            frames.model = None;
            frames.facts.extend(definitions);
            frames.facts.push(c);
            return Ok(());
        }
        let mut solver = self.solver.borrow_mut();
        for definition in definitions {
            cvc5_native::native("assert", solver.assert_formula(definition))?;
        }
        cvc5_native::native("assert", solver.assert_formula(c.clone()))?;
        Ok(())
    }

    fn solver_check(&self) -> BackendResult<SatResult> {
        self.solver_check_with_limits(SolverLimits::from_timeout_ms(self.timeout_ms.get()))
    }

    fn solver_check_with_limits(&self, limits: SolverLimits) -> BackendResult<SatResult> {
        if let Some(timeout_ms) = limits.timeout_ms() {
            self.solver_set_timeout(timeout_ms)?;
        }
        if let Some(frames) = &self.nested {
            return self.nested_check(&mut frames.borrow_mut());
        }
        let result = cvc5_native::native("check", self.solver.borrow_mut().check_sat())?;
        Ok(if result.is_sat() {
            SatResult::Sat
        } else if result.is_unsat() {
            SatResult::Unsat
        } else {
            SatResult::Unknown(cvc5_unknown_to_string(result.unknown_explanation()))
        })
    }

    fn solver_push(&self) -> BackendResult<()> {
        if let Some(frames) = &self.nested {
            let mut frames = frames.borrow_mut();
            frames.model = None;
            let length = frames.facts.len();
            frames.levels.push(length);
            return Ok(());
        }
        cvc5_native::native("push", self.solver.borrow_mut().push(1))?;
        Ok(())
    }

    fn solver_pop(&self) -> BackendResult<()> {
        if let Some(frames) = &self.nested {
            let mut frames = frames.borrow_mut();
            frames.model = None;
            let length = frames
                .levels
                .pop()
                .ok_or_else(|| cvc5_native::error("pop", "empty assertion stack"))?;
            frames.facts.truncate(length);
            return Ok(());
        }
        cvc5_native::native("pop", self.solver.borrow_mut().pop(1))?;
        Ok(())
    }

    fn solver_set_timeout(&self, ms: u64) -> BackendResult<()> {
        cvc5_native::native(
            "timeout",
            self.solver
                .borrow_mut()
                .set_option("tlimit-per", &ms.to_string()),
        )?;
        self.timeout_ms.set(ms);
        Ok(())
    }

    fn solver_get_model(&self) -> BackendResult<Option<Self::Model>> {
        let solver = match &self.nested {
            Some(frames) => match &frames.borrow().model {
                Some(model) => model.clone(),
                None => return Ok(None),
            },
            None => self.solver.clone(),
        };
        Ok(Some(Cvc5Model {
            solver,
            context: self.context.clone(),
        }))
    }

    fn bool_const(ctx: &Self::Context, val: bool) -> Self::Bool {
        ctx.tm.mk_boolean(val)
    }

    fn bool_var(ctx: &Self::Context, name: &str) -> Self::Bool {
        ctx.named_constant(name, ctx.tm.boolean_sort()?)
    }

    fn bool_and(ctx: &Self::Context, args: &[&Self::Bool]) -> Self::Bool {
        let args = args
            .iter()
            .map(|value| cvc5_value(value))
            .collect::<BackendResult<Vec<_>>>()?;
        cvc5_bool_term(
            ctx,
            Cvc5Kind::And,
            &args.iter().map(|a| (*a).clone()).collect::<Vec<_>>(),
        )
    }

    fn bool_or(ctx: &Self::Context, args: &[&Self::Bool]) -> Self::Bool {
        let args = args
            .iter()
            .map(|value| cvc5_value(value))
            .collect::<BackendResult<Vec<_>>>()?;
        cvc5_bool_term(
            ctx,
            Cvc5Kind::Or,
            &args.iter().map(|a| (*a).clone()).collect::<Vec<_>>(),
        )
    }

    fn bool_not(ctx: &Self::Context, b: &Self::Bool) -> Self::Bool {
        let b = cvc5_value(b)?;
        ctx.tm.mk_term(Cvc5Kind::Not, std::slice::from_ref(b))
    }

    fn bool_implies(ctx: &Self::Context, a: &Self::Bool, b: &Self::Bool) -> Self::Bool {
        let a = cvc5_value(a)?;
        let b = cvc5_value(b)?;
        ctx.tm.mk_term(Cvc5Kind::Implies, &[a.clone(), b.clone()])
    }

    fn bool_xor(ctx: &Self::Context, a: &Self::Bool, b: &Self::Bool) -> Self::Bool {
        let a = cvc5_value(a)?;
        let b = cvc5_value(b)?;
        ctx.tm.mk_term(Cvc5Kind::Xor, &[a.clone(), b.clone()])
    }

    fn bool_eq(ctx: &Self::Context, a: &Self::Bool, b: &Self::Bool) -> Self::Bool {
        let a = cvc5_value(a)?;
        let b = cvc5_value(b)?;
        ctx.tm.mk_term(Cvc5Kind::Equal, &[a.clone(), b.clone()])
    }

    fn bool_ite(
        ctx: &Self::Context,
        cond: &Self::Bool,
        t: &Self::Bool,
        e: &Self::Bool,
    ) -> Self::Bool {
        let cond = cvc5_value(cond)?;
        let t = cvc5_value(t)?;
        let e = cvc5_value(e)?;
        ctx.tm
            .mk_term(Cvc5Kind::Ite, &[cond.clone(), t.clone(), e.clone()])
    }

    fn int_lit(ctx: &Self::Context, n: i64) -> Self::Int {
        ctx.tm.mk_integer(n)
    }

    fn exact_int_val(ctx: &Self::Context, value: &abide_core::integer::LargeInt) -> Self::Int {
        ctx.tm.mk_integer_from_str(&value.to_string())
    }

    fn int_var(ctx: &Self::Context, name: &str) -> Self::Int {
        ctx.named_constant(name, ctx.tm.integer_sort()?)
    }

    fn int_add(ctx: &Self::Context, args: &[&Self::Int]) -> Self::Int {
        let args = args
            .iter()
            .map(|value| cvc5_value(value))
            .collect::<BackendResult<Vec<_>>>()?;
        match args.as_slice() {
            [] => return Self::int_lit(ctx, 0),
            [only] => return Ok((*only).clone()),
            _ => {}
        }
        ctx.tm.mk_term(
            Cvc5Kind::Add,
            &args.iter().map(|a| (*a).clone()).collect::<Vec<_>>(),
        )
    }

    fn int_sub(ctx: &Self::Context, args: &[&Self::Int]) -> Self::Int {
        let args = args
            .iter()
            .map(|value| cvc5_value(value))
            .collect::<BackendResult<Vec<_>>>()?;
        if args.is_empty() {
            return Err(cvc5_native::error(
                "subtract",
                "at least one operand required",
            ));
        }
        if let [only] = args.as_slice() {
            return Ok((*only).clone());
        }
        ctx.tm.mk_term(
            Cvc5Kind::Sub,
            &args.iter().map(|a| (*a).clone()).collect::<Vec<_>>(),
        )
    }

    fn int_mul(ctx: &Self::Context, args: &[&Self::Int]) -> Self::Int {
        let args = args
            .iter()
            .map(|value| cvc5_value(value))
            .collect::<BackendResult<Vec<_>>>()?;
        match args.as_slice() {
            [] => return Self::int_lit(ctx, 1),
            [only] => return Ok((*only).clone()),
            _ => {}
        }
        ctx.tm.mk_term(
            Cvc5Kind::Mult,
            &args.iter().map(|a| (*a).clone()).collect::<Vec<_>>(),
        )
    }

    fn int_div(ctx: &Self::Context, a: &Self::Int, b: &Self::Int) -> Self::Int {
        let a = cvc5_value(a)?;
        let b = cvc5_value(b)?;
        ctx.tm
            .mk_term(Cvc5Kind::IntsDivision, &[a.clone(), b.clone()])
    }

    fn int_modulo(ctx: &Self::Context, a: &Self::Int, b: &Self::Int) -> Self::Int {
        let a = cvc5_value(a)?;
        let b = cvc5_value(b)?;
        ctx.tm
            .mk_term(Cvc5Kind::IntsModulus, &[a.clone(), b.clone()])
    }

    fn int_neg(ctx: &Self::Context, a: &Self::Int) -> Self::Int {
        let a = cvc5_value(a)?;
        ctx.tm.mk_term(Cvc5Kind::Neg, std::slice::from_ref(a))
    }

    fn int_eq(ctx: &Self::Context, a: &Self::Int, b: &Self::Int) -> Self::Bool {
        let a = cvc5_value(a)?;
        let b = cvc5_value(b)?;
        ctx.tm.mk_term(Cvc5Kind::Equal, &[a.clone(), b.clone()])
    }

    fn int_lt(ctx: &Self::Context, a: &Self::Int, b: &Self::Int) -> Self::Bool {
        let a = cvc5_value(a)?;
        let b = cvc5_value(b)?;
        ctx.tm.mk_term(Cvc5Kind::Lt, &[a.clone(), b.clone()])
    }

    fn int_le(ctx: &Self::Context, a: &Self::Int, b: &Self::Int) -> Self::Bool {
        let a = cvc5_value(a)?;
        let b = cvc5_value(b)?;
        ctx.tm.mk_term(Cvc5Kind::Leq, &[a.clone(), b.clone()])
    }

    fn int_gt(ctx: &Self::Context, a: &Self::Int, b: &Self::Int) -> Self::Bool {
        let a = cvc5_value(a)?;
        let b = cvc5_value(b)?;
        ctx.tm.mk_term(Cvc5Kind::Gt, &[a.clone(), b.clone()])
    }

    fn int_ge(ctx: &Self::Context, a: &Self::Int, b: &Self::Int) -> Self::Bool {
        let a = cvc5_value(a)?;
        let b = cvc5_value(b)?;
        ctx.tm.mk_term(Cvc5Kind::Geq, &[a.clone(), b.clone()])
    }

    fn int_ite(ctx: &Self::Context, cond: &Self::Bool, t: &Self::Int, e: &Self::Int) -> Self::Int {
        let cond = cvc5_value(cond)?;
        let t = cvc5_value(t)?;
        let e = cvc5_value(e)?;
        ctx.tm
            .mk_term(Cvc5Kind::Ite, &[cond.clone(), t.clone(), e.clone()])
    }

    fn int_to_real(ctx: &Self::Context, a: &Self::Int) -> Self::Real {
        let a = cvc5_value(a)?;
        ctx.tm.mk_term(Cvc5Kind::ToReal, std::slice::from_ref(a))
    }

    fn real_to_int(ctx: &Self::Context, a: &Self::Real) -> Self::Int {
        let a = cvc5_value(a)?;
        ctx.tm.mk_term(Cvc5Kind::ToInteger, std::slice::from_ref(a))
    }

    fn real_val(ctx: &Self::Context, num: i64, den: i64) -> Self::Real {
        ctx.tm.mk_real_from_rational(num, den)
    }

    fn exact_real_val(ctx: &Self::Context, value: abide_core::real::Real) -> Self::Real {
        let (num, den) = value.parts();
        ctx.tm.mk_real_from_str(&format!("{num}/{den}"))
    }

    fn real_var(ctx: &Self::Context, name: &str) -> Self::Real {
        ctx.named_constant(name, ctx.tm.real_sort()?)
    }

    fn real_add(ctx: &Self::Context, args: &[&Self::Real]) -> Self::Real {
        let args = args
            .iter()
            .map(|value| cvc5_value(value))
            .collect::<BackendResult<Vec<_>>>()?;
        match args.as_slice() {
            [] => return Self::real_val(ctx, 0, 1),
            [only] => return Ok((*only).clone()),
            _ => {}
        }
        ctx.tm.mk_term(
            Cvc5Kind::Add,
            &args.iter().map(|a| (*a).clone()).collect::<Vec<_>>(),
        )
    }

    fn real_sub(ctx: &Self::Context, args: &[&Self::Real]) -> Self::Real {
        let args = args
            .iter()
            .map(|value| cvc5_value(value))
            .collect::<BackendResult<Vec<_>>>()?;
        if args.is_empty() {
            return Err(cvc5_native::error(
                "subtract",
                "at least one operand required",
            ));
        }
        if let [only] = args.as_slice() {
            return Ok((*only).clone());
        }
        ctx.tm.mk_term(
            Cvc5Kind::Sub,
            &args.iter().map(|a| (*a).clone()).collect::<Vec<_>>(),
        )
    }

    fn real_mul(ctx: &Self::Context, args: &[&Self::Real]) -> Self::Real {
        let args = args
            .iter()
            .map(|value| cvc5_value(value))
            .collect::<BackendResult<Vec<_>>>()?;
        match args.as_slice() {
            [] => return Self::real_val(ctx, 1, 1),
            [only] => return Ok((*only).clone()),
            _ => {}
        }
        ctx.tm.mk_term(
            Cvc5Kind::Mult,
            &args.iter().map(|a| (*a).clone()).collect::<Vec<_>>(),
        )
    }

    fn real_div(ctx: &Self::Context, a: &Self::Real, b: &Self::Real) -> Self::Real {
        let a = cvc5_value(a)?;
        let b = cvc5_value(b)?;
        ctx.tm.mk_term(Cvc5Kind::Division, &[a.clone(), b.clone()])
    }

    fn real_eq(ctx: &Self::Context, a: &Self::Real, b: &Self::Real) -> Self::Bool {
        let a = cvc5_value(a)?;
        let b = cvc5_value(b)?;
        ctx.tm.mk_term(Cvc5Kind::Equal, &[a.clone(), b.clone()])
    }

    fn real_lt(ctx: &Self::Context, a: &Self::Real, b: &Self::Real) -> Self::Bool {
        let a = cvc5_value(a)?;
        let b = cvc5_value(b)?;
        ctx.tm.mk_term(Cvc5Kind::Lt, &[a.clone(), b.clone()])
    }

    fn real_le(ctx: &Self::Context, a: &Self::Real, b: &Self::Real) -> Self::Bool {
        let a = cvc5_value(a)?;
        let b = cvc5_value(b)?;
        ctx.tm.mk_term(Cvc5Kind::Leq, &[a.clone(), b.clone()])
    }

    fn real_gt(ctx: &Self::Context, a: &Self::Real, b: &Self::Real) -> Self::Bool {
        let a = cvc5_value(a)?;
        let b = cvc5_value(b)?;
        ctx.tm.mk_term(Cvc5Kind::Gt, &[a.clone(), b.clone()])
    }

    fn real_ge(ctx: &Self::Context, a: &Self::Real, b: &Self::Real) -> Self::Bool {
        let a = cvc5_value(a)?;
        let b = cvc5_value(b)?;
        ctx.tm.mk_term(Cvc5Kind::Geq, &[a.clone(), b.clone()])
    }

    fn real_ite(
        ctx: &Self::Context,
        cond: &Self::Bool,
        t: &Self::Real,
        e: &Self::Real,
    ) -> Self::Real {
        let cond = cvc5_value(cond)?;
        let t = cvc5_value(t)?;
        let e = cvc5_value(e)?;
        ctx.tm
            .mk_term(Cvc5Kind::Ite, &[cond.clone(), t.clone(), e.clone()])
    }

    fn int_sort(ctx: &Self::Context) -> Self::Sort {
        ctx.tm.integer_sort()
    }

    fn bool_sort(ctx: &Self::Context) -> Self::Sort {
        ctx.tm.boolean_sort()
    }

    fn real_sort(ctx: &Self::Context) -> Self::Sort {
        ctx.tm.real_sort()
    }

    fn array_sort(ctx: &Self::Context, domain: &Self::Sort, range: &Self::Sort) -> Self::Sort {
        let domain = cvc5_value(domain)?;
        let range = cvc5_value(range)?;
        ctx.tm.mk_array_sort(domain.clone(), range.clone())
    }

    fn sort_array_domain(_ctx: &Self::Context, s: &Self::Sort) -> Option<Self::Sort> {
        cvc5_optional(cvc5_value(s).map(|s| {
            s.is_array()
                .then(|| cvc5_native::native("array_index_sort", s.array_index_sort()))
        }))
    }

    fn sort_array_range(_ctx: &Self::Context, s: &Self::Sort) -> Option<Self::Sort> {
        cvc5_optional(cvc5_value(s).map(|s| {
            s.is_array()
                .then(|| cvc5_native::native("array_element_sort", s.array_element_sort()))
        }))
    }

    fn sort_to_string(_ctx: &Self::Context, s: &Self::Sort) -> String {
        cvc5_text(s)
    }

    fn dynamic_fresh(ctx: &Self::Context, prefix: &str, sort: &Self::Sort) -> Self::Dynamic {
        let sort = cvc5_value(sort)?;
        let id = CVC5_FRESH_COUNTER.fetch_add(1, Ordering::Relaxed);
        ctx.tm.mk_const(sort.clone(), &format!("{prefix}!{id}"))
    }

    fn dynamic_const(ctx: &Self::Context, name: &str, sort: &Self::Sort) -> Self::Dynamic {
        let sort = cvc5_value(sort)?;
        ctx.named_constant(name, sort.clone())
    }

    fn dynamic_bound_var(ctx: &Self::Context, name: &str, sort: &Self::Sort) -> Self::Dynamic {
        let sort = cvc5_value(sort)?;
        ctx.tm.mk_var(sort.clone(), name)
    }

    fn dynamic_from_bool(_ctx: &Self::Context, b: &Self::Bool) -> Self::Dynamic {
        b.clone()
    }

    fn dynamic_from_int(_ctx: &Self::Context, i: &Self::Int) -> Self::Dynamic {
        i.clone()
    }

    fn dynamic_from_real(_ctx: &Self::Context, r: &Self::Real) -> Self::Dynamic {
        r.clone()
    }

    fn dynamic_from_array(_ctx: &Self::Context, a: &Self::Array) -> Self::Dynamic {
        a.clone()
    }

    fn dynamic_as_bool(_ctx: &Self::Context, d: &Self::Dynamic) -> Option<Self::Bool> {
        cvc5_optional(
            cvc5_value(d).map(|value| value.sort().is_boolean().then(|| Ok(value.clone()))),
        )
    }

    fn dynamic_as_int(_ctx: &Self::Context, d: &Self::Dynamic) -> Option<Self::Int> {
        cvc5_optional(
            cvc5_value(d).map(|value| value.sort().is_integer().then(|| Ok(value.clone()))),
        )
    }

    fn dynamic_as_real(_ctx: &Self::Context, d: &Self::Dynamic) -> Option<Self::Real> {
        cvc5_optional(cvc5_value(d).map(|value| value.sort().is_real().then(|| Ok(value.clone()))))
    }

    fn dynamic_as_array(_ctx: &Self::Context, d: &Self::Dynamic) -> Option<Self::Array> {
        cvc5_optional(cvc5_value(d).map(|value| value.sort().is_array().then(|| Ok(value.clone()))))
    }

    fn dynamic_eq(ctx: &Self::Context, a: &Self::Dynamic, b: &Self::Dynamic) -> Self::Bool {
        let a = cvc5_value(a)?;
        let b = cvc5_value(b)?;
        if super::smt::uses_nested_collections()
            && (cvc5_proper_child(a, b)? || cvc5_proper_child(b, a)?)
        {
            return Self::bool_const(ctx, false);
        }
        ctx.tm.mk_term(Cvc5Kind::Equal, &[a.clone(), b.clone()])
    }

    fn dynamic_ite(
        ctx: &Self::Context,
        cond: &Self::Bool,
        t: &Self::Dynamic,
        e: &Self::Dynamic,
    ) -> Self::Dynamic {
        let cond = cvc5_value(cond)?;
        let t = cvc5_value(t)?;
        let e = cvc5_value(e)?;
        ctx.tm
            .mk_term(Cvc5Kind::Ite, &[cond.clone(), t.clone(), e.clone()])
    }

    fn dynamic_get_sort(_ctx: &Self::Context, d: &Self::Dynamic) -> Self::Sort {
        Ok(cvc5_value(d)?.sort())
    }

    // Native sequences keep equality, length and indexing consistent in all contexts.
    fn seq_sort(ctx: &Self::Context, element: &Self::Sort) -> Self::Sort {
        let element = cvc5_value(element)?;
        ctx.tm.mk_sequence_sort(element.clone())
    }
    fn seq_empty(ctx: &Self::Context, element: &Self::Sort) -> Self::Dynamic {
        let element = cvc5_value(element)?;
        ctx.tm.mk_empty_sequence(element.clone())
    }
    fn seq_unit(ctx: &Self::Context, element: &Self::Dynamic) -> Self::Dynamic {
        let element = cvc5_value(element)?;
        ctx.tm
            .mk_term(Cvc5Kind::SeqUnit, std::slice::from_ref(element))
    }
    fn seq_concat(
        ctx: &Self::Context,
        left: &Self::Dynamic,
        right: &Self::Dynamic,
    ) -> Self::Dynamic {
        let left = cvc5_value(left)?;
        let right = cvc5_value(right)?;
        ctx.tm
            .mk_term(Cvc5Kind::SeqConcat, &[left.clone(), right.clone()])
    }
    fn seq_length(ctx: &Self::Context, seq: &Self::Dynamic) -> Self::Int {
        let seq = cvc5_value(seq)?;
        ctx.tm
            .mk_term(Cvc5Kind::SeqLength, std::slice::from_ref(seq))
    }
    fn seq_nth(ctx: &Self::Context, seq: &Self::Dynamic, index: &Self::Int) -> Self::Dynamic {
        let seq = cvc5_value(seq)?;
        let index = cvc5_value(index)?;
        ctx.tm
            .mk_term(Cvc5Kind::SeqNth, &[seq.clone(), index.clone()])
    }
    fn seq_extract(
        ctx: &Self::Context,
        seq: &Self::Dynamic,
        offset: &Self::Int,
        length: &Self::Int,
    ) -> Self::Dynamic {
        let seq = cvc5_value(seq)?;
        let offset = cvc5_value(offset)?;
        let length = cvc5_value(length)?;
        ctx.tm.mk_term(
            Cvc5Kind::SeqExtract,
            &[seq.clone(), offset.clone(), length.clone()],
        )
    }
    fn array_new_const(
        ctx: &Self::Context,
        name: &str,
        domain: &Self::Sort,
        range: &Self::Sort,
    ) -> Self::Array {
        let domain = cvc5_value(domain)?;
        let range = cvc5_value(range)?;
        let sort = ctx.tm.mk_array_sort(domain.clone(), range.clone())?;
        ctx.named_constant(name, sort)
    }

    fn array_const_array(
        ctx: &Self::Context,
        domain: &Self::Sort,
        default: &Self::Dynamic,
    ) -> Self::Array {
        let domain = cvc5_value(domain)?;
        let default = cvc5_value(default)?;
        let range = default.sort();
        let array_sort = ctx.tm.mk_array_sort(domain.clone(), range)?;
        ctx.tm.mk_const_array(array_sort, default.clone())
    }

    fn array_select(ctx: &Self::Context, a: &Self::Array, index: &Self::Dynamic) -> Self::Dynamic {
        let a = cvc5_value(a)?;
        let index = cvc5_value(index)?;
        ctx.tm
            .mk_term(Cvc5Kind::Select, &[a.clone(), index.clone()])
    }

    fn array_store(
        ctx: &Self::Context,
        a: &Self::Array,
        index: &Self::Dynamic,
        value: &Self::Dynamic,
    ) -> Self::Array {
        let a = cvc5_value(a)?;
        let index = cvc5_value(index)?;
        let value = cvc5_value(value)?;
        ctx.tm
            .mk_term(Cvc5Kind::Store, &[a.clone(), index.clone(), value.clone()])
    }

    fn array_eq(ctx: &Self::Context, a: &Self::Array, b: Self::Array) -> Self::Bool {
        let a = cvc5_value(a)?;
        let b = cvc5_value(&b)?.clone();
        ctx.tm.mk_term(Cvc5Kind::Equal, &[a.clone(), b])
    }

    fn array_ite(
        ctx: &Self::Context,
        cond: &Self::Bool,
        t: &Self::Array,
        e: &Self::Array,
    ) -> Self::Array {
        let cond = cvc5_value(cond)?;
        let t = cvc5_value(t)?;
        let e = cvc5_value(e)?;
        ctx.tm
            .mk_term(Cvc5Kind::Ite, &[cond.clone(), t.clone(), e.clone()])
    }

    fn array_get_sort(_ctx: &Self::Context, a: &Self::Array) -> Self::Sort {
        Ok(cvc5_value(a)?.sort())
    }

    fn forall(ctx: &Self::Context, bound: &[&Self::Dynamic], body: &Self::Bool) -> Self::Bool {
        let bound = bound
            .iter()
            .map(|value| cvc5_value(value))
            .collect::<BackendResult<Vec<_>>>()?;
        let body = cvc5_value(body)?;
        cvc5_binder(ctx, Cvc5Kind::Forall, &bound, body)
    }

    fn exists(ctx: &Self::Context, bound: &[&Self::Dynamic], body: &Self::Bool) -> Self::Bool {
        let bound = bound
            .iter()
            .map(|value| cvc5_value(value))
            .collect::<BackendResult<Vec<_>>>()?;
        let body = cvc5_value(body)?;
        cvc5_binder(ctx, Cvc5Kind::Exists, &bound, body)
    }

    fn lambda(ctx: &Self::Context, bound: &[&Self::Dynamic], body: &Self::Dynamic) -> Self::Array {
        let body = cvc5_value(body)?;
        let bound = bound
            .iter()
            .map(|v| cvc5_value(v))
            .collect::<BackendResult<Vec<_>>>()?;
        if bound.len() != 1 {
            return Err(cvc5_native::error(
                "lambda",
                "collection arrays require one index binder",
            ));
        }
        let sort = ctx.tm.mk_array_sort(bound[0].sort(), body.sort())?;
        let captures = cvc5_free_terms(body, &bound, true)?;
        let symbol_sort = if captures.is_empty() {
            sort
        } else {
            ctx.tm.mk_fun_sort(
                &captures
                    .iter()
                    .map(NativeCvc5Term::sort)
                    .collect::<Vec<_>>(),
                sort,
            )?
        };
        let symbol = ctx.tm.mk_anonymous_const(symbol_sort)?;
        let array = if captures.is_empty() {
            symbol.clone()
        } else {
            cvc5_apply_term(ctx, &symbol, &captures.iter().collect::<Vec<_>>())?
        };
        ctx.array_definitions.borrow_mut().insert(
            symbol.id(),
            Cvc5ArrayDefinition {
                captures,
                index: bound[0].clone(),
                body: body.clone(),
            },
        );
        Ok(array)
    }

    fn func_decl_new(
        ctx: &Self::Context,
        name: &str,
        domain: &[&Self::Sort],
        range: &Self::Sort,
    ) -> Self::FuncDecl {
        if domain.is_empty() {
            return ctx.named_constant(name, cvc5_value(range)?.clone());
        }
        let domain = domain
            .iter()
            .map(|s| cvc5_value(s).cloned())
            .collect::<BackendResult<Vec<_>>>()?;
        let sort = ctx.tm.mk_fun_sort(&domain, cvc5_value(range)?.clone())?;
        ctx.named_constant(name, sort)
    }

    fn func_decl_apply(
        ctx: &Self::Context,
        f: &Self::FuncDecl,
        args: &[&Self::Dynamic],
    ) -> Self::Dynamic {
        let f = cvc5_value(f)?;
        // A declared nullary function is a constant of its result sort.
        // Datatype constructors still need APPLY_CONSTRUCTOR even at arity zero.
        if args.is_empty() && cvc5_apply_kind(f) == Cvc5Kind::ApplyUf && !f.sort().is_fun() {
            return Ok(f.clone());
        }
        let args = args
            .iter()
            .map(|value| cvc5_value(value))
            .collect::<BackendResult<Vec<_>>>()?;
        cvc5_apply_term(ctx, f, &args)
    }

    fn func_decl_name(_ctx: &Self::Context, f: &Self::FuncDecl) -> String {
        cvc5_text(&cvc5_value(f).and_then(|value| {
            if value.has_symbol() {
                cvc5_native::native("symbol", value.symbol()).map(str::to_owned)
            } else {
                Ok(value.to_string())
            }
        }))
    }

    fn datatype_builder_new(ctx: &Self::Context, name: &str) -> Self::DatatypeBuilder {
        Cvc5DatatypeBuilder {
            tm: ctx.tm.clone(),
            name: name.to_owned(),
            variants: Vec::new(),
        }
    }

    fn datatype_builder_variant(
        _ctx: &Self::Context,
        mut builder: Self::DatatypeBuilder,
        name: &str,
        fields: Vec<(&str, Self::DatatypeAccessor)>,
    ) -> Self::DatatypeBuilder {
        builder.variants.push((
            name.to_owned(),
            fields
                .into_iter()
                .map(|(field_name, accessor)| (field_name.to_owned(), accessor))
                .collect(),
        ));
        builder
    }

    fn datatype_builder_finish(
        ctx: &Self::Context,
        builder: Self::DatatypeBuilder,
    ) -> BackendResult<Self::DatatypeSort> {
        single_datatype(
            SolverFamily::Cvc5,
            Self::datatype_builder_finish_group(ctx, vec![builder])?,
        )
    }

    fn datatype_builder_finish_group(
        _ctx: &Self::Context,
        builders: Vec<Self::DatatypeBuilder>,
    ) -> BackendResult<Vec<Self::DatatypeSort>> {
        let Some(tm) = builders.first().map(|builder| builder.tm.clone()) else {
            return Ok(Vec::new());
        };
        let mut decls = Vec::with_capacity(builders.len());
        for builder in &builders {
            let mut decl = tm.mk_dt_decl(&builder.name, false)?;
            for (ctor_name, fields) in &builder.variants {
                let mut ctor = tm.mk_dt_cons_decl(ctor_name)?;
                for (field_name, accessor) in fields {
                    Cvc5TermManager::name("add_selector", field_name)?;
                    match accessor {
                        Cvc5DatatypeAccessor::Sort(sort) => cvc5_native::native(
                            "add_selector",
                            ctor.add_selector(field_name, cvc5_value(sort)?.clone()),
                        )?,
                        Cvc5DatatypeAccessor::Datatype(datatype) => {
                            Cvc5TermManager::name("add_selector", datatype)?;
                            ctor.add_selector_unresolved(field_name, datatype);
                        }
                    }
                }
                cvc5_native::native("add_constructor", decl.add_constructor(&ctor))?;
            }
            decls.push(decl);
        }
        let sorts = tm.mk_dt_sorts(&decls)?;
        if sorts.len() != builders.len() {
            return Err(BackendError {
                backend: SolverFamily::Cvc5,
                operation: "datatype",
                message: format!(
                    "expected {} datatype sorts, the solver returned {}",
                    builders.len(),
                    sorts.len()
                ),
            });
        }
        let mut finished = Vec::with_capacity(sorts.len());
        for sort in sorts {
            let dt = sort.datatype()?;
            let mut variants = Vec::with_capacity(dt.num_constructors());
            for idx in 0..dt.num_constructors() {
                let ctor = dt.constructor(idx)?;
                let mut accessors = Vec::with_capacity(ctor.num_selectors());
                for i in 0..ctor.num_selectors() {
                    accessors.push(Ok(ctor.selector(i)?.term()));
                }
                variants.push(DatatypeVariant {
                    name: ctor.name().to_owned(),
                    constructor: Ok(ctor.term()),
                    tester: Ok(ctor.tester_term()),
                    accessors,
                });
            }
            finished.push(SolverDatatypeSort {
                sort: Ok(sort),
                variants,
            });
        }
        Ok(finished)
    }

    fn datatype_accessor_sort(_ctx: &Self::Context, sort: Self::Sort) -> Self::DatatypeAccessor {
        Cvc5DatatypeAccessor::Sort(sort)
    }

    fn datatype_accessor_datatype(_ctx: &Self::Context, name: &str) -> Self::DatatypeAccessor {
        Cvc5DatatypeAccessor::Datatype(name.to_owned())
    }

    fn datatype_forward_sort(ctx: &Self::Context, name: &str) -> Self::Sort {
        ctx.tm.mk_unresolved_dt_sort(name)
    }

    fn params_new() -> Self::Params {
        Cvc5Params::default()
    }

    fn params_set_bool(params: &mut Self::Params, key: &str, val: bool) {
        params.values.insert(key.to_owned(), val.to_string());
    }

    fn params_set_u32(params: &mut Self::Params, key: &str, val: u32) {
        params.values.insert(key.to_owned(), val.to_string());
    }

    fn params_set_symbol(params: &mut Self::Params, key: &str, val: &str) {
        params.values.insert(key.to_owned(), val.to_owned());
    }

    fn model_eval_bool(model: &Self::Model, b: &Self::Bool) -> BackendResult<Option<bool>> {
        let Some(value) = model.eval_term(b)? else {
            return Ok(None);
        };
        cvc5_bool_value(&value)
    }

    fn model_eval_int(model: &Self::Model, i: &Self::Int) -> BackendResult<Option<i64>> {
        let Some(value) = model.eval_term(i)? else {
            return Ok(None);
        };
        cvc5_int_value(&value)
    }

    fn model_eval_dynamic(model: &Self::Model, d: &Self::Dynamic) -> BackendResult<Option<String>> {
        Ok(model.eval_term(d)?.map(|value| format!("{value}")))
    }
}

// ── Runtime backend wrapper ────────────────────────────────────────

#[derive(Clone, Debug)]
pub enum RuntimeContext {
    Z3(()),
    Cvc5(Cvc5Context),
}

#[derive(Clone, Debug)]
pub enum RuntimeBool {
    Z3(Z3Bool),
    Cvc5(Cvc5Term),
}

#[derive(Clone, Debug)]
pub enum RuntimeInt {
    Z3(Z3Int),
    Cvc5(Cvc5Term),
}

#[derive(Clone, Debug)]
pub enum RuntimeReal {
    Z3(Z3Real),
    Cvc5(Cvc5Term),
}

/// Runtime float value. Only the Z3 variant is ever constructed — float
/// obligations route to Z3 because cvc5 cannot do FP arithmetic — but the
/// `Cvc5` variant exists to mirror the other runtime types and is treated as
/// unreachable in the float dispatch.
#[derive(Clone, Debug)]
pub enum RuntimeFloat {
    Z3(Z3Float),
    Cvc5(Cvc5Term),
}

#[derive(Clone, Debug)]
pub enum RuntimeDynamic {
    Z3(Z3Dynamic),
    Cvc5(Cvc5Term),
}

#[derive(Clone, Debug)]
pub enum RuntimeArray {
    Z3(Z3Array),
    Cvc5(Cvc5Term),
}

#[derive(Clone, Debug, PartialEq)]
pub enum RuntimeSort {
    Z3(Z3Sort),
    Cvc5(Cvc5Sort),
}

#[derive(Debug)]
pub enum RuntimeFuncDecl {
    Z3(Z3FuncDecl),
    Cvc5(Cvc5Term),
}

#[derive(Debug)]
pub enum RuntimeModel {
    Z3(Z3Model),
    Cvc5(Cvc5Model),
}

#[derive(Debug)]
pub struct RuntimeDatatypeSort {
    pub sort: RuntimeSort,
    pub variants: Vec<DatatypeVariant<RuntimeFuncDecl>>,
}

#[derive(Debug)]
pub enum RuntimeDatatypeAccessor {
    Z3(Z3DatatypeAccessor),
    Cvc5(Cvc5DatatypeAccessor),
}

#[derive(Debug)]
pub enum RuntimeDatatypeBuilder {
    Z3(Z3DatatypeBuilder),
    Cvc5(Cvc5DatatypeBuilder),
}

#[derive(Debug)]
pub enum RuntimeParams {
    Z3(Z3Params),
    Cvc5(Cvc5Params),
}

#[derive(Debug)]
pub enum RuntimeBackend {
    Z3(Z3Backend),
    Cvc5(Cvc5Backend),
}

pub trait RuntimeModelEval: Sized {
    fn runtime_eval(
        model: &RuntimeModel,
        ast: &Self,
        model_completion: bool,
    ) -> BackendResult<Option<Self>>;
}

impl RuntimeArray {
    pub fn store(&self, index: &RuntimeDynamic, value: &RuntimeDynamic) -> Self {
        let ctx = match self {
            RuntimeArray::Z3(_) => RuntimeContext::Z3(()),
            RuntimeArray::Cvc5(_) => RuntimeContext::Cvc5(Cvc5Backend::context_new()),
        };
        RuntimeBackend::array_store(&ctx, self, index, value)
    }

    pub fn select(&self, index: &RuntimeDynamic) -> RuntimeDynamic {
        let ctx = match self {
            RuntimeArray::Z3(_) => RuntimeContext::Z3(()),
            RuntimeArray::Cvc5(_) => RuntimeContext::Cvc5(Cvc5Backend::context_new()),
        };
        RuntimeBackend::array_select(&ctx, self, index)
    }
}

impl RuntimeDynamic {
    pub(super) fn same_term(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Z3(a), Self::Z3(b)) => a == b,
            (Self::Cvc5(Ok(a)), Self::Cvc5(Ok(b))) => a == b,
            _ => false,
        }
    }

    /// Recover candidate keys from a native model's store chain. Callers
    /// still need to establish that the remaining array has no other members.
    pub(super) fn array_store_parts(&self) -> Result<Option<(Self, Self)>, String> {
        match self {
            Self::Z3(term) if term.is_app() && term.decl().kind() == z3::DeclKind::Store => {
                let parts = term
                    .nth_child(0)
                    .zip(term.nth_child(1))
                    .ok_or_else(|| "invalid array store in counterexample".to_owned())?;
                Ok(Some((Self::Z3(parts.0), Self::Z3(parts.1))))
            }
            Self::Cvc5(value) => {
                let term = cvc5_value(value).map_err(|err| err.to_string())?;
                if term.kind() != Cvc5Kind::Store {
                    return Ok(None);
                }
                let base = term.child(0).map_err(|err| err.to_string())?;
                let key = term.child(1).map_err(|err| err.to_string())?;
                Ok(Some((Self::Cvc5(Ok(base)), Self::Cvc5(Ok(key)))))
            }
            _ => Ok(None),
        }
    }

    pub(super) fn is_constructor(&self) -> bool {
        match self {
            Self::Z3(t) => t.is_app() && t.decl().kind() == z3::DeclKind::DtConstructor,
            Self::Cvc5(t) => matches!(t,Ok(t) if t.kind()==Cvc5Kind::ApplyConstructor),
        }
    }

    /// Reduce literal projections without using the current solver's assumptions.
    pub(super) fn reduce_literal(&self) -> Result<Self, String> {
        match self {
            Self::Z3(term) => Ok(Self::Z3(term.simplify())),
            Self::Cvc5(value) => {
                let mut solver = cvc5_context().tm.solver().map_err(|e| e.to_string())?;
                let term = cvc5_value(value).map_err(|e| e.to_string())?;
                let reduced = solver
                    .simplify(term.clone(), false)
                    .map_err(|e| e.to_string())?;
                Ok(Self::Cvc5(Ok(reduced)))
            }
        }
    }

    /// Candidate ground reads for structural decrease. This is only
    /// discovery: the caller re-encodes the read and checks its guard.
    pub(super) fn collection_read(&self) -> Result<Option<(Self, Self)>, String> {
        match self {
            Self::Cvc5(term) => {
                let term = cvc5_value(term).map_err(|e| e.to_string())?;
                if !matches!(term.kind(), Cvc5Kind::Select | Cvc5Kind::SeqNth) {
                    return Ok(None);
                }
                let read = |i| {
                    term.child(i)
                        .map(|t| Self::Cvc5(Ok(t)))
                        .map_err(|e| e.to_string())
                };
                Ok(Some((read(0)?, read(1)?)))
            }
            Self::Z3(term)
                if term.is_app()
                    && matches!(
                        term.decl().kind(),
                        z3::DeclKind::Select | z3::DeclKind::SeqNth
                    ) =>
            {
                Ok(term
                    .nth_child(0)
                    .zip(term.nth_child(1))
                    .map(|(a, b)| (Self::Z3(a), Self::Z3(b))))
            }
            _ => Ok(None),
        }
    }

    /// The receiver of a datatype projection. Used only to discover ground
    /// instances of constructor facts, never to assume which variant matched.
    pub(super) fn selector_parent(&self) -> Result<Option<Self>, String> {
        match self {
            Self::Z3(term) if term.is_app() && term.decl().kind() == z3::DeclKind::DtAccessor => {
                Ok(term.nth_child(0).map(Self::Z3))
            }
            Self::Cvc5(value) => {
                let term = cvc5_value(value).map_err(|err| err.to_string())?;
                if term.kind() == Cvc5Kind::ApplySelector {
                    let parent = term.child(1).map_err(|err| err.to_string())?;
                    Ok(Some(Self::Cvc5(Ok(parent))))
                } else {
                    Ok(None)
                }
            }
            _ => Ok(None),
        }
    }

    pub fn as_bool(&self) -> Option<RuntimeBool> {
        let ctx = match self {
            RuntimeDynamic::Z3(_) => RuntimeContext::Z3(()),
            RuntimeDynamic::Cvc5(_) => RuntimeContext::Cvc5(Cvc5Backend::context_new()),
        };
        RuntimeBackend::dynamic_as_bool(&ctx, self)
    }

    pub fn as_int(&self) -> Option<RuntimeInt> {
        let ctx = match self {
            RuntimeDynamic::Z3(_) => RuntimeContext::Z3(()),
            RuntimeDynamic::Cvc5(_) => RuntimeContext::Cvc5(Cvc5Backend::context_new()),
        };
        RuntimeBackend::dynamic_as_int(&ctx, self)
    }

    pub fn as_real(&self) -> Option<RuntimeReal> {
        let ctx = match self {
            RuntimeDynamic::Z3(_) => RuntimeContext::Z3(()),
            RuntimeDynamic::Cvc5(_) => RuntimeContext::Cvc5(Cvc5Backend::context_new()),
        };
        RuntimeBackend::dynamic_as_real(&ctx, self)
    }
}

/// Collect every free constant in the supported scalar relation. An unfamiliar
/// term must be refused, since missing a choice changes the deadlock verdict.
fn cvc5_deadlock_constants(root: &NativeCvc5Term) -> Result<BTreeMap<u64, NativeCvc5Term>, String> {
    use Cvc5Kind as K;
    let mut pending = vec![root.clone()];
    let mut visited = std::collections::HashSet::new();
    let mut constants = BTreeMap::new();
    while let Some(term) = pending.pop() {
        if !visited.insert(term.id()) {
            continue;
        }
        match term.kind() {
            K::Constant if term.sort().is_integer() || term.sort().is_boolean() => {
                constants.insert(term.id(), term);
            }
            K::ConstBoolean | K::ConstInteger => {}
            K::Equal
            | K::Distinct
            | K::Not
            | K::And
            | K::Or
            | K::Xor
            | K::Ite
            | K::Implies
            | K::Add
            | K::Sub
            | K::Neg
            | K::Mult
            | K::Gt
            | K::Geq
            | K::Lt
            | K::Leq => {
                for i in 0..term.num_children() {
                    pending.push(term.child(i).map_err(|error| error.to_string())?);
                }
            }
            kind => {
                return Err(format!(
                    "unsupported cvc5 term {kind:?} in symbolic deadlock probe"
                ))
            }
        }
    }
    Ok(constants)
}

impl RuntimeBool {
    /// Existentially close a quantifier-free relation except for its state inputs.
    /// Unsupported term forms must fail closed: omitting a choice variable could
    /// turn a disabled parameter valuation into a false deadlock.
    pub fn exists_except(&self, inputs: &[RuntimeDynamic]) -> Result<Self, String> {
        fn constants(root: &Z3Dynamic) -> Result<BTreeMap<usize, Z3Dynamic>, String> {
            let mut pending = vec![root.clone()];
            let mut visited = std::collections::HashSet::new();
            let mut constants = BTreeMap::new();
            while let Some(term) = pending.pop() {
                let id = term.get_z3_ast().as_ptr() as usize;
                if !visited.insert(id) {
                    continue;
                }
                if !term.is_app() {
                    return Err("symbolic deadlock probing does not yet support quantified transition relations".to_owned());
                }
                if term.decl().kind() == z3::DeclKind::Uninterpreted {
                    if !term.is_const() {
                        return Err("symbolic deadlock probing does not yet support uninterpreted transition functions".to_owned());
                    }
                    constants.insert(id, term);
                } else {
                    pending.extend(term.children());
                }
            }
            Ok(constants)
        }

        let body = match self {
            Self::Z3(body) => body,
            Self::Cvc5(body) => {
                let body = cvc5_value(body).map_err(|err| err.to_string())?;
                let mut bound = cvc5_deadlock_constants(body)?;
                for input in inputs {
                    let RuntimeDynamic::Cvc5(input) = input else {
                        return Err("mixed solver families in deadlock state inputs".to_owned());
                    };
                    let input = cvc5_value(input).map_err(|err| err.to_string())?;
                    for id in cvc5_deadlock_constants(input)?.keys() {
                        bound.remove(id);
                    }
                }
                let ctx = Cvc5Backend::context_new();
                let variables = bound.values().collect::<Vec<_>>();
                let quantified = cvc5_binder(&ctx, Cvc5Kind::Exists, &variables, body)
                    .map_err(|err| err.to_string())?;
                return Ok(Self::Cvc5(Ok(quantified)));
            }
        };
        let mut bound = constants(&Z3Dynamic::from_ast(body))?;
        for input in inputs {
            let RuntimeDynamic::Z3(input) = input else {
                return Err("mixed solver families in deadlock state inputs".to_owned());
            };
            for id in constants(input)?.keys() {
                bound.remove(id);
            }
        }
        if bound.is_empty() {
            return Ok(self.clone());
        }
        let bound: Vec<&dyn Z3Ast> = bound.values().map(|term| term as &dyn Z3Ast).collect();
        Ok(Self::Z3(z3::ast::exists_const(&bound, &[], body)))
    }

    pub fn as_bool(&self) -> Option<bool> {
        match self {
            RuntimeBool::Z3(b) => b.as_bool(),
            RuntimeBool::Cvc5(b) => cvc5_optional(cvc5_value(b).and_then(cvc5_bool_value)),
        }
    }
}

impl RuntimeInt {
    pub fn as_integer(&self) -> Option<abide_core::integer::BigInt> {
        abide_core::integer::parse_solver_integer(&self.to_string())
    }

    pub fn as_i64(&self) -> Option<i64> {
        match self {
            RuntimeInt::Z3(i) => i.as_i64(),
            RuntimeInt::Cvc5(i) => cvc5_optional(cvc5_value(i).and_then(cvc5_int_value)),
        }
    }
}

impl RuntimeDatatypeSort {
    pub fn sort(&self) -> RuntimeSort {
        self.sort.clone()
    }
}

impl RuntimeModel {
    pub fn try_eval<T: RuntimeModelEval>(
        &self,
        ast: &T,
        model_completion: bool,
    ) -> BackendResult<Option<T>> {
        let family = match self {
            Self::Z3(_) => SolverFamily::Z3,
            Self::Cvc5(_) => SolverFamily::Cvc5,
        };
        checked(family, "model_read", || {
            T::runtime_eval(self, ast, model_completion)
        })
    }
    pub fn eval<T: RuntimeModelEval>(&self, ast: &T, model_completion: bool) -> Option<T> {
        match self.try_eval(ast, model_completion) {
            Ok(value) => value,
            Err(error) => {
                errors::record(&error);
                None
            }
        }
    }
}

#[allow(unreachable_patterns)]
impl RuntimeModelEval for RuntimeBool {
    fn runtime_eval(
        model: &RuntimeModel,
        ast: &Self,
        _model_completion: bool,
    ) -> BackendResult<Option<Self>> {
        Ok(match (model, ast) {
            (RuntimeModel::Z3(model), RuntimeBool::Z3(ast)) => {
                model.eval(ast, true).map(RuntimeBool::Z3)
            }
            (RuntimeModel::Cvc5(model), RuntimeBool::Cvc5(ast)) => model
                .eval_term(ast)?
                .map(|value| RuntimeBool::Cvc5(Ok(value))),
            _ => None,
        })
    }
}

#[allow(unreachable_patterns)]
impl RuntimeModelEval for RuntimeInt {
    fn runtime_eval(
        model: &RuntimeModel,
        ast: &Self,
        _model_completion: bool,
    ) -> BackendResult<Option<Self>> {
        Ok(match (model, ast) {
            (RuntimeModel::Z3(model), RuntimeInt::Z3(ast)) => {
                model.eval(ast, true).map(RuntimeInt::Z3)
            }
            (RuntimeModel::Cvc5(model), RuntimeInt::Cvc5(ast)) => model
                .eval_term(ast)?
                .map(|value| RuntimeInt::Cvc5(Ok(value))),
            _ => None,
        })
    }
}

#[allow(unreachable_patterns)]
impl RuntimeModelEval for RuntimeReal {
    fn runtime_eval(
        model: &RuntimeModel,
        ast: &Self,
        _model_completion: bool,
    ) -> BackendResult<Option<Self>> {
        Ok(match (model, ast) {
            (RuntimeModel::Z3(model), RuntimeReal::Z3(ast)) => {
                model.eval(ast, true).map(RuntimeReal::Z3)
            }
            (RuntimeModel::Cvc5(model), RuntimeReal::Cvc5(ast)) => model
                .eval_term(ast)?
                .map(|value| RuntimeReal::Cvc5(Ok(value))),
            _ => None,
        })
    }
}

#[allow(unreachable_patterns)]
impl RuntimeModelEval for RuntimeDynamic {
    fn runtime_eval(
        model: &RuntimeModel,
        ast: &Self,
        _model_completion: bool,
    ) -> BackendResult<Option<Self>> {
        Ok(match (model, ast) {
            (RuntimeModel::Z3(model), RuntimeDynamic::Z3(ast)) => {
                model.eval(ast, true).map(RuntimeDynamic::Z3)
            }
            (RuntimeModel::Cvc5(model), RuntimeDynamic::Cvc5(ast)) => model
                .eval_term(ast)?
                .map(|value| RuntimeDynamic::Cvc5(Ok(value))),
            _ => None,
        })
    }
}

#[allow(unreachable_patterns)]
impl RuntimeModelEval for RuntimeArray {
    fn runtime_eval(
        model: &RuntimeModel,
        ast: &Self,
        _model_completion: bool,
    ) -> BackendResult<Option<Self>> {
        Ok(match (model, ast) {
            (RuntimeModel::Z3(model), RuntimeArray::Z3(ast)) => {
                model.eval(ast, true).map(RuntimeArray::Z3)
            }
            (RuntimeModel::Cvc5(model), RuntimeArray::Cvc5(ast)) => model
                .eval_term(ast)?
                .map(|value| RuntimeArray::Cvc5(Ok(value))),
            _ => None,
        })
    }
}

impl fmt::Display for RuntimeBool {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            RuntimeBool::Z3(v) => write!(f, "{v}"),
            RuntimeBool::Cvc5(v) => display_cvc5(v, f),
        }
    }
}

impl fmt::Display for RuntimeInt {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            RuntimeInt::Z3(v) => write!(f, "{v}"),
            RuntimeInt::Cvc5(v) => display_cvc5(v, f),
        }
    }
}

impl fmt::Display for RuntimeReal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            RuntimeReal::Z3(v) => write!(f, "{v}"),
            RuntimeReal::Cvc5(v) => display_cvc5(v, f),
        }
    }
}

impl RuntimeModelEval for RuntimeFloat {
    fn runtime_eval(
        model: &RuntimeModel,
        ast: &Self,
        _model_completion: bool,
    ) -> BackendResult<Option<Self>> {
        Ok(match (model, ast) {
            (RuntimeModel::Z3(model), RuntimeFloat::Z3(ast)) => {
                model.eval(ast, true).map(RuntimeFloat::Z3)
            }
            // cvc5 never holds a float value.
            _ => None,
        })
    }
}

impl fmt::Display for RuntimeFloat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            RuntimeFloat::Z3(v) => write!(f, "{v}"),
            RuntimeFloat::Cvc5(v) => display_cvc5(v, f),
        }
    }
}

impl fmt::Display for RuntimeDynamic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            RuntimeDynamic::Z3(v) => write!(f, "{v}"),
            RuntimeDynamic::Cvc5(v) => display_cvc5(v, f),
        }
    }
}

impl fmt::Display for RuntimeArray {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            RuntimeArray::Z3(v) => write!(f, "{v}"),
            RuntimeArray::Cvc5(v) => display_cvc5(v, f),
        }
    }
}

fn panic_mixed_solver_terms(expected: SolverFamily) -> ! {
    panic!(
        "mixed solver terms encountered while using {:?} backend",
        expected
    )
}

/// IEEE-754 floating point is only available on the Z3 backend (cvc5 lacks FP
/// arithmetic kinds). Float-bearing obligations must be routed to Z3, so this
/// is unreachable in correct operation.
fn panic_float_on_cvc5() -> ! {
    panic!(
        "IEEE-754 floating-point obligations must be solved with the Z3 backend; \
         the cvc5 backend has no floating-point arithmetic"
    )
}

#[allow(unreachable_patterns)]
impl SolverBackend for RuntimeBackend {
    fn family() -> SolverFamily {
        active_solver_family()
    }

    fn capabilities() -> SolverCapabilities {
        match active_solver_family() {
            SolverFamily::Z3 => Z3Backend::capabilities(),
            SolverFamily::Cvc5 => Cvc5Backend::capabilities(),
        }
    }

    type Context = RuntimeContext;
    type Bool = RuntimeBool;
    type Int = RuntimeInt;
    type Real = RuntimeReal;
    type Float = RuntimeFloat;
    type Dynamic = RuntimeDynamic;
    type Array = RuntimeArray;
    type Sort = RuntimeSort;
    type FuncDecl = RuntimeFuncDecl;
    type Model = RuntimeModel;
    type DatatypeSort = RuntimeDatatypeSort;
    type DatatypeAccessor = RuntimeDatatypeAccessor;
    type DatatypeBuilder = RuntimeDatatypeBuilder;
    type Params = RuntimeParams;

    fn context_new() -> Self::Context {
        match active_solver_family() {
            SolverFamily::Z3 => {
                Z3Backend::context_new();
                RuntimeContext::Z3(())
            }
            SolverFamily::Cvc5 => RuntimeContext::Cvc5(Cvc5Backend::context_new()),
        }
    }

    fn solver_new(ctx: &Self::Context) -> BackendResult<Self> {
        match ctx {
            RuntimeContext::Z3(ctx) => Z3Backend::solver_new(ctx).map(RuntimeBackend::Z3),
            RuntimeContext::Cvc5(ctx) => Cvc5Backend::solver_new(ctx).map(RuntimeBackend::Cvc5),
        }
    }

    fn solver_assert(&self, c: &Self::Bool) -> BackendResult<()> {
        match (self, c) {
            (RuntimeBackend::Z3(solver), RuntimeBool::Z3(c)) => solver.solver_assert(c),
            (RuntimeBackend::Cvc5(solver), RuntimeBool::Cvc5(c)) => solver.solver_assert(c),
            (RuntimeBackend::Z3(_), _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeBackend::Cvc5(_), _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn solver_check(&self) -> BackendResult<SatResult> {
        match self {
            RuntimeBackend::Z3(solver) => solver.solver_check(),
            RuntimeBackend::Cvc5(solver) => solver.solver_check(),
        }
    }

    fn solver_check_with_limits(&self, limits: SolverLimits) -> BackendResult<SatResult> {
        match self {
            RuntimeBackend::Z3(solver) => solver.solver_check_with_limits(limits),
            RuntimeBackend::Cvc5(solver) => solver.solver_check_with_limits(limits),
        }
    }

    fn solver_push(&self) -> BackendResult<()> {
        match self {
            RuntimeBackend::Z3(solver) => solver.solver_push(),
            RuntimeBackend::Cvc5(solver) => solver.solver_push(),
        }
    }

    fn solver_pop(&self) -> BackendResult<()> {
        match self {
            RuntimeBackend::Z3(solver) => solver.solver_pop(),
            RuntimeBackend::Cvc5(solver) => solver.solver_pop(),
        }
    }

    fn solver_set_timeout(&self, ms: u64) -> BackendResult<()> {
        match self {
            RuntimeBackend::Z3(solver) => solver.solver_set_timeout(ms),
            RuntimeBackend::Cvc5(solver) => solver.solver_set_timeout(ms),
        }
    }

    fn solver_get_model(&self) -> BackendResult<Option<Self::Model>> {
        match self {
            RuntimeBackend::Z3(solver) => solver
                .solver_get_model()
                .map(|model| model.map(RuntimeModel::Z3)),
            RuntimeBackend::Cvc5(solver) => solver
                .solver_get_model()
                .map(|model| model.map(RuntimeModel::Cvc5)),
        }
    }

    fn bool_const(ctx: &Self::Context, val: bool) -> Self::Bool {
        match ctx {
            RuntimeContext::Z3(ctx) => RuntimeBool::Z3(Z3Backend::bool_const(ctx, val)),
            RuntimeContext::Cvc5(ctx) => RuntimeBool::Cvc5(Cvc5Backend::bool_const(ctx, val)),
        }
    }

    fn bool_var(ctx: &Self::Context, name: &str) -> Self::Bool {
        match ctx {
            RuntimeContext::Z3(ctx) => RuntimeBool::Z3(Z3Backend::bool_var(ctx, name)),
            RuntimeContext::Cvc5(ctx) => RuntimeBool::Cvc5(Cvc5Backend::bool_var(ctx, name)),
        }
    }

    fn bool_and(ctx: &Self::Context, args: &[&Self::Bool]) -> Self::Bool {
        match ctx {
            RuntimeContext::Z3(ctx) => RuntimeBool::Z3(Z3Backend::bool_and(
                ctx,
                &args
                    .iter()
                    .map(|arg| match arg {
                        RuntimeBool::Z3(arg) => arg,
                        _ => panic_mixed_solver_terms(SolverFamily::Z3),
                    })
                    .collect::<Vec<_>>(),
            )),
            RuntimeContext::Cvc5(ctx) => RuntimeBool::Cvc5(Cvc5Backend::bool_and(
                ctx,
                &args
                    .iter()
                    .map(|arg| match arg {
                        RuntimeBool::Cvc5(arg) => arg,
                        _ => panic_mixed_solver_terms(SolverFamily::Cvc5),
                    })
                    .collect::<Vec<_>>(),
            )),
        }
    }

    fn bool_or(ctx: &Self::Context, args: &[&Self::Bool]) -> Self::Bool {
        match ctx {
            RuntimeContext::Z3(ctx) => RuntimeBool::Z3(Z3Backend::bool_or(
                ctx,
                &args
                    .iter()
                    .map(|arg| match arg {
                        RuntimeBool::Z3(arg) => arg,
                        _ => panic_mixed_solver_terms(SolverFamily::Z3),
                    })
                    .collect::<Vec<_>>(),
            )),
            RuntimeContext::Cvc5(ctx) => RuntimeBool::Cvc5(Cvc5Backend::bool_or(
                ctx,
                &args
                    .iter()
                    .map(|arg| match arg {
                        RuntimeBool::Cvc5(arg) => arg,
                        _ => panic_mixed_solver_terms(SolverFamily::Cvc5),
                    })
                    .collect::<Vec<_>>(),
            )),
        }
    }

    fn bool_not(ctx: &Self::Context, b: &Self::Bool) -> Self::Bool {
        match (ctx, b) {
            (RuntimeContext::Z3(ctx), RuntimeBool::Z3(b)) => {
                RuntimeBool::Z3(Z3Backend::bool_not(ctx, b))
            }
            (RuntimeContext::Cvc5(ctx), RuntimeBool::Cvc5(b)) => {
                RuntimeBool::Cvc5(Cvc5Backend::bool_not(ctx, b))
            }
            (RuntimeContext::Z3(_), _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn bool_implies(ctx: &Self::Context, a: &Self::Bool, b: &Self::Bool) -> Self::Bool {
        match (ctx, a, b) {
            (RuntimeContext::Z3(ctx), RuntimeBool::Z3(a), RuntimeBool::Z3(b)) => {
                RuntimeBool::Z3(Z3Backend::bool_implies(ctx, a, b))
            }
            (RuntimeContext::Cvc5(ctx), RuntimeBool::Cvc5(a), RuntimeBool::Cvc5(b)) => {
                RuntimeBool::Cvc5(Cvc5Backend::bool_implies(ctx, a, b))
            }
            (RuntimeContext::Z3(_), _, _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _, _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn bool_xor(ctx: &Self::Context, a: &Self::Bool, b: &Self::Bool) -> Self::Bool {
        match (ctx, a, b) {
            (RuntimeContext::Z3(ctx), RuntimeBool::Z3(a), RuntimeBool::Z3(b)) => {
                RuntimeBool::Z3(Z3Backend::bool_xor(ctx, a, b))
            }
            (RuntimeContext::Cvc5(ctx), RuntimeBool::Cvc5(a), RuntimeBool::Cvc5(b)) => {
                RuntimeBool::Cvc5(Cvc5Backend::bool_xor(ctx, a, b))
            }
            (RuntimeContext::Z3(_), _, _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _, _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn bool_eq(ctx: &Self::Context, a: &Self::Bool, b: &Self::Bool) -> Self::Bool {
        match (ctx, a, b) {
            (RuntimeContext::Z3(ctx), RuntimeBool::Z3(a), RuntimeBool::Z3(b)) => {
                RuntimeBool::Z3(Z3Backend::bool_eq(ctx, a, b))
            }
            (RuntimeContext::Cvc5(ctx), RuntimeBool::Cvc5(a), RuntimeBool::Cvc5(b)) => {
                RuntimeBool::Cvc5(Cvc5Backend::bool_eq(ctx, a, b))
            }
            (RuntimeContext::Z3(_), _, _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _, _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn bool_ite(
        ctx: &Self::Context,
        cond: &Self::Bool,
        t: &Self::Bool,
        e: &Self::Bool,
    ) -> Self::Bool {
        match (ctx, cond, t, e) {
            (
                RuntimeContext::Z3(ctx),
                RuntimeBool::Z3(cond),
                RuntimeBool::Z3(t),
                RuntimeBool::Z3(e),
            ) => RuntimeBool::Z3(Z3Backend::bool_ite(ctx, cond, t, e)),
            (
                RuntimeContext::Cvc5(ctx),
                RuntimeBool::Cvc5(cond),
                RuntimeBool::Cvc5(t),
                RuntimeBool::Cvc5(e),
            ) => RuntimeBool::Cvc5(Cvc5Backend::bool_ite(ctx, cond, t, e)),
            (RuntimeContext::Z3(_), _, _, _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _, _, _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn int_lit(ctx: &Self::Context, n: i64) -> Self::Int {
        match ctx {
            RuntimeContext::Z3(ctx) => RuntimeInt::Z3(Z3Backend::int_lit(ctx, n)),
            RuntimeContext::Cvc5(ctx) => RuntimeInt::Cvc5(Cvc5Backend::int_lit(ctx, n)),
        }
    }

    fn exact_int_val(ctx: &Self::Context, value: &abide_core::integer::LargeInt) -> Self::Int {
        match ctx {
            RuntimeContext::Z3(ctx) => RuntimeInt::Z3(Z3Backend::exact_int_val(ctx, value)),
            RuntimeContext::Cvc5(ctx) => RuntimeInt::Cvc5(Cvc5Backend::exact_int_val(ctx, value)),
        }
    }

    fn int_var(ctx: &Self::Context, name: &str) -> Self::Int {
        match ctx {
            RuntimeContext::Z3(ctx) => RuntimeInt::Z3(Z3Backend::int_var(ctx, name)),
            RuntimeContext::Cvc5(ctx) => RuntimeInt::Cvc5(Cvc5Backend::int_var(ctx, name)),
        }
    }

    fn int_add(ctx: &Self::Context, args: &[&Self::Int]) -> Self::Int {
        match ctx {
            RuntimeContext::Z3(ctx) => RuntimeInt::Z3(Z3Backend::int_add(
                ctx,
                &args
                    .iter()
                    .map(|arg| match arg {
                        RuntimeInt::Z3(arg) => arg,
                        _ => panic_mixed_solver_terms(SolverFamily::Z3),
                    })
                    .collect::<Vec<_>>(),
            )),
            RuntimeContext::Cvc5(ctx) => RuntimeInt::Cvc5(Cvc5Backend::int_add(
                ctx,
                &args
                    .iter()
                    .map(|arg| match arg {
                        RuntimeInt::Cvc5(arg) => arg,
                        _ => panic_mixed_solver_terms(SolverFamily::Cvc5),
                    })
                    .collect::<Vec<_>>(),
            )),
        }
    }

    fn int_sub(ctx: &Self::Context, args: &[&Self::Int]) -> Self::Int {
        match ctx {
            RuntimeContext::Z3(ctx) => RuntimeInt::Z3(Z3Backend::int_sub(
                ctx,
                &args
                    .iter()
                    .map(|arg| match arg {
                        RuntimeInt::Z3(arg) => arg,
                        _ => panic_mixed_solver_terms(SolverFamily::Z3),
                    })
                    .collect::<Vec<_>>(),
            )),
            RuntimeContext::Cvc5(ctx) => RuntimeInt::Cvc5(Cvc5Backend::int_sub(
                ctx,
                &args
                    .iter()
                    .map(|arg| match arg {
                        RuntimeInt::Cvc5(arg) => arg,
                        _ => panic_mixed_solver_terms(SolverFamily::Cvc5),
                    })
                    .collect::<Vec<_>>(),
            )),
        }
    }

    fn int_mul(ctx: &Self::Context, args: &[&Self::Int]) -> Self::Int {
        match ctx {
            RuntimeContext::Z3(ctx) => RuntimeInt::Z3(Z3Backend::int_mul(
                ctx,
                &args
                    .iter()
                    .map(|arg| match arg {
                        RuntimeInt::Z3(arg) => arg,
                        _ => panic_mixed_solver_terms(SolverFamily::Z3),
                    })
                    .collect::<Vec<_>>(),
            )),
            RuntimeContext::Cvc5(ctx) => RuntimeInt::Cvc5(Cvc5Backend::int_mul(
                ctx,
                &args
                    .iter()
                    .map(|arg| match arg {
                        RuntimeInt::Cvc5(arg) => arg,
                        _ => panic_mixed_solver_terms(SolverFamily::Cvc5),
                    })
                    .collect::<Vec<_>>(),
            )),
        }
    }

    fn int_div(ctx: &Self::Context, a: &Self::Int, b: &Self::Int) -> Self::Int {
        match (ctx, a, b) {
            (RuntimeContext::Z3(ctx), RuntimeInt::Z3(a), RuntimeInt::Z3(b)) => {
                RuntimeInt::Z3(Z3Backend::int_div(ctx, a, b))
            }
            (RuntimeContext::Cvc5(ctx), RuntimeInt::Cvc5(a), RuntimeInt::Cvc5(b)) => {
                RuntimeInt::Cvc5(Cvc5Backend::int_div(ctx, a, b))
            }
            (RuntimeContext::Z3(_), _, _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _, _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn int_modulo(ctx: &Self::Context, a: &Self::Int, b: &Self::Int) -> Self::Int {
        match (ctx, a, b) {
            (RuntimeContext::Z3(ctx), RuntimeInt::Z3(a), RuntimeInt::Z3(b)) => {
                RuntimeInt::Z3(Z3Backend::int_modulo(ctx, a, b))
            }
            (RuntimeContext::Cvc5(ctx), RuntimeInt::Cvc5(a), RuntimeInt::Cvc5(b)) => {
                RuntimeInt::Cvc5(Cvc5Backend::int_modulo(ctx, a, b))
            }
            (RuntimeContext::Z3(_), _, _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _, _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn int_neg(ctx: &Self::Context, a: &Self::Int) -> Self::Int {
        match (ctx, a) {
            (RuntimeContext::Z3(ctx), RuntimeInt::Z3(a)) => {
                RuntimeInt::Z3(Z3Backend::int_neg(ctx, a))
            }
            (RuntimeContext::Cvc5(ctx), RuntimeInt::Cvc5(a)) => {
                RuntimeInt::Cvc5(Cvc5Backend::int_neg(ctx, a))
            }
            (RuntimeContext::Z3(_), _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn int_eq(ctx: &Self::Context, a: &Self::Int, b: &Self::Int) -> Self::Bool {
        match (ctx, a, b) {
            (RuntimeContext::Z3(ctx), RuntimeInt::Z3(a), RuntimeInt::Z3(b)) => {
                RuntimeBool::Z3(Z3Backend::int_eq(ctx, a, b))
            }
            (RuntimeContext::Cvc5(ctx), RuntimeInt::Cvc5(a), RuntimeInt::Cvc5(b)) => {
                RuntimeBool::Cvc5(Cvc5Backend::int_eq(ctx, a, b))
            }
            (RuntimeContext::Z3(_), _, _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _, _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn int_lt(ctx: &Self::Context, a: &Self::Int, b: &Self::Int) -> Self::Bool {
        match (ctx, a, b) {
            (RuntimeContext::Z3(ctx), RuntimeInt::Z3(a), RuntimeInt::Z3(b)) => {
                RuntimeBool::Z3(Z3Backend::int_lt(ctx, a, b))
            }
            (RuntimeContext::Cvc5(ctx), RuntimeInt::Cvc5(a), RuntimeInt::Cvc5(b)) => {
                RuntimeBool::Cvc5(Cvc5Backend::int_lt(ctx, a, b))
            }
            (RuntimeContext::Z3(_), _, _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _, _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn int_le(ctx: &Self::Context, a: &Self::Int, b: &Self::Int) -> Self::Bool {
        match (ctx, a, b) {
            (RuntimeContext::Z3(ctx), RuntimeInt::Z3(a), RuntimeInt::Z3(b)) => {
                RuntimeBool::Z3(Z3Backend::int_le(ctx, a, b))
            }
            (RuntimeContext::Cvc5(ctx), RuntimeInt::Cvc5(a), RuntimeInt::Cvc5(b)) => {
                RuntimeBool::Cvc5(Cvc5Backend::int_le(ctx, a, b))
            }
            (RuntimeContext::Z3(_), _, _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _, _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn int_gt(ctx: &Self::Context, a: &Self::Int, b: &Self::Int) -> Self::Bool {
        match (ctx, a, b) {
            (RuntimeContext::Z3(ctx), RuntimeInt::Z3(a), RuntimeInt::Z3(b)) => {
                RuntimeBool::Z3(Z3Backend::int_gt(ctx, a, b))
            }
            (RuntimeContext::Cvc5(ctx), RuntimeInt::Cvc5(a), RuntimeInt::Cvc5(b)) => {
                RuntimeBool::Cvc5(Cvc5Backend::int_gt(ctx, a, b))
            }
            (RuntimeContext::Z3(_), _, _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _, _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn int_ge(ctx: &Self::Context, a: &Self::Int, b: &Self::Int) -> Self::Bool {
        match (ctx, a, b) {
            (RuntimeContext::Z3(ctx), RuntimeInt::Z3(a), RuntimeInt::Z3(b)) => {
                RuntimeBool::Z3(Z3Backend::int_ge(ctx, a, b))
            }
            (RuntimeContext::Cvc5(ctx), RuntimeInt::Cvc5(a), RuntimeInt::Cvc5(b)) => {
                RuntimeBool::Cvc5(Cvc5Backend::int_ge(ctx, a, b))
            }
            (RuntimeContext::Z3(_), _, _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _, _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn int_ite(ctx: &Self::Context, cond: &Self::Bool, t: &Self::Int, e: &Self::Int) -> Self::Int {
        match (ctx, cond, t, e) {
            (
                RuntimeContext::Z3(ctx),
                RuntimeBool::Z3(cond),
                RuntimeInt::Z3(t),
                RuntimeInt::Z3(e),
            ) => RuntimeInt::Z3(Z3Backend::int_ite(ctx, cond, t, e)),
            (
                RuntimeContext::Cvc5(ctx),
                RuntimeBool::Cvc5(cond),
                RuntimeInt::Cvc5(t),
                RuntimeInt::Cvc5(e),
            ) => RuntimeInt::Cvc5(Cvc5Backend::int_ite(ctx, cond, t, e)),
            (RuntimeContext::Z3(_), _, _, _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _, _, _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn int_to_real(ctx: &Self::Context, a: &Self::Int) -> Self::Real {
        match (ctx, a) {
            (RuntimeContext::Z3(ctx), RuntimeInt::Z3(a)) => {
                RuntimeReal::Z3(Z3Backend::int_to_real(ctx, a))
            }
            (RuntimeContext::Cvc5(ctx), RuntimeInt::Cvc5(a)) => {
                RuntimeReal::Cvc5(Cvc5Backend::int_to_real(ctx, a))
            }
            (RuntimeContext::Z3(_), _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn real_to_int(ctx: &Self::Context, a: &Self::Real) -> Self::Int {
        match (ctx, a) {
            (RuntimeContext::Z3(ctx), RuntimeReal::Z3(a)) => {
                RuntimeInt::Z3(Z3Backend::real_to_int(ctx, a))
            }
            (RuntimeContext::Cvc5(ctx), RuntimeReal::Cvc5(a)) => {
                RuntimeInt::Cvc5(Cvc5Backend::real_to_int(ctx, a))
            }
            (RuntimeContext::Z3(_), _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn real_val(ctx: &Self::Context, num: i64, den: i64) -> Self::Real {
        match ctx {
            RuntimeContext::Z3(ctx) => RuntimeReal::Z3(Z3Backend::real_val(ctx, num, den)),
            RuntimeContext::Cvc5(ctx) => RuntimeReal::Cvc5(Cvc5Backend::real_val(ctx, num, den)),
        }
    }

    fn exact_real_val(ctx: &Self::Context, value: abide_core::real::Real) -> Self::Real {
        match ctx {
            RuntimeContext::Z3(ctx) => RuntimeReal::Z3(Z3Backend::exact_real_val(ctx, value)),
            RuntimeContext::Cvc5(ctx) => RuntimeReal::Cvc5(Cvc5Backend::exact_real_val(ctx, value)),
        }
    }

    fn real_var(ctx: &Self::Context, name: &str) -> Self::Real {
        match ctx {
            RuntimeContext::Z3(ctx) => RuntimeReal::Z3(Z3Backend::real_var(ctx, name)),
            RuntimeContext::Cvc5(ctx) => RuntimeReal::Cvc5(Cvc5Backend::real_var(ctx, name)),
        }
    }

    fn real_add(ctx: &Self::Context, args: &[&Self::Real]) -> Self::Real {
        match ctx {
            RuntimeContext::Z3(ctx) => RuntimeReal::Z3(Z3Backend::real_add(
                ctx,
                &args
                    .iter()
                    .map(|arg| match arg {
                        RuntimeReal::Z3(arg) => arg,
                        _ => panic_mixed_solver_terms(SolverFamily::Z3),
                    })
                    .collect::<Vec<_>>(),
            )),
            RuntimeContext::Cvc5(ctx) => RuntimeReal::Cvc5(Cvc5Backend::real_add(
                ctx,
                &args
                    .iter()
                    .map(|arg| match arg {
                        RuntimeReal::Cvc5(arg) => arg,
                        _ => panic_mixed_solver_terms(SolverFamily::Cvc5),
                    })
                    .collect::<Vec<_>>(),
            )),
        }
    }

    fn real_sub(ctx: &Self::Context, args: &[&Self::Real]) -> Self::Real {
        match ctx {
            RuntimeContext::Z3(ctx) => RuntimeReal::Z3(Z3Backend::real_sub(
                ctx,
                &args
                    .iter()
                    .map(|arg| match arg {
                        RuntimeReal::Z3(arg) => arg,
                        _ => panic_mixed_solver_terms(SolverFamily::Z3),
                    })
                    .collect::<Vec<_>>(),
            )),
            RuntimeContext::Cvc5(ctx) => RuntimeReal::Cvc5(Cvc5Backend::real_sub(
                ctx,
                &args
                    .iter()
                    .map(|arg| match arg {
                        RuntimeReal::Cvc5(arg) => arg,
                        _ => panic_mixed_solver_terms(SolverFamily::Cvc5),
                    })
                    .collect::<Vec<_>>(),
            )),
        }
    }

    fn real_mul(ctx: &Self::Context, args: &[&Self::Real]) -> Self::Real {
        match ctx {
            RuntimeContext::Z3(ctx) => RuntimeReal::Z3(Z3Backend::real_mul(
                ctx,
                &args
                    .iter()
                    .map(|arg| match arg {
                        RuntimeReal::Z3(arg) => arg,
                        _ => panic_mixed_solver_terms(SolverFamily::Z3),
                    })
                    .collect::<Vec<_>>(),
            )),
            RuntimeContext::Cvc5(ctx) => RuntimeReal::Cvc5(Cvc5Backend::real_mul(
                ctx,
                &args
                    .iter()
                    .map(|arg| match arg {
                        RuntimeReal::Cvc5(arg) => arg,
                        _ => panic_mixed_solver_terms(SolverFamily::Cvc5),
                    })
                    .collect::<Vec<_>>(),
            )),
        }
    }

    fn real_div(ctx: &Self::Context, a: &Self::Real, b: &Self::Real) -> Self::Real {
        match (ctx, a, b) {
            (RuntimeContext::Z3(ctx), RuntimeReal::Z3(a), RuntimeReal::Z3(b)) => {
                RuntimeReal::Z3(Z3Backend::real_div(ctx, a, b))
            }
            (RuntimeContext::Cvc5(ctx), RuntimeReal::Cvc5(a), RuntimeReal::Cvc5(b)) => {
                RuntimeReal::Cvc5(Cvc5Backend::real_div(ctx, a, b))
            }
            (RuntimeContext::Z3(_), _, _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _, _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn real_eq(ctx: &Self::Context, a: &Self::Real, b: &Self::Real) -> Self::Bool {
        match (ctx, a, b) {
            (RuntimeContext::Z3(ctx), RuntimeReal::Z3(a), RuntimeReal::Z3(b)) => {
                RuntimeBool::Z3(Z3Backend::real_eq(ctx, a, b))
            }
            (RuntimeContext::Cvc5(ctx), RuntimeReal::Cvc5(a), RuntimeReal::Cvc5(b)) => {
                RuntimeBool::Cvc5(Cvc5Backend::real_eq(ctx, a, b))
            }
            (RuntimeContext::Z3(_), _, _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _, _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn real_lt(ctx: &Self::Context, a: &Self::Real, b: &Self::Real) -> Self::Bool {
        match (ctx, a, b) {
            (RuntimeContext::Z3(ctx), RuntimeReal::Z3(a), RuntimeReal::Z3(b)) => {
                RuntimeBool::Z3(Z3Backend::real_lt(ctx, a, b))
            }
            (RuntimeContext::Cvc5(ctx), RuntimeReal::Cvc5(a), RuntimeReal::Cvc5(b)) => {
                RuntimeBool::Cvc5(Cvc5Backend::real_lt(ctx, a, b))
            }
            (RuntimeContext::Z3(_), _, _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _, _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn real_le(ctx: &Self::Context, a: &Self::Real, b: &Self::Real) -> Self::Bool {
        match (ctx, a, b) {
            (RuntimeContext::Z3(ctx), RuntimeReal::Z3(a), RuntimeReal::Z3(b)) => {
                RuntimeBool::Z3(Z3Backend::real_le(ctx, a, b))
            }
            (RuntimeContext::Cvc5(ctx), RuntimeReal::Cvc5(a), RuntimeReal::Cvc5(b)) => {
                RuntimeBool::Cvc5(Cvc5Backend::real_le(ctx, a, b))
            }
            (RuntimeContext::Z3(_), _, _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _, _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn real_gt(ctx: &Self::Context, a: &Self::Real, b: &Self::Real) -> Self::Bool {
        match (ctx, a, b) {
            (RuntimeContext::Z3(ctx), RuntimeReal::Z3(a), RuntimeReal::Z3(b)) => {
                RuntimeBool::Z3(Z3Backend::real_gt(ctx, a, b))
            }
            (RuntimeContext::Cvc5(ctx), RuntimeReal::Cvc5(a), RuntimeReal::Cvc5(b)) => {
                RuntimeBool::Cvc5(Cvc5Backend::real_gt(ctx, a, b))
            }
            (RuntimeContext::Z3(_), _, _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _, _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn real_ge(ctx: &Self::Context, a: &Self::Real, b: &Self::Real) -> Self::Bool {
        match (ctx, a, b) {
            (RuntimeContext::Z3(ctx), RuntimeReal::Z3(a), RuntimeReal::Z3(b)) => {
                RuntimeBool::Z3(Z3Backend::real_ge(ctx, a, b))
            }
            (RuntimeContext::Cvc5(ctx), RuntimeReal::Cvc5(a), RuntimeReal::Cvc5(b)) => {
                RuntimeBool::Cvc5(Cvc5Backend::real_ge(ctx, a, b))
            }
            (RuntimeContext::Z3(_), _, _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _, _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn real_ite(
        ctx: &Self::Context,
        cond: &Self::Bool,
        t: &Self::Real,
        e: &Self::Real,
    ) -> Self::Real {
        match (ctx, cond, t, e) {
            (
                RuntimeContext::Z3(ctx),
                RuntimeBool::Z3(cond),
                RuntimeReal::Z3(t),
                RuntimeReal::Z3(e),
            ) => RuntimeReal::Z3(Z3Backend::real_ite(ctx, cond, t, e)),
            (
                RuntimeContext::Cvc5(ctx),
                RuntimeBool::Cvc5(cond),
                RuntimeReal::Cvc5(t),
                RuntimeReal::Cvc5(e),
            ) => RuntimeReal::Cvc5(Cvc5Backend::real_ite(ctx, cond, t, e)),
            (RuntimeContext::Z3(_), _, _, _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _, _, _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    // ── IEEE-754 binary64 floating point — Z3 only (DDR-059) ────────
    fn float_lit(ctx: &Self::Context, value: f64) -> Self::Float {
        match ctx {
            RuntimeContext::Z3(ctx) => RuntimeFloat::Z3(Z3Backend::float_lit(ctx, value)),
            RuntimeContext::Cvc5(_) => panic_float_on_cvc5(),
        }
    }

    fn float_var(ctx: &Self::Context, name: &str) -> Self::Float {
        match ctx {
            RuntimeContext::Z3(ctx) => RuntimeFloat::Z3(Z3Backend::float_var(ctx, name)),
            RuntimeContext::Cvc5(_) => panic_float_on_cvc5(),
        }
    }

    fn float_add(ctx: &Self::Context, a: &Self::Float, b: &Self::Float) -> Self::Float {
        match (ctx, a, b) {
            (RuntimeContext::Z3(ctx), RuntimeFloat::Z3(a), RuntimeFloat::Z3(b)) => {
                RuntimeFloat::Z3(Z3Backend::float_add(ctx, a, b))
            }
            _ => panic_float_on_cvc5(),
        }
    }

    fn float_sub(ctx: &Self::Context, a: &Self::Float, b: &Self::Float) -> Self::Float {
        match (ctx, a, b) {
            (RuntimeContext::Z3(ctx), RuntimeFloat::Z3(a), RuntimeFloat::Z3(b)) => {
                RuntimeFloat::Z3(Z3Backend::float_sub(ctx, a, b))
            }
            _ => panic_float_on_cvc5(),
        }
    }

    fn float_mul(ctx: &Self::Context, a: &Self::Float, b: &Self::Float) -> Self::Float {
        match (ctx, a, b) {
            (RuntimeContext::Z3(ctx), RuntimeFloat::Z3(a), RuntimeFloat::Z3(b)) => {
                RuntimeFloat::Z3(Z3Backend::float_mul(ctx, a, b))
            }
            _ => panic_float_on_cvc5(),
        }
    }

    fn float_div(ctx: &Self::Context, a: &Self::Float, b: &Self::Float) -> Self::Float {
        match (ctx, a, b) {
            (RuntimeContext::Z3(ctx), RuntimeFloat::Z3(a), RuntimeFloat::Z3(b)) => {
                RuntimeFloat::Z3(Z3Backend::float_div(ctx, a, b))
            }
            _ => panic_float_on_cvc5(),
        }
    }

    fn float_ieee_rem(ctx: &Self::Context, a: &Self::Float, b: &Self::Float) -> Self::Float {
        match (ctx, a, b) {
            (RuntimeContext::Z3(ctx), RuntimeFloat::Z3(a), RuntimeFloat::Z3(b)) => {
                RuntimeFloat::Z3(Z3Backend::float_ieee_rem(ctx, a, b))
            }
            _ => panic_float_on_cvc5(),
        }
    }

    fn float_abs(ctx: &Self::Context, a: &Self::Float) -> Self::Float {
        match (ctx, a) {
            (RuntimeContext::Z3(ctx), RuntimeFloat::Z3(a)) => {
                RuntimeFloat::Z3(Z3Backend::float_abs(ctx, a))
            }
            _ => panic_float_on_cvc5(),
        }
    }

    fn float_floor(ctx: &Self::Context, a: &Self::Float) -> Self::Float {
        match (ctx, a) {
            (RuntimeContext::Z3(ctx), RuntimeFloat::Z3(a)) => {
                RuntimeFloat::Z3(Z3Backend::float_floor(ctx, a))
            }
            _ => panic_float_on_cvc5(),
        }
    }

    fn float_neg(ctx: &Self::Context, a: &Self::Float) -> Self::Float {
        match (ctx, a) {
            (RuntimeContext::Z3(ctx), RuntimeFloat::Z3(a)) => {
                RuntimeFloat::Z3(Z3Backend::float_neg(ctx, a))
            }
            _ => panic_float_on_cvc5(),
        }
    }

    fn float_eq(ctx: &Self::Context, a: &Self::Float, b: &Self::Float) -> Self::Bool {
        match (ctx, a, b) {
            (RuntimeContext::Z3(ctx), RuntimeFloat::Z3(a), RuntimeFloat::Z3(b)) => {
                RuntimeBool::Z3(Z3Backend::float_eq(ctx, a, b))
            }
            _ => panic_float_on_cvc5(),
        }
    }

    fn float_lt(ctx: &Self::Context, a: &Self::Float, b: &Self::Float) -> Self::Bool {
        match (ctx, a, b) {
            (RuntimeContext::Z3(ctx), RuntimeFloat::Z3(a), RuntimeFloat::Z3(b)) => {
                RuntimeBool::Z3(Z3Backend::float_lt(ctx, a, b))
            }
            _ => panic_float_on_cvc5(),
        }
    }

    fn float_le(ctx: &Self::Context, a: &Self::Float, b: &Self::Float) -> Self::Bool {
        match (ctx, a, b) {
            (RuntimeContext::Z3(ctx), RuntimeFloat::Z3(a), RuntimeFloat::Z3(b)) => {
                RuntimeBool::Z3(Z3Backend::float_le(ctx, a, b))
            }
            _ => panic_float_on_cvc5(),
        }
    }

    fn float_gt(ctx: &Self::Context, a: &Self::Float, b: &Self::Float) -> Self::Bool {
        match (ctx, a, b) {
            (RuntimeContext::Z3(ctx), RuntimeFloat::Z3(a), RuntimeFloat::Z3(b)) => {
                RuntimeBool::Z3(Z3Backend::float_gt(ctx, a, b))
            }
            _ => panic_float_on_cvc5(),
        }
    }

    fn float_ge(ctx: &Self::Context, a: &Self::Float, b: &Self::Float) -> Self::Bool {
        match (ctx, a, b) {
            (RuntimeContext::Z3(ctx), RuntimeFloat::Z3(a), RuntimeFloat::Z3(b)) => {
                RuntimeBool::Z3(Z3Backend::float_ge(ctx, a, b))
            }
            _ => panic_float_on_cvc5(),
        }
    }

    fn float_ite(
        ctx: &Self::Context,
        cond: &Self::Bool,
        t: &Self::Float,
        e: &Self::Float,
    ) -> Self::Float {
        match (ctx, cond, t, e) {
            (
                RuntimeContext::Z3(ctx),
                RuntimeBool::Z3(cond),
                RuntimeFloat::Z3(t),
                RuntimeFloat::Z3(e),
            ) => RuntimeFloat::Z3(Z3Backend::float_ite(ctx, cond, t, e)),
            _ => panic_float_on_cvc5(),
        }
    }

    fn float_sort(ctx: &Self::Context) -> Self::Sort {
        match ctx {
            RuntimeContext::Z3(ctx) => RuntimeSort::Z3(Z3Backend::float_sort(ctx)),
            RuntimeContext::Cvc5(_) => panic_float_on_cvc5(),
        }
    }

    fn int_sort(ctx: &Self::Context) -> Self::Sort {
        match ctx {
            RuntimeContext::Z3(ctx) => RuntimeSort::Z3(Z3Backend::int_sort(ctx)),
            RuntimeContext::Cvc5(ctx) => RuntimeSort::Cvc5(Cvc5Backend::int_sort(ctx)),
        }
    }

    fn bool_sort(ctx: &Self::Context) -> Self::Sort {
        match ctx {
            RuntimeContext::Z3(ctx) => RuntimeSort::Z3(Z3Backend::bool_sort(ctx)),
            RuntimeContext::Cvc5(ctx) => RuntimeSort::Cvc5(Cvc5Backend::bool_sort(ctx)),
        }
    }

    fn real_sort(ctx: &Self::Context) -> Self::Sort {
        match ctx {
            RuntimeContext::Z3(ctx) => RuntimeSort::Z3(Z3Backend::real_sort(ctx)),
            RuntimeContext::Cvc5(ctx) => RuntimeSort::Cvc5(Cvc5Backend::real_sort(ctx)),
        }
    }

    fn array_sort(ctx: &Self::Context, domain: &Self::Sort, range: &Self::Sort) -> Self::Sort {
        match (ctx, domain, range) {
            (RuntimeContext::Z3(ctx), RuntimeSort::Z3(domain), RuntimeSort::Z3(range)) => {
                RuntimeSort::Z3(Z3Backend::array_sort(ctx, domain, range))
            }
            (RuntimeContext::Cvc5(ctx), RuntimeSort::Cvc5(domain), RuntimeSort::Cvc5(range)) => {
                RuntimeSort::Cvc5(Cvc5Backend::array_sort(ctx, domain, range))
            }
            (RuntimeContext::Z3(_), _, _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _, _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn sort_array_domain(ctx: &Self::Context, s: &Self::Sort) -> Option<Self::Sort> {
        match (ctx, s) {
            (RuntimeContext::Z3(ctx), RuntimeSort::Z3(s)) => {
                Z3Backend::sort_array_domain(ctx, s).map(RuntimeSort::Z3)
            }
            (RuntimeContext::Cvc5(ctx), RuntimeSort::Cvc5(s)) => {
                Cvc5Backend::sort_array_domain(ctx, s).map(RuntimeSort::Cvc5)
            }
            (RuntimeContext::Z3(_), _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn sort_array_range(ctx: &Self::Context, s: &Self::Sort) -> Option<Self::Sort> {
        match (ctx, s) {
            (RuntimeContext::Z3(ctx), RuntimeSort::Z3(s)) => {
                Z3Backend::sort_array_range(ctx, s).map(RuntimeSort::Z3)
            }
            (RuntimeContext::Cvc5(ctx), RuntimeSort::Cvc5(s)) => {
                Cvc5Backend::sort_array_range(ctx, s).map(RuntimeSort::Cvc5)
            }
            (RuntimeContext::Z3(_), _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn sort_to_string(ctx: &Self::Context, s: &Self::Sort) -> String {
        match (ctx, s) {
            (RuntimeContext::Z3(ctx), RuntimeSort::Z3(s)) => Z3Backend::sort_to_string(ctx, s),
            (RuntimeContext::Cvc5(ctx), RuntimeSort::Cvc5(s)) => {
                Cvc5Backend::sort_to_string(ctx, s)
            }
            (RuntimeContext::Z3(_), _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn dynamic_fresh(ctx: &Self::Context, prefix: &str, sort: &Self::Sort) -> Self::Dynamic {
        match (ctx, sort) {
            (RuntimeContext::Z3(ctx), RuntimeSort::Z3(sort)) => {
                RuntimeDynamic::Z3(Z3Backend::dynamic_fresh(ctx, prefix, sort))
            }
            (RuntimeContext::Cvc5(ctx), RuntimeSort::Cvc5(sort)) => {
                RuntimeDynamic::Cvc5(Cvc5Backend::dynamic_fresh(ctx, prefix, sort))
            }
            (RuntimeContext::Z3(_), _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn dynamic_const(ctx: &Self::Context, name: &str, sort: &Self::Sort) -> Self::Dynamic {
        match (ctx, sort) {
            (RuntimeContext::Z3(ctx), RuntimeSort::Z3(sort)) => {
                RuntimeDynamic::Z3(Z3Backend::dynamic_const(ctx, name, sort))
            }
            (RuntimeContext::Cvc5(ctx), RuntimeSort::Cvc5(sort)) => {
                RuntimeDynamic::Cvc5(Cvc5Backend::dynamic_const(ctx, name, sort))
            }
            (RuntimeContext::Z3(_), _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn dynamic_bound_var(ctx: &Self::Context, name: &str, sort: &Self::Sort) -> Self::Dynamic {
        match (ctx, sort) {
            (RuntimeContext::Z3(ctx), RuntimeSort::Z3(sort)) => {
                RuntimeDynamic::Z3(Z3Backend::dynamic_bound_var(ctx, name, sort))
            }
            (RuntimeContext::Cvc5(ctx), RuntimeSort::Cvc5(sort)) => {
                RuntimeDynamic::Cvc5(Cvc5Backend::dynamic_bound_var(ctx, name, sort))
            }
            (RuntimeContext::Z3(_), _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn dynamic_from_bool(ctx: &Self::Context, b: &Self::Bool) -> Self::Dynamic {
        match (ctx, b) {
            (RuntimeContext::Z3(ctx), RuntimeBool::Z3(b)) => {
                RuntimeDynamic::Z3(Z3Backend::dynamic_from_bool(ctx, b))
            }
            (RuntimeContext::Cvc5(ctx), RuntimeBool::Cvc5(b)) => {
                RuntimeDynamic::Cvc5(Cvc5Backend::dynamic_from_bool(ctx, b))
            }
            (RuntimeContext::Z3(_), _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn dynamic_from_int(ctx: &Self::Context, i: &Self::Int) -> Self::Dynamic {
        match (ctx, i) {
            (RuntimeContext::Z3(ctx), RuntimeInt::Z3(i)) => {
                RuntimeDynamic::Z3(Z3Backend::dynamic_from_int(ctx, i))
            }
            (RuntimeContext::Cvc5(ctx), RuntimeInt::Cvc5(i)) => {
                RuntimeDynamic::Cvc5(Cvc5Backend::dynamic_from_int(ctx, i))
            }
            (RuntimeContext::Z3(_), _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn dynamic_from_real(ctx: &Self::Context, r: &Self::Real) -> Self::Dynamic {
        match (ctx, r) {
            (RuntimeContext::Z3(ctx), RuntimeReal::Z3(r)) => {
                RuntimeDynamic::Z3(Z3Backend::dynamic_from_real(ctx, r))
            }
            (RuntimeContext::Cvc5(ctx), RuntimeReal::Cvc5(r)) => {
                RuntimeDynamic::Cvc5(Cvc5Backend::dynamic_from_real(ctx, r))
            }
            (RuntimeContext::Z3(_), _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn dynamic_from_float(ctx: &Self::Context, f: &Self::Float) -> Self::Dynamic {
        match (ctx, f) {
            (RuntimeContext::Z3(ctx), RuntimeFloat::Z3(f)) => {
                RuntimeDynamic::Z3(Z3Backend::dynamic_from_float(ctx, f))
            }
            _ => panic_float_on_cvc5(),
        }
    }

    fn dynamic_as_float(ctx: &Self::Context, d: &Self::Dynamic) -> Option<Self::Float> {
        match (ctx, d) {
            (RuntimeContext::Z3(ctx), RuntimeDynamic::Z3(d)) => {
                Z3Backend::dynamic_as_float(ctx, d).map(RuntimeFloat::Z3)
            }
            // cvc5 never carries floats; a dynamic is never a float there.
            _ => None,
        }
    }

    fn float_as_f64(ctx: &Self::Context, f: &Self::Float) -> f64 {
        match (ctx, f) {
            (RuntimeContext::Z3(ctx), RuntimeFloat::Z3(f)) => Z3Backend::float_as_f64(ctx, f),
            _ => panic_float_on_cvc5(),
        }
    }

    fn dynamic_from_array(ctx: &Self::Context, a: &Self::Array) -> Self::Dynamic {
        match (ctx, a) {
            (RuntimeContext::Z3(ctx), RuntimeArray::Z3(a)) => {
                RuntimeDynamic::Z3(Z3Backend::dynamic_from_array(ctx, a))
            }
            (RuntimeContext::Cvc5(ctx), RuntimeArray::Cvc5(a)) => {
                RuntimeDynamic::Cvc5(Cvc5Backend::dynamic_from_array(ctx, a))
            }
            (RuntimeContext::Z3(_), _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn dynamic_as_bool(ctx: &Self::Context, d: &Self::Dynamic) -> Option<Self::Bool> {
        match (ctx, d) {
            (RuntimeContext::Z3(ctx), RuntimeDynamic::Z3(d)) => {
                Z3Backend::dynamic_as_bool(ctx, d).map(RuntimeBool::Z3)
            }
            (RuntimeContext::Cvc5(ctx), RuntimeDynamic::Cvc5(d)) => {
                Cvc5Backend::dynamic_as_bool(ctx, d).map(RuntimeBool::Cvc5)
            }
            (RuntimeContext::Z3(_), _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn dynamic_as_int(ctx: &Self::Context, d: &Self::Dynamic) -> Option<Self::Int> {
        match (ctx, d) {
            (RuntimeContext::Z3(ctx), RuntimeDynamic::Z3(d)) => {
                Z3Backend::dynamic_as_int(ctx, d).map(RuntimeInt::Z3)
            }
            (RuntimeContext::Cvc5(ctx), RuntimeDynamic::Cvc5(d)) => {
                Cvc5Backend::dynamic_as_int(ctx, d).map(RuntimeInt::Cvc5)
            }
            (RuntimeContext::Z3(_), _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn dynamic_as_real(ctx: &Self::Context, d: &Self::Dynamic) -> Option<Self::Real> {
        match (ctx, d) {
            (RuntimeContext::Z3(ctx), RuntimeDynamic::Z3(d)) => {
                Z3Backend::dynamic_as_real(ctx, d).map(RuntimeReal::Z3)
            }
            (RuntimeContext::Cvc5(ctx), RuntimeDynamic::Cvc5(d)) => {
                Cvc5Backend::dynamic_as_real(ctx, d).map(RuntimeReal::Cvc5)
            }
            (RuntimeContext::Z3(_), _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn dynamic_as_array(ctx: &Self::Context, d: &Self::Dynamic) -> Option<Self::Array> {
        match (ctx, d) {
            (RuntimeContext::Z3(ctx), RuntimeDynamic::Z3(d)) => {
                Z3Backend::dynamic_as_array(ctx, d).map(RuntimeArray::Z3)
            }
            (RuntimeContext::Cvc5(ctx), RuntimeDynamic::Cvc5(d)) => {
                Cvc5Backend::dynamic_as_array(ctx, d).map(RuntimeArray::Cvc5)
            }
            (RuntimeContext::Z3(_), _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn dynamic_eq(ctx: &Self::Context, a: &Self::Dynamic, b: &Self::Dynamic) -> Self::Bool {
        match (ctx, a, b) {
            (RuntimeContext::Z3(ctx), RuntimeDynamic::Z3(a), RuntimeDynamic::Z3(b)) => {
                RuntimeBool::Z3(Z3Backend::dynamic_eq(ctx, a, b))
            }
            (RuntimeContext::Cvc5(ctx), RuntimeDynamic::Cvc5(a), RuntimeDynamic::Cvc5(b)) => {
                RuntimeBool::Cvc5(Cvc5Backend::dynamic_eq(ctx, a, b))
            }
            (RuntimeContext::Z3(_), _, _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _, _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn dynamic_ite(
        ctx: &Self::Context,
        cond: &Self::Bool,
        t: &Self::Dynamic,
        e: &Self::Dynamic,
    ) -> Self::Dynamic {
        match (ctx, cond, t, e) {
            (
                RuntimeContext::Z3(ctx),
                RuntimeBool::Z3(cond),
                RuntimeDynamic::Z3(t),
                RuntimeDynamic::Z3(e),
            ) => RuntimeDynamic::Z3(Z3Backend::dynamic_ite(ctx, cond, t, e)),
            (
                RuntimeContext::Cvc5(ctx),
                RuntimeBool::Cvc5(cond),
                RuntimeDynamic::Cvc5(t),
                RuntimeDynamic::Cvc5(e),
            ) => RuntimeDynamic::Cvc5(Cvc5Backend::dynamic_ite(ctx, cond, t, e)),
            (RuntimeContext::Z3(_), _, _, _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _, _, _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn dynamic_get_sort(ctx: &Self::Context, d: &Self::Dynamic) -> Self::Sort {
        match (ctx, d) {
            (RuntimeContext::Z3(ctx), RuntimeDynamic::Z3(d)) => {
                RuntimeSort::Z3(Z3Backend::dynamic_get_sort(ctx, d))
            }
            (RuntimeContext::Cvc5(ctx), RuntimeDynamic::Cvc5(d)) => {
                RuntimeSort::Cvc5(Cvc5Backend::dynamic_get_sort(ctx, d))
            }
            (RuntimeContext::Z3(_), _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    // Native sequences keep equality, length and indexing consistent in all contexts.
    fn seq_sort(ctx: &Self::Context, element: &Self::Sort) -> Self::Sort {
        match (ctx, element) {
            (RuntimeContext::Z3(ctx), RuntimeSort::Z3(element)) => {
                RuntimeSort::Z3(Z3Backend::seq_sort(ctx, element))
            }
            (RuntimeContext::Cvc5(ctx), RuntimeSort::Cvc5(element)) => {
                RuntimeSort::Cvc5(Cvc5Backend::seq_sort(ctx, element))
            }
            (RuntimeContext::Z3(_), _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }
    fn seq_empty(ctx: &Self::Context, element: &Self::Sort) -> Self::Dynamic {
        match (ctx, element) {
            (RuntimeContext::Z3(ctx), RuntimeSort::Z3(element)) => {
                RuntimeDynamic::Z3(Z3Backend::seq_empty(ctx, element))
            }
            (RuntimeContext::Cvc5(ctx), RuntimeSort::Cvc5(element)) => {
                RuntimeDynamic::Cvc5(Cvc5Backend::seq_empty(ctx, element))
            }
            (RuntimeContext::Z3(_), _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }
    fn seq_unit(ctx: &Self::Context, element: &Self::Dynamic) -> Self::Dynamic {
        match (ctx, element) {
            (RuntimeContext::Z3(ctx), RuntimeDynamic::Z3(element)) => {
                RuntimeDynamic::Z3(Z3Backend::seq_unit(ctx, element))
            }
            (RuntimeContext::Cvc5(ctx), RuntimeDynamic::Cvc5(element)) => {
                RuntimeDynamic::Cvc5(Cvc5Backend::seq_unit(ctx, element))
            }
            (RuntimeContext::Z3(_), _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }
    fn seq_concat(
        ctx: &Self::Context,
        left: &Self::Dynamic,
        right: &Self::Dynamic,
    ) -> Self::Dynamic {
        match (ctx, left, right) {
            (RuntimeContext::Z3(ctx), RuntimeDynamic::Z3(left), RuntimeDynamic::Z3(right)) => {
                RuntimeDynamic::Z3(Z3Backend::seq_concat(ctx, left, right))
            }
            (
                RuntimeContext::Cvc5(ctx),
                RuntimeDynamic::Cvc5(left),
                RuntimeDynamic::Cvc5(right),
            ) => RuntimeDynamic::Cvc5(Cvc5Backend::seq_concat(ctx, left, right)),
            (RuntimeContext::Z3(_), _, _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _, _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }
    fn seq_length(ctx: &Self::Context, seq: &Self::Dynamic) -> Self::Int {
        match (ctx, seq) {
            (RuntimeContext::Z3(ctx), RuntimeDynamic::Z3(seq)) => {
                RuntimeInt::Z3(Z3Backend::seq_length(ctx, seq))
            }
            (RuntimeContext::Cvc5(ctx), RuntimeDynamic::Cvc5(seq)) => {
                RuntimeInt::Cvc5(Cvc5Backend::seq_length(ctx, seq))
            }
            (RuntimeContext::Z3(_), _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }
    fn seq_nth(ctx: &Self::Context, seq: &Self::Dynamic, index: &Self::Int) -> Self::Dynamic {
        match (ctx, seq, index) {
            (RuntimeContext::Z3(ctx), RuntimeDynamic::Z3(seq), RuntimeInt::Z3(index)) => {
                RuntimeDynamic::Z3(Z3Backend::seq_nth(ctx, seq, index))
            }
            (RuntimeContext::Cvc5(ctx), RuntimeDynamic::Cvc5(seq), RuntimeInt::Cvc5(index)) => {
                RuntimeDynamic::Cvc5(Cvc5Backend::seq_nth(ctx, seq, index))
            }
            (RuntimeContext::Z3(_), _, _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _, _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }
    fn seq_extract(
        ctx: &Self::Context,
        seq: &Self::Dynamic,
        offset: &Self::Int,
        length: &Self::Int,
    ) -> Self::Dynamic {
        match (ctx, seq, offset, length) {
            (
                RuntimeContext::Z3(ctx),
                RuntimeDynamic::Z3(seq),
                RuntimeInt::Z3(offset),
                RuntimeInt::Z3(length),
            ) => RuntimeDynamic::Z3(Z3Backend::seq_extract(ctx, seq, offset, length)),
            (
                RuntimeContext::Cvc5(ctx),
                RuntimeDynamic::Cvc5(seq),
                RuntimeInt::Cvc5(offset),
                RuntimeInt::Cvc5(length),
            ) => RuntimeDynamic::Cvc5(Cvc5Backend::seq_extract(ctx, seq, offset, length)),
            (RuntimeContext::Z3(_), _, _, _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _, _, _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }
    fn array_new_const(
        ctx: &Self::Context,
        name: &str,
        domain: &Self::Sort,
        range: &Self::Sort,
    ) -> Self::Array {
        match (ctx, domain, range) {
            (RuntimeContext::Z3(ctx), RuntimeSort::Z3(domain), RuntimeSort::Z3(range)) => {
                RuntimeArray::Z3(Z3Backend::array_new_const(ctx, name, domain, range))
            }
            (RuntimeContext::Cvc5(ctx), RuntimeSort::Cvc5(domain), RuntimeSort::Cvc5(range)) => {
                RuntimeArray::Cvc5(Cvc5Backend::array_new_const(ctx, name, domain, range))
            }
            (RuntimeContext::Z3(_), _, _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _, _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn array_const_array(
        ctx: &Self::Context,
        domain: &Self::Sort,
        default: &Self::Dynamic,
    ) -> Self::Array {
        match (ctx, domain, default) {
            (RuntimeContext::Z3(ctx), RuntimeSort::Z3(domain), RuntimeDynamic::Z3(default)) => {
                RuntimeArray::Z3(Z3Backend::array_const_array(ctx, domain, default))
            }
            (
                RuntimeContext::Cvc5(ctx),
                RuntimeSort::Cvc5(domain),
                RuntimeDynamic::Cvc5(default),
            ) => RuntimeArray::Cvc5(Cvc5Backend::array_const_array(ctx, domain, default)),
            (RuntimeContext::Z3(_), _, _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _, _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn array_select(ctx: &Self::Context, a: &Self::Array, index: &Self::Dynamic) -> Self::Dynamic {
        match (ctx, a, index) {
            (RuntimeContext::Z3(ctx), RuntimeArray::Z3(a), RuntimeDynamic::Z3(index)) => {
                RuntimeDynamic::Z3(Z3Backend::array_select(ctx, a, index))
            }
            (RuntimeContext::Cvc5(ctx), RuntimeArray::Cvc5(a), RuntimeDynamic::Cvc5(index)) => {
                RuntimeDynamic::Cvc5(Cvc5Backend::array_select(ctx, a, index))
            }
            (RuntimeContext::Z3(_), _, _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _, _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn array_store(
        ctx: &Self::Context,
        a: &Self::Array,
        index: &Self::Dynamic,
        value: &Self::Dynamic,
    ) -> Self::Array {
        match (ctx, a, index, value) {
            (
                RuntimeContext::Z3(ctx),
                RuntimeArray::Z3(a),
                RuntimeDynamic::Z3(index),
                RuntimeDynamic::Z3(value),
            ) => RuntimeArray::Z3(Z3Backend::array_store(ctx, a, index, value)),
            (
                RuntimeContext::Cvc5(ctx),
                RuntimeArray::Cvc5(a),
                RuntimeDynamic::Cvc5(index),
                RuntimeDynamic::Cvc5(value),
            ) => RuntimeArray::Cvc5(Cvc5Backend::array_store(ctx, a, index, value)),
            (RuntimeContext::Z3(_), _, _, _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _, _, _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn array_eq(ctx: &Self::Context, a: &Self::Array, b: Self::Array) -> Self::Bool {
        match (ctx, a, b) {
            (RuntimeContext::Z3(ctx), RuntimeArray::Z3(a), RuntimeArray::Z3(b)) => {
                RuntimeBool::Z3(Z3Backend::array_eq(ctx, a, b))
            }
            (RuntimeContext::Cvc5(ctx), RuntimeArray::Cvc5(a), RuntimeArray::Cvc5(b)) => {
                RuntimeBool::Cvc5(Cvc5Backend::array_eq(ctx, a, b))
            }
            (RuntimeContext::Z3(_), _, _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _, _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn array_ite(
        ctx: &Self::Context,
        cond: &Self::Bool,
        t: &Self::Array,
        e: &Self::Array,
    ) -> Self::Array {
        match (ctx, cond, t, e) {
            (
                RuntimeContext::Z3(ctx),
                RuntimeBool::Z3(cond),
                RuntimeArray::Z3(t),
                RuntimeArray::Z3(e),
            ) => RuntimeArray::Z3(Z3Backend::array_ite(ctx, cond, t, e)),
            (
                RuntimeContext::Cvc5(ctx),
                RuntimeBool::Cvc5(cond),
                RuntimeArray::Cvc5(t),
                RuntimeArray::Cvc5(e),
            ) => RuntimeArray::Cvc5(Cvc5Backend::array_ite(ctx, cond, t, e)),
            (RuntimeContext::Z3(_), _, _, _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _, _, _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn array_get_sort(ctx: &Self::Context, a: &Self::Array) -> Self::Sort {
        match (ctx, a) {
            (RuntimeContext::Z3(ctx), RuntimeArray::Z3(a)) => {
                RuntimeSort::Z3(Z3Backend::array_get_sort(ctx, a))
            }
            (RuntimeContext::Cvc5(ctx), RuntimeArray::Cvc5(a)) => {
                RuntimeSort::Cvc5(Cvc5Backend::array_get_sort(ctx, a))
            }
            (RuntimeContext::Z3(_), _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn forall(ctx: &Self::Context, bound: &[&Self::Dynamic], body: &Self::Bool) -> Self::Bool {
        match (ctx, body) {
            (RuntimeContext::Z3(ctx), RuntimeBool::Z3(body)) => RuntimeBool::Z3(Z3Backend::forall(
                ctx,
                &bound
                    .iter()
                    .map(|arg| match arg {
                        RuntimeDynamic::Z3(arg) => arg,
                        _ => panic_mixed_solver_terms(SolverFamily::Z3),
                    })
                    .collect::<Vec<_>>(),
                body,
            )),
            (RuntimeContext::Cvc5(ctx), RuntimeBool::Cvc5(body)) => {
                RuntimeBool::Cvc5(Cvc5Backend::forall(
                    ctx,
                    &bound
                        .iter()
                        .map(|arg| match arg {
                            RuntimeDynamic::Cvc5(arg) => arg,
                            _ => panic_mixed_solver_terms(SolverFamily::Cvc5),
                        })
                        .collect::<Vec<_>>(),
                    body,
                ))
            }
            (RuntimeContext::Z3(_), _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn exists(ctx: &Self::Context, bound: &[&Self::Dynamic], body: &Self::Bool) -> Self::Bool {
        match (ctx, body) {
            (RuntimeContext::Z3(ctx), RuntimeBool::Z3(body)) => RuntimeBool::Z3(Z3Backend::exists(
                ctx,
                &bound
                    .iter()
                    .map(|arg| match arg {
                        RuntimeDynamic::Z3(arg) => arg,
                        _ => panic_mixed_solver_terms(SolverFamily::Z3),
                    })
                    .collect::<Vec<_>>(),
                body,
            )),
            (RuntimeContext::Cvc5(ctx), RuntimeBool::Cvc5(body)) => {
                RuntimeBool::Cvc5(Cvc5Backend::exists(
                    ctx,
                    &bound
                        .iter()
                        .map(|arg| match arg {
                            RuntimeDynamic::Cvc5(arg) => arg,
                            _ => panic_mixed_solver_terms(SolverFamily::Cvc5),
                        })
                        .collect::<Vec<_>>(),
                    body,
                ))
            }
            (RuntimeContext::Z3(_), _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn lambda(ctx: &Self::Context, bound: &[&Self::Dynamic], body: &Self::Dynamic) -> Self::Array {
        match (ctx, body) {
            (RuntimeContext::Z3(ctx), RuntimeDynamic::Z3(body)) => {
                RuntimeArray::Z3(Z3Backend::lambda(
                    ctx,
                    &bound
                        .iter()
                        .map(|arg| match arg {
                            RuntimeDynamic::Z3(arg) => arg,
                            _ => panic_mixed_solver_terms(SolverFamily::Z3),
                        })
                        .collect::<Vec<_>>(),
                    body,
                ))
            }
            (RuntimeContext::Cvc5(ctx), RuntimeDynamic::Cvc5(body)) => {
                RuntimeArray::Cvc5(Cvc5Backend::lambda(
                    ctx,
                    &bound
                        .iter()
                        .map(|arg| match arg {
                            RuntimeDynamic::Cvc5(arg) => arg,
                            _ => panic_mixed_solver_terms(SolverFamily::Cvc5),
                        })
                        .collect::<Vec<_>>(),
                    body,
                ))
            }
            (RuntimeContext::Z3(_), _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn func_decl_new(
        ctx: &Self::Context,
        name: &str,
        domain: &[&Self::Sort],
        range: &Self::Sort,
    ) -> Self::FuncDecl {
        match (ctx, range) {
            (RuntimeContext::Z3(ctx), RuntimeSort::Z3(range)) => {
                RuntimeFuncDecl::Z3(Z3Backend::func_decl_new(
                    ctx,
                    name,
                    &domain
                        .iter()
                        .map(|arg| match arg {
                            RuntimeSort::Z3(arg) => arg,
                            _ => panic_mixed_solver_terms(SolverFamily::Z3),
                        })
                        .collect::<Vec<_>>(),
                    range,
                ))
            }
            (RuntimeContext::Cvc5(ctx), RuntimeSort::Cvc5(range)) => {
                RuntimeFuncDecl::Cvc5(Cvc5Backend::func_decl_new(
                    ctx,
                    name,
                    &domain
                        .iter()
                        .map(|arg| match arg {
                            RuntimeSort::Cvc5(arg) => arg,
                            _ => panic_mixed_solver_terms(SolverFamily::Cvc5),
                        })
                        .collect::<Vec<_>>(),
                    range,
                ))
            }
            (RuntimeContext::Z3(_), _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn func_decl_apply(
        ctx: &Self::Context,
        f: &Self::FuncDecl,
        args: &[&Self::Dynamic],
    ) -> Self::Dynamic {
        match (ctx, f) {
            (RuntimeContext::Z3(ctx), RuntimeFuncDecl::Z3(f)) => {
                RuntimeDynamic::Z3(Z3Backend::func_decl_apply(
                    ctx,
                    f,
                    &args
                        .iter()
                        .map(|arg| match arg {
                            RuntimeDynamic::Z3(arg) => arg,
                            _ => panic_mixed_solver_terms(SolverFamily::Z3),
                        })
                        .collect::<Vec<_>>(),
                ))
            }
            (RuntimeContext::Cvc5(ctx), RuntimeFuncDecl::Cvc5(f)) => {
                RuntimeDynamic::Cvc5(Cvc5Backend::func_decl_apply(
                    ctx,
                    f,
                    &args
                        .iter()
                        .map(|arg| match arg {
                            RuntimeDynamic::Cvc5(arg) => arg,
                            _ => panic_mixed_solver_terms(SolverFamily::Cvc5),
                        })
                        .collect::<Vec<_>>(),
                ))
            }
            (RuntimeContext::Z3(_), _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn func_decl_name(ctx: &Self::Context, f: &Self::FuncDecl) -> String {
        match (ctx, f) {
            (RuntimeContext::Z3(ctx), RuntimeFuncDecl::Z3(f)) => Z3Backend::func_decl_name(ctx, f),
            (RuntimeContext::Cvc5(ctx), RuntimeFuncDecl::Cvc5(f)) => {
                Cvc5Backend::func_decl_name(ctx, f)
            }
            (RuntimeContext::Z3(_), _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn datatype_builder_new(ctx: &Self::Context, name: &str) -> Self::DatatypeBuilder {
        match ctx {
            RuntimeContext::Z3(ctx) => {
                RuntimeDatatypeBuilder::Z3(Z3Backend::datatype_builder_new(ctx, name))
            }
            RuntimeContext::Cvc5(ctx) => {
                RuntimeDatatypeBuilder::Cvc5(Cvc5Backend::datatype_builder_new(ctx, name))
            }
        }
    }

    fn datatype_builder_variant(
        ctx: &Self::Context,
        builder: Self::DatatypeBuilder,
        name: &str,
        fields: Vec<(&str, Self::DatatypeAccessor)>,
    ) -> Self::DatatypeBuilder {
        match (ctx, builder) {
            (RuntimeContext::Z3(ctx), RuntimeDatatypeBuilder::Z3(builder)) => {
                RuntimeDatatypeBuilder::Z3(Z3Backend::datatype_builder_variant(
                    ctx,
                    builder,
                    name,
                    fields
                        .into_iter()
                        .map(|(field, accessor)| match accessor {
                            RuntimeDatatypeAccessor::Z3(accessor) => (field, accessor),
                            _ => panic_mixed_solver_terms(SolverFamily::Z3),
                        })
                        .collect(),
                ))
            }
            (RuntimeContext::Cvc5(ctx), RuntimeDatatypeBuilder::Cvc5(builder)) => {
                RuntimeDatatypeBuilder::Cvc5(Cvc5Backend::datatype_builder_variant(
                    ctx,
                    builder,
                    name,
                    fields
                        .into_iter()
                        .map(|(field, accessor)| match accessor {
                            RuntimeDatatypeAccessor::Cvc5(accessor) => (field, accessor),
                            _ => panic_mixed_solver_terms(SolverFamily::Cvc5),
                        })
                        .collect(),
                ))
            }
            (RuntimeContext::Z3(_), _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn datatype_builder_finish(
        ctx: &Self::Context,
        builder: Self::DatatypeBuilder,
    ) -> BackendResult<Self::DatatypeSort> {
        single_datatype(
            Self::family(),
            Self::datatype_builder_finish_group(ctx, vec![builder])?,
        )
    }

    fn datatype_builder_finish_group(
        ctx: &Self::Context,
        builders: Vec<Self::DatatypeBuilder>,
    ) -> BackendResult<Vec<Self::DatatypeSort>> {
        fn runtime_sort<S, F>(
            dt: SolverDatatypeSort<S, F>,
            sort: fn(S) -> RuntimeSort,
            decl: fn(F) -> RuntimeFuncDecl,
        ) -> RuntimeDatatypeSort {
            RuntimeDatatypeSort {
                sort: sort(dt.sort),
                variants: dt
                    .variants
                    .into_iter()
                    .map(|variant| DatatypeVariant {
                        name: variant.name,
                        constructor: decl(variant.constructor),
                        tester: decl(variant.tester),
                        accessors: variant.accessors.into_iter().map(decl).collect(),
                    })
                    .collect(),
            }
        }
        Ok(match ctx {
            RuntimeContext::Z3(ctx) => {
                let builders = builders
                    .into_iter()
                    .map(|builder| match builder {
                        RuntimeDatatypeBuilder::Z3(builder) => builder,
                        RuntimeDatatypeBuilder::Cvc5(_) => {
                            panic_mixed_solver_terms(SolverFamily::Z3)
                        }
                    })
                    .collect();
                Z3Backend::datatype_builder_finish_group(ctx, builders)?
                    .into_iter()
                    .map(|dt| runtime_sort(dt, RuntimeSort::Z3, RuntimeFuncDecl::Z3))
                    .collect()
            }
            RuntimeContext::Cvc5(ctx) => {
                let builders = builders
                    .into_iter()
                    .map(|builder| match builder {
                        RuntimeDatatypeBuilder::Cvc5(builder) => builder,
                        RuntimeDatatypeBuilder::Z3(_) => {
                            panic_mixed_solver_terms(SolverFamily::Cvc5)
                        }
                    })
                    .collect();
                Cvc5Backend::datatype_builder_finish_group(ctx, builders)?
                    .into_iter()
                    .map(|dt| runtime_sort(dt, RuntimeSort::Cvc5, RuntimeFuncDecl::Cvc5))
                    .collect()
            }
        })
    }

    fn datatype_forward_sort(ctx: &Self::Context, name: &str) -> Self::Sort {
        match ctx {
            RuntimeContext::Z3(ctx) => RuntimeSort::Z3(Z3Backend::datatype_forward_sort(ctx, name)),
            RuntimeContext::Cvc5(ctx) => {
                RuntimeSort::Cvc5(Cvc5Backend::datatype_forward_sort(ctx, name))
            }
        }
    }

    fn datatype_accessor_datatype(ctx: &Self::Context, name: &str) -> Self::DatatypeAccessor {
        match ctx {
            RuntimeContext::Z3(ctx) => {
                RuntimeDatatypeAccessor::Z3(Z3Backend::datatype_accessor_datatype(ctx, name))
            }
            RuntimeContext::Cvc5(ctx) => {
                RuntimeDatatypeAccessor::Cvc5(Cvc5Backend::datatype_accessor_datatype(ctx, name))
            }
        }
    }

    fn datatype_accessor_sort(ctx: &Self::Context, sort: Self::Sort) -> Self::DatatypeAccessor {
        match (ctx, sort) {
            (RuntimeContext::Z3(ctx), RuntimeSort::Z3(sort)) => {
                RuntimeDatatypeAccessor::Z3(Z3Backend::datatype_accessor_sort(ctx, sort))
            }
            (RuntimeContext::Cvc5(ctx), RuntimeSort::Cvc5(sort)) => {
                RuntimeDatatypeAccessor::Cvc5(Cvc5Backend::datatype_accessor_sort(ctx, sort))
            }
            (RuntimeContext::Z3(_), _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeContext::Cvc5(_), _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn params_new() -> Self::Params {
        match active_solver_family() {
            SolverFamily::Z3 => RuntimeParams::Z3(Z3Backend::params_new()),
            SolverFamily::Cvc5 => RuntimeParams::Cvc5(Cvc5Backend::params_new()),
        }
    }

    fn params_set_bool(params: &mut Self::Params, key: &str, val: bool) {
        match params {
            RuntimeParams::Z3(params) => Z3Backend::params_set_bool(params, key, val),
            RuntimeParams::Cvc5(params) => Cvc5Backend::params_set_bool(params, key, val),
        }
    }

    fn params_set_u32(params: &mut Self::Params, key: &str, val: u32) {
        match params {
            RuntimeParams::Z3(params) => Z3Backend::params_set_u32(params, key, val),
            RuntimeParams::Cvc5(params) => Cvc5Backend::params_set_u32(params, key, val),
        }
    }

    fn params_set_symbol(params: &mut Self::Params, key: &str, val: &str) {
        match params {
            RuntimeParams::Z3(params) => Z3Backend::params_set_symbol(params, key, val),
            RuntimeParams::Cvc5(params) => Cvc5Backend::params_set_symbol(params, key, val),
        }
    }

    fn model_eval_bool(model: &Self::Model, b: &Self::Bool) -> BackendResult<Option<bool>> {
        match (model, b) {
            (RuntimeModel::Z3(model), RuntimeBool::Z3(b)) => Z3Backend::model_eval_bool(model, b),
            (RuntimeModel::Cvc5(model), RuntimeBool::Cvc5(b)) => {
                Cvc5Backend::model_eval_bool(model, b)
            }
            (RuntimeModel::Z3(_), _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeModel::Cvc5(_), _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn model_eval_int(model: &Self::Model, i: &Self::Int) -> BackendResult<Option<i64>> {
        match (model, i) {
            (RuntimeModel::Z3(model), RuntimeInt::Z3(i)) => Z3Backend::model_eval_int(model, i),
            (RuntimeModel::Cvc5(model), RuntimeInt::Cvc5(i)) => {
                Cvc5Backend::model_eval_int(model, i)
            }
            (RuntimeModel::Z3(_), _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeModel::Cvc5(_), _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }

    fn model_eval_dynamic(model: &Self::Model, d: &Self::Dynamic) -> BackendResult<Option<String>> {
        match (model, d) {
            (RuntimeModel::Z3(model), RuntimeDynamic::Z3(d)) => {
                Z3Backend::model_eval_dynamic(model, d)
            }
            (RuntimeModel::Cvc5(model), RuntimeDynamic::Cvc5(d)) => {
                Cvc5Backend::model_eval_dynamic(model, d)
            }
            (RuntimeModel::Z3(_), _) => panic_mixed_solver_terms(SolverFamily::Z3),
            (RuntimeModel::Cvc5(_), _) => panic_mixed_solver_terms(SolverFamily::Cvc5),
        }
    }
}

pub(crate) fn z3_check_chc(chc_text: &str, error_relation: &str, timeout_ms: u64) -> ChcResult {
    let fp = Z3Fixedpoint::new();

    let mut params = Z3Params::new();
    params.set_symbol("engine", "spacer");
    params.set_bool("xform.slice", false);
    let limit = z3_timeout_param_ms(timeout_ms);
    if let Some(timeout) = limit {
        params.set_u32("timeout", timeout);
    }
    if let Err(error) = fp.set_params(&params) {
        let error = BackendError {
            backend: SolverFamily::Z3,
            operation: "chc_params",
            message: error.to_string(),
        };
        errors::record(&error);
        return ChcResult::Unknown(error.to_string());
    }

    if let Err(e) = fp.load_smtlib2(chc_text) {
        return ChcResult::Unknown(format!("CHC parse error: {e}"));
    }

    let error_rel = Z3FuncDecl::new(error_relation, &[], &Z3Sort::bool());
    fp.register_relation(&error_rel);

    let error_query = error_rel.apply(&[]);
    let started = std::time::Instant::now();
    match fp.query(&error_query) {
        Z3SatResult::Unsat => ChcResult::Proved,
        Z3SatResult::Sat => {
            let answer = fp.get_answer().map_or_else(String::new, |a| format!("{a}"));
            ChcResult::Counterexample(answer)
        }
        Z3SatResult::Unknown => z3_chc_unknown(
            fp.get_reason_unknown(),
            started.elapsed().as_millis(),
            limit,
        ),
    }
}

fn z3_chc_unknown(reason: String, elapsed_ms: u128, limit: Option<u32>) -> ChcResult {
    // Fixedpoint can report "ok" for an unknown query. Elapsed wall time
    // provides context but cannot distinguish a timeout from cancellation.
    if !reason.trim().is_empty() && !reason.trim().eq_ignore_ascii_case("ok") {
        return ChcResult::Unknown(reason);
    }
    let budget = limit.map_or_else(String::new, |ms| format!(" (limit {ms} ms)"));
    ChcResult::Unknown(format!(
        "Z3 fixedpoint returned unknown after {elapsed_ms} ms{budget}, no reason supplied"
    ))
}

fn z3_timeout_param_ms(timeout_ms: u64) -> Option<u32> {
    if timeout_ms == 0 {
        return None;
    }
    Some(timeout_ms.min(u64::from(u32::MAX)) as u32)
}

pub(crate) fn cvc5_check_chc(chc_text: &str, _error_relation: &str, _timeout_ms: u64) -> ChcResult {
    ChcResult::Unknown(format!(
        "CVC5 does not support Abide's current Z3-style fixedpoint CHC text (`declare-var`, `rule`, `query`) yet; use `--chc-solver z3` for IC3/PDR (input size: {} bytes)",
        chc_text.len()
    ))
}

// ── AbideSolver wrapper ─────────────────────────────────────────────

/// A checked solver session. A failed API operation permanently invalidates
/// this session. Mutation methods latch errors for the batched encoder API;
/// checked consumers can use `status` immediately. Verdict/model reads cannot
/// bypass the latch, and the obligation scope records failures before proof reuse.
pub struct AbideSolver<B: SolverBackend = Z3Backend> {
    _ctx: B::Context,
    backend: BackendResult<B>,
    error: RefCell<Option<BackendError>>,
    timeout_ms: Cell<Option<u64>>,
    depth: Cell<usize>,
}
impl<B: SolverBackend> AbideSolver<B> {
    pub fn new() -> Self {
        let ctx = B::context_new();
        let backend = checked(B::family(), "new", || B::solver_new(&ctx));
        Self {
            backend,
            _ctx: ctx,
            error: RefCell::new(None),
            timeout_ms: Cell::new(None),
            depth: Cell::new(0),
        }
    }
    pub fn status(&self) -> BackendResult<()> {
        if let Some(error) = self.error.borrow().as_ref() {
            return Err(error.clone());
        }
        self.backend.as_ref().map(|_| ()).map_err(Clone::clone)
    }
    fn perform<T>(
        &self,
        operation: &'static str,
        f: impl FnOnce(&B) -> BackendResult<T>,
    ) -> BackendResult<T> {
        self.status().inspect_err(errors::record)?;
        let backend = self.backend.as_ref().map_err(Clone::clone)?;
        checked(B::family(), operation, || f(backend)).inspect_err(|error| {
            *self.error.borrow_mut() = Some(error.clone());
        })
    }
    fn mutate(&self, operation: &'static str, f: impl FnOnce(&B) -> BackendResult<()>) {
        if let Err(error) = self.perform(operation, f) {
            errors::record(&error);
        }
    }
    pub fn assert<T: Borrow<B::Bool>>(&self, c: T) {
        self.mutate("assert", |b| b.solver_assert(c.borrow()));
    }
    pub fn check(&self) -> SatResult {
        match self.perform("check", SolverBackend::solver_check) {
            Ok(result) => result,
            Err(error) => SatResult::Error(error),
        }
    }
    pub fn check_with_limits(&self, limits: SolverLimits) -> SatResult {
        if let Some(ms) = limits.timeout_ms() {
            self.set_timeout(ms);
        }
        match self.perform("check", |b| b.solver_check_with_limits(limits)) {
            Ok(result) => result,
            Err(error) => SatResult::Error(error),
        }
    }
    pub fn push(&self) {
        self.mutate("push", |b| {
            b.solver_push()?;
            self.depth.set(self.depth.get() + 1);
            Ok(())
        });
    }
    pub fn pop(&self) {
        self.mutate("pop", |b| {
            let depth = self
                .depth
                .get()
                .checked_sub(1)
                .ok_or_else(|| BackendError {
                    backend: B::family(),
                    operation: "pop",
                    message: "empty assertion stack".into(),
                })?;
            b.solver_pop()?;
            self.depth.set(depth);
            Ok(())
        });
    }
    pub fn set_timeout(&self, ms: u64) {
        self.mutate("timeout", |b| {
            b.solver_set_timeout(ms)?;
            self.timeout_ms.set(Some(ms));
            Ok(())
        });
    }
    #[cfg(test)]
    pub(crate) fn configured_timeout_ms(&self) -> Option<u64> {
        self.timeout_ms.get()
    }
    pub fn try_get_model(&self) -> BackendResult<Option<B::Model>> {
        self.perform("model", SolverBackend::solver_get_model)
    }
    pub fn get_model(&self) -> Option<B::Model> {
        match self.try_get_model() {
            Ok(model) => model,
            Err(error) => {
                errors::record(&error);
                None
            }
        }
    }
    pub fn family(&self) -> SolverFamily {
        B::family()
    }
    pub fn capabilities(&self) -> SolverCapabilities {
        B::capabilities()
    }
}
impl AbideSolver<RuntimeBackend> {
    pub(super) fn enable_finite_input_model_search(&self) {
        self.mutate("finite input model search", |backend| {
            if let RuntimeBackend::Cvc5(backend) = backend {
                cvc5_native::native(
                    "set_option",
                    backend.solver.borrow_mut().set_option("mbqi", "true"),
                )?;
            }
            Ok(())
        });
    }
}

impl<B: SolverBackend> Default for AbideSolver<B> {
    fn default() -> Self {
        Self::new()
    }
}

// ── Type aliases (active backend = runtime-selected) ────────────────

/// The active solver backend used by the verifier SMT facade.
pub type ActiveBackend = RuntimeBackend;

pub type Bool = <ActiveBackend as SolverBackend>::Bool;
pub type Int = <ActiveBackend as SolverBackend>::Int;
pub type Real = <ActiveBackend as SolverBackend>::Real;
pub type Float = <ActiveBackend as SolverBackend>::Float;
pub type Dynamic = <ActiveBackend as SolverBackend>::Dynamic;
pub type Array = <ActiveBackend as SolverBackend>::Array;
pub type Sort = <ActiveBackend as SolverBackend>::Sort;
pub type FuncDecl = <ActiveBackend as SolverBackend>::FuncDecl;
pub type Model = <ActiveBackend as SolverBackend>::Model;
pub type DatatypeSort = <ActiveBackend as SolverBackend>::DatatypeSort;
pub type DatatypeAccessor = <ActiveBackend as SolverBackend>::DatatypeAccessor;
pub type DatatypeBuilder = <ActiveBackend as SolverBackend>::DatatypeBuilder;
pub type Params = <ActiveBackend as SolverBackend>::Params;

#[cfg(test)]
#[allow(clippy::let_unit_value)]
mod tests {
    use super::*;

    #[test]
    fn recursive_backend_relaxation_never_supplies_a_witness() {
        let ctx = cvc5_context();
        let t = ctx.tm.mk_boolean(true).unwrap();
        assert!(matches!(
            prove_nested(&ctx, &t, "1000").unwrap(),
            SatResult::Unknown(_)
        ));
    }
    #[test]
    fn recursive_backend_negated_quantifier_does_not_assert_its_instances() {
        // not (forall i. i = 0) and a[1] = 0 is satisfiable. Unconditionally
        // asserting the instance at index 1 would manufacture a proof.
        let ctx = cvc5_context();
        let tm = &ctx.tm;
        let int = tm.integer_sort().unwrap();
        let zero = tm.mk_integer(0).unwrap();
        let i = tm.mk_anonymous_var(int.clone()).unwrap();
        let body = tm
            .mk_term(Cvc5Kind::Equal, &[i.clone(), zero.clone()])
            .unwrap();
        let all = cvc5_binder(&ctx, Cvc5Kind::Forall, &[&i], &body).unwrap();
        let negated = tm.mk_term(Cvc5Kind::Not, &[all]).unwrap();
        let array = tm
            .mk_anonymous_const(tm.mk_array_sort(int.clone(), int).unwrap())
            .unwrap();
        let read = tm
            .mk_term(Cvc5Kind::Select, &[array, tm.mk_integer(1).unwrap()])
            .unwrap();
        let eq = tm.mk_term(Cvc5Kind::Equal, &[read, zero]).unwrap();
        let query = tm.mk_term(Cvc5Kind::And, &[negated, eq]).unwrap();
        assert!(matches!(
            prove_nested(&ctx, &query, "1000").unwrap(),
            SatResult::Unknown(_)
        ));
    }

    #[test]
    fn recursive_backend_scoped_models() {
        let ctx = cvc5_context();
        let mut solver = Cvc5Backend::solver_new(&ctx).unwrap();
        solver.nested = Some(RefCell::default());
        solver.solver_assert(&ctx.tm.mk_boolean(true)).unwrap();
        assert!(matches!(solver.solver_check().unwrap(), SatResult::Sat));
        assert!(solver.solver_get_model().unwrap().is_some());
        solver.solver_push().unwrap();
        solver.solver_assert(&ctx.tm.mk_boolean(false)).unwrap();
        assert!(matches!(solver.solver_check().unwrap(), SatResult::Unsat));
        assert!(solver.solver_get_model().unwrap().is_none());
        solver.solver_pop().unwrap();
        assert!(matches!(solver.solver_check().unwrap(), SatResult::Sat));
    }

    #[test]
    fn failed_assertion_invalidates_solver_session() {
        fn check<B: SolverBackend>() {
            let solver = AbideSolver::<B>::new();
            let ctx = B::context_new();
            failure_probe::with_failure("assert", || {
                solver.assert(B::bool_const(&ctx, false));
                let result = solver.check();
                assert!(
                    format!("{result:?}").contains("Error"),
                    "failed assertion must invalidate the session, got {result:?}"
                );
                assert!(format!("{:?}", solver.check()).contains("Error"));
            });
        }
        check::<Z3Backend>();
        check::<Cvc5Backend>();
    }

    #[test]
    fn named_backend_symbols_reconstruct_the_same_model_values() {
        fn check<B: SolverBackend>() {
            let ctx = B::context_new();
            let solver = AbideSolver::<B>::new();
            let name = "named_symbol_reconstruction";
            let original = B::bool_var(&ctx, name);
            solver.assert(&original);
            solver.assert(B::bool_not(&ctx, &B::bool_var(&ctx, name)));
            assert_eq!(
                solver.check(),
                SatResult::Unsat,
                "same named Bool must be one symbol"
            );
        }
        check::<Z3Backend>();
        check::<Cvc5Backend>();
    }

    #[test]
    fn cvc5_nullary_declaration_applies_as_a_typed_constant() {
        let ctx = Cvc5Backend::context_new();
        let int = Cvc5Backend::int_sort(&ctx);
        let name = "nullary_int";
        let f = Cvc5Backend::func_decl_new(&ctx, name, &[], &int);
        let value = Cvc5Backend::func_decl_apply(&ctx, &f, &[]).expect("full nullary application");
        assert_eq!(value, Cvc5Backend::dynamic_const(&ctx, name, &int).unwrap());
    }

    #[test]
    fn cvc5_named_symbols_share_sort_identity_without_capturing_fresh_variables() {
        let ctx = Cvc5Backend::context_new();
        let int = Cvc5Backend::int_sort(&ctx);
        let boolean = Cvc5Backend::bool_sort(&ctx);
        let real = Cvc5Backend::real_sort(&ctx);
        let name = "typed_reconstructed_symbol";
        for (sort, term) in [
            (&int, Cvc5Backend::int_var(&ctx, name)),
            (&boolean, Cvc5Backend::bool_var(&ctx, name)),
            (&real, Cvc5Backend::real_var(&ctx, name)),
        ] {
            assert_eq!(term, Cvc5Backend::dynamic_const(&ctx, name, sort));
        }
        assert_eq!(
            Cvc5Backend::array_new_const(&ctx, name, &int, &boolean),
            Cvc5Backend::dynamic_const(&ctx, name, &Cvc5Backend::array_sort(&ctx, &int, &boolean))
        );
        assert_eq!(
            Cvc5Backend::func_decl_new(&ctx, name, &[&int], &boolean),
            Cvc5Backend::func_decl_new(&ctx, name, &[&int], &boolean)
        );
        assert_ne!(
            Cvc5Backend::int_var(&ctx, name),
            Cvc5Backend::int_var(&ctx, "another_symbol")
        );
        assert_ne!(
            Cvc5Backend::dynamic_fresh(&ctx, name, &int),
            Cvc5Backend::dynamic_fresh(&ctx, name, &int)
        );
        assert_ne!(
            Cvc5Backend::dynamic_bound_var(&ctx, name, &int),
            Cvc5Backend::dynamic_bound_var(&ctx, name, &int)
        );
        let first_sort = ctx.tm.mk_uninterpreted_sort("same_printed_sort");
        let second_sort = ctx.tm.mk_uninterpreted_sort("same_printed_sort");
        assert_ne!(first_sort, second_sort);
        assert_ne!(
            Cvc5Backend::dynamic_const(&ctx, name, &first_sort),
            Cvc5Backend::dynamic_const(&ctx, name, &second_sort)
        );
    }

    fn exercise_backend_surface<B: SolverBackend>() {
        let ctx = B::context_new();
        let solver = AbideSolver::<B>::new();
        solver.set_timeout(1_000);

        let t = B::bool_const(&ctx, true);
        let f = B::bool_const(&ctx, false);
        let b = B::bool_var(&ctx, "backend_surface_b");
        let not_b = B::bool_not(&ctx, &b);
        let bool_ite = B::bool_ite(&ctx, &b, &t, &f);
        let bool_formula = B::bool_and(
            &ctx,
            &[
                &B::bool_or(&ctx, &[&b, &not_b]),
                &B::bool_implies(&ctx, &bool_ite, &b),
                &B::bool_xor(&ctx, &t, &f),
                &B::bool_eq(&ctx, &t, &t),
            ],
        );

        let one = B::int_lit(&ctx, 1);
        let two = B::int_lit(&ctx, 2);
        let three = B::int_lit(&ctx, 3);
        let x = B::int_var(&ctx, "backend_surface_x");
        let int_expr = B::int_sub(
            &ctx,
            &[
                &B::int_add(&ctx, &[&one, &two, &three]),
                &B::int_lit(&ctx, 1),
            ],
        );
        let int_expr = B::int_mul(&ctx, &[&int_expr, &B::int_lit(&ctx, 1)]);
        let int_expr = B::int_div(&ctx, &int_expr, &B::int_lit(&ctx, 1));
        let int_expr = B::int_sub(
            &ctx,
            &[&int_expr, &B::int_modulo(&ctx, &B::int_lit(&ctx, 5), &two)],
        );
        let int_expr = B::int_add(&ctx, &[&int_expr, &B::int_neg(&ctx, &B::int_lit(&ctx, -1))]);
        let int_ite = B::int_ite(&ctx, &t, &int_expr, &one);
        let int_formula = B::bool_and(
            &ctx,
            &[
                &B::int_eq(&ctx, &x, &B::int_lit(&ctx, 6)),
                &B::int_lt(&ctx, &one, &two),
                &B::int_le(&ctx, &two, &two),
                &B::int_gt(&ctx, &three, &two),
                &B::int_ge(&ctx, &three, &three),
                &B::int_eq(&ctx, &int_ite, &B::int_lit(&ctx, 6)),
            ],
        );

        let r1 = B::real_val(&ctx, 1, 2);
        let r2 = B::real_val(&ctx, 3, 2);
        let r3 = B::real_var(&ctx, "backend_surface_r");
        let real_expr = B::real_div(
            &ctx,
            &B::real_mul(
                &ctx,
                &[&B::real_add(&ctx, &[&r1, &r2]), &B::real_val(&ctx, 2, 1)],
            ),
            &B::real_val(&ctx, 2, 1),
        );
        let real_expr = B::real_sub(&ctx, &[&real_expr, &B::real_val(&ctx, 1, 1)]);
        let real_ite = B::real_ite(&ctx, &t, &real_expr, &r1);
        let real_formula = B::bool_and(
            &ctx,
            &[
                &B::real_eq(&ctx, &r3, &B::real_val(&ctx, 1, 1)),
                &B::real_lt(&ctx, &r1, &r2),
                &B::real_le(&ctx, &r1, &r1),
                &B::real_gt(&ctx, &r2, &r1),
                &B::real_ge(&ctx, &r2, &r2),
                &B::real_eq(&ctx, &real_ite, &B::real_val(&ctx, 1, 1)),
            ],
        );

        let int_sort = B::int_sort(&ctx);
        let bool_sort = B::bool_sort(&ctx);
        let real_sort = B::real_sort(&ctx);
        let array_sort = B::array_sort(&ctx, &int_sort, &bool_sort);
        assert!(B::sort_array_domain(&ctx, &array_sort).is_some());
        assert!(B::sort_array_range(&ctx, &array_sort).is_some());
        assert!(!B::sort_to_string(&ctx, &real_sort).is_empty());

        let dx = B::dynamic_from_int(&ctx, &x);
        let db = B::dynamic_from_bool(&ctx, &b);
        let dr = B::dynamic_from_real(&ctx, &r3);
        let fresh = B::dynamic_fresh(&ctx, "backend_surface_fresh", &int_sort);
        let named = B::dynamic_const(&ctx, "backend_surface_named", &int_sort);
        assert!(B::dynamic_as_int(&ctx, &dx).is_some());
        assert!(B::dynamic_as_bool(&ctx, &db).is_some());
        assert!(B::dynamic_as_real(&ctx, &dr).is_some());
        let _ = B::dynamic_get_sort(&ctx, &fresh);
        let dyn_ite = B::dynamic_ite(&ctx, &t, &dx, &named);
        let dyn_formula = B::dynamic_eq(&ctx, &dyn_ite, &dx);

        let array = B::array_new_const(&ctx, "backend_surface_array", &int_sort, &bool_sort);
        let default_array = B::array_const_array(&ctx, &int_sort, &B::dynamic_from_bool(&ctx, &f));
        let stored = B::array_store(
            &ctx,
            &default_array,
            &B::dynamic_from_int(&ctx, &one),
            &B::dynamic_from_bool(&ctx, &t),
        );
        let selected = B::array_select(&ctx, &stored, &B::dynamic_from_int(&ctx, &one));
        let arr_dyn = B::dynamic_from_array(&ctx, &array);
        assert!(B::dynamic_as_array(&ctx, &arr_dyn).is_some());
        let _ = B::array_get_sort(&ctx, &stored);
        let array_formula = B::bool_and(
            &ctx,
            &[
                &B::dynamic_eq(&ctx, &selected, &B::dynamic_from_bool(&ctx, &t)),
                &B::array_eq(
                    &ctx,
                    &B::array_ite(&ctx, &t, &stored, &default_array),
                    stored.clone(),
                ),
            ],
        );

        let quantifier_formula = if B::family() == SolverFamily::Z3 {
            let q_var = B::dynamic_const(&ctx, "backend_surface_q", &int_sort);
            let q_int = B::dynamic_as_int(&ctx, &q_var).expect("int dynamic");
            let q_body = B::int_eq(&ctx, &q_int, &q_int);
            let forall = B::forall(&ctx, &[&q_var], &q_body);
            let exists = B::exists(&ctx, &[&q_var], &q_body);
            let lambda = B::lambda(&ctx, &[&q_var], &B::dynamic_from_int(&ctx, &q_int));
            let _ = B::array_get_sort(&ctx, &lambda);
            B::bool_and(&ctx, &[&forall, &exists])
        } else {
            B::bool_const(&ctx, true)
        };

        let func = B::func_decl_new(&ctx, "backend_surface_func", &[&int_sort], &bool_sort);
        let applied = B::func_decl_apply(&ctx, &func, &[&B::dynamic_from_int(&ctx, &one)]);
        assert_eq!(B::func_decl_name(&ctx, &func), "backend_surface_func");
        let _ = B::dynamic_as_bool(&ctx, &applied);

        let dt = B::datatype_builder_finish(
            &ctx,
            B::datatype_builder_variant(
                &ctx,
                B::datatype_builder_new(&ctx, "BackendSurfaceOption"),
                "None",
                vec![],
            ),
        )
        .expect("valid test datatype");
        let _ = format!("{dt:?}");

        let mut params = B::params_new();
        B::params_set_bool(&mut params, "model", true);
        B::params_set_u32(&mut params, "timeout", 10);
        B::params_set_symbol(&mut params, "engine", "default");
        let _ = format!("{params:?}");

        let _ = (
            bool_formula,
            int_formula,
            real_formula,
            dyn_formula,
            array_formula,
            quantifier_formula,
        );

        solver.assert(B::bool_and(
            &ctx,
            &[
                &B::bool_eq(&ctx, &b, &t),
                &B::int_eq(&ctx, &x, &B::int_lit(&ctx, 6)),
            ],
        ));
        assert_eq!(solver.check(), SatResult::Sat);
        let model = solver.get_model().expect("sat model");
        assert_eq!(
            B::model_eval_bool(&model, &b).expect("successful model read"),
            Some(true)
        );
        assert_eq!(
            B::model_eval_int(&model, &x).expect("successful model read"),
            Some(6)
        );
        assert!(B::model_eval_dynamic(&model, &dx)
            .expect("successful model read")
            .is_some());
    }

    #[test]
    fn sat_result_eq() {
        assert_eq!(SatResult::Sat, SatResult::Sat);
        assert_eq!(SatResult::Unsat, SatResult::Unsat);
        assert_ne!(SatResult::Sat, SatResult::Unsat);
    }

    #[test]
    fn cvc5_deadlock_closure_preserves_inputs_and_quantifies_choices() {
        type B = Cvc5Backend;
        let ctx = B::context_new();
        let x = B::int_var(&ctx, "current");
        let y = B::int_var(&ctx, "choice");
        let domain = B::int_eq(&ctx, &x, &B::int_lit(&ctx, 3));
        let relation = B::bool_and(&ctx, &[&domain, &B::int_eq(&ctx, &x, &y)]);
        let closed = RuntimeBool::Cvc5(relation)
            .exists_except(&[RuntimeDynamic::Cvc5(x)])
            .unwrap();
        let RuntimeBool::Cvc5(closed) = closed else {
            panic!("changed solver family")
        };
        let solver = AbideSolver::<B>::new();
        solver.assert(B::bool_not(&ctx, &B::bool_eq(&ctx, &closed, &domain)));
        assert_eq!(solver.check(), SatResult::Unsat);
    }

    #[test]
    fn deadlock_quantification_rejects_unsupported_relations() {
        let x = Z3Backend::dynamic_const(&(), "deadlock_x", &Z3Backend::int_sort(&()));
        let body = Z3Backend::dynamic_eq(&(), &x, &x);
        let quantified = Z3Backend::forall(&(), &[&x], &body);
        assert!(RuntimeBool::Z3(quantified)
            .exists_except(&[])
            .unwrap_err()
            .contains("quantified transition relations"));

        let int_sort = Z3Backend::int_sort(&());
        let bool_sort = Z3Backend::bool_sort(&());
        let function = Z3Backend::func_decl_new(&(), "deadlock_f", &[&int_sort], &bool_sort);
        let application = Z3Backend::func_decl_apply(&(), &function, &[&x]);
        let application = Z3Backend::dynamic_as_bool(&(), &application).unwrap();
        assert!(RuntimeBool::Z3(application)
            .exists_except(&[])
            .unwrap_err()
            .contains("uninterpreted transition functions"));

        let ctx = Cvc5Backend::context_new();
        let constant = Cvc5Backend::int_var(&ctx, "choice");
        let body = Cvc5Backend::int_eq(&ctx, &constant, &constant);
        let quantified = Cvc5Backend::forall(&ctx, &[&constant], &body);
        assert!(RuntimeBool::Cvc5(quantified)
            .exists_except(&[])
            .unwrap_err()
            .contains("cvc5"));
    }

    #[test]
    fn backend_surface_exercises_z3_and_cvc5_paths() {
        assert_eq!(Z3Backend::family(), SolverFamily::Z3);
        assert_eq!(Cvc5Backend::family(), SolverFamily::Cvc5);
        assert!(Cvc5Backend::capabilities().native_sequences);
        assert!(format!(
            "{:?}",
            Z3Backend::solver_new(&()).expect("backend test operation")
        )
        .contains("Z3Backend"));
        let cvc5_ctx = Cvc5Backend::context_new();
        assert!(format!("{cvc5_ctx:?}").contains("Cvc5Context"));
        assert!(format!(
            "{:?}",
            Cvc5Backend::solver_new(&cvc5_ctx).expect("backend test operation")
        )
        .contains("Cvc5Backend"));

        exercise_backend_surface::<Z3Backend>();
        exercise_backend_surface::<Cvc5Backend>();
    }

    #[test]
    fn z3_check_with_limits_accepts_explicit_timeout() {
        let solver = AbideSolver::<Z3Backend>::new();
        solver.assert(Z3Backend::bool_const(&(), true));

        assert_eq!(
            solver.check_with_limits(SolverLimits::from_timeout_ms(1_000)),
            SatResult::Sat
        );
    }

    #[test]
    fn z3_chc_unknown_reports_elapsed_time_without_inventing_a_cause() {
        for reason in ["ok", "", " OK "] {
            let ChcResult::Unknown(message) = z3_chc_unknown(reason.to_owned(), 5104, Some(5000))
            else {
                panic!("inconclusive query must remain unknown");
            };
            assert_eq!(
                message,
                "Z3 fixedpoint returned unknown after 5104 ms (limit 5000 ms), no reason supplied"
            );
        }
        assert!(matches!(
            z3_chc_unknown("ok".to_owned(), 3, None),
            ChcResult::Unknown(message) if message == "Z3 fixedpoint returned unknown after 3 ms, no reason supplied"
        ));
        assert!(matches!(
            z3_chc_unknown("canceled".to_owned(), 42, Some(5000)),
            ChcResult::Unknown(message) if message == "canceled"
        ));
    }

    #[test]
    fn z3_chc_timeout_limit_returns_typed_result() {
        let chc = r#"
            (declare-rel Reach (Int))
            (declare-rel Error ())
            (declare-var x Int)
            (rule (Reach 0) base)
            (rule (=> (and (Reach x) (< x 5)) (Reach (+ x 1))) step)
            (rule (=> (and (Reach x) (< x 0)) Error) err)
        "#;

        let result = z3_check_chc(chc, "Error", 1_000);
        assert!(matches!(result, ChcResult::Proved), "got: {result:?}");
    }

    #[test]
    fn z3_timeout_param_skips_zero_and_clamps_to_u32() {
        assert_eq!(z3_timeout_param_ms(0), None);
        assert_eq!(z3_timeout_param_ms(1), Some(1));
        assert_eq!(z3_timeout_param_ms(u64::from(u32::MAX) + 1), Some(u32::MAX));
    }

    #[test]
    fn abide_solver_records_configured_timeout() {
        let solver = AbideSolver::<Z3Backend>::new();
        assert_eq!(solver.timeout_ms.get(), None);

        solver.set_timeout(123);
        assert_eq!(solver.timeout_ms.get(), Some(123));
    }

    #[test]
    fn z3_backend_bool_const() {
        let ctx = Z3Backend::context_new();
        let t = Z3Backend::bool_const(&ctx, true);
        let f = Z3Backend::bool_const(&ctx, false);
        let solver = AbideSolver::<Z3Backend>::new();
        // true is satisfiable
        solver.assert(&t);
        assert_eq!(solver.check(), SatResult::Sat);
        // true AND false is unsatisfiable
        solver.assert(&f);
        assert_eq!(solver.check(), SatResult::Unsat);
    }

    #[test]
    fn z3_capabilities_match_current_backend_shape() {
        let caps = Z3Backend::capabilities();
        assert!(caps.arrays);
        assert!(caps.datatypes);
        assert!(caps.quantifiers);
        assert!(caps.models);
        assert!(caps.incremental);
        assert!(caps.chc);
        assert!(!caps.native_sequences);
        assert!(!caps.native_bags);
    }

    #[test]
    fn solver_capabilities_require_all_core_smt_features_for_standard_tasks() {
        let supported = SolverCapabilities {
            arrays: true,
            datatypes: true,
            quantifiers: true,
            models: true,
            incremental: true,
            chc: true,
            native_sequences: false,
            native_bags: false,
            unsat_cores: false,
        };

        assert!(supported.supports(VerificationTask::Property));
        assert!(supported.supports(VerificationTask::FunctionVc));
        assert!(supported.supports(VerificationTask::Chc));

        assert!(!SolverCapabilities {
            arrays: false,
            ..supported
        }
        .supports(VerificationTask::Property));
        assert!(!SolverCapabilities {
            quantifiers: false,
            ..supported
        }
        .supports(VerificationTask::Property));
        assert!(!SolverCapabilities {
            models: false,
            ..supported
        }
        .supports(VerificationTask::Property));
        assert!(!SolverCapabilities {
            incremental: false,
            ..supported
        }
        .supports(VerificationTask::Property));
        assert!(!SolverCapabilities {
            chc: false,
            ..supported
        }
        .supports(VerificationTask::Chc));
    }

    #[test]
    fn backend_score_returns_exact_routing_penalties_and_preferences() {
        let supported = SolverCapabilities {
            arrays: true,
            datatypes: true,
            quantifiers: true,
            models: true,
            incremental: true,
            chc: true,
            native_sequences: false,
            native_bags: false,
            unsat_cores: false,
        };

        assert_eq!(
            backend_score(
                SolverFamily::Z3,
                SolverCapabilities {
                    arrays: false,
                    ..supported
                },
                VerificationTask::Property,
                BackendRequirements::default()
            ),
            -1
        );
        assert_eq!(
            backend_score(
                SolverFamily::Cvc5,
                SolverCapabilities {
                    chc: false,
                    ..supported
                },
                VerificationTask::Property,
                BackendRequirements {
                    chc: true,
                    ..BackendRequirements::default()
                }
            ),
            -1
        );
        assert_eq!(
            backend_score(
                SolverFamily::Z3,
                supported,
                VerificationTask::Property,
                BackendRequirements {
                    unsat_cores: true,
                    ..BackendRequirements::default()
                }
            ),
            -1
        );
        assert_eq!(
            backend_score(
                SolverFamily::Z3,
                supported,
                VerificationTask::Property,
                BackendRequirements {
                    bags: true,
                    ..BackendRequirements::default()
                }
            ),
            -20
        );
        assert_eq!(
            backend_score(
                SolverFamily::Z3,
                supported,
                VerificationTask::Property,
                BackendRequirements {
                    sequences: true,
                    ..BackendRequirements::default()
                }
            ),
            -10
        );
        assert_eq!(
            backend_score(
                SolverFamily::Z3,
                supported,
                VerificationTask::Chc,
                BackendRequirements::for_task(VerificationTask::Chc)
            ),
            50
        );
        assert_eq!(
            backend_score(
                SolverFamily::Cvc5,
                SolverCapabilities {
                    native_sequences: true,
                    native_bags: true,
                    unsat_cores: true,
                    ..supported
                },
                VerificationTask::Property,
                BackendRequirements {
                    sequences: true,
                    bags: true,
                    ..BackendRequirements::default()
                }
            ),
            140
        );
    }

    #[test]
    fn backend_score_prefers_native_bags_when_requested() {
        let z3 = Z3Backend::capabilities();
        let cvc5_like = SolverCapabilities {
            native_bags: true,
            native_sequences: true,
            unsat_cores: true,
            chc: false,
            ..z3
        };

        let req = BackendRequirements {
            bags: true,
            ..BackendRequirements::default()
        };

        assert!(
            backend_score(
                SolverFamily::Cvc5,
                cvc5_like,
                VerificationTask::Property,
                req
            ) > backend_score(SolverFamily::Z3, z3, VerificationTask::Property, req)
        );
    }

    #[test]
    fn backend_score_keeps_chc_on_z3_by_default() {
        let z3 = Z3Backend::capabilities();
        let cvc5_like = SolverCapabilities { chc: true, ..z3 };

        let req = BackendRequirements::for_task(VerificationTask::Chc);

        assert!(
            backend_score(SolverFamily::Z3, z3, VerificationTask::Chc, req)
                > backend_score(SolverFamily::Cvc5, cvc5_like, VerificationTask::Chc, req)
        );
    }

    #[test]
    fn cvc5_backend_context_reuses_term_manager() {
        let a = Cvc5Backend::context_new();
        let b = Cvc5Backend::context_new();
        let x = Cvc5Backend::int_var(&a, "x");
        let y = Cvc5Backend::int_var(&b, "y");
        let sum = Cvc5Backend::int_add(&a, &[&x, &y]);
        assert!(sum.expect("integer sum").sort().is_integer());
    }

    #[test]
    fn cvc5_thread_cleanup_releases_context_and_datatype_caches() {
        set_active_solver_family(SolverFamily::Cvc5).unwrap();
        let first = Cvc5Backend::context_new();
        let cached_names = Rc::downgrade(&first.named_constants);
        let second = Cvc5Backend::context_new();
        assert!(Rc::ptr_eq(&first.named_constants, &second.named_constants));
        let map = super::super::smt::map_option_sort(&crate::ir::types::IRType::Int).unwrap();
        let cached_map = Rc::downgrade(&map);
        let tuple = super::super::smt::tuple_sort(&[crate::ir::types::IRType::Int]).unwrap();
        let cached_tuple = Rc::downgrade(&tuple);
        let enumeration = super::super::smt::enum_sort(
            "TeardownEnum",
            &[crate::ir::types::IRVariant::simple("Ready")],
        )
        .unwrap();
        let cached_enum = Rc::downgrade(&enumeration);
        let record = super::super::smt::record_sort(
            "TeardownRecord",
            &[crate::ir::types::IRRecordField {
                name: "value".into(),
                ty: crate::ir::types::IRType::Int,
            }],
        )
        .unwrap();
        let cached_record = Rc::downgrade(&record);
        drop(first);
        assert!(
            cached_names.upgrade().is_some(),
            "live caller lost its state"
        );
        drop(second);
        drop(map);
        drop(tuple);
        drop(enumeration);
        drop(record);
        clear_cvc5_thread_state();
        assert!(
            cached_names.upgrade().is_none(),
            "native context outlives the native teardown callback"
        );
        assert!(
            cached_map.upgrade().is_none(),
            "native map cache survived teardown"
        );
        assert!(
            cached_tuple.upgrade().is_none(),
            "native tuple cache survived teardown"
        );
        assert!(
            cached_enum.upgrade().is_none(),
            "native enum cache survived teardown"
        );
        assert!(
            cached_record.upgrade().is_none(),
            "native record cache survived teardown"
        );
        set_active_solver_family(SolverFamily::Z3).unwrap();
    }

    #[test]
    fn cvc5_models_keep_native_state_alive_when_thread_caches_are_drained() {
        let ctx = Cvc5Backend::context_new();
        let names = Rc::downgrade(&ctx.named_constants);
        let x = Cvc5Backend::int_var(&ctx, "retained_model_value");
        let solver = AbideSolver::<Cvc5Backend>::new();
        solver.assert(Cvc5Backend::int_eq(
            &ctx,
            &x,
            &Cvc5Backend::int_lit(&ctx, 7),
        ));
        assert_eq!(solver.check(), SatResult::Sat);
        let model = solver.get_model().expect("checked SAT model");
        drop(solver);
        drop(ctx);
        clear_cvc5_thread_state();
        assert!(names.upgrade().is_some(), "model lost its native owner");
        assert_eq!(Cvc5Backend::model_eval_int(&model, &x).unwrap(), Some(7));
        drop(model);
        assert!(
            names.upgrade().is_none(),
            "released model leaked its context"
        );
    }

    #[test]
    fn cvc5_backend_basic_sat() {
        let ctx = Cvc5Backend::context_new();
        let x = Cvc5Backend::int_var(&ctx, "x");
        let zero = Cvc5Backend::int_lit(&ctx, 0);
        let gt = Cvc5Backend::int_gt(&ctx, &x, &zero);
        let solver = AbideSolver::<Cvc5Backend>::new();
        solver.assert(&gt);
        assert_eq!(solver.check(), SatResult::Sat);
    }

    #[test]
    fn z3_backend_int_lit() {
        let ctx = Z3Backend::context_new();
        let five = Z3Backend::int_lit(&ctx, 5);
        let three = Z3Backend::int_lit(&ctx, 3);
        let sum = Z3Backend::int_add(&ctx, &[&five, &three]);
        let eight = Z3Backend::int_lit(&ctx, 8);
        let eq = Z3Backend::int_eq(&ctx, &sum, &eight);
        let solver = AbideSolver::<Z3Backend>::new();
        solver.assert(&eq);
        assert_eq!(solver.check(), SatResult::Sat);
    }

    #[test]
    fn z3_backend_push_pop() {
        let ctx = Z3Backend::context_new();
        let solver = AbideSolver::<Z3Backend>::new();
        let x = Z3Backend::bool_var(&ctx, "x");
        solver.assert(&x);
        assert_eq!(solver.check(), SatResult::Sat);

        solver.push();
        solver.assert(Z3Backend::bool_not(&ctx, &x));
        assert_eq!(solver.check(), SatResult::Unsat);
        solver.pop();

        // After pop, only x is asserted — should be SAT again
        assert_eq!(solver.check(), SatResult::Sat);
    }

    #[test]
    fn runtime_backend_defaults_to_z3() {
        set_active_solver_family(SolverFamily::Z3).unwrap();
        let solver = AbideSolver::<RuntimeBackend>::new();
        assert_eq!(solver.family(), SolverFamily::Z3);
    }

    #[test]
    fn runtime_backend_can_switch_to_cvc5() {
        set_active_solver_family(SolverFamily::Cvc5).unwrap();
        let ctx = RuntimeBackend::context_new();
        let gt = RuntimeBackend::int_gt(
            &ctx,
            &RuntimeBackend::int_lit(&ctx, 4),
            &RuntimeBackend::int_lit(&ctx, 3),
        );
        let solver = AbideSolver::<RuntimeBackend>::new();
        assert_eq!(solver.family(), SolverFamily::Cvc5);
        solver.assert(&gt);
        assert_eq!(solver.check(), SatResult::Sat);
        set_active_solver_family(SolverFamily::Z3).unwrap();
    }

    fn with_runtime_family<T>(family: SolverFamily, f: impl FnOnce(&RuntimeContext) -> T) -> T {
        set_active_solver_family(family).unwrap();
        let ctx = RuntimeBackend::context_new();
        let result = f(&ctx);
        set_active_solver_family(SolverFamily::Z3).unwrap();
        result
    }

    #[test]
    fn runtime_int_arithmetic_arities_agree_across_backends() {
        for family in [SolverFamily::Z3, SolverFamily::Cvc5] {
            with_runtime_family(family, |ctx| {
                let lit = |n| RuntimeBackend::int_lit(ctx, n);
                let seven = lit(7);
                let two = lit(2);
                let one = lit(1);
                let cases = [
                    (RuntimeBackend::int_add(ctx, &[]), 0),
                    (RuntimeBackend::int_mul(ctx, &[]), 1),
                    (RuntimeBackend::int_add(ctx, &[&seven]), 7),
                    (RuntimeBackend::int_mul(ctx, &[&seven]), 7),
                    (RuntimeBackend::int_sub(ctx, &[&seven]), 7),
                    (RuntimeBackend::int_neg(ctx, &seven), -7),
                    (RuntimeBackend::int_add(ctx, &[&seven, &two, &one]), 10),
                    (RuntimeBackend::int_sub(ctx, &[&seven, &two, &one]), 4),
                    (RuntimeBackend::int_mul(ctx, &[&seven, &two, &one]), 14),
                ];
                for (actual, expected) in cases {
                    let solver = AbideSolver::<RuntimeBackend>::new();
                    solver.assert(RuntimeBackend::bool_not(
                        ctx,
                        &RuntimeBackend::int_eq(ctx, &actual, &lit(expected)),
                    ));
                    assert_eq!(
                        solver.check(),
                        SatResult::Unsat,
                        "{family:?}: expected {expected}"
                    );
                }
            });
        }
    }

    #[test]
    fn runtime_real_arithmetic_arities_agree_across_backends() {
        for family in [SolverFamily::Z3, SolverFamily::Cvc5] {
            with_runtime_family(family, |ctx| {
                let lit = |n| RuntimeBackend::real_val(ctx, n, 1);
                let seven = lit(7);
                let two = lit(2);
                let one = lit(1);
                let cases = [
                    (RuntimeBackend::real_add(ctx, &[]), 0),
                    (RuntimeBackend::real_mul(ctx, &[]), 1),
                    (RuntimeBackend::real_add(ctx, &[&seven]), 7),
                    (RuntimeBackend::real_mul(ctx, &[&seven]), 7),
                    (RuntimeBackend::real_sub(ctx, &[&seven]), 7),
                    (RuntimeBackend::real_sub(ctx, &[&lit(0), &seven]), -7),
                    (RuntimeBackend::real_add(ctx, &[&seven, &two, &one]), 10),
                    (RuntimeBackend::real_sub(ctx, &[&seven, &two, &one]), 4),
                    (RuntimeBackend::real_mul(ctx, &[&seven, &two, &one]), 14),
                ];
                for (actual, expected) in cases {
                    let solver = AbideSolver::<RuntimeBackend>::new();
                    solver.assert(RuntimeBackend::bool_not(
                        ctx,
                        &RuntimeBackend::real_eq(ctx, &actual, &lit(expected)),
                    ));
                    assert_eq!(
                        solver.check(),
                        SatResult::Unsat,
                        "{family:?}: expected {expected}"
                    );
                }
            });
        }
    }

    #[test]
    fn runtime_wrappers_project_scalar_dynamic_values_for_each_backend() {
        for family in [SolverFamily::Z3, SolverFamily::Cvc5] {
            with_runtime_family(family, |ctx| {
                let bool_dyn =
                    RuntimeBackend::dynamic_from_bool(ctx, &RuntimeBackend::bool_const(ctx, true));
                let projected_bool = bool_dyn.as_bool().expect("dynamic bool should project");
                assert_eq!(projected_bool.as_bool(), Some(true));
                assert!(!projected_bool.to_string().is_empty());
                let false_bool =
                    RuntimeBackend::dynamic_from_bool(ctx, &RuntimeBackend::bool_const(ctx, false));
                let projected_false_bool = false_bool
                    .as_bool()
                    .expect("dynamic false bool should project");
                assert_eq!(projected_false_bool.as_bool(), Some(false));

                let int_dyn =
                    RuntimeBackend::dynamic_from_int(ctx, &RuntimeBackend::int_lit(ctx, 42));
                let projected_int = int_dyn.as_int().expect("dynamic int should project");
                assert_eq!(projected_int.as_i64(), Some(42));
                assert!(projected_int.to_string().contains("42"));

                let real_dyn =
                    RuntimeBackend::dynamic_from_real(ctx, &RuntimeBackend::real_val(ctx, 3, 2));
                let projected_real = real_dyn.as_real().expect("dynamic real should project");
                assert!(!projected_real.to_string().is_empty());
                assert!(!real_dyn.to_string().is_empty());

                let array = RuntimeBackend::array_const_array(
                    ctx,
                    &RuntimeBackend::int_sort(ctx),
                    &RuntimeBackend::dynamic_from_bool(
                        ctx,
                        &RuntimeBackend::bool_const(ctx, false),
                    ),
                );
                assert!(!array.to_string().is_empty());
            });
        }
    }

    #[test]
    fn runtime_model_eval_covers_scalar_dynamic_and_array_values_for_each_backend() {
        for family in [SolverFamily::Z3, SolverFamily::Cvc5] {
            with_runtime_family(family, |ctx| {
                let solver = AbideSolver::<RuntimeBackend>::new();
                let b = RuntimeBackend::bool_var(ctx, "runtime_model_b");
                let i = RuntimeBackend::int_var(ctx, "runtime_model_i");
                let r = RuntimeBackend::real_var(ctx, "runtime_model_r");
                let array = RuntimeBackend::array_const_array(
                    ctx,
                    &RuntimeBackend::int_sort(ctx),
                    &RuntimeBackend::dynamic_from_bool(
                        ctx,
                        &RuntimeBackend::bool_const(ctx, false),
                    ),
                );
                let stored = RuntimeBackend::array_store(
                    ctx,
                    &array,
                    &RuntimeBackend::dynamic_from_int(ctx, &RuntimeBackend::int_lit(ctx, 1)),
                    &RuntimeBackend::dynamic_from_bool(ctx, &RuntimeBackend::bool_const(ctx, true)),
                );
                let dynamic_i = RuntimeBackend::dynamic_from_int(ctx, &i);

                solver.assert(RuntimeBackend::bool_eq(
                    ctx,
                    &b,
                    &RuntimeBackend::bool_const(ctx, true),
                ));
                solver.assert(RuntimeBackend::int_eq(
                    ctx,
                    &i,
                    &RuntimeBackend::int_lit(ctx, 42),
                ));
                solver.assert(RuntimeBackend::real_eq(
                    ctx,
                    &r,
                    &RuntimeBackend::real_val(ctx, 3, 2),
                ));
                assert_eq!(solver.check(), SatResult::Sat);

                let model = solver.get_model().expect("runtime model");
                let evaluated_bool = model.eval(&b, true).expect("bool eval");
                assert_eq!(evaluated_bool.as_bool(), Some(true));
                let evaluated_int = model.eval(&i, true).expect("int eval");
                assert_eq!(evaluated_int.as_i64(), Some(42));
                let evaluated_real = model.eval(&r, true).expect("real eval");
                assert!(!evaluated_real.to_string().is_empty());
                let evaluated_dynamic = model.eval(&dynamic_i, true).expect("dynamic eval");
                let evaluated_dynamic_int =
                    evaluated_dynamic.as_int().expect("dynamic int projection");
                assert_eq!(evaluated_dynamic_int.as_i64(), Some(42));
                let evaluated_array = model.eval(&stored, true).expect("array eval");
                assert!(!evaluated_array.to_string().is_empty());
            });
        }
    }

    #[test]
    fn runtime_backend_model_eval_facade_returns_concrete_values_for_each_backend() {
        for family in [SolverFamily::Z3, SolverFamily::Cvc5] {
            with_runtime_family(family, |ctx| {
                let solver = RuntimeBackend::solver_new(ctx).expect("backend test operation");
                let b = RuntimeBackend::bool_var(ctx, "runtime_facade_b");
                let b_true = RuntimeBackend::bool_var(ctx, "runtime_facade_b_true");
                let i = RuntimeBackend::int_var(ctx, "runtime_facade_i");
                let d = RuntimeBackend::dynamic_from_int(ctx, &i);

                solver
                    .solver_assert(&RuntimeBackend::bool_eq(
                        ctx,
                        &b,
                        &RuntimeBackend::bool_const(ctx, false),
                    ))
                    .expect("backend test operation");
                solver
                    .solver_assert(&RuntimeBackend::bool_eq(
                        ctx,
                        &b_true,
                        &RuntimeBackend::bool_const(ctx, true),
                    ))
                    .expect("backend test operation");
                solver
                    .solver_assert(&RuntimeBackend::int_eq(
                        ctx,
                        &i,
                        &RuntimeBackend::int_lit(ctx, 42),
                    ))
                    .expect("backend test operation");
                assert_eq!(
                    solver.solver_check().expect("backend test operation"),
                    SatResult::Sat
                );

                let model = solver
                    .solver_get_model()
                    .expect("backend test operation")
                    .expect("runtime model");
                assert_eq!(
                    RuntimeBackend::model_eval_bool(&model, &b).expect("successful model read"),
                    Some(false)
                );
                assert_eq!(
                    RuntimeBackend::model_eval_bool(&model, &b_true)
                        .expect("successful model read"),
                    Some(true)
                );
                assert_eq!(
                    RuntimeBackend::model_eval_int(&model, &i).expect("successful model read"),
                    Some(42)
                );
                let dynamic_value = RuntimeBackend::model_eval_dynamic(&model, &d)
                    .expect("successful model read")
                    .expect("dynamic value");
                assert!(dynamic_value.contains("42"));
            });
        }
    }

    #[test]
    fn runtime_solver_lifecycle_forwards_push_pop_and_timeout_for_each_backend() {
        for family in [SolverFamily::Z3, SolverFamily::Cvc5] {
            with_runtime_family(family, |ctx| {
                let solver = RuntimeBackend::solver_new(ctx).expect("backend test operation");
                solver
                    .solver_set_timeout(321)
                    .expect("backend test operation");
                match &solver {
                    RuntimeBackend::Z3(backend) => assert_eq!(backend.timeout_ms.get(), 321),
                    RuntimeBackend::Cvc5(backend) => assert_eq!(backend.timeout_ms.get(), 321),
                }

                let flag = RuntimeBackend::bool_var(ctx, "runtime_lifecycle_flag");
                solver.solver_assert(&flag).expect("backend test operation");
                assert_eq!(
                    solver.solver_check().expect("backend test operation"),
                    SatResult::Sat
                );

                solver.solver_push().expect("backend test operation");
                solver
                    .solver_assert(&RuntimeBackend::bool_not(ctx, &flag))
                    .expect("backend test operation");
                assert_eq!(
                    solver.solver_check().expect("backend test operation"),
                    SatResult::Unsat
                );

                solver.solver_pop().expect("backend test operation");
                assert_eq!(
                    solver.solver_check().expect("backend test operation"),
                    SatResult::Sat
                );
            });
        }
    }

    #[test]
    fn runtime_backend_forwards_bool_int_and_real_variadic_ops_for_each_backend() {
        for family in [SolverFamily::Z3, SolverFamily::Cvc5] {
            with_runtime_family(family, |ctx| {
                let bool_and = RuntimeBackend::bool_and(
                    ctx,
                    &[
                        &RuntimeBackend::bool_const(ctx, true),
                        &RuntimeBackend::bool_const(ctx, true),
                    ],
                );
                let bool_or = RuntimeBackend::bool_or(
                    ctx,
                    &[
                        &RuntimeBackend::bool_const(ctx, false),
                        &RuntimeBackend::bool_const(ctx, true),
                    ],
                );

                let int_add = RuntimeBackend::int_add(
                    ctx,
                    &[
                        &RuntimeBackend::int_lit(ctx, 2),
                        &RuntimeBackend::int_lit(ctx, 3),
                    ],
                );
                let int_sub = RuntimeBackend::int_sub(
                    ctx,
                    &[
                        &RuntimeBackend::int_lit(ctx, 9),
                        &RuntimeBackend::int_lit(ctx, 4),
                    ],
                );
                let int_mul = RuntimeBackend::int_mul(
                    ctx,
                    &[
                        &RuntimeBackend::int_lit(ctx, 3),
                        &RuntimeBackend::int_lit(ctx, 4),
                    ],
                );

                let real_add = RuntimeBackend::real_add(
                    ctx,
                    &[
                        &RuntimeBackend::real_val(ctx, 1, 2),
                        &RuntimeBackend::real_val(ctx, 3, 2),
                    ],
                );
                let real_sub = RuntimeBackend::real_sub(
                    ctx,
                    &[
                        &RuntimeBackend::real_val(ctx, 5, 2),
                        &RuntimeBackend::real_val(ctx, 1, 2),
                    ],
                );
                let real_mul = RuntimeBackend::real_mul(
                    ctx,
                    &[
                        &RuntimeBackend::real_val(ctx, 2, 1),
                        &RuntimeBackend::real_val(ctx, 3, 2),
                    ],
                );
                let solver = RuntimeBackend::solver_new(ctx).expect("backend test operation");
                solver
                    .solver_assert(&RuntimeBackend::bool_eq(
                        ctx,
                        &bool_and,
                        &RuntimeBackend::bool_const(ctx, true),
                    ))
                    .expect("backend test operation");
                solver
                    .solver_assert(&RuntimeBackend::bool_eq(
                        ctx,
                        &bool_or,
                        &RuntimeBackend::bool_const(ctx, true),
                    ))
                    .expect("backend test operation");
                solver
                    .solver_assert(&RuntimeBackend::int_eq(
                        ctx,
                        &int_add,
                        &RuntimeBackend::int_lit(ctx, 5),
                    ))
                    .expect("backend test operation");
                solver
                    .solver_assert(&RuntimeBackend::int_eq(
                        ctx,
                        &int_sub,
                        &RuntimeBackend::int_lit(ctx, 5),
                    ))
                    .expect("backend test operation");
                solver
                    .solver_assert(&RuntimeBackend::int_eq(
                        ctx,
                        &int_mul,
                        &RuntimeBackend::int_lit(ctx, 12),
                    ))
                    .expect("backend test operation");
                solver
                    .solver_assert(&RuntimeBackend::real_eq(
                        ctx,
                        &real_add,
                        &RuntimeBackend::real_val(ctx, 2, 1),
                    ))
                    .expect("backend test operation");
                solver
                    .solver_assert(&RuntimeBackend::real_eq(
                        ctx,
                        &real_sub,
                        &RuntimeBackend::real_val(ctx, 2, 1),
                    ))
                    .expect("backend test operation");
                solver
                    .solver_assert(&RuntimeBackend::real_eq(
                        ctx,
                        &real_mul,
                        &RuntimeBackend::real_val(ctx, 3, 1),
                    ))
                    .expect("backend test operation");
                assert_eq!(
                    solver.solver_check().expect("backend test operation"),
                    SatResult::Sat
                );
            });
        }
    }

    #[test]
    fn runtime_backend_forwards_sort_names_and_array_dynamic_projection_for_each_backend() {
        for family in [SolverFamily::Z3, SolverFamily::Cvc5] {
            with_runtime_family(family, |ctx| {
                let int_sort = RuntimeBackend::int_sort(ctx);
                let bool_sort = RuntimeBackend::bool_sort(ctx);
                let array_sort = RuntimeBackend::array_sort(ctx, &int_sort, &bool_sort);

                let domain = RuntimeBackend::sort_array_domain(ctx, &array_sort)
                    .expect("array domain should be present");
                let range = RuntimeBackend::sort_array_range(ctx, &array_sort)
                    .expect("array range should be present");
                assert_eq!(RuntimeBackend::sort_to_string(ctx, &int_sort), "Int");
                assert_eq!(RuntimeBackend::sort_to_string(ctx, &bool_sort), "Bool");
                assert_eq!(
                    RuntimeBackend::sort_to_string(ctx, &domain),
                    RuntimeBackend::sort_to_string(ctx, &int_sort)
                );
                assert_eq!(
                    RuntimeBackend::sort_to_string(ctx, &range),
                    RuntimeBackend::sort_to_string(ctx, &bool_sort)
                );
                assert!(!RuntimeBackend::sort_to_string(ctx, &array_sort).is_empty());

                let array = RuntimeBackend::array_const_array(
                    ctx,
                    &int_sort,
                    &RuntimeBackend::dynamic_from_bool(
                        ctx,
                        &RuntimeBackend::bool_const(ctx, false),
                    ),
                );
                let array_dynamic = RuntimeBackend::dynamic_from_array(ctx, &array);
                let projected_array =
                    RuntimeBackend::dynamic_as_array(ctx, &array_dynamic).expect("array dynamic");
                assert!(!projected_array.to_string().is_empty());
            });
        }
    }

    #[test]
    fn runtime_collection_lambda_is_an_array_with_exact_select_and_free_scope() {
        for family in [SolverFamily::Z3, SolverFamily::Cvc5] {
            with_runtime_family(family, |ctx| {
                let sort = RuntimeBackend::int_sort(ctx);
                let x = RuntimeBackend::dynamic_const(ctx, "lambda_index", &sort);
                let free = RuntimeBackend::dynamic_const(ctx, "lambda_free", &sort);
                let xi = RuntimeBackend::dynamic_as_int(ctx, &x).unwrap();
                let fi = RuntimeBackend::dynamic_as_int(ctx, &free).unwrap();
                let body = RuntimeBackend::int_add(ctx, &[&xi, &fi]);
                let array = RuntimeBackend::lambda(
                    ctx,
                    &[&x],
                    &RuntimeBackend::dynamic_from_int(ctx, &body),
                );
                assert!(
                    RuntimeBackend::sort_array_domain(
                        ctx,
                        &RuntimeBackend::array_get_sort(ctx, &array)
                    )
                    .is_some(),
                    "{family:?}: lambda must be an array"
                );
                let selected = RuntimeBackend::array_select(ctx, &array, &x);
                let selected = RuntimeBackend::dynamic_as_int(ctx, &selected).unwrap();
                let equal = RuntimeBackend::int_eq(ctx, &selected, &body);
                let check = |formula: &RuntimeBool, expected| {
                    let solver = RuntimeBackend::solver_new(ctx).expect("backend test operation");
                    solver
                        .solver_set_timeout(5000)
                        .expect("backend test operation");
                    solver
                        .solver_assert(formula)
                        .expect("backend test operation");
                    assert_eq!(
                        solver.solver_check().expect("backend test operation"),
                        expected,
                        "{family:?}"
                    );
                };
                check(&RuntimeBackend::bool_not(ctx, &equal), SatResult::Unsat);
                // Binding the captured free value outside the array term must
                // bind its defining expression too, not a detached axiom.
                let all_free_equal = RuntimeBackend::forall(ctx, &[&free], &equal);
                check(
                    &RuntimeBackend::bool_not(ctx, &all_free_equal),
                    SatResult::Unsat,
                );
                check(&RuntimeBackend::int_eq(ctx, &selected, &xi), SatResult::Sat);
                check(
                    &RuntimeBackend::bool_not(ctx, &RuntimeBackend::int_eq(ctx, &selected, &xi)),
                    SatResult::Sat,
                );
                let zero = RuntimeBackend::int_lit(ctx, 0);
                let one = RuntimeBackend::int_lit(ctx, 1);
                let zero_d = RuntimeBackend::dynamic_from_int(ctx, &zero);
                let one_d = RuntimeBackend::dynamic_from_int(ctx, &one);
                let stored = RuntimeBackend::array_store(ctx, &array, &one_d, &zero_d);
                let at_zero = RuntimeBackend::dynamic_as_int(
                    ctx,
                    &RuntimeBackend::array_select(ctx, &stored, &zero_d),
                )
                .unwrap();
                let exact = RuntimeBackend::int_eq(ctx, &at_zero, &fi);
                check(&RuntimeBackend::bool_not(ctx, &exact), SatResult::Unsat);
                check(&exact, SatResult::Sat);
                let quantified = RuntimeBackend::forall(ctx, &[&free], &exact);
                check(
                    &RuntimeBackend::bool_not(ctx, &quantified),
                    SatResult::Unsat,
                );

                let zeros = RuntimeBackend::lambda(ctx, &[&x], &zero_d);
                let expected = RuntimeBackend::array_const_array(ctx, &sort, &zero_d);
                let extensional = RuntimeBackend::array_eq(ctx, &zeros, expected.clone());
                check(
                    &RuntimeBackend::bool_not(ctx, &extensional),
                    SatResult::Unsat,
                );
                // Passing arrays through an opaque function retains their
                // definitions; read normalization alone cannot prove this.
                let array_sort = RuntimeBackend::array_get_sort(ctx, &zeros);
                let observer =
                    RuntimeBackend::func_decl_new(ctx, "array_observer", &[&array_sort], &sort);
                let observe = |array| {
                    RuntimeBackend::func_decl_apply(
                        ctx,
                        &observer,
                        &[&RuntimeBackend::dynamic_from_array(ctx, array)],
                    )
                };
                let observed_equal =
                    RuntimeBackend::dynamic_eq(ctx, &observe(&zeros), &observe(&expected));
                check(
                    &RuntimeBackend::bool_not(ctx, &observed_equal),
                    SatResult::Unsat,
                );

                // Scalar witnesses must evaluate the same defined array as
                // assertions, including after an unrelated store.
                let witness = RuntimeBackend::solver_new(ctx).expect("backend test operation");
                witness
                    .solver_set_timeout(5000)
                    .expect("backend test operation");
                witness
                    .solver_assert(&RuntimeBackend::int_eq(
                        ctx,
                        &fi,
                        &RuntimeBackend::int_lit(ctx, 3),
                    ))
                    .expect("backend test operation");
                witness
                    .solver_assert(&exact)
                    .expect("backend test operation");
                assert_eq!(
                    witness.solver_check().expect("backend test operation"),
                    SatResult::Sat
                );
                let model = witness
                    .solver_get_model()
                    .expect("backend test operation")
                    .unwrap();
                assert_eq!(
                    RuntimeBackend::model_eval_int(&model, &at_zero)
                        .expect("successful model read"),
                    Some(3)
                );
                let incremental = RuntimeBackend::solver_new(ctx).expect("backend test operation");
                incremental
                    .solver_set_timeout(5000)
                    .expect("backend test operation");
                for _ in 0..2 {
                    incremental.solver_push().expect("backend test operation");
                    incremental
                        .solver_assert(&RuntimeBackend::bool_not(ctx, &exact))
                        .expect("backend test operation");
                    assert_eq!(
                        incremental.solver_check().expect("backend test operation"),
                        SatResult::Unsat,
                        "{family:?}: definition must survive reuse after pop"
                    );
                    incremental.solver_pop().expect("backend test operation");
                    incremental.solver_push().expect("backend test operation");
                    incremental
                        .solver_assert(&RuntimeBackend::bool_not(ctx, &observed_equal))
                        .expect("backend test operation");
                    assert_eq!(
                        incremental.solver_check().expect("backend test operation"),
                        SatResult::Unsat
                    );
                    incremental.solver_pop().expect("backend test operation");
                }
            });
        }
    }

    #[test]
    fn runtime_quantifiers_bind_constants_without_capturing_free_or_nested_variables() {
        for family in [SolverFamily::Z3, SolverFamily::Cvc5] {
            with_runtime_family(family, |ctx| {
                let sort = RuntimeBackend::int_sort(ctx);
                let x = RuntimeBackend::dynamic_const(ctx, "scope_x", &sort);
                let y = RuntimeBackend::dynamic_const(ctx, "scope_y", &sort);
                let free = RuntimeBackend::dynamic_const(ctx, "scope_free", &sort);
                let xi = RuntimeBackend::dynamic_as_int(ctx, &x).unwrap();
                let yi = RuntimeBackend::dynamic_as_int(ctx, &y).unwrap();
                let fi = RuntimeBackend::dynamic_as_int(ctx, &free).unwrap();
                let check = |formula: &RuntimeBool, expected| {
                    let solver = RuntimeBackend::solver_new(ctx).expect("backend test operation");
                    solver
                        .solver_assert(formula)
                        .expect("backend test operation");
                    assert_eq!(
                        solver.solver_check().expect("backend test operation"),
                        expected,
                        "{family:?}"
                    );
                };
                let all_equal_free =
                    RuntimeBackend::forall(ctx, &[&x], &RuntimeBackend::int_eq(ctx, &xi, &fi));
                check(&all_equal_free, SatResult::Unsat);
                let some_greater_free =
                    RuntimeBackend::exists(ctx, &[&x], &RuntimeBackend::int_gt(ctx, &xi, &fi));
                check(&some_greater_free, SatResult::Sat);
                let inner =
                    RuntimeBackend::exists(ctx, &[&y], &RuntimeBackend::int_gt(ctx, &yi, &xi));
                let nested = RuntimeBackend::forall(ctx, &[&x], &inner);
                check(&RuntimeBackend::bool_not(ctx, &nested), SatResult::Unsat);
                // A separately quantified occurrence of x must not capture the free x
                // used outside that binder, even if both originated from the same term.
                let inner_x =
                    RuntimeBackend::exists(ctx, &[&x], &RuntimeBackend::int_gt(ctx, &xi, &yi));
                let body = RuntimeBackend::bool_and(
                    ctx,
                    &[&inner_x, &RuntimeBackend::int_eq(ctx, &xi, &fi)],
                );
                let outer = RuntimeBackend::forall(ctx, &[&x], &body);
                check(&outer, SatResult::Unsat);
            });
        }
    }

    #[test]
    fn runtime_backend_forwards_quantifiers_functions_datatypes_and_params_for_each_backend() {
        for family in [SolverFamily::Z3, SolverFamily::Cvc5] {
            with_runtime_family(family, |ctx| {
                let int_sort = RuntimeBackend::int_sort(ctx);
                let bool_sort = RuntimeBackend::bool_sort(ctx);
                let bound = RuntimeBackend::dynamic_bound_var(ctx, "runtime_adv_x", &int_sort);
                let bound_int = RuntimeBackend::dynamic_as_int(ctx, &bound).expect("bound int");
                let body = RuntimeBackend::int_eq(ctx, &bound_int, &bound_int);
                let forall = RuntimeBackend::forall(ctx, &[&bound], &body);
                let exists = RuntimeBackend::exists(ctx, &[&bound], &body);
                let lambda = RuntimeBackend::lambda(
                    ctx,
                    &[&bound],
                    &RuntimeBackend::dynamic_from_int(ctx, &bound_int),
                );
                let lambda_sort = RuntimeBackend::array_get_sort(ctx, &lambda);
                assert!(!RuntimeBackend::sort_to_string(ctx, &lambda_sort).is_empty());

                let solver = RuntimeBackend::solver_new(ctx).expect("backend test operation");
                solver
                    .solver_assert(&forall)
                    .expect("backend test operation");
                solver
                    .solver_assert(&exists)
                    .expect("backend test operation");
                assert_eq!(
                    solver.solver_check().expect("backend test operation"),
                    SatResult::Sat
                );

                let func = RuntimeBackend::func_decl_new(
                    ctx,
                    "runtime_advanced_func",
                    &[&int_sort],
                    &bool_sort,
                );
                assert_eq!(
                    RuntimeBackend::func_decl_name(ctx, &func),
                    "runtime_advanced_func"
                );
                let applied = RuntimeBackend::func_decl_apply(
                    ctx,
                    &func,
                    &[&RuntimeBackend::dynamic_from_int(
                        ctx,
                        &RuntimeBackend::int_lit(ctx, 1),
                    )],
                );
                assert!(RuntimeBackend::dynamic_as_bool(ctx, &applied).is_some());

                let datatype = RuntimeBackend::datatype_builder_finish(
                    ctx,
                    RuntimeBackend::datatype_builder_variant(
                        ctx,
                        RuntimeBackend::datatype_builder_new(ctx, "RuntimeAdvancedOption"),
                        "Some",
                        vec![(
                            "value",
                            RuntimeBackend::datatype_accessor_sort(ctx, int_sort.clone()),
                        )],
                    ),
                )
                .expect("valid test datatype");
                assert_eq!(datatype.variants.len(), 1);
                assert_eq!(datatype.variants[0].name, "Some");
                assert_eq!(
                    RuntimeBackend::func_decl_name(ctx, &datatype.variants[0].constructor),
                    "Some"
                );

                let mut params = RuntimeBackend::params_new();
                RuntimeBackend::params_set_bool(&mut params, "runtime-bool", true);
                RuntimeBackend::params_set_u32(&mut params, "runtime-timeout", 17);
                RuntimeBackend::params_set_symbol(&mut params, "runtime-engine", "default");
                match &params {
                    RuntimeParams::Z3(_) => assert!(!format!("{params:?}").is_empty()),
                    RuntimeParams::Cvc5(params) => {
                        assert_eq!(params.values.get("runtime-bool"), Some(&"true".to_owned()));
                        assert_eq!(params.values.get("runtime-timeout"), Some(&"17".to_owned()));
                        assert_eq!(
                            params.values.get("runtime-engine"),
                            Some(&"default".to_owned())
                        );
                    }
                }
            });
        }
    }

    #[test]
    fn z3_backend_quantifier() {
        // forall x: Int. x >= 0 OR x < 0 (tautology)
        let ctx = Z3Backend::context_new();
        let x = Z3Backend::dynamic_from_int(&ctx, &Z3Backend::int_var(&ctx, "x"));
        let x_int = Z3Backend::dynamic_as_int(&ctx, &x).unwrap();
        let zero = Z3Backend::int_lit(&ctx, 0);
        let ge = Z3Backend::int_ge(&ctx, &x_int, &zero);
        let lt = Z3Backend::int_lt(&ctx, &x_int, &zero);
        let body = Z3Backend::bool_or(&ctx, &[&ge, &lt]);
        let q = Z3Backend::forall(&ctx, &[&x], &body);

        let solver = AbideSolver::<Z3Backend>::new();
        // Assert the negation — should be UNSAT (the forall is a tautology)
        solver.assert(Z3Backend::bool_not(&ctx, &q));
        assert_eq!(solver.check(), SatResult::Unsat);
    }
}

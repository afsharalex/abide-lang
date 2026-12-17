//! SMT solver facade — the single point of backend contact for the verify module.
//!
//! Every other file in verify/ imports solver types from here, never from `z3::`
//! directly. All operations dispatch through the `SolverBackend` trait
//! (implemented by `Z3Backend` in `solver.rs`), ensuring a future backend swap
//! only touches solver.rs.

#![allow(clippy::needless_borrows_for_generic_args)]

use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap};
use std::rc::Rc;

use crate::ir::types::{IRBinOp, IRUnOp};

use super::solver::{self, ActiveBackend, SolverBackend, SolverFamily};

// ── Type re-exports from solver ─────────────────────────────────────
// All solver types used by verify/ are re-exported here so no other file
// needs `use z3::` or `use super::solver::` directly.

// AST types used pervasively as value types throughout verify/
pub use super::solver::{Array, Bool, Dynamic, Float, Int, Real};

// Sort, function declarations, solver parameters
pub use super::solver::{FuncDecl, Params, Sort};

// Model for counterexample extraction
pub use super::solver::Model;

// ADT construction (used by context.rs)
pub use super::solver::{DatatypeAccessor, DatatypeBuilder, DatatypeSort};

// CHC solving result type (used by ic3.rs)
pub use super::solver::ChcResult;

// Ast trait (needed by downstream files for trait method access)
pub use super::solver::Ast;

// Solver-independent result type and solver wrapper
pub use super::solver::{SatResult, SolverLimits};

/// Concrete solver wrapper (always uses the active backend from solver.rs).
pub type AbideSolver = solver::AbideSolver<ActiveBackend>;

use crate::ir::types::{IRType, IRVariant};

/// Shorthand for the active backend to reduce verbosity.
type AB = ActiveBackend;

thread_local! {
    static ACTIVE_BACKEND_CONTEXT: RefCell<Option<(SolverFamily, <AB as SolverBackend>::Context)>> =
        const { RefCell::new(None) };
    static MAP_OPTION_SORT_CACHE: RefCell<HashMap<(SolverFamily, String), Rc<DatatypeSort>>> =
        RefCell::new(HashMap::new());
    static TUPLE_SORT_CACHE: RefCell<HashMap<(SolverFamily, String), Rc<DatatypeSort>>> =
        RefCell::new(HashMap::new());
    static RECORD_SORT_CACHE: RefCell<HashMap<(SolverFamily, String), Rc<DatatypeSort>>> =
        RefCell::new(HashMap::new());
    static ENUM_SORT_CACHE: RefCell<HashMap<(SolverFamily, String), Rc<DatatypeSort>>> =
        RefCell::new(HashMap::new());
    static NESTED_GROUPS: RefCell<BTreeSet<String>> = const { RefCell::new(BTreeSet::new()) };
    static NESTED_IN_PROGRAM: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// Payload enum definitions of the program being verified, by name. A
    /// recursive occurrence of an enum is lowered to a field-less reference;
    /// this is where the reference is resolved to the definition.
    static ENUM_DEFINITIONS: RefCell<HashMap<String, Vec<IRVariant>>> =
        RefCell::new(HashMap::new());
    /// Enums whose sorts are under construction.
    static ENUM_SORTS_IN_PROGRESS: RefCell<BTreeSet<String>> =
        const { RefCell::new(BTreeSet::new()) };
    /// Placeholder sorts for enums under construction that occur inside a
    /// sequence field of their own group.
    static ENUM_SORT_PLACEHOLDERS: RefCell<HashMap<String, Sort>> =
        RefCell::new(HashMap::new());
}

fn with_backend_context<R>(f: impl FnOnce(&<AB as SolverBackend>::Context) -> R) -> R {
    ACTIVE_BACKEND_CONTEXT.with(|cell| {
        let family = AB::family();
        let needs_refresh = {
            let borrow = cell.borrow();
            !matches!(borrow.as_ref(), Some((current, _)) if *current == family)
        };
        if needs_refresh {
            *cell.borrow_mut() = Some((family, AB::context_new()));
        }
        let borrow = cell.borrow();
        let (_, ctx) = borrow.as_ref().expect("backend context initialized");
        f(ctx)
    })
}

/// Drain native handles while the native library's TLS is still alive.
pub(super) fn clear_native_thread_state() {
    let _ = MAP_OPTION_SORT_CACHE.try_with(|cache| cache.borrow_mut().clear());
    let _ = TUPLE_SORT_CACHE.try_with(|cache| cache.borrow_mut().clear());
    let _ = RECORD_SORT_CACHE.try_with(|cache| cache.borrow_mut().clear());
    let _ = NESTED_GROUPS.try_with(|groups| groups.borrow_mut().clear());
    let _ = NESTED_IN_PROGRAM.try_with(|flag| flag.set(false));
    let _ = ENUM_SORT_CACHE.try_with(|cache| cache.borrow_mut().clear());
    let _ = ACTIVE_BACKEND_CONTEXT.try_with(|cell| cell.borrow_mut().take());
}

macro_rules! backend {
    ($method:ident $(, $arg:expr )* $(,)?) => {
        with_backend_context(|ctx| AB::$method(ctx $(, $arg )*))
    };
}

// ── Backend-neutral AST helper traits ───────────────────────────────

/// Backend-neutral boolean AST operations.
///
/// Verify/ code previously relied on Z3 inherent methods like
/// `Bool::from_bool`, `Bool::new_const`, `b.not()`, and `b.implies(c)`.
/// These traits keep the call-site ergonomics while routing through
/// the active backend instead of assuming Z3-specific APIs.
pub trait BoolAstExt: Sized {
    fn from_bool(val: bool) -> Self;
    fn new_const<S: AsRef<str>>(name: S) -> Self;
    fn and(args: &[&Self]) -> Self;
    fn or(args: &[&Self]) -> Self;
    fn xor(a: &Self, b: &Self) -> Self;
    fn not(&self) -> Self;
    fn implies(&self, rhs: &Self) -> Self;
    fn eq(&self, rhs: Self) -> Self;
}

impl BoolAstExt for Bool {
    fn from_bool(val: bool) -> Self {
        backend!(bool_const, val)
    }

    fn new_const<S: AsRef<str>>(name: S) -> Self {
        backend!(bool_var, name.as_ref())
    }

    fn and(args: &[&Self]) -> Self {
        backend!(bool_and, args)
    }

    fn or(args: &[&Self]) -> Self {
        backend!(bool_or, args)
    }

    fn xor(a: &Self, b: &Self) -> Self {
        backend!(bool_xor, a, b)
    }

    fn not(&self) -> Self {
        backend!(bool_not, self)
    }

    fn implies(&self, rhs: &Self) -> Self {
        backend!(bool_implies, self, rhs)
    }

    fn eq(&self, rhs: Self) -> Self {
        backend!(bool_eq, self, &rhs)
    }
}

/// Backend-neutral integer AST operations.
pub trait IntAstExt: Sized {
    fn from_i64(val: i64) -> Self;
    fn new_const<S: AsRef<str>>(name: S) -> Self;
    fn eq(&self, rhs: Self) -> Bool;
    fn lt(&self, rhs: Self) -> Bool;
    fn le(&self, rhs: Self) -> Bool;
    fn gt(&self, rhs: Self) -> Bool;
    fn ge(&self, rhs: Self) -> Bool;
}

impl IntAstExt for Int {
    fn from_i64(val: i64) -> Self {
        backend!(int_lit, val)
    }

    fn new_const<S: AsRef<str>>(name: S) -> Self {
        backend!(int_var, name.as_ref())
    }

    fn eq(&self, rhs: Self) -> Bool {
        backend!(int_eq, self, &rhs)
    }

    fn lt(&self, rhs: Self) -> Bool {
        backend!(int_lt, self, &rhs)
    }

    fn le(&self, rhs: Self) -> Bool {
        backend!(int_le, self, &rhs)
    }

    fn gt(&self, rhs: Self) -> Bool {
        backend!(int_gt, self, &rhs)
    }

    fn ge(&self, rhs: Self) -> Bool {
        backend!(int_ge, self, &rhs)
    }
}

/// Backend-neutral real AST comparison operations.
pub trait RealAstExt: Sized {
    fn eq(&self, rhs: Self) -> Bool;
    fn lt(&self, rhs: Self) -> Bool;
    fn le(&self, rhs: Self) -> Bool;
    fn gt(&self, rhs: Self) -> Bool;
    fn ge(&self, rhs: Self) -> Bool;
}

impl RealAstExt for Real {
    fn eq(&self, rhs: Self) -> Bool {
        backend!(real_eq, self, &rhs)
    }

    fn lt(&self, rhs: Self) -> Bool {
        backend!(real_lt, self, &rhs)
    }

    fn le(&self, rhs: Self) -> Bool {
        backend!(real_le, self, &rhs)
    }

    fn gt(&self, rhs: Self) -> Bool {
        backend!(real_gt, self, &rhs)
    }

    fn ge(&self, rhs: Self) -> Bool {
        backend!(real_ge, self, &rhs)
    }
}

/// Backend-neutral sort constructors.
pub trait SortExt: Sized {
    fn int() -> Self;
    fn bool() -> Self;
    fn real() -> Self;
}

impl SortExt for Sort {
    fn int() -> Self {
        backend!(int_sort)
    }

    fn bool() -> Self {
        backend!(bool_sort)
    }

    fn real() -> Self {
        backend!(real_sort)
    }
}

/// Backend-neutral function declaration helpers.
pub trait FuncDeclExt {
    fn name(&self) -> String;
}

impl FuncDeclExt for FuncDecl {
    fn name(&self) -> String {
        backend!(func_decl_name, self)
    }
}

// ── Boolean combinators ─────────────────────────────────────────────

/// Conjunction of boolean expressions.
pub fn bool_and(args: &[&Bool]) -> Bool {
    backend!(bool_and, args)
}

/// Disjunction of boolean expressions.
pub fn bool_or(args: &[&Bool]) -> Bool {
    backend!(bool_or, args)
}

/// Negation.
pub fn bool_not(b: &Bool) -> Bool {
    backend!(bool_not, b)
}

/// Implication: a => b.
pub fn bool_implies(a: &Bool, b: &Bool) -> Bool {
    backend!(bool_implies, a, b)
}

/// Boolean constant (true/false).
pub fn bool_const(val: bool) -> Bool {
    backend!(bool_const, val)
}

/// Named boolean variable.
pub fn bool_named(name: &str) -> Bool {
    backend!(bool_var, name)
}

/// Exclusive or.
pub fn bool_xor(a: &Bool, b: &Bool) -> Bool {
    backend!(bool_xor, a, b)
}

/// Backend-neutral boolean if-then-else.
pub fn bool_ite(cond: &Bool, then_val: &Bool, else_val: &Bool) -> Bool {
    backend!(bool_ite, cond, then_val, else_val)
}

/// Backend-neutral boolean equality.
pub fn bool_eq(a: &Bool, b: &Bool) -> Bool {
    backend!(bool_eq, a, b)
}

// ── Integer helpers ─────────────────────────────────────────────────

/// Integer literal.
pub fn int_lit(n: i64) -> Int {
    backend!(int_lit, n)
}

/// Named integer variable.
pub fn int_const(name: &str) -> Int {
    backend!(int_var, name)
}

/// Named integer variable (AST-level helper).
pub fn int_named(name: &str) -> Int {
    backend!(int_var, name)
}

/// Sum of integer expressions.
pub fn int_add(args: &[&Int]) -> Int {
    backend!(int_add, args)
}

/// Difference of integer expressions.
pub fn int_sub(args: &[&Int]) -> Int {
    backend!(int_sub, args)
}

/// Backend-neutral integer if-then-else.
pub fn int_ite(cond: &Bool, then_val: &Int, else_val: &Int) -> Int {
    backend!(int_ite, cond, then_val, else_val)
}

/// Backend-neutral integer equality.
pub fn int_eq(a: &Int, b: &Int) -> Bool {
    backend!(int_eq, a, b)
}

/// Backend-neutral integer less-than.
pub fn int_lt(a: &Int, b: &Int) -> Bool {
    backend!(int_lt, a, b)
}

/// Backend-neutral integer less-than-or-equal.
pub fn int_le(a: &Int, b: &Int) -> Bool {
    backend!(int_le, a, b)
}

/// Backend-neutral integer greater-than.
pub fn int_gt(a: &Int, b: &Int) -> Bool {
    backend!(int_gt, a, b)
}

/// Backend-neutral integer greater-than-or-equal.
pub fn int_ge(a: &Int, b: &Int) -> Bool {
    backend!(int_ge, a, b)
}

/// Backend-neutral real if-then-else.
pub fn real_ite(cond: &Bool, then_val: &Real, else_val: &Real) -> Real {
    backend!(real_ite, cond, then_val, else_val)
}

/// Backend-neutral real equality.
pub fn real_eq(a: &Real, b: &Real) -> Bool {
    backend!(real_eq, a, b)
}

/// Backend-neutral real less-than.
pub fn real_lt(a: &Real, b: &Real) -> Bool {
    backend!(real_lt, a, b)
}

/// Backend-neutral real less-than-or-equal.
pub fn real_le(a: &Real, b: &Real) -> Bool {
    backend!(real_le, a, b)
}

/// Backend-neutral real greater-than.
pub fn real_gt(a: &Real, b: &Real) -> Bool {
    backend!(real_gt, a, b)
}

/// Backend-neutral real greater-than-or-equal.
pub fn real_ge(a: &Real, b: &Real) -> Bool {
    backend!(real_ge, a, b)
}

/// Lift an integer SMT term into the real sort.
pub fn int_to_real(i: &Int) -> Real {
    backend!(int_to_real, i)
}

/// Floor a real toward negative infinity (SMT-LIB `to_int`).
pub fn real_to_int(r: &Real) -> Int {
    backend!(real_to_int, r)
}

/// Euclidean real remainder (`%`): `a - |b| * floor(a / |b|)`, in `[0, |b|)`,
/// matching the integer `%` and the simulator's exact-rational remainder.
pub fn real_mod(a: &Real, b: &Real) -> Real {
    let zero = backend!(real_val, 0, 1);
    let neg_b = backend!(real_sub, &[&zero, b]);
    let nonneg = backend!(real_ge, b, &zero);
    let abs_b = backend!(real_ite, &nonneg, b, &neg_b);
    let floor_q = backend!(real_to_int, &backend!(real_div, a, &abs_b));
    let q_real = backend!(int_to_real, &floor_q);
    let scaled = backend!(real_mul, &[&abs_b, &q_real]);
    backend!(real_sub, &[a, &scaled])
}

/// IEEE-754 magnitude of a `float`.
pub fn float_abs(a: &Float) -> Float {
    backend!(float_abs, a)
}

/// Round a `float` toward negative infinity to an integral value.
pub fn float_floor(a: &Float) -> Float {
    backend!(float_floor, a)
}

/// Exact Euclidean remainder rounded once to binary64 (nearest, ties to even).
/// For finite operands, IEEE remainder is exact. If negative, adding |b| gives
/// the exact Euclidean result with one rounding; otherwise it is already exact.
/// Keep a rounded endpoint equal to |b| and normalize exact zero to +0.
/// Nonfinite operands produce NaN. Call-site definedness rejects either zero
/// divisor; the total SMT primitive must not make such calls valid.
pub fn float_rem(a: &Float, b: &Float) -> Float {
    let zero = backend!(float_lit, 0.0);
    let abs_b = float_abs(b);
    let ieee = backend!(float_ieee_rem, a, b);
    let remainder = float_ite(&float_lt(&ieee, &zero), &float_add(&ieee, &abs_b), &ieee);
    let normalized = float_ite(&float_eq(&remainder, &zero), &zero, &remainder);
    // IEEE remainder returns a for finite a and infinite b; Abide explicitly
    // returns NaN for any nonfinite operand. NaN/infinite a already gives NaN.
    let finite_divisor = float_lt(&abs_b, &backend!(float_lit, f64::INFINITY));
    float_ite(&finite_divisor, &normalized, &backend!(float_lit, f64::NAN))
}

// ── Quantifiers ─────────────────────────────────────────────────────

/// Universal quantifier: forall bound. body.
pub fn forall(bound: &[&Dynamic], body: &Bool) -> Bool {
    backend!(forall, bound, body)
}

/// Existential quantifier: exists bound. body.
pub fn exists(bound: &[&Dynamic], body: &Bool) -> Bool {
    backend!(exists, bound, body)
}

/// Lambda array: lambda bound. body.
pub fn lambda(bound: &[&Dynamic], body: &Dynamic) -> Array {
    backend!(lambda, bound, body)
}

// ── Dynamic/ADT helpers ─────────────────────────────────────────────

/// Create a fresh Dynamic constant with a unique name.
pub fn dynamic_fresh(prefix: &str, sort: &Sort) -> Dynamic {
    backend!(dynamic_fresh, prefix, sort)
}

/// Integer sort helper.
pub fn sort_int() -> Sort {
    backend!(int_sort)
}

/// Boolean sort helper.
pub fn sort_bool() -> Sort {
    backend!(bool_sort)
}

/// Real sort helper.
pub fn sort_real() -> Sort {
    backend!(real_sort)
}

/// Create a named Dynamic constant.
pub fn dynamic_const(name: &str, sort: &Sort) -> Dynamic {
    backend!(dynamic_const, name, sort)
}

/// Create a named Dynamic term suitable for solver quantifier/lambda binders.
pub fn dynamic_bound_var(name: &str, sort: &Sort) -> Dynamic {
    backend!(dynamic_bound_var, name, sort)
}

/// Wrap a Bool as Dynamic.
pub fn bool_to_dynamic(b: &Bool) -> Dynamic {
    backend!(dynamic_from_bool, b)
}

/// Wrap an Int as Dynamic.
pub fn int_to_dynamic(i: &Int) -> Dynamic {
    backend!(dynamic_from_int, i)
}

/// Wrap a Real as Dynamic.
pub fn real_to_dynamic(r: &Real) -> Dynamic {
    backend!(dynamic_from_real, r)
}

/// Wrap an Array as Dynamic.
pub fn array_to_dynamic(a: &Array) -> Dynamic {
    backend!(dynamic_from_array, a)
}

/// Create a constant array (all elements have the same value).
pub fn const_array(domain: &Sort, default: &Dynamic) -> Array {
    backend!(array_const_array, domain, default)
}

/// Backend-neutral array if-then-else.
pub fn array_ite(cond: &Bool, then_val: &Array, else_val: &Array) -> Array {
    backend!(array_ite, cond, then_val, else_val)
}

/// Backend-neutral dynamic if-then-else.
pub fn dynamic_ite(cond: &Bool, then_val: &Dynamic, else_val: &Dynamic) -> Dynamic {
    backend!(dynamic_ite, cond, then_val, else_val)
}

/// Backend-neutral dynamic equality.
pub fn dynamic_eq(a: &Dynamic, b: &Dynamic) -> Bool {
    backend!(dynamic_eq, a, b)
}

/// Attempt to view a dynamic term as Bool.
pub fn dynamic_as_bool(d: &Dynamic) -> Option<Bool> {
    backend!(dynamic_as_bool, d)
}

/// Attempt to view a dynamic term as Int.
pub fn dynamic_as_int(d: &Dynamic) -> Option<Int> {
    backend!(dynamic_as_int, d)
}

/// Attempt to view a dynamic term as Real.
pub fn dynamic_as_real(d: &Dynamic) -> Option<Real> {
    backend!(dynamic_as_real, d)
}

/// Cast a Dynamic to a binary64 `float`, if it has float sort.
pub fn dynamic_as_float(d: &Dynamic) -> Option<Float> {
    backend!(dynamic_as_float, d)
}

/// Read the `f64` value of a (model-evaluated) float numeral.
pub fn float_as_f64(f: &Float) -> f64 {
    backend!(float_as_f64, f)
}

/// Attempt to view a dynamic term as Array.
pub fn dynamic_as_array(d: &Dynamic) -> Option<Array> {
    backend!(dynamic_as_array, d)
}

/// Return the sort of a dynamic term.
pub fn dynamic_sort(d: &Dynamic) -> Sort {
    backend!(dynamic_get_sort, d)
}

/// Return a backend-neutral string name for a sort.
pub fn sort_name(s: &Sort) -> String {
    backend!(sort_to_string, s)
}

/// Backend-neutral array equality.
pub fn array_eq(a: &Array, b: &Array) -> Bool {
    backend!(array_eq, a, b.clone())
}

/// Create a new function declaration.
pub fn func_decl(name: &str, domain: &[&Sort], range: &Sort) -> FuncDecl {
    backend!(func_decl_new, name, domain, range)
}

/// Return the backend-neutral display name for a function declaration.
pub fn func_decl_name(f: &FuncDecl) -> String {
    backend!(func_decl_name, f)
}

/// Apply a function declaration to dynamic arguments.
pub fn func_decl_apply(f: &FuncDecl, args: &[&Dynamic]) -> Dynamic {
    backend!(func_decl_apply, f, args)
}

/// Create a datatype builder.
pub fn datatype_builder(name: &str) -> DatatypeBuilder {
    backend!(datatype_builder_new, name)
}

/// Add a variant to a datatype builder.
pub fn datatype_builder_variant(
    builder: DatatypeBuilder,
    name: &str,
    fields: Vec<(&str, DatatypeAccessor)>,
) -> DatatypeBuilder {
    backend!(datatype_builder_variant, builder, name, fields)
}

/// Finish a datatype builder.
pub fn datatype_builder_finish(builder: DatatypeBuilder) -> Result<DatatypeSort, String> {
    solver::checked(AB::family(), "datatype", || {
        backend!(datatype_builder_finish, builder)
    })
    .map_err(String::from)
}

/// Construct a datatype field accessor from a sort.
pub fn datatype_accessor_sort(sort: Sort) -> DatatypeAccessor {
    backend!(datatype_accessor_sort, sort)
}

/// Construct a field accessor that names a datatype of the group being built.
pub fn datatype_accessor_datatype(name: &str) -> DatatypeAccessor {
    backend!(datatype_accessor_datatype, name)
}

/// Finish datatypes that may refer to one another.
pub fn datatype_builder_finish_group(
    builders: Vec<DatatypeBuilder>,
) -> Result<Vec<DatatypeSort>, String> {
    solver::checked(AB::family(), "datatype", || {
        backend!(datatype_builder_finish_group, builders)
    })
    .map_err(String::from)
}

pub(super) fn uses_nested_collections() -> bool {
    NESTED_IN_PROGRAM.with(std::cell::Cell::get)
}

/// Replace the payload enum definitions used to resolve enum references.
/// Called when the verification context of a program is built.
pub fn set_enum_definitions(definitions: HashMap<String, Vec<IRVariant>>) {
    NESTED_IN_PROGRAM.with(|flag| flag.set(false));
    ENUM_DEFINITIONS.with(|slot| *slot.borrow_mut() = definitions);
}

fn enum_definition(name: &str) -> Option<Vec<IRVariant>> {
    ENUM_DEFINITIONS.with(|slot| slot.borrow().get(name).cloned())
}

/// Whether values of an enum type are datatype values: the type carries
/// payload fields, or it is a reference to a payload enum by name.
pub fn enum_has_payload(ty: &IRType) -> bool {
    match ty {
        IRType::Enum { name, .. } => {
            ty.has_variant_fields()
                || ENUM_DEFINITIONS.with(|slot| slot.borrow().contains_key(name))
        }
        _ => false,
    }
}

/// Stop at each nominal enum. Its declaration is traversed separately by
/// the group search, which keeps mutually recursive branches finite.
fn linked_enums<'a>(ty: &'a IRType, links: &mut Vec<(&'a str, &'a [IRVariant])>) {
    match ty {
        IRType::Enum { name, variants } => links.push((name, variants)),
        IRType::Refinement { base, .. } => linked_enums(base, links),
        IRType::Seq { element } => linked_enums(element, links),
        IRType::Map { value, .. } => linked_enums(value, links),
        IRType::Record { fields, .. } => {
            for field in fields {
                linked_enums(&field.ty, links);
            }
        }
        IRType::Tuple { elements } => {
            for element in elements {
                linked_enums(element, links);
            }
        }
        _ => {}
    }
}

/// Whether a type mentions one of `members` anywhere inside it.
fn mentions_enum(ty: &IRType, members: &[&str], visiting: &mut BTreeSet<String>) -> bool {
    match ty {
        IRType::Enum { name, variants } => {
            if members.contains(&name.as_str()) {
                return true;
            }
            if !visiting.insert(name.clone()) {
                return false;
            }
            resolved_enum_definition(name, variants)
                .iter()
                .flat_map(|variant| &variant.fields)
                .any(|field| mentions_enum(&field.ty, members, visiting))
        }
        IRType::Record { fields, .. } => fields
            .iter()
            .any(|field| mentions_enum(&field.ty, members, visiting)),
        IRType::Tuple { elements } => elements
            .iter()
            .any(|element| mentions_enum(element, members, visiting)),
        IRType::Set { element } | IRType::Seq { element } => {
            mentions_enum(element, members, visiting)
        }
        IRType::Map { key, value } => {
            mentions_enum(key, members, visiting) || mentions_enum(value, members, visiting)
        }
        IRType::Fn { param, result } => {
            mentions_enum(param, members, visiting) || mentions_enum(result, members, visiting)
        }
        IRType::Refinement { base, .. } => mentions_enum(base, members, visiting),
        IRType::Int
        | IRType::Bool
        | IRType::String
        | IRType::Identity
        | IRType::Real
        | IRType::Float
        | IRType::Entity { .. } => false,
    }
}

/// Collect the ancillary datatypes on paths back into a recursive group.
/// Products need their constructors and projections in this group. A map
/// needs its optional entry datatype here too: its array range is a forward
/// reference to None | Some(value), preserving absence at every depth.
#[derive(Default)]
struct RecursiveFields<'a> {
    by_name: std::collections::BTreeMap<String, &'a IRType>,
    through_sequence: bool,
    through_map: bool,
}

impl<'a> RecursiveFields<'a> {
    fn collect(&mut self, ty: &'a IRType, members: &[&str]) -> Result<bool, String> {
        let recursive = match ty {
            IRType::Enum { name, .. } if members.contains(&name.as_str()) => true,
            IRType::Refinement { base, .. } => self.collect(base, members)?,
            IRType::Seq { element } => {
                let rec = self.collect(element, members)?;
                self.through_sequence |= rec;
                rec
            }
            IRType::Map { key, value } => {
                if mentions_enum(key, members, &mut BTreeSet::new()) {
                    return Err(crate::messages::recursive_enum_through_container(
                        members[0],
                    ));
                }
                let rec = self.collect(value, members)?;
                self.through_map |= rec;
                if rec {
                    self.register(option_name(value), ty)?;
                }
                rec
            }
            IRType::Record { fields, .. } => {
                let mut rec = false;
                for field in fields {
                    rec |= self.collect(&field.ty, members)?;
                }
                rec
            }
            IRType::Tuple { elements } => {
                let mut rec = false;
                for element in elements {
                    rec |= self.collect(element, members)?;
                }
                rec
            }
            _ => {
                for member in members {
                    if mentions_enum(ty, &[member], &mut BTreeSet::new()) {
                        return Err(crate::messages::recursive_enum_through_container(member));
                    }
                }
                false
            }
        };
        if recursive && matches!(ty, IRType::Tuple { .. } | IRType::Record { .. }) {
            self.register(product_name(ty), ty)?;
        }
        Ok(recursive)
    }

    fn register(&mut self, name: String, ty: &'a IRType) -> Result<(), String> {
        if self
            .by_name
            .insert(name.clone(), ty)
            .is_some_and(|previous| field_key(previous) != field_key(ty))
        {
            return Err(format!("conflicting recursive datatypes named `{name}`"));
        }
        Ok(())
    }

    fn target(&self, ty: &IRType, members: &[&str]) -> Option<String> {
        match ty {
            IRType::Refinement { base, .. } => self.target(base, members),
            IRType::Enum { name, .. } if members.contains(&name.as_str()) => Some(name.clone()),
            IRType::Record { .. } | IRType::Tuple { .. } if !self.by_name.is_empty() => {
                let name = product_name(ty);
                self.by_name.contains_key(&name).then_some(name)
            }
            _ => None,
        }
    }

    fn accessor(&self, ty: &IRType, members: &[&str]) -> Result<DatatypeAccessor, String> {
        if let Some(target) = self.target(ty, members) {
            return Ok(datatype_accessor_datatype(&target));
        }
        Ok(datatype_accessor_sort(ir_type_to_sort(ty)?))
    }

    fn builders(&self, members: &[&str]) -> Result<Vec<DatatypeBuilder>, String> {
        let mut builders = Vec::new();
        for (name, ty) in &self.by_name {
            if let IRType::Map { value, .. } = ty {
                let builder = datatype_builder_variant(datatype_builder(name), "None", vec![]);
                builders.push(datatype_builder_variant(
                    builder,
                    "Some",
                    vec![("value", self.accessor(value, members)?)],
                ));
                continue;
            }
            let (constructor, fields): (_, Vec<_>) = match ty {
                IRType::Record { fields, .. } => (
                    "Record",
                    fields.iter().map(|f| (f.name.clone(), &f.ty)).collect(),
                ),
                IRType::Tuple { elements } => (
                    "Tuple",
                    elements
                        .iter()
                        .enumerate()
                        .map(|(i, t)| (format!("field{i}"), t))
                        .collect(),
                ),
                _ => return Err("expected recursive product".into()),
            };
            let accessors = fields
                .iter()
                .map(|(field, t)| Ok((field.as_str(), self.accessor(t, members)?)))
                .collect::<Result<Vec<_>, String>>()?;
            builders.push(datatype_builder_variant(
                datatype_builder(name),
                constructor,
                accessors,
            ));
        }
        Ok(builders)
    }
}

// The solver sees the same nominal enum whether lowering supplied its full
// definition or a shallow back-reference. Refinements restrict that carrier.
fn carrier_key(ty: &IRType) -> String {
    match ty {
        IRType::Refinement { base, .. } => carrier_key(base),
        IRType::Enum { name, variants } => {
            format!("enum {name}:{:?}", resolved_enum_definition(name, variants))
        }
        IRType::Record { name, fields } => record_key(name, fields),
        IRType::Tuple { elements } => tuple_key(elements),
        IRType::Seq { element } => format!("seq {}", carrier_key(element)),
        IRType::Map { key, value } => format!("map {}{}", component_key(key), component_key(value)),
        _ => format!("{ty:?}"),
    }
}

// Delimit components without repeatedly escaping nested keys.
fn component_key(ty: &IRType) -> String {
    let key = carrier_key(ty);
    format!("{}:{key}", key.len())
}

fn record_key(name: &str, fields: &[crate::ir::types::IRRecordField]) -> String {
    let fields = fields
        .iter()
        .map(|f| format!("{}:{}", f.name, component_key(&f.ty)))
        .collect::<String>();
    format!("record {name}:{fields}")
}

fn tuple_key(elements: &[IRType]) -> String {
    let fields = elements.iter().map(component_key).collect::<String>();
    format!("tuple {fields}")
}

// Entry constructors are shared by maps with the same value carrier,
// regardless of the key sort. Keep their cache keys separate from products.
fn field_key(ty: &IRType) -> String {
    match ty {
        IRType::Map { value, .. } => option_key(value),
        _ => carrier_key(ty),
    }
}
fn option_key(value: &IRType) -> String {
    format!("entry {}", carrier_key(value))
}
fn option_name(value: &IRType) -> String {
    format!("MapValOption_{}", stable_hash_hex(&option_key(value)))
}

fn product_name(ty: &IRType) -> String {
    let kind = if matches!(ty, IRType::Record { .. }) {
        "Record"
    } else {
        "Tuple"
    };
    format!("{kind}Val_{}", stable_hash_hex(&carrier_key(ty)))
}

/// The definition to use for an enum seen with these variants.
pub(super) fn resolved_enum_definition(name: &str, variants: &[IRVariant]) -> Vec<IRVariant> {
    enum_definition(name).unwrap_or_else(|| variants.to_vec())
}

/// The enums that must be declared together with `root`: those it reaches
/// through fields, products and sequence elements that reach it back. `root` is
/// first.
fn recursive_enum_group(root: &str, definition: &[IRVariant]) -> Vec<(String, Vec<IRVariant>)> {
    fn reachable(
        name: &str,
        definition: &[IRVariant],
        known: &mut HashMap<String, Vec<IRVariant>>,
    ) -> BTreeSet<String> {
        let mut seen = BTreeSet::new();
        let mut pending = vec![(name.to_owned(), definition.to_vec())];
        while let Some((current, current_definition)) = pending.pop() {
            known
                .entry(current)
                .or_insert_with(|| current_definition.clone());
            let mut links = Vec::new();
            for field in current_definition
                .iter()
                .flat_map(|variant| &variant.fields)
            {
                linked_enums(&field.ty, &mut links);
            }
            for (target, inline) in links {
                if seen.insert(target.to_owned()) {
                    let target_definition = known
                        .get(target)
                        .cloned()
                        .unwrap_or_else(|| resolved_enum_definition(target, inline));
                    pending.push((target.to_owned(), target_definition));
                }
            }
        }
        seen
    }

    let mut known = HashMap::new();
    known.insert(root.to_owned(), definition.to_vec());
    let from_root = reachable(root, definition, &mut known);
    let mut group = vec![(root.to_owned(), definition.to_vec())];
    for member in from_root {
        if member == root {
            continue;
        }
        let member_definition = known[&member].clone();
        if reachable(&member, &member_definition, &mut known).contains(root) {
            group.push((member, member_definition));
        }
    }
    group
}

/// Marks enums as under construction until dropped.
struct EnumSortsInProgress(Vec<String>);

impl EnumSortsInProgress {
    fn enter(names: Vec<String>) -> Result<Self, String> {
        ENUM_SORTS_IN_PROGRESS.with(|slot| {
            let mut active = slot.borrow_mut();
            if let Some(name) = names.iter().find(|name| active.contains(*name)) {
                return Err(crate::messages::recursive_enum_through_container(name));
            }
            active.extend(names.iter().cloned());
            Ok(Self(names))
        })
    }
}

impl Drop for EnumSortsInProgress {
    fn drop(&mut self) {
        let _ = ENUM_SORTS_IN_PROGRESS.try_with(|slot| {
            if let Ok(mut active) = slot.try_borrow_mut() {
                for name in &self.0 {
                    active.remove(name);
                }
            }
        });
        let _ = ENUM_SORT_PLACEHOLDERS.try_with(|slot| {
            if let Ok(mut placeholders) = slot.try_borrow_mut() {
                for name in &self.0 {
                    placeholders.remove(name);
                }
            }
        });
    }
}

fn stable_hash_hex(s: &str) -> String {
    use std::hash::{Hash, Hasher};
    let mut hasher = std::collections::hash_map::DefaultHasher::new();
    s.hash(&mut hasher);
    format!("{:016x}", hasher.finish())
}

pub fn map_option_sort(value_ty: &IRType) -> Result<Rc<DatatypeSort>, String> {
    let family = AB::family();
    let key = format!("{value_ty:?}");
    MAP_OPTION_SORT_CACHE.with(|cache| {
        if let Some(found) = cache.borrow().get(&(family, key.clone())) {
            return Ok(Rc::clone(found));
        }

        let value_sort = ir_type_to_sort(value_ty)?;
        // Resolving the value may have declared its entry in a recursive group.
        if let Some(found) = cache.borrow().get(&(family, option_key(value_ty))) {
            return Ok(Rc::clone(found));
        }
        let name = format!("MapValOption_{}", stable_hash_hex(&key));
        let builder = datatype_builder_variant(datatype_builder(&name), "None", vec![]);
        let builder = datatype_builder_variant(
            builder,
            "Some",
            vec![("value", datatype_accessor_sort(value_sort))],
        );
        let sort = Rc::new(datatype_builder_finish(builder)?);
        cache.borrow_mut().insert((family, key), Rc::clone(&sort));
        Ok(sort)
    })
}

pub fn seq_sort(element_ty: &IRType) -> Result<Sort, String> {
    Ok({
        let sort = ir_type_to_sort(element_ty)?;
        backend!(seq_sort, &sort)
    })
}

pub fn tuple_sort(elements: &[IRType]) -> Result<Rc<DatatypeSort>, String> {
    let family = AB::family();
    // A refinement constrains values of its carrier. It cannot change
    // the product sort when a raw tuple is checked at a typed boundary.
    let sorts = elements
        .iter()
        .map(ir_type_to_sort)
        .collect::<Result<Vec<_>, _>>()?;
    let key = format!("{:?}", sorts.iter().map(sort_name).collect::<Vec<_>>());
    TUPLE_SORT_CACHE.with(|cache| {
        // Resolving the children can build this tuple inside a recursive group.
        if let Some(found) = cache.borrow().get(&(family, tuple_key(elements))) {
            return Ok(Rc::clone(found));
        }
        if let Some(found) = cache.borrow().get(&(family, key.clone())) {
            return Ok(Rc::clone(found));
        }

        let name = format!("TupleVal_{}", stable_hash_hex(&key));
        let field_names = (0..elements.len())
            .map(|idx| format!("field{idx}"))
            .collect::<Vec<_>>();
        let field_accessors = sorts
            .into_iter()
            .map(datatype_accessor_sort)
            .collect::<Vec<_>>();
        let field_refs = field_names
            .iter()
            .zip(field_accessors)
            .map(|(name, accessor)| (name.as_str(), accessor))
            .collect::<Vec<_>>();
        let builder = datatype_builder_variant(datatype_builder(&name), "Tuple", field_refs);
        let sort = Rc::new(datatype_builder_finish(builder)?);
        cache.borrow_mut().insert((family, key), Rc::clone(&sort));
        Ok(sort)
    })
}

/// The datatype sort of a payload enum.
///
/// An enum that refers to itself, or to enums that refer back to it, through
/// direct fields, products, sequence elements or map values is declared as
/// one group of recursive datatypes. Recursion through a set element or
/// map key is rejected.
pub fn enum_sort(name: &str, variants: &[IRVariant]) -> Result<Rc<DatatypeSort>, String> {
    let family = AB::family();
    let definition = resolved_enum_definition(name, variants);
    let cache_key = |name: &str, definition: &[IRVariant]| format!("{name}:{definition:?}");
    let cached = |key: &str| {
        ENUM_SORT_CACHE.with(|cache| cache.borrow().get(&(family, key.to_owned())).cloned())
    };
    let key = cache_key(name, &definition);
    if let Some(found) = cached(&key) {
        if NESTED_GROUPS.with(|groups| groups.borrow().contains(&key)) {
            NESTED_IN_PROGRAM.with(|flag| flag.set(true));
        }
        return Ok(found);
    }

    let group = recursive_enum_group(name, &definition);
    let _in_progress =
        EnumSortsInProgress::enter(group.iter().map(|(member, _)| member.clone()).collect())?;
    let members = group
        .iter()
        .map(|(member, _)| member.as_str())
        .collect::<Vec<_>>();
    let mut nested = RecursiveFields::default();
    for field in group
        .iter()
        .flat_map(|(_, definition)| definition)
        .flat_map(|variant| &variant.fields)
    {
        nested.collect(&field.ty, &members)?;
    }
    let _product_guard = EnumSortsInProgress::enter(nested.by_name.keys().cloned().collect())?;
    if nested.through_sequence || nested.through_map {
        // Sequence elements and array ranges need sorts before the group exists.
        ENUM_SORT_PLACEHOLDERS.with(|slot| {
            let mut placeholders = slot.borrow_mut();
            for member in members
                .iter()
                .copied()
                .chain(nested.by_name.keys().map(String::as_str))
            {
                placeholders.insert(member.to_owned(), backend!(datatype_forward_sort, member));
            }
        });
    }
    let mut builders = Vec::with_capacity(group.len() + nested.by_name.len());
    for (member, member_definition) in &group {
        let mut builder = datatype_builder(member);
        for variant in member_definition {
            let fields = variant
                .fields
                .iter()
                .map(|field| {
                    let accessor = nested.accessor(&field.ty, &members)?;
                    Ok((field.name.as_str(), accessor))
                })
                .collect::<Result<Vec<_>, String>>()?;
            builder = datatype_builder_variant(builder, &variant.name, fields);
        }
        builders.push(builder);
    }
    builders.extend(nested.builders(&members)?);
    let expected = builders.len();
    let mut sorts = datatype_builder_finish_group(builders)?;
    if sorts.len() != expected {
        return Err(format!(
            "expected {expected} datatype sorts for enum `{name}`, the solver returned {}",
            sorts.len()
        ));
    }
    for (ty, sort) in nested.by_name.values().zip(sorts.drain(group.len()..)) {
        let cache = match ty {
            IRType::Record { .. } => &RECORD_SORT_CACHE,
            IRType::Map { .. } => &MAP_OPTION_SORT_CACHE,
            _ => &TUPLE_SORT_CACHE,
        };
        cache.with(|cache| {
            cache
                .borrow_mut()
                .insert((family, field_key(ty)), Rc::new(sort));
        });
    }
    let mut root = None;
    for ((member, member_definition), sort) in group.iter().zip(sorts) {
        let sort = Rc::new(sort);
        if nested.through_map || nested.through_sequence {
            NESTED_IN_PROGRAM.with(|flag| flag.set(true));
            NESTED_GROUPS.with(|groups| {
                groups
                    .borrow_mut()
                    .insert(cache_key(member, member_definition))
            });
        }
        ENUM_SORT_CACHE.with(|cache| {
            cache.borrow_mut().insert(
                (family, cache_key(member, member_definition)),
                Rc::clone(&sort),
            );
        });
        if member == name {
            root = Some(sort);
        }
    }
    root.ok_or_else(|| format!("no datatype sort was built for enum `{name}`"))
}

pub fn record_sort(
    name: &str,
    fields: &[crate::ir::types::IRRecordField],
) -> Result<Rc<DatatypeSort>, String> {
    let family = AB::family();
    let key = format!("{name}:{fields:?}");
    RECORD_SORT_CACHE.with(|cache| {
        if let Some(found) = cache.borrow().get(&(family, key.clone())) {
            return Ok(Rc::clone(found));
        }
        let sort_name = format!("RecordVal_{}", stable_hash_hex(&key));
        let accessors = fields
            .iter()
            .map(|field| {
                Ok((
                    field.name.as_str(),
                    datatype_accessor_sort(ir_type_to_sort(&field.ty)?),
                ))
            })
            .collect::<Result<Vec<_>, String>>()?;
        // Resolving a child enum may have built this record in its group.
        if let Some(found) = cache.borrow().get(&(family, record_key(name, fields))) {
            return Ok(Rc::clone(found));
        }
        let builder = datatype_builder_variant(datatype_builder(&sort_name), "Record", accessors);
        let sort = Rc::new(datatype_builder_finish(builder)?);
        cache.borrow_mut().insert((family, key), Rc::clone(&sort));
        Ok(sort)
    })
}

pub fn product_value(ty: &IRType, elements: Vec<SmtValue>) -> Result<SmtValue, String> {
    match ty {
        IRType::Tuple { elements: types } => tuple_value(types, elements),
        IRType::Record { name, fields } => {
            if fields.len() != elements.len() {
                return Err("record arity mismatch".to_owned());
            }
            let sort = record_sort(name, fields)?;
            let args = elements
                .iter()
                .map(SmtValue::to_dynamic)
                .collect::<Vec<_>>();
            Ok(SmtValue::Dynamic(func_decl_apply(
                &sort.variants[0].constructor,
                &args.iter().collect::<Vec<_>>(),
            )))
        }
        _ => Err(format!("product literal with non-product type: {ty:?}")),
    }
}

pub fn product_field(value: &SmtValue, ty: &IRType, field: &str) -> Result<SmtValue, String> {
    if let IRType::Tuple { elements } = ty {
        let index = crate::ir::types::tuple_field_index(field)
            .filter(|index| *index < elements.len())
            .ok_or_else(|| format!("unknown tuple component `{field}`"))?;
        let sort = tuple_sort(elements)?;
        let component = func_decl_apply(&sort.variants[0].accessors[index], &[&value.to_dynamic()]);
        return Ok(dynamic_to_typed_value(component, &elements[index]));
    }
    record_field(value, ty, field)
}

pub fn record_field(value: &SmtValue, ty: &IRType, field: &str) -> Result<SmtValue, String> {
    let IRType::Record { name, fields } = ty else {
        return Err("record projection requires record type".to_owned());
    };
    let index = fields
        .iter()
        .position(|f| f.name == field)
        .ok_or_else(|| format!("unknown field `{field}` in record `{name}`"))?;
    let sort = record_sort(name, fields)?;
    let projected = func_decl_apply(&sort.variants[0].accessors[index], &[&value.to_dynamic()]);
    Ok(dynamic_to_typed_value(projected, &fields[index].ty))
}

// ── Z3 value wrapper ────────────────────────────────────────────────

/// An SMT AST value — wraps the concrete sort variants.
///
/// All Abide expressions compile down to one of these.
#[derive(Debug, Clone)]
pub enum SmtValue {
    /// Int sort — used for int, identity, enum variants (encoded as sequential IDs).
    Int(Int),
    /// Bool sort — direct mapping from Abide Bool.
    Bool(Bool),
    /// Real sort — mathematical reals, including irrational values.
    Real(Real),
    /// IEEE-754 binary64 sort — used for the Abide `float` type (DDR-059).
    /// Distinct from [`SmtValue::Real`]: rounding, NaN, infinities, signed zero.
    Float(Float),
    /// Array sort — used for `Map<K,V>` (store/select), `Set<T>` (characteristic function).
    Array(Array),
    /// Tuple/product value with its structural elements retained for fieldwise equality.
    Tuple {
        value: Dynamic,
        elements: Vec<SmtValue>,
    },
    /// Exact sequence term plus its update operands for guarded read-over-write
    /// reduction. The native term remains authoritative for equality and escape
    /// into arbitrary expressions; no solver axioms or fresh values are added.
    SeqUpdate {
        value: Dynamic,
        original: Box<SmtValue>,
        index: Int,
        replacement: Box<SmtValue>,
    },
    /// Native sequence with exact construction metadata for guarded indexing.
    SeqView {
        value: Dynamic,
        view: Rc<SequenceView>,
    },
    /// Uninterpreted/dynamic sort — used for complex types and array select results.
    Dynamic(Dynamic),
    /// Uninterpreted function — used for lambda encodings.
    /// The function has a definitional axiom asserted on the solver.
    /// Carries (`FuncDecl`, `param_sorts`, `range_sort`) for partial application.
    /// Wrapped in Rc because `FuncDecl` does not implement Clone.
    Func(std::rc::Rc<(FuncDecl, Vec<Sort>, Sort)>),
}

#[derive(Debug, Clone)]
pub enum SequenceView {
    Literal(Vec<SmtValue>),
    Concat(SmtValue, SmtValue),
    Cut {
        source: SmtValue,
        start: Int,
        length: Int,
        valid: Bool,
    },
    Tail(SmtValue),
    Choice(Bool, SmtValue, SmtValue),
}

impl SmtValue {
    /// Extract as Bool. Returns error if wrong variant.
    pub fn as_bool(&self) -> Result<&Bool, String> {
        match self {
            SmtValue::Bool(b) => Ok(b),
            other => Err(format!("type error: expected Bool, got {other:?}")),
        }
    }

    /// Extract as Int. Returns error if wrong variant.
    pub fn as_int(&self) -> Result<&Int, String> {
        match self {
            SmtValue::Int(i) => Ok(i),
            other => Err(format!("type error: expected Int, got {other:?}")),
        }
    }

    /// Extract as Real. Returns error if wrong variant.
    pub fn as_real(&self) -> Result<&Real, String> {
        match self {
            SmtValue::Real(r) => Ok(r),
            other => Err(format!("type error: expected Real, got {other:?}")),
        }
    }

    /// Extract as Array. Returns error if wrong variant.
    pub fn as_array(&self) -> Result<&Array, String> {
        match self {
            SmtValue::Array(a) => Ok(a),
            other => Err(format!("type error: expected Array, got {other:?}")),
        }
    }

    /// Extract the underlying AST as Dynamic (works for any variant).
    pub fn to_dynamic(&self) -> Dynamic {
        match self {
            SmtValue::Int(i) => backend!(dynamic_from_int, i),
            SmtValue::Bool(b) => backend!(dynamic_from_bool, b),
            SmtValue::Real(r) => backend!(dynamic_from_real, r),
            SmtValue::Float(f) => backend!(dynamic_from_float, f),
            SmtValue::Array(a) => backend!(dynamic_from_array, a),
            SmtValue::Tuple { value, .. }
            | SmtValue::SeqUpdate { value, .. }
            | SmtValue::SeqView { value, .. } => value.clone(),
            SmtValue::Dynamic(d) => d.clone(),
            SmtValue::Func(f) => {
                // A function value as Dynamic: create a nullary application
                // (this is a fallback — Func values are normally applied, not coerced)
                backend!(func_decl_apply, &f.0, &[])
            }
        }
    }

    /// Convert to a Bool (for use in assertions).
    /// Int -> Bool via (int != 0), Bool -> Bool, Dynamic -> Bool (sort cast).
    pub fn to_bool(&self) -> Result<Bool, String> {
        match self {
            SmtValue::Bool(b) => Ok(b.clone()),
            SmtValue::Int(i) => {
                let zero = backend!(int_lit, 0);
                Ok(backend!(bool_not, &backend!(int_eq, i, &zero)))
            }
            SmtValue::Dynamic(d) => backend!(dynamic_as_bool, d)
                .ok_or_else(|| format!("type error: cannot convert Dynamic to Bool: {d:?}")),
            other => Err(format!("type error: cannot convert {other:?} to Bool")),
        }
    }
}

fn int_like_dynamic_to_smt_value(d: Dynamic) -> SmtValue {
    if let Some(i) = dynamic_as_int(&d) {
        SmtValue::Int(i)
    } else {
        SmtValue::Dynamic(d)
    }
}

pub fn dynamic_to_typed_value(d: Dynamic, ty: &IRType) -> SmtValue {
    match ty {
        IRType::Bool => dynamic_as_bool(&d).map_or(SmtValue::Dynamic(d), SmtValue::Bool),
        IRType::Int
        | IRType::Identity
        | IRType::String
        | IRType::Enum { .. }
        | IRType::Entity { .. }
        | IRType::Fn { .. } => int_like_dynamic_to_smt_value(d),
        IRType::Tuple { .. } | IRType::Record { .. } => SmtValue::Dynamic(d),
        IRType::Real => {
            dynamic_as_real(&d).map_or_else(|| SmtValue::Dynamic(d.clone()), SmtValue::Real)
        }
        IRType::Float => dynamic_as_float(&d).map_or(SmtValue::Dynamic(d), SmtValue::Float),
        IRType::Set { .. } | IRType::Map { .. } => {
            dynamic_as_array(&d).map_or(SmtValue::Dynamic(d), SmtValue::Array)
        }
        IRType::Seq { .. } => SmtValue::Dynamic(d),
        IRType::Refinement { base, .. } => dynamic_to_typed_value(d, base),
    }
}

pub fn map_none_dynamic(value_ty: &IRType) -> Result<Dynamic, String> {
    Ok({
        let option = map_option_sort(value_ty)?;
        func_decl_apply(&option.variants[0].constructor, &[])
    })
}

pub fn map_some_dynamic(value_ty: &IRType, value: &SmtValue) -> Result<Dynamic, String> {
    Ok({
        let option = map_option_sort(value_ty)?;
        let payload = value.to_dynamic();
        func_decl_apply(&option.variants[1].constructor, &[&payload])
    })
}

pub fn map_is_some(value_ty: &IRType, opt: &Dynamic) -> Result<Bool, String> {
    Ok({
        let option = map_option_sort(value_ty)?;
        dynamic_as_bool(&func_decl_apply(&option.variants[1].tester, &[opt]))
            .expect("map option tester must return Bool")
    })
}

/// Return the payload selector. Its value on None is unspecified by SMT.
/// Callers must establish presence before exposing it as a language value.
fn map_payload(value_ty: &IRType, opt: &Dynamic) -> Result<SmtValue, String> {
    let option = map_option_sort(value_ty)?;
    let payload = func_decl_apply(&option.variants[1].accessors[0], &[opt]);
    Ok(dynamic_to_typed_value(payload, value_ty))
}

pub fn map_lookup(map: &SmtValue, key: &SmtValue, value_ty: &IRType) -> Result<SmtValue, String> {
    let opt = map.as_array()?.select(&key.to_dynamic());
    map_payload(value_ty, &opt)
}

pub fn map_store(
    map: &SmtValue,
    key: &SmtValue,
    value: &SmtValue,
    value_ty: &IRType,
) -> Result<SmtValue, String> {
    let stored = map
        .as_array()?
        .store(&key.to_dynamic(), &map_some_dynamic(value_ty, value)?);
    Ok(SmtValue::Array(stored))
}

pub fn map_has(map: &SmtValue, key: &SmtValue, value_ty: &IRType) -> Result<SmtValue, String> {
    let opt = map.as_array()?.select(&key.to_dynamic());
    Ok(SmtValue::Bool(map_is_some(value_ty, &opt)?))
}

/// Compare the entire array with its restriction to the supplied keys. Copy
/// optional cells verbatim so an absent cell stays distinct from Some(0).
pub fn map_supported_at(
    map: &SmtValue,
    key: &IRType,
    value: &IRType,
    keys: &[SmtValue],
) -> Result<Bool, String> {
    let array = map.as_array()?;
    let mut projected = const_array(&ir_type_to_sort(key)?, &map_none_dynamic(value)?);
    for key in keys {
        let index = key.to_dynamic();
        projected = projected.store(&index, &array.select(&index));
    }
    Ok(array_eq(array, &projected))
}

pub fn map_domain(map: &SmtValue, key_ty: &IRType, value_ty: &IRType) -> Result<SmtValue, String> {
    let arr = map.as_array()?;
    let key_sort = ir_type_to_sort(key_ty)?;
    let key = dynamic_fresh("md", &key_sort);
    let body = bool_to_dynamic(&map_is_some(value_ty, &arr.select(&key))?);
    Ok(SmtValue::Array(lambda(&[&key], &body)))
}

pub fn map_merge(
    left: &SmtValue,
    right: &SmtValue,
    key_ty: &IRType,
    value_ty: &IRType,
) -> Result<SmtValue, String> {
    let left_arr = left.as_array()?;
    let right_arr = right.as_array()?;
    let key_sort = ir_type_to_sort(key_ty)?;
    let key = dynamic_fresh("mm", &key_sort);
    let left_opt = left_arr.select(&key);
    let right_opt = right_arr.select(&key);
    let body = dynamic_ite(&map_is_some(value_ty, &right_opt)?, &right_opt, &left_opt);
    Ok(SmtValue::Array(lambda(&[&key], &body)))
}

pub fn map_range(map: &SmtValue, key_ty: &IRType, value_ty: &IRType) -> Result<SmtValue, String> {
    let arr = map.as_array()?;
    let key_sort = ir_type_to_sort(key_ty)?;
    let value_sort = ir_type_to_sort(value_ty)?;
    let value = dynamic_fresh("mr", &value_sort);
    let key = dynamic_fresh("mk", &key_sort);
    let opt = arr.select(&key);
    let present = map_is_some(value_ty, &opt)?;
    let candidate = map_payload(value_ty, &opt)?;
    let value_expr = dynamic_to_typed_value(value.clone(), value_ty);
    let matches = smt_eq(&candidate, &value_expr)?;
    let witness = exists(&[&key], &bool_and(&[&present, &matches]));
    Ok(SmtValue::Array(lambda(
        &[&value],
        &bool_to_dynamic(&witness),
    )))
}

fn seq_dynamic(value: &SmtValue) -> Result<Dynamic, String> {
    match value {
        SmtValue::Dynamic(d)
        | SmtValue::SeqUpdate { value: d, .. }
        | SmtValue::SeqView { value: d, .. } => Ok(d.clone()),
        other => Err(format!(
            "type error: expected Seq dynamic value, got {other:?}"
        )),
    }
}

pub fn seq_length(value: &SmtValue, _element_ty: &IRType) -> Result<SmtValue, String> {
    let seq = seq_dynamic(value)?;
    let native = SmtValue::Int(backend!(seq_length, &seq));
    if let SmtValue::SeqView { view, .. } = value {
        return match view.as_ref() {
            SequenceView::Literal(elements) => Ok(int_val(elements.len() as i64)),
            SequenceView::Concat(left, right) => Ok(SmtValue::Int(int_add(&[
                seq_length(left, _element_ty)?.as_int()?,
                seq_length(right, _element_ty)?.as_int()?,
            ]))),
            SequenceView::Cut { valid, length, .. } => {
                Ok(smt_ite(valid, &SmtValue::Int(length.clone()), &native))
            }
            SequenceView::Tail(original) => {
                let length = seq_length(original, _element_ty)?;
                Ok(smt_ite(
                    &int_gt(length.as_int()?, &int_lit(0)),
                    &SmtValue::Int(int_sub(&[length.as_int()?, &int_lit(1)])),
                    &int_val(0),
                ))
            }
            SequenceView::Choice(condition, left, right) => Ok(smt_ite(
                condition,
                &seq_length(left, _element_ty)?,
                &seq_length(right, _element_ty)?,
            )),
        };
    }
    if let SmtValue::SeqUpdate {
        original, index, ..
    } = value
    {
        let length = seq_length(original, _element_ty)?;
        let valid = sequence_index_in_bounds(index, length.as_int()?);
        return Ok(smt_ite(&valid, &length, &native));
    }
    Ok(native)
}

fn sequence_index_in_bounds(index: &Int, length: &Int) -> Bool {
    bool_and(&[&int_ge(index, &int_lit(0)), &int_lt(index, length)])
}

pub fn tuple_value(element_tys: &[IRType], elements: Vec<SmtValue>) -> Result<SmtValue, String> {
    if element_tys.len() != elements.len() {
        return Err(format!(
            "tuple arity mismatch: type has {} elements, value has {}",
            element_tys.len(),
            elements.len()
        ));
    }
    let sort = tuple_sort(element_tys)?;
    let args = elements
        .iter()
        .map(SmtValue::to_dynamic)
        .collect::<Vec<_>>();
    let arg_refs = args.iter().collect::<Vec<_>>();
    Ok(SmtValue::Tuple {
        value: func_decl_apply(&sort.variants[0].constructor, &arg_refs),
        elements,
    })
}

pub fn seq_literal(element_ty: &IRType, elements: &[SmtValue]) -> Result<SmtValue, String> {
    Ok({
        let sort = ir_type_to_sort(element_ty)?;
        let mut seq = backend!(seq_empty, &sort);
        for element in elements {
            let unit = backend!(seq_unit, &element.to_dynamic());
            seq = backend!(seq_concat, &seq, &unit);
        }
        SmtValue::SeqView {
            value: seq,
            view: Rc::new(SequenceView::Literal(elements.to_vec())),
        }
    })
}

pub fn seq_index(
    value: &SmtValue,
    key: &SmtValue,
    element_ty: &IRType,
) -> Result<SmtValue, String> {
    let seq = seq_dynamic(value)?;
    let index = key.as_int()?;
    let native = dynamic_to_typed_value(backend!(seq_nth, &seq, index), element_ty);
    // Ground reads are already cheap in the native sequence theory. Expanding
    // their construction tree introduces redundant branches in recursive VCs;
    // reserve the view rewrite for symbolic indices (notably quantified ones).
    if let Some(index) = index.as_i64().and_then(|n| usize::try_from(n).ok()) {
        if let SmtValue::SeqView { view, .. } = value {
            let literal = match view.as_ref() {
                SequenceView::Literal(elements) => Some(elements),
                SequenceView::Concat(SmtValue::SeqView { view, .. }, _) => match view.as_ref() {
                    SequenceView::Literal(elements) => Some(elements),
                    _ => None,
                },
                _ => None,
            };
            if let Some(element) = literal.and_then(|elements| elements.get(index)) {
                return Ok(element.clone());
            }
            return Ok(native);
        }
    }
    if let SmtValue::SeqView { view, .. } = value {
        let selected = match view.as_ref() {
            SequenceView::Literal(elements) => {
                let mut result = native.clone();
                for (i, element) in elements.iter().enumerate().rev() {
                    result = smt_ite(&int_eq(index, &int_lit(i as i64)), element, &result);
                }
                return Ok(result);
            }
            SequenceView::Concat(left, right) => {
                let length = seq_length(left, element_ty)?;
                smt_ite(
                    &int_lt(index, length.as_int()?),
                    &seq_index(left, key, element_ty)?,
                    &seq_index(
                        right,
                        &SmtValue::Int(int_sub(&[index, length.as_int()?])),
                        element_ty,
                    )?,
                )
            }
            SequenceView::Cut {
                source,
                start,
                length,
                valid,
            } => {
                // Only replace nth when the cut and the read are both defined.
                // Otherwise preserve the exact native value, including an
                // unspecified out-of-range nth.
                let in_range = bool_and(&[valid, &sequence_index_in_bounds(index, length)]);
                let offset = SmtValue::Int(int_add(&[start, index]));
                return Ok(smt_ite(
                    &in_range,
                    &seq_index(source, &offset, element_ty)?,
                    &native,
                ));
            }
            SequenceView::Tail(original) => seq_index(
                original,
                &SmtValue::Int(int_add(&[index, &int_lit(1)])),
                element_ty,
            )?,
            SequenceView::Choice(condition, left, right) => {
                return Ok(smt_ite(
                    condition,
                    &seq_index(left, key, element_ty)?,
                    &seq_index(right, key, element_ty)?,
                ))
            }
        };
        // Outside the source index domain keep the original unspecified native
        // term. Normalization must never invent an out-of-bounds value.
        let length = seq_length(value, element_ty)?;
        return Ok(smt_ite(
            &sequence_index_in_bounds(index, length.as_int()?),
            &selected,
            &native,
        ));
    }
    if let SmtValue::SeqUpdate {
        original,
        index: update_index,
        replacement,
        ..
    } = value
    {
        let length = seq_length(original, element_ty)?;
        // Outside either range retain the native term: seq.nth outside its
        // domain is unspecified, and an invalid update must never add facts.
        let valid = bool_and(&[
            &sequence_index_in_bounds(index, length.as_int()?),
            &sequence_index_in_bounds(update_index, length.as_int()?),
        ]);
        let selected = smt_ite(
            &int_eq(index, update_index),
            replacement,
            &seq_index(original, key, element_ty)?,
        );
        return Ok(smt_ite(&valid, &selected, &native));
    }
    Ok(native)
}

pub fn seq_head(value: &SmtValue, element_ty: &IRType) -> Result<SmtValue, String> {
    let native = seq_index(value, &int_val(0), element_ty)?;
    if let Some((left, _, nonempty)) = symbolic_prefix(value, element_ty)? {
        return Ok(smt_ite(
            &nonempty,
            &seq_index(left, &int_val(0), element_ty)?,
            &native,
        ));
    }
    Ok(native)
}

/// Prefix and suffix cuts share an inclusive endpoint domain. A two-ended
/// slice is a suffix of a prefix, so the second domain also checks ordering.
pub(super) fn seq_cut(
    value: &SmtValue,
    endpoint: &SmtValue,
    prefix: bool,
    check: impl FnOnce(Bool) -> Result<(), String>,
) -> Result<SmtValue, String> {
    let seq = seq_dynamic(value)?;
    let i = endpoint.as_int()?;
    // A second cut uses the first cut's exact length on its valid path.
    let native_len = backend!(seq_length, &seq);
    let len = match value {
        SmtValue::SeqView { view, .. } => match view.as_ref() {
            SequenceView::Cut { valid, length, .. } => int_ite(valid, length, &native_len),
            _ => native_len,
        },
        _ => native_len,
    };
    let zero = int_lit(0);
    let valid = bool_and(&[&int_ge(i, &zero), &int_le(i, &len)]);
    check(valid.clone())?;
    let (start, length) = if prefix {
        (zero, i.clone())
    } else {
        (i.clone(), int_sub(&[&len, i]))
    };
    Ok(SmtValue::SeqView {
        value: backend!(seq_extract, &seq, &start, &length),
        view: Rc::new(SequenceView::Cut {
            source: value.clone(),
            start,
            length,
            valid,
        }),
    })
}

/// Use ordinary element equality (including IEEE comparisons) at a valid
/// position. Out-of-range SMT nth values can never satisfy membership.
pub(super) fn seq_contains(
    seq: &SmtValue,
    needle: &SmtValue,
    element: &IRType,
) -> Result<SmtValue, String> {
    let bound = dynamic_fresh("seq_member", &sort_int());
    let i = dynamic_to_typed_value(bound.clone(), &IRType::Int);
    let len = seq_length(seq, element)?;
    let valid = sequence_index_in_bounds(i.as_int()?, len.as_int()?);
    let equal = binop("OpEq", &seq_index(seq, &i, element)?, needle)?.to_bool()?;
    Ok(SmtValue::Bool(exists(
        &[&bound],
        &bool_and(&[&valid, &equal]),
    )))
}

/// Exact replacement term. Callers must prove 0 <= index < length first.
pub fn seq_update(
    value: &SmtValue,
    key: &SmtValue,
    replacement: &SmtValue,
) -> Result<SmtValue, String> {
    let seq = seq_dynamic(value)?;
    let index = key.as_int()?;
    let length = backend!(seq_length, &seq);
    let prefix = backend!(seq_extract, &seq, &int_lit(0), index);
    let suffix = backend!(seq_extract, &seq, &int_add(&[index, &int_lit(1)]), &length);
    let unit = backend!(seq_unit, &replacement.to_dynamic());
    Ok(SmtValue::SeqUpdate {
        value: backend!(seq_concat, &backend!(seq_concat, &prefix, &unit), &suffix),
        original: Box::new(value.clone()),
        index: index.clone(),
        replacement: Box::new(replacement.clone()),
    })
}

// Expose the same head and tail terms used by induction on the left
// argument of concat. Only split a plain symbolic prefix, never recursively
// distribute over a tree of views. Retain the native term for empty prefixes.
fn symbolic_prefix<'a>(
    value: &'a SmtValue,
    element_ty: &IRType,
) -> Result<Option<(&'a SmtValue, &'a SmtValue, Bool)>, String> {
    if let SmtValue::SeqView { view, .. } = value {
        if let SequenceView::Concat(left @ SmtValue::Dynamic(_), right) = view.as_ref() {
            let length = seq_length(left, element_ty)?;
            return Ok(Some((left, right, int_gt(length.as_int()?, &int_lit(0)))));
        }
    }
    Ok(None)
}

pub fn seq_tail(value: &SmtValue, element_ty: &IRType) -> Result<SmtValue, String> {
    // Exact constructor identities remove native extract/concat terms before
    // recursive definitions see them. These rules need no input bound or axiom.
    if let SmtValue::SeqView { view, .. } = value {
        match view.as_ref() {
            SequenceView::Literal(elements) => {
                return seq_literal(element_ty, elements.get(1..).unwrap_or(&[]));
            }
            SequenceView::Concat(SmtValue::SeqView { view, .. }, right) => {
                if let SequenceView::Literal(elements) = view.as_ref() {
                    if elements.len() == 1 {
                        return Ok(right.clone());
                    }
                }
            }
            _ => {}
        }
    }
    let seq = seq_dynamic(value)?;
    let length = backend!(seq_length, &seq);
    let native = SmtValue::SeqView {
        value: backend!(seq_extract, &seq, &int_lit(1), &length),
        view: Rc::new(SequenceView::Tail(value.clone())),
    };
    if let Some((left, right, nonempty)) = symbolic_prefix(value, element_ty)? {
        let step = seq_concat(&seq_tail(left, element_ty)?, right, element_ty)?;
        return Ok(smt_ite(&nonempty, &step, &native));
    }
    Ok(native)
}

/// Ground sequence identity for a native tail term. Recursive proof queries can
/// then use congruence instead of searching for the split point of an extract.
/// The guard is essential: an empty sequence has no first element.
pub(super) fn native_tail_decomposition(tail: &SmtValue) -> Option<Bool> {
    let SmtValue::SeqView { value, view } = tail else {
        return None;
    };
    let SequenceView::Tail(original) = view.as_ref() else {
        return None;
    };
    let original = original.to_dynamic();
    let length = backend!(seq_length, &original);
    let head = backend!(seq_nth, &original, &int_lit(0));
    let rebuilt = backend!(seq_concat, &backend!(seq_unit, &head), value);
    Some(bool_implies(
        &int_gt(&length, &int_lit(0)),
        &dynamic_eq(&original, &rebuilt),
    ))
}

pub fn seq_concat(
    left: &SmtValue,
    right: &SmtValue,
    _element_ty: &IRType,
) -> Result<SmtValue, String> {
    let l = seq_dynamic(left)?;
    let r = seq_dynamic(right)?;
    let empty_literal = |value: &SmtValue| {
        matches!(value, SmtValue::SeqView { view, .. }
            if matches!(view.as_ref(), SequenceView::Literal(elements) if elements.is_empty()))
    };
    if empty_literal(left) {
        return Ok(right.clone());
    }
    if empty_literal(right) {
        return Ok(left.clone());
    }
    Ok(SmtValue::SeqView {
        value: backend!(seq_concat, &l, &r),
        view: Rc::new(SequenceView::Concat(left.clone(), right.clone())),
    })
}

// ── Sort mapping ────────────────────────────────────────────────────

/// Map an Abide IR type to a solver sort.
///
/// Fieldless enums use integer variant IDs; payload enums and records use
/// shared nominal datatype sorts, including inside collections and products.
#[allow(clippy::match_same_arms)] // arms will diverge as encoding matures
pub fn ir_type_to_sort(ty: &IRType) -> Result<Sort, String> {
    if matches!(ty, IRType::Record { .. } | IRType::Tuple { .. }) {
        if let Some(sort) = ENUM_SORT_PLACEHOLDERS.with(|slot| {
            let pending = slot.borrow();
            if pending.is_empty() {
                None
            } else {
                pending.get(&product_name(ty)).cloned()
            }
        }) {
            return Ok(sort);
        }
    }
    Ok({
        match ty {
            IRType::Int | IRType::Identity => backend!(int_sort),
            IRType::Bool => backend!(bool_sort),
            IRType::Real => backend!(real_sort),
            IRType::Float => backend!(float_sort),
            IRType::String => backend!(int_sort), // strings as uninterpreted ints for now
            IRType::Enum { name, variants } if enum_has_payload(ty) => {
                let placeholder =
                    ENUM_SORT_PLACEHOLDERS.with(|slot| slot.borrow().get(name).cloned());
                match placeholder {
                    Some(sort) => sort,
                    None => enum_sort(name, variants)?.sort(),
                }
            }
            IRType::Enum { .. } => backend!(int_sort),
            IRType::Entity { .. } => backend!(int_sort), // entity refs as slot indices
            IRType::Fn { .. } => backend!(int_sort),     // functions as uninterpreted for now
            IRType::Record { name, fields } => record_sort(name, fields)?.sort(),
            IRType::Set { element } => {
                let sort = ir_type_to_sort(element)?;
                backend!(array_sort, &sort, &backend!(bool_sort))
            }
            IRType::Seq { element } => seq_sort(element)?,
            IRType::Map { key, value } => {
                let pending = ENUM_SORT_PLACEHOLDERS.with(|slot| {
                    let pending = slot.borrow();
                    if pending.is_empty() {
                        None
                    } else {
                        pending.get(&option_name(value)).cloned()
                    }
                });
                let range = match pending {
                    Some(forward) => forward,
                    None => map_option_sort(value)?.sort(),
                };
                let key_sort = ir_type_to_sort(key)?;
                backend!(array_sort, &key_sort, &range)
            }
            IRType::Tuple { elements } => tuple_sort(elements)?.sort(),
            IRType::Refinement { base, .. } => ir_type_to_sort(base)?, // use base type sort
        }
    })
}

// ── Literal construction ────────────────────────────────────────────

/// Create an Int constant from an i64 value.
pub fn int_val(v: i64) -> SmtValue {
    SmtValue::Int(backend!(int_lit, v))
}

/// Create an exact integer constant beyond the compact representation.
pub fn big_int_val(value: &abide_core::integer::LargeInt) -> SmtValue {
    SmtValue::Int(backend!(exact_int_val, value))
}

/// Create a Bool constant.
pub fn bool_val(v: bool) -> SmtValue {
    SmtValue::Bool(backend!(bool_const, v))
}

/// Create a Real literal without narrowing its checked rational components.
pub fn real_literal(value: abide_core::real::Real) -> SmtValue {
    SmtValue::Real(backend!(exact_real_val, value))
}

/// Create a Real constant from numerator/denominator.
pub fn real_val(num: i64, den: i64) -> SmtValue {
    SmtValue::Real(backend!(real_val, num, den))
}

/// Create a named Int variable.
pub fn int_var(name: &str) -> SmtValue {
    SmtValue::Int(backend!(int_var, name))
}

/// Create a named Bool variable.
pub fn bool_var(name: &str) -> SmtValue {
    SmtValue::Bool(backend!(bool_var, name))
}

/// Create a named Real variable.
pub fn real_var(name: &str) -> SmtValue {
    SmtValue::Real(backend!(real_var, name))
}

// ── IEEE-754 binary64 floating point (DDR-059) ──────────────────────
// `float` is a distinct sort from `real`; these route to the backend's FP
// theory (Z3 only). Arithmetic rounds nearest-ties-to-even; comparisons follow
// IEEE semantics.

/// Create a binary64 `float` constant from an `f64`.
pub fn float_lit(value: f64) -> SmtValue {
    SmtValue::Float(backend!(float_lit, value))
}

/// Create a named binary64 `float` variable.
pub fn float_var(name: &str) -> SmtValue {
    SmtValue::Float(backend!(float_var, name))
}

/// Backend-neutral float addition.
pub fn float_add(a: &Float, b: &Float) -> Float {
    backend!(float_add, a, b)
}

/// Backend-neutral float subtraction.
pub fn float_sub(a: &Float, b: &Float) -> Float {
    backend!(float_sub, a, b)
}

/// Backend-neutral float multiplication.
pub fn float_mul(a: &Float, b: &Float) -> Float {
    backend!(float_mul, a, b)
}

/// Backend-neutral float division.
pub fn float_div(a: &Float, b: &Float) -> Float {
    backend!(float_div, a, b)
}

/// Backend-neutral float negation.
pub fn float_neg(a: &Float) -> Float {
    backend!(float_neg, a)
}

/// Backend-neutral IEEE float equality (`NaN != NaN`, `+0.0 == -0.0`).
pub fn float_eq(a: &Float, b: &Float) -> Bool {
    backend!(float_eq, a, b)
}

/// Backend-neutral IEEE float less-than.
pub fn float_lt(a: &Float, b: &Float) -> Bool {
    backend!(float_lt, a, b)
}

/// Backend-neutral IEEE float less-than-or-equal.
pub fn float_le(a: &Float, b: &Float) -> Bool {
    backend!(float_le, a, b)
}

/// Backend-neutral IEEE float greater-than.
pub fn float_gt(a: &Float, b: &Float) -> Bool {
    backend!(float_gt, a, b)
}

/// Backend-neutral IEEE float greater-than-or-equal.
pub fn float_ge(a: &Float, b: &Float) -> Bool {
    backend!(float_ge, a, b)
}

/// Backend-neutral float if-then-else.
pub fn float_ite(cond: &Bool, then_val: &Float, else_val: &Float) -> Float {
    backend!(float_ite, cond, then_val, else_val)
}

/// Default value for a given IR type, returned as Dynamic.
/// Used for constant-array initialization in collection literal encoding.
/// Recurses for nested collections: `Map<K, Set<T>>` gets a const-array default.
pub fn default_dynamic(ty: &IRType) -> Result<Dynamic, String> {
    Ok({
        match ty {
            IRType::Bool => backend!(dynamic_from_bool, &backend!(bool_const, false)),
            IRType::Real => backend!(dynamic_from_real, &backend!(real_val, 0, 1)),
            IRType::Float => backend!(dynamic_from_float, &backend!(float_lit, 0.0)),
            IRType::Map { key, value } => {
                let key_sort = ir_type_to_sort(key)?;
                let val_default = map_none_dynamic(value)?;
                backend!(
                    dynamic_from_array,
                    &backend!(array_const_array, &key_sort, &val_default)
                )
            }
            IRType::Set { element } => {
                let elem_sort = ir_type_to_sort(element)?;
                let false_val = backend!(dynamic_from_bool, &backend!(bool_const, false));
                backend!(
                    dynamic_from_array,
                    &backend!(array_const_array, &elem_sort, &false_val)
                )
            }
            IRType::Seq { element } => seq_literal(element, &[])?.to_dynamic(),
            _ => backend!(dynamic_from_int, &backend!(int_lit, 0)),
        }
    })
}

/// Create a named Array variable for a Map/Set/Seq field.
pub fn array_var(name: &str, ty: &IRType) -> Result<SmtValue, String> {
    let sort = ir_type_to_sort(ty)?;
    let domain = backend!(sort_array_domain, &sort)
        .ok_or_else(|| format!("type error: expected array sort for '{name}', got {ty:?}"))?;
    let range = backend!(sort_array_range, &sort)
        .ok_or_else(|| format!("type error: expected array sort for '{name}', got {ty:?}"))?;
    Ok(SmtValue::Array(backend!(
        array_new_const,
        name,
        &domain,
        &range
    )))
}

/// Assert that two `SmtValue`s are equal, returning a Bool constraint.
///
/// Handles same-variant pairs directly. For cross-variant pairs involving
/// Dynamic (e.g., `Array::select` result vs Int field), coerces the typed
/// operand to Dynamic and uses generic equality. Float storage equality is also
/// structural: NaN can be copied and signed zeros stay distinct. Source `==`
/// uses IEEE equality through `binop`, where NaN != NaN and +0 == -0.
pub fn smt_eq(a: &SmtValue, b: &SmtValue) -> Result<Bool, String> {
    match (a, b) {
        (SmtValue::Int(x), SmtValue::Int(y)) => Ok(backend!(int_eq, x, y)),
        (SmtValue::Bool(x), SmtValue::Bool(y)) => Ok(backend!(bool_eq, x, y)),
        (SmtValue::Real(x), SmtValue::Real(y)) => Ok(backend!(real_eq, x, y)),
        (SmtValue::Float(_), SmtValue::Float(_)) => {
            Ok(dynamic_eq(&a.to_dynamic(), &b.to_dynamic()))
        }
        (SmtValue::Real(x), SmtValue::Int(y)) => {
            Ok(backend!(real_eq, x, &backend!(int_to_real, y)))
        }
        (SmtValue::Int(x), SmtValue::Real(y)) => {
            Ok(backend!(real_eq, &backend!(int_to_real, x), y))
        }
        (SmtValue::Array(x), SmtValue::Array(y)) => Ok(backend!(array_eq, x, y.clone())),
        (SmtValue::Tuple { elements: xs, .. }, SmtValue::Tuple { elements: ys, .. }) => {
            if xs.len() != ys.len() {
                return Ok(bool_const(false));
            }
            let equalities = xs
                .iter()
                .zip(ys)
                .map(|(x, y)| smt_eq(x, y))
                .collect::<Result<Vec<_>, _>>()?;
            let refs = equalities.iter().collect::<Vec<_>>();
            Ok(bool_and(&refs))
        }
        // Cross-variant: coerce both to Dynamic for generic equality
        (
            SmtValue::Dynamic(d)
            | SmtValue::SeqUpdate { value: d, .. }
            | SmtValue::SeqView { value: d, .. },
            other,
        )
        | (
            other,
            SmtValue::Dynamic(d)
            | SmtValue::SeqUpdate { value: d, .. }
            | SmtValue::SeqView { value: d, .. },
        ) => Ok(backend!(dynamic_eq, d, &other.to_dynamic())),
        _ => Err(format!("sort mismatch in equality: {a:?} vs {b:?}")),
    }
}

/// Compare two `SmtValue`s for inequality: `a != b`.
pub fn smt_neq(a: &SmtValue, b: &SmtValue) -> Result<Bool, String> {
    let eq = smt_eq(a, b)?;
    Ok(backend!(bool_not, &eq))
}

/// Conditional select: `if cond then then_val else else_val`.
/// Both branches must have the same sort.
pub fn smt_ite(cond: &Bool, then_val: &SmtValue, else_val: &SmtValue) -> SmtValue {
    if (matches!(
        then_val,
        SmtValue::SeqView { .. } | SmtValue::SeqUpdate { .. }
    ) || matches!(
        else_val,
        SmtValue::SeqView { .. } | SmtValue::SeqUpdate { .. }
    )) && dynamic_sort(&then_val.to_dynamic()) == dynamic_sort(&else_val.to_dynamic())
    {
        return SmtValue::SeqView {
            value: backend!(
                dynamic_ite,
                cond,
                &then_val.to_dynamic(),
                &else_val.to_dynamic()
            ),
            view: Rc::new(SequenceView::Choice(
                cond.clone(),
                then_val.clone(),
                else_val.clone(),
            )),
        };
    }
    match (then_val, else_val) {
        (SmtValue::Int(t), SmtValue::Int(e)) => SmtValue::Int(backend!(int_ite, cond, t, e)),
        (SmtValue::Bool(t), SmtValue::Bool(e)) => SmtValue::Bool(backend!(bool_ite, cond, t, e)),
        (SmtValue::Real(t), SmtValue::Real(e)) => SmtValue::Real(backend!(real_ite, cond, t, e)),
        (SmtValue::Float(t), SmtValue::Float(e)) => SmtValue::Float(float_ite(cond, t, e)),
        (SmtValue::Real(t), SmtValue::Int(e)) => {
            SmtValue::Real(backend!(real_ite, cond, t, &backend!(int_to_real, e)))
        }
        (SmtValue::Int(t), SmtValue::Real(e)) => {
            SmtValue::Real(backend!(real_ite, cond, &backend!(int_to_real, t), e))
        }
        (SmtValue::Array(t), SmtValue::Array(e)) => {
            SmtValue::Array(backend!(array_ite, cond, t, e))
        }
        // Cross-variant: coerce to Dynamic
        _ => SmtValue::Dynamic(backend!(
            dynamic_ite,
            cond,
            &then_val.to_dynamic(),
            &else_val.to_dynamic(),
        )),
    }
}

// ── Binary operations ───────────────────────────────────────────────

fn mixed_numeric_reals(lhs: &SmtValue, rhs: &SmtValue) -> Option<(Real, Real)> {
    match (lhs, rhs) {
        (SmtValue::Real(a), SmtValue::Int(b)) => Some((a.clone(), backend!(int_to_real, b))),
        (SmtValue::Int(a), SmtValue::Real(b)) => Some((backend!(int_to_real, a), b.clone())),
        _ => None,
    }
}

type BinopResult = Result<SmtValue, String>;

/// Apply a binary operation to two `SmtValue`s.
///
/// Returns the result as an `SmtValue`. Operand types must match.
pub fn binop(op: &str, lhs: &SmtValue, rhs: &SmtValue) -> Result<SmtValue, String> {
    let op = IRBinOp::try_from(op)?;
    binop_typed(op, lhs, rhs)
}

fn binop_typed(op: IRBinOp, lhs: &SmtValue, rhs: &SmtValue) -> Result<SmtValue, String> {
    if let Some(result) = int_binop(op, lhs, rhs) {
        return result;
    }
    if let Some(result) = real_binop(op, lhs, rhs) {
        return result;
    }
    if let Some(result) = float_binop(op, lhs, rhs) {
        return result;
    }
    if let Some(result) = mixed_numeric_binop(op, lhs, rhs) {
        return result;
    }
    if let Some(result) = bool_binop(op, lhs, rhs) {
        return result;
    }
    if let Some(result) = array_binop(op, lhs, rhs) {
        return result;
    }
    if let Some(result) = collection_binop(op, lhs, rhs) {
        return result;
    }
    if let Some(result) = composition_binop(op, lhs, rhs) {
        return result;
    }
    if let Some(result) = dynamic_binop(op, lhs, rhs) {
        return result;
    }
    Err(format!("unsupported binop: {op} on {lhs:?}, {rhs:?}"))
}

fn int_binop(op: IRBinOp, lhs: &SmtValue, rhs: &SmtValue) -> Option<BinopResult> {
    let (SmtValue::Int(a), SmtValue::Int(b)) = (lhs, rhs) else {
        return None;
    };
    Some(match op {
        IRBinOp::OpAdd => Ok(SmtValue::Int(backend!(int_add, &[a, b]))),
        IRBinOp::OpSub => Ok(SmtValue::Int(backend!(int_sub, &[a, b]))),
        IRBinOp::OpMul => Ok(SmtValue::Int(backend!(int_mul, &[a, b]))),
        // Integer `/` and `%` are EUCLIDEAN: the SMT-LIB `div`/`mod` that the
        // Z3/cvc5 backends emit satisfy `a = b*(a div b) + (a mod b)` with
        // `0 <= a mod b < |b|` for `b != 0`. This is the canonical Abide
        // semantics; the concrete evaluators (explicit-state checker, witness
        // simulator) use `div_euclid`/`rem_euclid` to match. Division by zero
        // is undefined — the solver leaves `div`/`mod` total here, while the
        // concrete evaluators reject it conservatively.
        IRBinOp::OpDiv => Ok(SmtValue::Int(backend!(int_div, a, b))),
        IRBinOp::OpMod => Ok(SmtValue::Int(backend!(int_modulo, a, b))),
        IRBinOp::OpEq => Ok(SmtValue::Bool(backend!(int_eq, a, b))),
        IRBinOp::OpNEq => Ok(SmtValue::Bool(backend!(bool_not, &backend!(int_eq, a, b)))),
        IRBinOp::OpLt => Ok(SmtValue::Bool(backend!(int_lt, a, b))),
        IRBinOp::OpGt => Ok(SmtValue::Bool(backend!(int_gt, a, b))),
        IRBinOp::OpLe => Ok(SmtValue::Bool(backend!(int_le, a, b))),
        IRBinOp::OpGe => Ok(SmtValue::Bool(backend!(int_ge, a, b))),
        _ => return None,
    })
}

fn real_binop(op: IRBinOp, lhs: &SmtValue, rhs: &SmtValue) -> Option<BinopResult> {
    let (SmtValue::Real(a), SmtValue::Real(b)) = (lhs, rhs) else {
        return None;
    };
    Some(match op {
        IRBinOp::OpAdd => Ok(SmtValue::Real(backend!(real_add, &[a, b]))),
        IRBinOp::OpSub => Ok(SmtValue::Real(backend!(real_sub, &[a, b]))),
        IRBinOp::OpMul => Ok(SmtValue::Real(backend!(real_mul, &[a, b]))),
        IRBinOp::OpDiv => Ok(SmtValue::Real(backend!(real_div, a, b))),
        IRBinOp::OpMod => Ok(SmtValue::Real(real_mod(a, b))),
        IRBinOp::OpEq => Ok(SmtValue::Bool(backend!(real_eq, a, b))),
        IRBinOp::OpNEq => Ok(SmtValue::Bool(backend!(bool_not, &backend!(real_eq, a, b)))),
        IRBinOp::OpLt => Ok(SmtValue::Bool(backend!(real_lt, a, b))),
        IRBinOp::OpGt => Ok(SmtValue::Bool(backend!(real_gt, a, b))),
        IRBinOp::OpLe => Ok(SmtValue::Bool(backend!(real_le, a, b))),
        IRBinOp::OpGe => Ok(SmtValue::Bool(backend!(real_ge, a, b))),
        _ => return None,
    })
}

/// IEEE-754 binary64 `float` arithmetic (DDR-059). Only matches `float`/`float`
/// operands — float never coerces with `int` or `real`, so a mixed expression
/// is left for the type checker to reject rather than silently converted.
fn float_binop(op: IRBinOp, lhs: &SmtValue, rhs: &SmtValue) -> Option<BinopResult> {
    let (SmtValue::Float(a), SmtValue::Float(b)) = (lhs, rhs) else {
        return None;
    };
    Some(match op {
        IRBinOp::OpAdd => Ok(SmtValue::Float(float_add(a, b))),
        IRBinOp::OpSub => Ok(SmtValue::Float(float_sub(a, b))),
        IRBinOp::OpMul => Ok(SmtValue::Float(float_mul(a, b))),
        IRBinOp::OpDiv => Ok(SmtValue::Float(float_div(a, b))),
        IRBinOp::OpMod => Ok(SmtValue::Float(float_rem(a, b))),
        IRBinOp::OpEq => Ok(SmtValue::Bool(float_eq(a, b))),
        IRBinOp::OpNEq => Ok(SmtValue::Bool(backend!(bool_not, &float_eq(a, b)))),
        IRBinOp::OpLt => Ok(SmtValue::Bool(float_lt(a, b))),
        IRBinOp::OpGt => Ok(SmtValue::Bool(float_gt(a, b))),
        IRBinOp::OpLe => Ok(SmtValue::Bool(float_le(a, b))),
        IRBinOp::OpGe => Ok(SmtValue::Bool(float_ge(a, b))),
        _ => return None,
    })
}

fn mixed_numeric_binop(op: IRBinOp, lhs: &SmtValue, rhs: &SmtValue) -> Option<BinopResult> {
    let (a, b) = mixed_numeric_reals(lhs, rhs)?;
    Some(match op {
        IRBinOp::OpAdd => Ok(SmtValue::Real(backend!(real_add, &[&a, &b]))),
        IRBinOp::OpSub => Ok(SmtValue::Real(backend!(real_sub, &[&a, &b]))),
        IRBinOp::OpMul => Ok(SmtValue::Real(backend!(real_mul, &[&a, &b]))),
        IRBinOp::OpDiv => Ok(SmtValue::Real(backend!(real_div, &a, &b))),
        IRBinOp::OpMod => Ok(SmtValue::Real(real_mod(&a, &b))),
        IRBinOp::OpEq => Ok(SmtValue::Bool(backend!(real_eq, &a, &b))),
        IRBinOp::OpNEq => Ok(SmtValue::Bool(backend!(
            bool_not,
            &backend!(real_eq, &a, &b)
        ))),
        IRBinOp::OpLt => Ok(SmtValue::Bool(backend!(real_lt, &a, &b))),
        IRBinOp::OpLe => Ok(SmtValue::Bool(backend!(real_le, &a, &b))),
        IRBinOp::OpGt => Ok(SmtValue::Bool(backend!(real_gt, &a, &b))),
        IRBinOp::OpGe => Ok(SmtValue::Bool(backend!(real_ge, &a, &b))),
        _ => return None,
    })
}

fn bool_binop(op: IRBinOp, lhs: &SmtValue, rhs: &SmtValue) -> Option<BinopResult> {
    let (SmtValue::Bool(a), SmtValue::Bool(b)) = (lhs, rhs) else {
        return None;
    };
    Some(match op {
        IRBinOp::OpEq => Ok(SmtValue::Bool(backend!(bool_eq, a, b))),
        IRBinOp::OpNEq => Ok(SmtValue::Bool(backend!(bool_not, &backend!(bool_eq, a, b)))),
        IRBinOp::OpAnd => Ok(SmtValue::Bool(backend!(bool_and, &[a, b]))),
        IRBinOp::OpOr => Ok(SmtValue::Bool(backend!(bool_or, &[a, b]))),
        IRBinOp::OpImplies => Ok(SmtValue::Bool(backend!(bool_implies, a, b))),
        _ => return None,
    })
}

fn array_binop(op: IRBinOp, lhs: &SmtValue, rhs: &SmtValue) -> Option<BinopResult> {
    let (SmtValue::Array(a), SmtValue::Array(b)) = (lhs, rhs) else {
        return None;
    };
    Some(match op {
        IRBinOp::OpEq => Ok(SmtValue::Bool(backend!(array_eq, a, b.clone()))),
        IRBinOp::OpNEq => Ok(SmtValue::Bool(backend!(
            bool_not,
            &backend!(array_eq, a, b.clone())
        ))),
        _ => return None,
    })
}

fn composition_binop(op: IRBinOp, lhs: &SmtValue, rhs: &SmtValue) -> Option<BinopResult> {
    let (SmtValue::Bool(a), SmtValue::Bool(b)) = (lhs, rhs) else {
        return None;
    };
    Some(match op {
        IRBinOp::OpSeq => Ok(SmtValue::Bool(backend!(bool_implies, a, b))),
        IRBinOp::OpSameStep | IRBinOp::OpUnord | IRBinOp::OpConc => {
            Ok(SmtValue::Bool(backend!(bool_and, &[a, b])))
        }
        IRBinOp::OpXor => Ok(SmtValue::Bool(backend!(bool_xor, a, b))),
        _ => return None,
    })
}

fn collection_binop(op: IRBinOp, lhs: &SmtValue, rhs: &SmtValue) -> Option<BinopResult> {
    match (op, lhs, rhs) {
        (IRBinOp::OpDiamond | IRBinOp::OpSetUnion, SmtValue::Array(a), SmtValue::Array(b)) => {
            Some(Ok(SmtValue::Array(set_lambda_binop("su", a, b, |x, y| {
                backend!(bool_or, &[x, y])
            }))))
        }
        (IRBinOp::OpSetIntersect, SmtValue::Array(a), SmtValue::Array(b)) => {
            Some(Ok(SmtValue::Array(set_lambda_binop("si", a, b, |x, y| {
                backend!(bool_and, &[x, y])
            }))))
        }
        (IRBinOp::OpSetDiff, SmtValue::Array(a), SmtValue::Array(b)) => {
            Some(Ok(SmtValue::Array(set_lambda_binop("sd", a, b, |x, y| {
                backend!(bool_and, &[x, &backend!(bool_not, y)])
            }))))
        }
        (IRBinOp::OpSetSubset, SmtValue::Array(a), SmtValue::Array(b)) => Some(Ok(SmtValue::Bool(
            set_quantified_binop("ss", a, b, |x, y| backend!(bool_implies, x, y)),
        ))),
        (IRBinOp::OpDisjoint | IRBinOp::OpSetDisjoint, SmtValue::Array(a), SmtValue::Array(b)) => {
            Some(Ok(SmtValue::Bool(set_quantified_binop(
                "sj",
                a,
                b,
                |x, y| backend!(bool_not, &backend!(bool_and, &[x, y])),
            ))))
        }
        (IRBinOp::OpSeqConcat | IRBinOp::OpSeqCons, SmtValue::Array(_), SmtValue::Array(_)) => {
            Some(Err(
                "Seq::concat on symbolic sequences requires length tracking; \
             use Seq literals directly for concrete concatenation"
                    .to_owned(),
            ))
        }
        (IRBinOp::OpSetMember, _, SmtValue::Array(s)) => Some(set_member(lhs, s)),
        _ => None,
    }
}

fn set_lambda_binop(
    prefix: &str,
    a: &Array,
    b: &Array,
    combine: impl FnOnce(&Bool, &Bool) -> Bool,
) -> Array {
    let (x, a_x, b_x) = set_operands(prefix, a, b);
    let body = combine(&a_x, &b_x);
    backend!(lambda, &[&x], &backend!(dynamic_from_bool, &body))
}

fn set_quantified_binop(
    prefix: &str,
    a: &Array,
    b: &Array,
    combine: impl FnOnce(&Bool, &Bool) -> Bool,
) -> Bool {
    let (x, a_x, b_x) = set_operands(prefix, a, b);
    let body = combine(&a_x, &b_x);
    backend!(forall, &[&x], &body)
}

fn set_operands(prefix: &str, a: &Array, b: &Array) -> (Dynamic, Bool, Bool) {
    let sort = backend!(array_get_sort, a);
    let domain = backend!(sort_array_domain, &sort).unwrap();
    let x = backend!(dynamic_fresh, prefix, &domain);
    let a_x = backend!(dynamic_as_bool, &backend!(array_select, a, &x)).unwrap();
    let b_x = backend!(dynamic_as_bool, &backend!(array_select, b, &x)).unwrap();
    (x, a_x, b_x)
}

fn set_member(elem: &SmtValue, set: &Array) -> BinopResult {
    let elem = match elem {
        SmtValue::Int(x) => backend!(dynamic_from_int, x),
        SmtValue::Dynamic(x) => x.clone(),
        SmtValue::Bool(x) => backend!(dynamic_from_bool, x),
        SmtValue::Real(x) => backend!(dynamic_from_real, x),
        other => {
            return Err(format!(
                "type error: Set::member element cannot be {other:?}"
            ));
        }
    };
    Ok(SmtValue::Bool(
        backend!(dynamic_as_bool, &backend!(array_select, set, &elem)).unwrap(),
    ))
}

fn dynamic_binop(op: IRBinOp, lhs: &SmtValue, rhs: &SmtValue) -> Option<BinopResult> {
    if let SmtValue::SeqUpdate { value, .. } | SmtValue::SeqView { value, .. } = lhs {
        return dynamic_binop(op, &SmtValue::Dynamic(value.clone()), rhs);
    }
    if let SmtValue::SeqUpdate { value, .. } | SmtValue::SeqView { value, .. } = rhs {
        return dynamic_binop(op, lhs, &SmtValue::Dynamic(value.clone()));
    }
    let (dynamic, other, dynamic_on_left) = match (lhs, rhs) {
        (SmtValue::Dynamic(d), other) => (d, other, true),
        (other, SmtValue::Dynamic(d)) => (d, other, false),
        _ => return None,
    };
    if matches!(other, SmtValue::Tuple { .. }) && matches!(op, IRBinOp::OpEq | IRBinOp::OpNEq) {
        let term = other.to_dynamic();
        if dynamic_sort(dynamic) != dynamic_sort(&term) {
            return Some(Err(
                "tuple equality requires matching component sorts".to_owned()
            ));
        }
        let equal = dynamic_eq(dynamic, &term);
        return Some(Ok(SmtValue::Bool(if op == IRBinOp::OpEq {
            equal
        } else {
            bool_not(&equal)
        })));
    }
    if let SmtValue::Dynamic(d2) = other {
        // Source operators on two erased floats must never reach the
        // structural equality fallback (NaN and signed zeros differ).
        if let Some(a) = dynamic_as_float(dynamic) {
            let Some(b) = dynamic_as_float(d2) else {
                return Some(Err("expected matching binary64 operands".into()));
            };
            return Some(binop_typed(op, &SmtValue::Float(a), &SmtValue::Float(b)));
        }
        if let Some(i) = backend!(dynamic_as_int, dynamic) {
            return Some(if dynamic_on_left {
                binop_typed(op, &SmtValue::Int(i), rhs)
            } else {
                binop_typed(op, lhs, &SmtValue::Int(i))
            });
        }
        if let Some(b) = backend!(dynamic_as_bool, dynamic) {
            return Some(if dynamic_on_left {
                binop_typed(op, &SmtValue::Bool(b), rhs)
            } else {
                binop_typed(op, lhs, &SmtValue::Bool(b))
            });
        }
        return Some(match op {
            IRBinOp::OpEq => Ok(SmtValue::Bool(backend!(dynamic_eq, dynamic, d2))),
            IRBinOp::OpNEq => Ok(SmtValue::Bool(backend!(
                bool_not,
                &backend!(dynamic_eq, dynamic, d2)
            ))),
            _ => Err(format!(
                "type error: cannot apply {op} to ADT/Dynamic operands"
            )),
        });
    }
    Some(match coerce_dynamic(op, dynamic, other) {
        Ok(coerced) if dynamic_on_left => binop_typed(op, &coerced, rhs),
        Ok(coerced) => binop_typed(op, lhs, &coerced),
        Err(err) => Err(err),
    })
}

fn coerce_dynamic(op: IRBinOp, dynamic: &Dynamic, other: &SmtValue) -> BinopResult {
    match other {
        SmtValue::Int(_) => backend!(dynamic_as_int, dynamic)
            .map(SmtValue::Int)
            .ok_or_else(|| format!("type error: Dynamic->Int cast failed in {op}")),
        SmtValue::Bool(_) => backend!(dynamic_as_bool, dynamic)
            .map(SmtValue::Bool)
            .ok_or_else(|| format!("type error: Dynamic->Bool cast failed in {op}")),
        SmtValue::Real(_) => backend!(dynamic_as_real, dynamic)
            .map(SmtValue::Real)
            .ok_or_else(|| format!("type error: Dynamic->Real cast failed in {op}")),
        SmtValue::Float(_) => backend!(dynamic_as_float, dynamic)
            .map(SmtValue::Float)
            .ok_or_else(|| format!("type error: Dynamic->Float cast failed in {op}")),
        SmtValue::Dynamic(_) => unreachable!("handled by dynamic_binop"),
        SmtValue::Array(_) => Err(format!("type error: cannot apply {op} to Array operand")),
        SmtValue::Tuple { .. } | SmtValue::SeqUpdate { .. } | SmtValue::SeqView { .. } => Err(
            format!("type error: cannot apply {op} to structured operand"),
        ),
        SmtValue::Func(_) => Err(format!("type error: cannot apply {op} to function value")),
    }
}

/// Negate a boolean or apply unary minus in the operand's numeric domain.
/// Accepts IR op names: `"OpNot"`, `"OpNeg"`.
pub fn unop(op: &str, val: &SmtValue) -> Result<SmtValue, String> {
    let op = IRUnOp::try_from(op)?;
    unop_typed(op, val)
}

fn unop_typed(op: IRUnOp, val: &SmtValue) -> Result<SmtValue, String> {
    match op {
        IRUnOp::OpNot => {
            let b = val.as_bool()?;
            Ok(SmtValue::Bool(backend!(bool_not, b)))
        }
        IRUnOp::OpNeg => {
            if let SmtValue::Float(float) = val {
                return Ok(SmtValue::Float(backend!(float_neg, float)));
            }
            if let SmtValue::Real(real) = val {
                let zero = backend!(real_val, 0, 1);
                return Ok(SmtValue::Real(backend!(real_sub, &[&zero, real])));
            }
            let i = val.as_int()?;
            Ok(SmtValue::Int(backend!(int_neg, i)))
        }

        // Collection unary operations
        IRUnOp::OpSetEmpty => {
            let arr = val.as_array()?;
            let sort = backend!(array_get_sort, arr);
            let empty = backend!(
                array_const_array,
                &backend!(sort_array_domain, &sort).unwrap(),
                &backend!(dynamic_from_bool, &backend!(bool_const, false)),
            );
            Ok(SmtValue::Bool(backend!(array_eq, arr, empty)))
        }
        IRUnOp::OpSetSize => {
            // Set size via cardinality — reuse existing Card encoding path
            Err("Set::size should use # (cardinality) operator".to_owned())
        }
        IRUnOp::OpSeqHead => {
            let arr = val.as_array()?;
            let zero = backend!(int_lit, 0);
            Ok(SmtValue::Dynamic(backend!(
                array_select,
                arr,
                &backend!(dynamic_from_int, &zero),
            )))
        }
        IRUnOp::OpSeqTail => {
            let arr = val.as_array()?;
            let idx = backend!(dynamic_fresh, "st", &backend!(int_sort));
            let idx_int = backend!(dynamic_as_int, &idx)
                .ok_or_else(|| "Seq::tail expected Int sequence index".to_owned())?;
            let one = backend!(int_lit, 1);
            let shifted = backend!(int_add, &[&idx_int, &one]);
            let body = backend!(array_select, arr, &backend!(dynamic_from_int, &shifted));
            let tail = backend!(lambda, &[&idx], &body);
            Ok(SmtValue::Array(tail))
        }
        IRUnOp::OpSeqLength => {
            // Seq length via cardinality
            Err("Seq::length should use # (cardinality) operator".to_owned())
        }
        IRUnOp::OpSeqEmpty => {
            // Check if sequence is empty (length == 0)
            Err("Seq::empty requires length tracking".to_owned())
        }
        // Map::domain, Map::range — deferred: requires domain tracking.
        IRUnOp::OpMapDomain
        | IRUnOp::OpMapRange
        | IRUnOp::OpRelTranspose
        | IRUnOp::OpRelReach
        | IRUnOp::OpRelationTranspose
        | IRUnOp::OpRelationReach => Err(format!("unsupported unop: {op}")),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn assert_unsat_with(assertion: &Bool) {
        let solver = AbideSolver::new();
        solver.assert(assertion);
        assert_eq!(solver.check(), SatResult::Unsat);
    }

    fn variant(name: &str, fields: &[(&str, IRType)]) -> IRVariant {
        IRVariant {
            name: name.to_owned(),
            fields: fields
                .iter()
                .map(|(field, ty)| crate::ir::types::IRVariantField {
                    name: (*field).to_owned(),
                    ty: ty.clone(),
                })
                .collect(),
        }
    }

    /// A field-less reference to an enum, as lowering emits for a recursive
    /// occurrence.
    fn reference(name: &str) -> IRType {
        IRType::Enum {
            name: name.to_owned(),
            variants: Vec::new(),
        }
    }

    fn group_names(root: &str, definition: &[IRVariant]) -> Vec<String> {
        recursive_enum_group(root, definition)
            .into_iter()
            .map(|(name, _)| name)
            .collect()
    }

    #[test]
    fn recursive_enum_groups_follow_product_and_sequence_edges() {
        let expr = [
            variant("Lit", &[("value", IRType::Int)]),
            variant("Neg", &[("inner", reference("Expr"))]),
        ];
        assert_eq!(group_names("Expr", &expr), ["Expr"]);

        let term = vec![
            variant("Num", &[("n", IRType::Int)]),
            variant("Do", &[("body", reference("Stmt"))]),
        ];
        let colour = vec![variant("Red", &[]), variant("Green", &[])];
        let stmt = [
            variant("Skip", &[]),
            variant(
                "Eval",
                &[(
                    "e",
                    IRType::Enum {
                        name: "Term".to_owned(),
                        variants: term.clone(),
                    },
                )],
            ),
            // A payload enum that does not refer back stays outside the group.
            variant(
                "Paint",
                &[(
                    "colour",
                    IRType::Enum {
                        name: "Colour".to_owned(),
                        variants: colour,
                    },
                )],
            ),
        ];
        assert_eq!(group_names("Stmt", &stmt), ["Stmt", "Term"]);

        let group = [variant(
            "Pair",
            &[(
                "edge",
                IRType::Tuple {
                    elements: vec![
                        IRType::Int,
                        IRType::Enum {
                            name: "Term".into(),
                            variants: term,
                        },
                    ],
                },
            )],
        )];
        assert_eq!(group_names("Stmt", &group), ["Stmt", "Term"]);

        // A sequence element links enums into one group, as a direct field
        // does.
        let bush = vec![variant("Bud", &[("rose", reference("Rose"))])];
        let rose = [
            variant("Tip", &[]),
            variant(
                "Branch",
                &[(
                    "sub",
                    IRType::Seq {
                        element: Box::new(IRType::Enum {
                            name: "Bush".to_owned(),
                            variants: bush,
                        }),
                    },
                )],
            ),
        ];
        assert_eq!(group_names("Rose", &rose), ["Rose", "Bush"]);

        // A set element does not: such recursion is rejected separately.
        let tree = [
            variant("Leaf", &[]),
            variant(
                "Node",
                &[(
                    "kids",
                    IRType::Set {
                        element: Box::new(reference("Tree")),
                    },
                )],
            ),
        ];
        assert_eq!(group_names("Tree", &tree), ["Tree"]);
    }

    #[test]
    fn recursive_backend_cvc5_sequence_round_trip() {
        super::super::set_active_solver_family(SolverFamily::Cvc5).unwrap();
        a_sequence_field_holds_values_of_the_datatype();
        super::super::set_active_solver_family(SolverFamily::Z3).unwrap();
    }

    #[test]
    fn recursive_backend_cvc5_optional_map_entries() {
        super::super::set_active_solver_family(SolverFamily::Cvc5).unwrap();
        recursive_map_option_preserves_presence_and_projection();
        super::super::set_active_solver_family(SolverFamily::Z3).unwrap();
    }

    #[test]
    fn a_sequence_field_holds_values_of_the_datatype() {
        let json = [
            variant("Null", &[]),
            variant(
                "Arr",
                &[(
                    "items",
                    IRType::Seq {
                        element: Box::new(reference("Json")),
                    },
                )],
            ),
        ];
        set_enum_definitions(HashMap::from([("Json".to_owned(), json.to_vec())]));
        let sort = enum_sort("Json", &json).expect("nested recursive enum sort");
        let arr = &sort.variants[1];
        let element = dynamic_const("nested_element", &sort.sort());
        let items = seq_literal(&reference("Json"), &[SmtValue::Dynamic(element.clone())])
            .expect("sequence of the datatype");
        let wrapped = func_decl_apply(&arr.constructor, &[&items.to_dynamic()]);
        let unwrapped = SmtValue::Dynamic(func_decl_apply(&arr.accessors[0], &[&wrapped]));
        let head = seq_head(&unwrapped, &reference("Json")).expect("head of the field");
        set_enum_definitions(HashMap::new());
        assert_value_eq(&head, &SmtValue::Dynamic(element));
        assert!(ENUM_SORT_PLACEHOLDERS.with(|slot| slot.borrow().is_empty()));
    }

    #[test]
    fn recursive_product_projects_the_original_field() {
        let child_ty = reference("ProductTree");
        let fields = [IRType::Int, child_ty.clone()];
        let tree = [
            variant("Leaf", &[]),
            variant(
                "Tag",
                &[(
                    "pair",
                    IRType::Tuple {
                        elements: fields.to_vec(),
                    },
                )],
            ),
        ];
        set_enum_definitions(HashMap::from([("ProductTree".to_owned(), tree.to_vec())]));
        let family = enum_sort("ProductTree", &tree).expect("group containing the tuple");
        let tuple = tuple_sort(&fields).expect("same product sort outside the group");
        let value = dynamic_const("product_child", &family.sort());
        let tag = dynamic_const("product_label", &ir_type_to_sort(&IRType::Int).unwrap());
        let pair = func_decl_apply(&tuple.variants[0].constructor, &[&tag, &value]);
        let wrapped = func_decl_apply(&family.variants[1].constructor, &[&pair]);
        let children = func_decl_apply(&family.variants[1].accessors[0], &[&wrapped]);
        let right = func_decl_apply(&tuple.variants[0].accessors[1], &[&children]);
        assert_value_eq(&SmtValue::Dynamic(right), &SmtValue::Dynamic(value));
        set_enum_definitions(HashMap::new());
    }

    #[test]
    fn a_recursive_field_holds_a_value_of_the_datatype() {
        let expr = [
            variant("Lit", &[("value", IRType::Int)]),
            variant("Neg", &[("inner", reference("Expr"))]),
        ];
        let sort = enum_sort("Expr", &expr).expect("recursive enum sort");
        let neg = &sort.variants[1];
        let inner = dynamic_const("recursive_field_value", &sort.sort());
        // Before recursive sorts the field was an integer, and applying the
        // constructor to a datatype value was ill-sorted.
        let wrapped = func_decl_apply(&neg.constructor, &[&inner]);
        let unwrapped = func_decl_apply(&neg.accessors[0], &[&wrapped]);
        assert_value_eq(&SmtValue::Dynamic(unwrapped), &SmtValue::Dynamic(inner));
    }

    #[test]
    fn recursive_map_option_preserves_presence_and_projection() {
        let child = reference("Document");
        let map = IRType::Map {
            key: Box::new(IRType::Int),
            value: Box::new(child.clone()),
        };
        let doc = [
            variant("Null", &[]),
            variant("Obj", &[("fields", map.clone())]),
        ];
        set_enum_definitions(HashMap::from([("Document".to_owned(), doc.to_vec())]));
        // Resolving a map before the enum must still use the group's option sort.
        let empty = dynamic_to_typed_value(default_dynamic(&map).expect("recursive map"), &map);
        let dt = enum_sort("Document", &doc).unwrap();
        let item = SmtValue::Dynamic(dynamic_const("item", &dt.sort()));
        let stored = map_store(&empty, &int_val(7), &item, &child).unwrap();
        let wrapped = func_decl_apply(&dt.variants[1].constructor, &[&stored.to_dynamic()]);
        let fields = dynamic_to_typed_value(
            func_decl_apply(&dt.variants[1].accessors[0], &[&wrapped]),
            &map,
        );
        assert_bool_value(map_has(&fields, &int_val(7), &child).unwrap(), true);
        assert_bool_value(map_has(&fields, &int_val(8), &child).unwrap(), false);
        assert_value_eq(&map_lookup(&fields, &int_val(7), &child).unwrap(), &item);
        assert_unsat_with(&smt_eq(&item, &SmtValue::Dynamic(wrapped)).unwrap());
        set_enum_definitions(HashMap::new());
    }

    #[test]
    fn recursion_through_a_container_is_an_error_not_an_integer_field() {
        let json = [
            variant("Null", &[]),
            variant(
                "Obj",
                &[(
                    "members",
                    IRType::Map {
                        key: Box::new(reference("Json")),
                        value: Box::new(IRType::Int),
                    },
                )],
            ),
        ];
        set_enum_definitions(HashMap::from([("Json".to_owned(), json.to_vec())]));
        let error = enum_sort("Json", &json).expect_err("nested recursion is unsupported");
        set_enum_definitions(HashMap::new());
        assert_eq!(
            error,
            crate::messages::recursive_enum_through_container("Json")
        );
        // The failed construction leaves no enum marked as in progress.
        assert!(ENUM_SORTS_IN_PROGRESS.with(|slot| slot.borrow().is_empty()));
        assert!(ENUM_SORT_PLACEHOLDERS.with(|slot| slot.borrow().is_empty()));
    }

    fn assert_value_eq(actual: &SmtValue, expected: &SmtValue) {
        let eq = smt_eq(actual, expected).expect("value equality should encode");
        assert_unsat_with(&bool_not(&eq));
    }

    fn assert_bool_value(actual: SmtValue, expected: bool) {
        assert_value_eq(&actual, &bool_val(expected));
    }

    fn assert_int_value(actual: SmtValue, expected: i64) {
        assert_value_eq(&actual, &int_val(expected));
    }

    fn assert_real_value(actual: SmtValue, numerator: i64, denominator: i64) {
        assert_value_eq(&actual, &real_val(numerator, denominator));
    }

    #[test]
    fn symbolic_concat_tail_exposes_the_left_step_without_assuming_nonempty() {
        for family in [SolverFamily::Z3, SolverFamily::Cvc5] {
            super::super::set_active_solver_family(family).unwrap();
            let ty = IRType::Int;
            let sort = seq_sort(&ty).unwrap();
            let a = SmtValue::Dynamic(dynamic_fresh("a", &sort));
            let b = SmtValue::Dynamic(dynamic_fresh("b", &sort));
            let joined = seq_concat(&a, &b, &ty).unwrap();
            let tail = seq_tail(&joined, &ty).unwrap();
            let SmtValue::SeqView { view, .. } = &tail else {
                panic!("tail needs a view")
            };
            assert!(
                matches!(view.as_ref(),SequenceView::Choice(_,SmtValue::SeqView{view: step,..},_) if matches!(step.as_ref(),SequenceView::Concat(..))),
                "must expose the induction step behind its guard"
            );
            // Native concatenation has no view and serves as an independent oracle.
            let raw = SmtValue::Dynamic(joined.to_dynamic());
            let solver = AbideSolver::new();
            solver.set_timeout(3000);
            solver.assert(int_le(
                seq_length(&a, &ty).unwrap().as_int().unwrap(),
                &int_lit(3),
            ));
            solver.assert(bool_or(&[
                &smt_neq(&tail, &seq_tail(&raw, &ty).unwrap()).unwrap(),
                &smt_neq(
                    &seq_head(&joined, &ty).unwrap(),
                    &seq_head(&raw, &ty).unwrap(),
                )
                .unwrap(),
            ]));
            assert_eq!(solver.check(), SatResult::Unsat, "{family:?}");
        }
        super::super::set_active_solver_family(SolverFamily::Z3).unwrap();
    }

    #[test]
    fn sequence_slice_index_rebases_symbolic_positions() {
        let ty = IRType::Int;
        let xs = SmtValue::Dynamic(dynamic_fresh("xs", &seq_sort(&ty).unwrap()));
        let lo = int_var("lo");
        let hi = int_var("hi");
        let j = int_var("j");
        let solver = AbideSolver::new();
        solver.set_timeout(1500);
        let check = |condition: Bool| {
            solver.assert(condition);
            Ok(())
        };
        let prefix = seq_cut(&xs, &hi, true, check).unwrap();
        let slice = seq_cut(&prefix, &lo, false, check).unwrap();
        let offset = SmtValue::Int(int_add(&[lo.as_int().unwrap(), j.as_int().unwrap()]));
        solver.assert(int_ge(j.as_int().unwrap(), &int_lit(0)));
        solver.assert(int_lt(offset.as_int().unwrap(), hi.as_int().unwrap()));
        solver.assert(
            smt_neq(
                &seq_index(&slice, &j, &ty).unwrap(),
                &seq_index(&xs, &offset, &ty).unwrap(),
            )
            .unwrap(),
        );
        assert_eq!(solver.check(), SatResult::Unsat);
    }

    #[test]
    fn normalized_sequence_reads_agree_with_native_in_and_out_of_bounds() {
        for family in [SolverFamily::Z3, SolverFamily::Cvc5] {
            super::super::set_active_solver_family(family).unwrap();
            {
                let ty = IRType::Int;
                let xs = SmtValue::Dynamic(dynamic_fresh(
                    "xs",
                    &seq_sort(&ty).expect("valid test encoding"),
                ));
                let singleton = seq_literal(&ty, &[int_val(7)]).expect("valid test encoding");
                let prepend = seq_concat(&singleton, &xs, &ty).unwrap();
                let native_tail = SmtValue::Dynamic(backend!(
                    seq_extract,
                    &prepend.to_dynamic(),
                    &int_lit(1),
                    &backend!(seq_length, &prepend.to_dynamic())
                ));
                let solver = AbideSolver::new();
                solver.set_timeout(1000);
                solver.assert(bool_not(
                    &smt_eq(&seq_tail(&prepend, &ty).unwrap(), &native_tail).unwrap(),
                ));
                assert_eq!(
                    solver.check(),
                    SatResult::Unsat,
                    "{family:?}: tail identity"
                );
                let literal =
                    seq_literal(&ty, &[int_val(7), int_val(8)]).expect("valid test encoding");
                let tail = seq_tail(&xs, &ty).unwrap();
                let joined = seq_concat(&literal, &tail, &ty).unwrap();
                let choice = smt_ite(bool_var("choice").as_bool().unwrap(), &joined, &literal);
                for value in [&literal, &tail, &joined, &choice] {
                    let i = int_var("index");
                    let normalized = seq_index(value, &i, &ty).unwrap();
                    let native = dynamic_to_typed_value(
                        backend!(seq_nth, &value.to_dynamic(), i.as_int().unwrap()),
                        &ty,
                    );
                    let solver = AbideSolver::new();
                    solver.set_timeout(1000);
                    solver.assert(int_le(
                        seq_length(&xs, &ty).unwrap().as_int().unwrap(),
                        &int_lit(2),
                    ));
                    // No restriction on the index: negative and past-end reads
                    // must keep exactly the native unspecified value.
                    solver.assert(bool_not(&smt_eq(&normalized, &native).unwrap()));
                    assert_eq!(solver.check(), SatResult::Unsat, "{family:?}: {value:?}");
                }
            }
            super::super::set_active_solver_family(SolverFamily::Z3).unwrap();
        }
    }

    #[test]
    fn sequence_prefix_induction_keeps_symbolic_index_reasoning_small() {
        for family in [SolverFamily::Z3, SolverFamily::Cvc5] {
            super::super::set_active_solver_family(family).unwrap();
            {
                let ty = IRType::Int;
                let xs = SmtValue::Dynamic(dynamic_fresh(
                    "xs",
                    &seq_sort(&ty).expect("valid test encoding"),
                ));
                let rest = SmtValue::Dynamic(dynamic_fresh(
                    "rest",
                    &seq_sort(&ty).expect("valid test encoding"),
                ));
                let n = int_var("n");
                let i = int_var("i");
                let tail = seq_tail(&xs, &ty).unwrap();
                let head = seq_index(&xs, &int_val(0), &ty).unwrap();
                let built = seq_concat(
                    &seq_literal(&ty, &[head]).expect("valid test encoding"),
                    &rest,
                    &ty,
                )
                .unwrap();
                let zero = int_eq(n.as_int().unwrap(), &int_lit(0));
                let result = super::super::encode::encode_ite(
                    &zero,
                    &seq_literal(&ty, &[]).expect("valid test encoding"),
                    &built,
                )
                .unwrap();
                let in_range = |limit: &Int| {
                    bool_and(&[
                        &int_ge(i.as_int().unwrap(), &int_lit(0)),
                        &int_lt(i.as_int().unwrap(), limit),
                    ])
                };
                let previous = int_sub(&[n.as_int().unwrap(), &int_lit(1)]);
                let ih = forall(
                    &[&i.to_dynamic()],
                    &bool_implies(
                        &in_range(&previous),
                        &smt_eq(
                            &seq_index(&rest, &i, &ty).unwrap(),
                            &seq_index(&tail, &i, &ty).unwrap(),
                        )
                        .unwrap(),
                    ),
                );
                let goal = forall(
                    &[&i.to_dynamic()],
                    &bool_implies(
                        &in_range(n.as_int().unwrap()),
                        &smt_eq(
                            &seq_index(&result, &i, &ty).unwrap(),
                            &seq_index(&xs, &i, &ty).unwrap(),
                        )
                        .unwrap(),
                    ),
                );
                let solver = AbideSolver::new();
                solver.set_timeout(1000);
                solver.assert(int_ge(n.as_int().unwrap(), &int_lit(0)));
                solver.assert(int_le(
                    n.as_int().unwrap(),
                    seq_length(&xs, &ty).unwrap().as_int().unwrap(),
                ));
                solver.assert(bool_implies(
                    &bool_not(&zero),
                    &int_eq(seq_length(&rest, &ty).unwrap().as_int().unwrap(), &previous),
                ));
                solver.assert(bool_implies(&bool_not(&zero), &ih));
                solver.assert(bool_not(&goal));
                assert_eq!(solver.check(), SatResult::Unsat, "{family:?}");
            }
            super::super::set_active_solver_family(SolverFamily::Z3).unwrap();
        }
    }

    #[test]
    fn float_state_equality_preserves_nan_and_signed_zero() {
        for (left, right, expected) in [
            (f64::NAN, f64::NAN, true),
            (0.0, -0.0, false),
            (0.25, 0.25, true),
        ] {
            let eq = smt_eq(&float_lit(left), &float_lit(right)).expect("float storage equality");
            assert_unsat_with(&bool_not(&bool_eq(&eq, &bool_const(expected))));
        }
        // Source == keeps IEEE equality, distinct from copying a stored value.
        assert_bool_value(
            binop("OpEq", &float_lit(f64::NAN), &float_lit(f64::NAN)).unwrap(),
            false,
        );
        assert_bool_value(
            binop("OpEq", &float_lit(0.0), &float_lit(-0.0)).unwrap(),
            true,
        );
    }

    /// Assert a `float` SMT value equals a literal via the IEEE-754 `OpEq`
    /// predicate, distinct from structural equality used for storing values.
    fn assert_float_value(actual: SmtValue, expected: f64) {
        let eq = binop("OpEq", &actual, &float_lit(expected)).expect("float eq");
        let SmtValue::Bool(b) = eq else {
            panic!("float OpEq should yield Bool, got {eq:?}");
        };
        assert_unsat_with(&bool_not(&b));
    }

    fn int_set(elements: &[i64]) -> SmtValue {
        let set_ty = IRType::Set {
            element: Box::new(IRType::Int),
        };
        let set = dynamic_to_typed_value(
            default_dynamic(&set_ty).expect("valid test encoding"),
            &set_ty,
        );
        let mut array = set
            .as_array()
            .expect("set default should decode as array")
            .clone();
        for element in elements {
            array = array.store(
                &int_val(*element).to_dynamic(),
                &bool_val(true).to_dynamic(),
            );
        }
        SmtValue::Array(array)
    }

    fn assert_int_member(set: &SmtValue, element: i64, expected: bool) {
        let member = binop("OpSetMember", &int_val(element), set).expect("set membership");
        assert_bool_value(member, expected);
    }

    #[test]
    fn backend_neutral_ast_extension_traits_dispatch_to_active_backend() {
        let t = <Bool as BoolAstExt>::from_bool(true);
        let f = <Bool as BoolAstExt>::from_bool(false);
        let b = <Bool as BoolAstExt>::new_const("smt_ext_b");
        let not_b = <Bool as BoolAstExt>::not(&b);
        let excluded_middle = <Bool as BoolAstExt>::or(&[&b, &not_b]);
        let conjunction = <Bool as BoolAstExt>::and(&[&t, &excluded_middle]);
        let xor_tf = <Bool as BoolAstExt>::xor(&t, &f);
        let implication = <Bool as BoolAstExt>::implies(&conjunction, &xor_tf);
        let bool_eq_self = <Bool as BoolAstExt>::eq(&b, b.clone());

        let one = <Int as IntAstExt>::from_i64(1);
        let two = <Int as IntAstExt>::new_const("smt_ext_i");
        let int_constraints = [
            <Int as IntAstExt>::lt(&one, two.clone()),
            <Int as IntAstExt>::le(&one, two.clone()),
            <Int as IntAstExt>::gt(&two, one.clone()),
            <Int as IntAstExt>::ge(&two, one.clone()),
            <Int as IntAstExt>::eq(&one, one.clone()),
        ];

        let SmtValue::Real(real_one) = real_val(1, 1) else {
            panic!("expected real");
        };
        let SmtValue::Real(real_two) = real_val(2, 1) else {
            panic!("expected real");
        };
        let real_constraints = [
            <Real as RealAstExt>::lt(&real_one, real_two.clone()),
            <Real as RealAstExt>::le(&real_one, real_two.clone()),
            <Real as RealAstExt>::gt(&real_two, real_one.clone()),
            <Real as RealAstExt>::ge(&real_two, real_one.clone()),
            <Real as RealAstExt>::eq(&real_one, real_one.clone()),
        ];

        let _ = <Sort as SortExt>::int();
        let _ = <Sort as SortExt>::bool();
        let _ = <Sort as SortExt>::real();

        let solver = AbideSolver::new();
        solver.assert(&implication);
        solver.assert(&bool_eq_self);
        solver.assert(&int_eq(&two, &int_lit(2)));
        for constraint in &int_constraints {
            solver.assert(constraint);
        }
        for constraint in &real_constraints {
            solver.assert(constraint);
        }
        assert_eq!(solver.check(), SatResult::Sat);
    }

    #[test]
    fn backend_helper_names_hashes_and_dynamic_projection_are_observable() {
        assert_eq!(sort_name(&sort_int()), "Int");
        assert_eq!(sort_name(&sort_bool()), "Bool");
        assert_eq!(sort_name(&sort_real()), "Real");

        let decl = func_decl("smt_helper_decl", &[&sort_int()], &sort_bool());
        assert_eq!(func_decl_name(&decl), "smt_helper_decl");
        assert_eq!(decl.name(), "smt_helper_decl");

        let int_hash = stable_hash_hex("Int");
        let bool_hash = stable_hash_hex("Bool");
        assert_eq!(int_hash.len(), 16);
        assert_eq!(bool_hash.len(), 16);
        assert_ne!(int_hash, bool_hash);

        let real_dynamic = real_val(3, 2).to_dynamic();
        let projected_real =
            dynamic_as_real(&real_dynamic).expect("dynamic should project to real");
        assert_value_eq(&SmtValue::Real(projected_real), &real_val(3, 2));

        let float_dynamic = float_lit(0.25).to_dynamic();
        let projected_float =
            dynamic_as_float(&float_dynamic).expect("dynamic should project to float");
        assert_eq!(float_as_f64(&projected_float), 0.25);
    }

    #[test]
    fn tuple_value_rejects_arity_mismatch_before_encoding() {
        let err = tuple_value(&[IRType::Int, IRType::Bool], vec![int_val(1)])
            .expect_err("tuple arity mismatch should be rejected");
        assert!(err.contains("tuple arity mismatch"));
        assert!(err.contains("type has 2 elements"));
        assert!(err.contains("value has 1"));
    }

    #[test]
    fn smt_eq_compares_tuple_values_structurally() {
        let left = tuple_value(
            &[IRType::Int, IRType::Bool],
            vec![int_val(1), bool_val(true)],
        )
        .expect("left tuple");
        let same = tuple_value(
            &[IRType::Int, IRType::Bool],
            vec![int_val(1), bool_val(true)],
        )
        .expect("same tuple");
        let different = tuple_value(
            &[IRType::Int, IRType::Bool],
            vec![int_val(1), bool_val(false)],
        )
        .expect("different tuple");

        let same_eq = smt_eq(&left, &same).expect("same tuple equality");
        assert_unsat_with(&bool_not(&same_eq));
        let different_eq = smt_eq(&left, &different).expect("different tuple equality");
        assert_unsat_with(&different_eq);

        let short = SmtValue::Tuple {
            value: int_val(0).to_dynamic(),
            elements: vec![int_val(1)],
        };
        let arity_eq = smt_eq(&left, &short).expect("tuple arity mismatch equality");
        assert_unsat_with(&arity_eq);
    }

    #[test]
    fn uniform_sequence_update_reductions_match_native_terms() {
        for family in [SolverFamily::Z3, SolverFamily::Cvc5] {
            solver::set_active_solver_family(family).unwrap();
            for length in 0..=3 {
                let elements: Vec<_> = (0..length)
                    .map(|i| int_var(&format!("element_{i}")))
                    .collect();
                let xs = seq_literal(&IRType::Int, &elements).expect("valid test encoding");
                for index in -1..=length + 1 {
                    let updated =
                        seq_update(&xs, &int_val(index), &int_var("replacement")).unwrap();
                    let native = SmtValue::Dynamic(updated.to_dynamic());
                    assert_value_eq(
                        &seq_length(&updated, &IRType::Int).unwrap(),
                        &seq_length(&native, &IRType::Int).unwrap(),
                    );
                    for key in -1..=length + 1 {
                        assert_value_eq(
                            &seq_index(&updated, &int_val(key), &IRType::Int).unwrap(),
                            &seq_index(&native, &int_val(key), &IRType::Int).unwrap(),
                        );
                    }
                }
            }
        }
        solver::set_active_solver_family(SolverFamily::Z3).unwrap();
    }

    #[test]
    fn uniform_sequence_update_symbolic_frame() {
        for family in [SolverFamily::Z3, SolverFamily::Cvc5] {
            solver::set_active_solver_family(family).unwrap();
            let xs = SmtValue::Dynamic(dynamic_const(
                "update_xs",
                &seq_sort(&IRType::Int).expect("valid test encoding"),
            ));
            let i = SmtValue::Int(int_const("update_i"));
            let j = SmtValue::Int(int_const("update_j"));
            let updated = seq_update(&xs, &i, &int_val(9)).unwrap();
            let len = seq_length(&xs, &IRType::Int).unwrap();
            let solver = AbideSolver::new();
            solver.set_timeout(5000);
            for k in [&i, &j] {
                solver.assert(int_ge(k.as_int().unwrap(), &int_lit(0)));
                solver.assert(int_lt(k.as_int().unwrap(), len.as_int().unwrap()));
            }
            solver.assert(smt_neq(&i, &j).unwrap());
            solver.assert(
                smt_neq(
                    &seq_index(&updated, &j, &IRType::Int).unwrap(),
                    &seq_index(&xs, &j, &IRType::Int).unwrap(),
                )
                .unwrap(),
            );
            assert_eq!(solver.check(), SatResult::Unsat, "{family:?}");
        }
        solver::set_active_solver_family(SolverFamily::Z3).unwrap();
    }

    #[test]
    fn symbolic_sequence_length_is_nonnegative() {
        let xs = SmtValue::Dynamic(dynamic_const(
            "xs",
            &seq_sort(&IRType::Int).expect("valid test encoding"),
        ));
        let length = seq_length(&xs, &IRType::Int).unwrap();
        assert_unsat_with(&int_lt(length.as_int().unwrap(), &int_lit(0)));
    }

    #[test]
    fn sequence_equality_ignores_out_of_range_array_entries() {
        let empty = seq_literal(&IRType::Int, &[]).expect("valid test encoding");
        let one = seq_literal(&IRType::Int, &[int_val(42)]).expect("valid test encoding");
        let tail = seq_tail(&one, &IRType::Int).unwrap();
        assert_value_eq(&tail, &empty);
        assert_bool_value(binop("OpEq", &tail, &empty).unwrap(), true);
        assert_bool_value(binop("OpNEq", &tail, &empty).unwrap(), false);
        assert_bool_value(binop("OpEq", &one, &empty).unwrap(), false);
        let other = seq_literal(&IRType::Int, &[int_val(43)]).expect("valid test encoding");
        assert_bool_value(binop("OpEq", &one, &other).unwrap(), false);
        let nested_ty = IRType::Seq {
            element: Box::new(IRType::Int),
        };
        let nested_tail = seq_literal(&nested_ty, &[tail]).expect("valid test encoding");
        let nested_empty = seq_literal(&nested_ty, &[empty]).expect("valid test encoding");
        assert_value_eq(&nested_tail, &nested_empty);
        let nested_other = seq_literal(&nested_ty, &[other]).expect("valid test encoding");
        assert_bool_value(binop("OpEq", &nested_tail, &nested_other).unwrap(), false);
    }

    #[test]
    fn sequence_logical_equality_and_lengths_work_on_both_backends() {
        for family in [SolverFamily::Z3, SolverFamily::Cvc5] {
            solver::set_active_solver_family(family).unwrap();
            let one = seq_literal(&IRType::Int, &[int_val(3)]).expect("valid test encoding");
            let empty = seq_literal(&IRType::Int, &[]).expect("valid test encoding");
            let tail = seq_tail(&one, &IRType::Int).unwrap();
            assert_value_eq(&tail, &empty);
            assert_int_value(seq_length(&tail, &IRType::Int).unwrap(), 0);
            assert_value_eq(&seq_concat(&empty, &one, &IRType::Int).unwrap(), &one);
            assert_bool_value(binop("OpEq", &one, &empty).unwrap(), false);
            symbolic_sequence_length_is_nonnegative();
        }
        solver::set_active_solver_family(SolverFamily::Z3).unwrap();
    }

    #[test]
    fn smt_eq_proves_typed_and_dynamic_equalities() {
        let int_eq_true = smt_eq(&int_val(1), &int_val(1)).expect("int equality");
        assert_unsat_with(&bool_not(&int_eq_true));

        let int_eq_false = smt_eq(&int_val(1), &int_val(2)).expect("int disequality");
        assert_unsat_with(&int_eq_false);

        let real_eq_true = smt_eq(&real_val(1, 2), &real_val(1, 2)).expect("real equality");
        assert_unsat_with(&bool_not(&real_eq_true));

        let mixed_eq_true = smt_eq(&int_val(1), &real_val(1, 1)).expect("int/real equality");
        assert_unsat_with(&bool_not(&mixed_eq_true));

        let dynamic_int = SmtValue::Dynamic(int_val(3).to_dynamic());
        let dynamic_eq = smt_eq(&dynamic_int, &int_val(3)).expect("dynamic/int equality");
        assert_unsat_with(&bool_not(&dynamic_eq));

        let dynamic_eq = smt_eq(&dynamic_int, &SmtValue::Dynamic(int_val(3).to_dynamic()))
            .expect("dynamic/dynamic equality");
        assert_unsat_with(&bool_not(&dynamic_eq));

        let set_ty = IRType::Set {
            element: Box::new(IRType::Int),
        };
        let empty_left = dynamic_to_typed_value(
            default_dynamic(&set_ty).expect("valid test encoding"),
            &set_ty,
        );
        let empty_right = dynamic_to_typed_value(
            default_dynamic(&set_ty).expect("valid test encoding"),
            &set_ty,
        );
        let set_eq = smt_eq(&empty_left, &empty_right).expect("array equality");
        assert_unsat_with(&bool_not(&set_eq));
    }

    #[test]
    fn float_joins_retain_the_binary64_sort() {
        let a = float_lit(-0.0);
        let b = float_lit(0.0);
        let cond = bool_const(true);
        for merged in [
            smt_ite(&cond, &a, &b),
            crate::verify::encode::encode_ite(&cond, &a, &b).unwrap(),
        ] {
            assert!(matches!(merged, SmtValue::Float(_)), "{merged:?}");
            assert_unsat_with(&bool_not(&smt_eq(&merged, &a).unwrap()));
        }
    }

    #[test]
    fn float_dynamic_comparisons_recover_source_equality() {
        for (a, b, eq) in [(f64::NAN, f64::NAN, false), (-0.0, 0.0, true)] {
            let left = SmtValue::Dynamic(float_lit(a).to_dynamic());
            let right = SmtValue::Dynamic(float_lit(b).to_dynamic());
            assert_bool_value(binop("OpEq", &left, &right).unwrap(), eq);
            assert_bool_value(binop("OpNEq", &left, &right).unwrap(), !eq);
            assert_bool_value(SmtValue::Bool(smt_eq(&left, &right).unwrap()), !eq);
        }
    }

    #[test]
    fn smt_ite_preserves_branch_sorts_and_values() {
        let true_cond = bool_val(true).to_bool().expect("bool cond");
        let int_choice = smt_ite(&true_cond, &int_val(7), &int_val(9));
        assert!(matches!(int_choice, SmtValue::Int(_)));
        let int_eq = smt_eq(&int_choice, &int_val(7)).expect("int ite equality");
        assert_unsat_with(&bool_not(&int_eq));

        let false_cond = bool_val(false).to_bool().expect("bool cond");
        let bool_choice = smt_ite(&false_cond, &bool_val(true), &bool_val(false));
        assert!(matches!(bool_choice, SmtValue::Bool(_)));
        let bool_eq = smt_eq(&bool_choice, &bool_val(false)).expect("bool ite equality");
        assert_unsat_with(&bool_not(&bool_eq));

        let real_choice = smt_ite(&true_cond, &real_val(7, 2), &real_val(9, 2));
        assert!(matches!(real_choice, SmtValue::Real(_)));
        let real_eq = smt_eq(&real_choice, &real_val(7, 2)).expect("real ite equality");
        assert_unsat_with(&bool_not(&real_eq));

        let mixed_real_int_choice = smt_ite(&true_cond, &real_val(4, 1), &int_val(5));
        assert!(matches!(mixed_real_int_choice, SmtValue::Real(_)));
        let mixed_real_int_eq =
            smt_eq(&mixed_real_int_choice, &real_val(4, 1)).expect("real/int ite equality");
        assert_unsat_with(&bool_not(&mixed_real_int_eq));

        let dynamic_choice = smt_ite(&true_cond, &int_val(4), &real_val(5, 1));
        let dynamic_eq = smt_eq(&dynamic_choice, &int_val(4)).expect("dynamic ite equality");
        assert_unsat_with(&bool_not(&dynamic_eq));

        let dynamic_same_sort_choice = smt_ite(
            &true_cond,
            &SmtValue::Dynamic(int_val(4).to_dynamic()),
            &SmtValue::Dynamic(int_val(5).to_dynamic()),
        );
        let dynamic_same_sort_eq =
            smt_eq(&dynamic_same_sort_choice, &int_val(4)).expect("dynamic/dynamic ite equality");
        assert_unsat_with(&bool_not(&dynamic_same_sort_eq));

        let set_ty = IRType::Set {
            element: Box::new(IRType::Int),
        };
        let empty_set = dynamic_to_typed_value(
            default_dynamic(&set_ty).expect("valid test encoding"),
            &set_ty,
        );
        let singleton_set = binop("OpSetUnion", &empty_set, &empty_set).expect("set union");
        let array_choice = smt_ite(&true_cond, &empty_set, &singleton_set);
        assert!(matches!(array_choice, SmtValue::Array(_)));
    }

    #[test]
    fn smt_default_dynamic_decodes_to_zero_values_and_empty_collections() {
        let bool_default = dynamic_to_typed_value(
            default_dynamic(&IRType::Bool).expect("valid test encoding"),
            &IRType::Bool,
        );
        let bool_eq = smt_eq(&bool_default, &bool_val(false)).expect("bool default equality");
        assert_unsat_with(&bool_not(&bool_eq));

        let int_default = dynamic_to_typed_value(
            default_dynamic(&IRType::Int).expect("valid test encoding"),
            &IRType::Int,
        );
        let int_eq = smt_eq(&int_default, &int_val(0)).expect("int default equality");
        assert_unsat_with(&bool_not(&int_eq));

        let real_default = dynamic_to_typed_value(
            default_dynamic(&IRType::Real).expect("valid test encoding"),
            &IRType::Real,
        );
        let real_eq = smt_eq(&real_default, &real_val(0, 1)).expect("real default equality");
        assert_unsat_with(&bool_not(&real_eq));

        let float_default = dynamic_to_typed_value(
            default_dynamic(&IRType::Float).expect("valid test encoding"),
            &IRType::Float,
        );
        assert_float_value(float_default, 0.0);

        let seq_ty = IRType::Seq {
            element: Box::new(IRType::Int),
        };
        let seq_default = dynamic_to_typed_value(
            default_dynamic(&seq_ty).expect("valid test encoding"),
            &seq_ty,
        );
        let seq_len = seq_length(&seq_default, &IRType::Int).expect("seq length");
        let seq_len_eq = smt_eq(&seq_len, &int_val(0)).expect("seq length equality");
        assert_unsat_with(&bool_not(&seq_len_eq));

        let set_ty = IRType::Set {
            element: Box::new(IRType::Int),
        };
        let set_default = dynamic_to_typed_value(
            default_dynamic(&set_ty).expect("valid test encoding"),
            &set_ty,
        );
        let member = binop("OpSetMember", &int_val(1), &set_default).expect("set membership");
        let member_eq = smt_eq(&member, &bool_val(false)).expect("set default membership");
        assert_unsat_with(&bool_not(&member_eq));

        let map_ty = IRType::Map {
            key: Box::new(IRType::Int),
            value: Box::new(IRType::Bool),
        };
        let map_default = dynamic_to_typed_value(
            default_dynamic(&map_ty).expect("valid test encoding"),
            &map_ty,
        );
        let map_has_key = map_has(&map_default, &int_val(1), &IRType::Bool).expect("map has");
        let map_has_eq = smt_eq(&map_has_key, &bool_val(false)).expect("map default has");
        assert_unsat_with(&bool_not(&map_has_eq));
        let stored = map_store(&map_default, &int_val(1), &bool_val(false), &IRType::Bool)
            .expect("store an actual false value");
        let present = map_has(&stored, &int_val(1), &IRType::Bool).unwrap();
        assert_unsat_with(&bool_not(present.as_bool().unwrap()));
        let value = map_lookup(&stored, &int_val(1), &IRType::Bool).unwrap();
        assert_unsat_with(value.as_bool().unwrap());
    }

    #[test]
    fn binop_evaluates_int_operator_family() {
        assert_int_value(
            binop("OpAdd", &int_val(2), &int_val(3)).expect("int add"),
            5,
        );
        assert_int_value(
            binop("OpSub", &int_val(7), &int_val(4)).expect("int sub"),
            3,
        );
        assert_int_value(
            binop("OpMul", &int_val(3), &int_val(4)).expect("int mul"),
            12,
        );
        assert_int_value(
            binop("OpDiv", &int_val(9), &int_val(3)).expect("int div"),
            3,
        );
        assert_int_value(
            binop("OpMod", &int_val(10), &int_val(4)).expect("int mod"),
            2,
        );

        assert_bool_value(
            binop("OpEq", &int_val(4), &int_val(4)).expect("int eq"),
            true,
        );
        assert_bool_value(
            binop("OpNEq", &int_val(4), &int_val(5)).expect("int neq"),
            true,
        );
        assert_bool_value(
            binop("OpLt", &int_val(2), &int_val(3)).expect("int lt"),
            true,
        );
        assert_bool_value(
            binop("OpGt", &int_val(3), &int_val(2)).expect("int gt"),
            true,
        );
        assert_bool_value(
            binop("OpLe", &int_val(2), &int_val(2)).expect("int le"),
            true,
        );
        assert_bool_value(
            binop("OpGe", &int_val(3), &int_val(3)).expect("int ge"),
            true,
        );
    }

    #[test]
    fn binop_evaluates_real_operator_family() {
        assert_real_value(
            binop("OpAdd", &real_val(1, 2), &real_val(3, 2)).expect("real add"),
            2,
            1,
        );
        assert_real_value(
            binop("OpSub", &real_val(5, 2), &real_val(1, 2)).expect("real sub"),
            2,
            1,
        );
        assert_real_value(
            binop("OpMul", &real_val(2, 1), &real_val(3, 2)).expect("real mul"),
            3,
            1,
        );
        assert_real_value(
            binop("OpDiv", &real_val(3, 1), &real_val(2, 1)).expect("real div"),
            3,
            2,
        );

        assert_bool_value(
            binop("OpEq", &real_val(4, 1), &real_val(4, 1)).expect("real eq"),
            true,
        );
        assert_bool_value(
            binop("OpNEq", &real_val(4, 1), &real_val(5, 1)).expect("real neq"),
            true,
        );
        assert_bool_value(
            binop("OpLt", &real_val(2, 1), &real_val(3, 1)).expect("real lt"),
            true,
        );
        assert_bool_value(
            binop("OpGt", &real_val(3, 1), &real_val(2, 1)).expect("real gt"),
            true,
        );
        assert_bool_value(
            binop("OpLe", &real_val(2, 1), &real_val(2, 1)).expect("real le"),
            true,
        );
        assert_bool_value(
            binop("OpGe", &real_val(3, 1), &real_val(3, 1)).expect("real ge"),
            true,
        );
        // Euclidean `%`: 15/2 % 2 = 3/2, non-negative even for a negative
        // dividend (-15/2 % 2 = 1/2), matching the simulator's exact rational.
        assert_real_value(
            binop("OpMod", &real_val(15, 2), &real_val(2, 1)).expect("real mod"),
            3,
            2,
        );
        assert_real_value(
            binop("OpMod", &real_val(-15, 2), &real_val(2, 1)).expect("real mod neg"),
            1,
            2,
        );
        assert_real_value(
            binop("OpMod", &real_val(15, 2), &real_val(-2, 1)).expect("real mod neg divisor"),
            3,
            2,
        );
    }

    #[test]
    fn binop_evaluates_float_modulo_as_euclidean_binary64() {
        // Abide adjusts exact IEEE remainder to the Euclidean result, rounded
        // once; it does not expose the native nearest-integer sign convention.
        assert_float_value(
            binop("OpMod", &float_lit(5.5), &float_lit(2.0)).expect("float mod"),
            1.5,
        );
        // Non-negative remainder for a negative dividend.
        assert_float_value(
            binop("OpMod", &float_lit(-5.5), &float_lit(2.0)).expect("float mod neg"),
            0.5,
        );
        // Negative divisor uses |b|.
        assert_float_value(
            binop("OpMod", &float_lit(5.5), &float_lit(-2.0)).expect("float mod neg divisor"),
            1.5,
        );
    }

    #[test]
    fn float_remainder_rounds_once_without_quotient_overflow() {
        for (a, b, expected) in [
            (1e308, 1e-308, f64::from_bits(708_093_261_633_040)),
            (-1e308, 1e-308, f64::from_bits(1_315_929_271_440_066)),
            (f64::MAX, 3.0, 2.0),
            (-f64::EPSILON / 4.0, 1.0, 1.0),
            (
                -3.0 * f64::EPSILON / 4.0,
                1.0,
                f64::from_bits(4_607_182_418_800_017_406),
            ),
            (-0.0, 2.0, 0.0),
            (-4.0, 2.0, 0.0),
        ] {
            let actual = binop("OpMod", &float_lit(a), &float_lit(b)).unwrap();
            // Stored-value equality also distinguishes +0 from -0.
            let same = smt_eq(&actual, &float_lit(expected)).unwrap();
            assert_unsat_with(&bool_not(&same));
        }
        for (a, b) in [
            (f64::INFINITY, 1.0),
            (1.0, f64::INFINITY),
            (f64::NAN, 1.0),
            (1.0, f64::NAN),
        ] {
            let actual = binop("OpMod", &float_lit(a), &float_lit(b)).unwrap();
            assert_bool_value(binop("OpNEq", &actual, &actual).unwrap(), true);
        }
    }

    #[test]
    fn binop_evaluates_float_operator_family() {
        assert_float_value(
            binop("OpAdd", &float_lit(1.25), &float_lit(2.5)).expect("float add"),
            3.75,
        );
        assert_float_value(
            binop("OpSub", &float_lit(5.5), &float_lit(2.0)).expect("float sub"),
            3.5,
        );
        assert_float_value(
            binop("OpMul", &float_lit(1.5), &float_lit(4.0)).expect("float mul"),
            6.0,
        );
        assert_float_value(
            binop("OpDiv", &float_lit(7.0), &float_lit(2.0)).expect("float div"),
            3.5,
        );

        assert_bool_value(
            binop("OpEq", &float_lit(4.0), &float_lit(4.0)).expect("float eq"),
            true,
        );
        assert_bool_value(
            binop("OpNEq", &float_lit(4.0), &float_lit(5.0)).expect("float neq"),
            true,
        );
        assert_bool_value(
            binop("OpLt", &float_lit(2.0), &float_lit(3.0)).expect("float lt"),
            true,
        );
        assert_bool_value(
            binop("OpGt", &float_lit(3.0), &float_lit(2.0)).expect("float gt"),
            true,
        );
        assert_bool_value(
            binop("OpLe", &float_lit(2.0), &float_lit(2.0)).expect("float le"),
            true,
        );
        assert_bool_value(
            binop("OpGe", &float_lit(3.0), &float_lit(3.0)).expect("float ge"),
            true,
        );
    }

    #[test]
    fn binop_evaluates_mixed_numeric_operator_family() {
        assert_real_value(
            binop("OpAdd", &int_val(1), &real_val(1, 2)).expect("mixed add"),
            3,
            2,
        );
        assert_real_value(
            binop("OpSub", &int_val(2), &real_val(1, 2)).expect("mixed sub"),
            3,
            2,
        );
        assert_real_value(
            binop("OpMul", &int_val(2), &real_val(3, 2)).expect("mixed mul"),
            3,
            1,
        );
        assert_real_value(
            binop("OpDiv", &int_val(3), &real_val(2, 1)).expect("mixed div"),
            3,
            2,
        );
        assert_real_value(
            binop("OpMod", &int_val(7), &real_val(2, 1)).expect("mixed mod"),
            1,
            1,
        );

        assert_bool_value(
            binop("OpEq", &int_val(1), &real_val(1, 1)).expect("mixed eq"),
            true,
        );
        assert_bool_value(
            binop("OpNEq", &int_val(1), &real_val(2, 1)).expect("mixed neq"),
            true,
        );
        assert_bool_value(
            binop("OpLt", &int_val(1), &real_val(2, 1)).expect("mixed lt"),
            true,
        );
        assert_bool_value(
            binop("OpLe", &int_val(1), &real_val(1, 1)).expect("mixed le"),
            true,
        );
        assert_bool_value(
            binop("OpGt", &int_val(2), &real_val(1, 1)).expect("mixed gt"),
            true,
        );
        assert_bool_value(
            binop("OpGe", &int_val(1), &real_val(1, 1)).expect("mixed ge"),
            true,
        );
    }

    #[test]
    fn binop_evaluates_bool_and_array_operator_families() {
        assert_bool_value(
            binop("OpEq", &bool_val(true), &bool_val(true)).expect("bool eq"),
            true,
        );
        assert_bool_value(
            binop("OpNEq", &bool_val(true), &bool_val(false)).expect("bool neq"),
            true,
        );
        assert_bool_value(
            binop("OpAnd", &bool_val(true), &bool_val(true)).expect("bool and"),
            true,
        );
        assert_bool_value(
            binop("OpOr", &bool_val(false), &bool_val(true)).expect("bool or"),
            true,
        );
        assert_bool_value(
            binop("OpImplies", &bool_val(false), &bool_val(false)).expect("bool implies"),
            true,
        );

        let set_ty = IRType::Set {
            element: Box::new(IRType::Int),
        };
        let empty_set = dynamic_to_typed_value(
            default_dynamic(&set_ty).expect("valid test encoding"),
            &set_ty,
        );
        let singleton_set = SmtValue::Array(
            empty_set
                .as_array()
                .expect("empty set should decode as array")
                .store(&int_val(1).to_dynamic(), &bool_val(true).to_dynamic()),
        );
        assert_bool_value(
            binop("OpEq", &empty_set, &empty_set).expect("array eq"),
            true,
        );
        assert_bool_value(
            binop("OpNEq", &empty_set, &singleton_set).expect("array neq"),
            true,
        );
    }

    #[test]
    fn binop_evaluates_composition_operator_family() {
        assert_bool_value(
            binop("OpSeq", &bool_val(false), &bool_val(false)).expect("seq composition"),
            true,
        );
        assert_bool_value(
            binop("OpSameStep", &bool_val(true), &bool_val(true)).expect("same-step composition"),
            true,
        );
        assert_bool_value(
            binop("OpUnord", &bool_val(true), &bool_val(true)).expect("unordered composition"),
            true,
        );
        assert_bool_value(
            binop("OpConc", &bool_val(true), &bool_val(true)).expect("concurrent composition"),
            true,
        );
        assert_bool_value(
            binop("OpXor", &bool_val(true), &bool_val(false)).expect("xor composition"),
            true,
        );
    }

    #[test]
    fn binop_evaluates_collection_operator_family() {
        let left = int_set(&[1, 2]);
        let right = int_set(&[2, 3]);
        let singleton = int_set(&[2]);
        let disjoint = int_set(&[4]);

        let intersection =
            binop("OpSetIntersect", &left, &right).expect("set intersection should encode");
        assert_int_member(&intersection, 1, false);
        assert_int_member(&intersection, 2, true);

        let difference = binop("OpSetDiff", &left, &right).expect("set diff should encode");
        assert_int_member(&difference, 1, true);
        assert_int_member(&difference, 2, false);

        assert_bool_value(
            binop("OpSetSubset", &singleton, &left).expect("set subset"),
            true,
        );
        assert_bool_value(
            binop("OpSetDisjoint", &singleton, &disjoint).expect("set disjoint"),
            true,
        );

        let seq_concat_error = binop("OpSeqConcat", &left, &right)
            .expect_err("symbolic sequence concat should remain rejected");
        assert!(seq_concat_error.contains("requires length tracking"));
    }

    #[test]
    fn binop_evaluates_dynamic_operator_family() {
        let dynamic_int = SmtValue::Dynamic(int_val(2).to_dynamic());
        assert_int_value(
            binop("OpAdd", &dynamic_int, &int_val(3)).expect("dynamic int on left"),
            5,
        );

        let dynamic_rhs = SmtValue::Dynamic(int_val(2).to_dynamic());
        assert_int_value(
            binop("OpSub", &int_val(5), &dynamic_rhs).expect("dynamic int on right"),
            3,
        );

        let dynamic_bool = SmtValue::Dynamic(bool_val(true).to_dynamic());
        assert_bool_value(
            binop("OpAnd", &dynamic_bool, &bool_val(true)).expect("dynamic bool on left"),
            true,
        );

        let seq_one = seq_literal(&IRType::Int, &[int_val(1)]).expect("valid test encoding");
        let seq_two = seq_literal(&IRType::Int, &[int_val(2)]).expect("valid test encoding");
        assert_bool_value(binop("OpEq", &seq_one, &seq_one).expect("dynamic eq"), true);
        assert_bool_value(
            binop("OpNEq", &seq_one, &seq_two).expect("dynamic neq"),
            true,
        );
    }

    #[test]
    fn binop_rejects_unknown_operator_before_type_dispatch() {
        let err = binop("OpNeq", &int_val(1), &int_val(2))
            .expect_err("typo-cased operator should be rejected canonically");
        assert!(
            err.contains("unknown IR binary operator `OpNeq`"),
            "unexpected typo rejection error: {err}"
        );
    }

    #[test]
    fn unop_evaluates_scalar_collection_and_error_cases() {
        assert_bool_value(unop("OpNot", &bool_val(false)).expect("bool not"), true);
        assert_int_value(unop("OpNeg", &int_val(3)).expect("int neg"), -3);

        let empty = int_set(&[]);
        let singleton = int_set(&[1]);
        assert_bool_value(unop("OpSetEmpty", &empty).expect("set empty"), true);
        assert_bool_value(
            unop("OpSetEmpty", &singleton).expect("set non-empty"),
            false,
        );

        let set_size_error = unop("OpSetSize", &empty).expect_err("set size should be rejected");
        assert!(set_size_error.contains("cardinality"));

        // Legacy raw-array operators remain separately covered.
        let seq_data = SmtValue::Array(
            const_array(&sort_int(), &int_val(0).to_dynamic())
                .store(&int_val(0).to_dynamic(), &int_val(7).to_dynamic())
                .store(&int_val(1).to_dynamic(), &int_val(8).to_dynamic()),
        );
        let head = unop("OpSeqHead", &seq_data).expect("seq head");
        assert_value_eq(&head, &int_val(7));

        let tail = unop("OpSeqTail", &seq_data).expect("seq tail");
        let tail_head = unop("OpSeqHead", &tail).expect("seq tail head");
        assert_value_eq(&tail_head, &int_val(8));

        let seq_length_error =
            unop("OpSeqLength", &seq_data).expect_err("seq length should be rejected");
        assert!(seq_length_error.contains("cardinality"));
        let seq_empty_error = unop("OpSeqEmpty", &seq_data).expect_err("seq empty should reject");
        assert!(seq_empty_error.contains("length tracking"));
    }

    #[test]
    fn float_negation_preserves_binary64_sort_sign_and_special_values() {
        for (value, expected) in [
            (1.5, -1.5),
            (-1.5, 1.5),
            (0.0, -0.0),
            (-0.0, 0.0),
            (f64::INFINITY, f64::NEG_INFINITY),
            (f64::NAN, f64::NAN),
        ] {
            let actual = unop("OpNeg", &float_lit(value)).expect("float negation");
            assert!(matches!(actual, SmtValue::Float(_)));
            let same = smt_eq(&actual, &float_lit(expected)).unwrap();
            assert_unsat_with(&bool_not(&same));
        }
    }

    #[test]
    fn real_negation_preserves_real_sort_and_exact_value() {
        for family in [SolverFamily::Z3, SolverFamily::Cvc5] {
            solver::set_active_solver_family(family).unwrap();
            let value = real_val(1, 3);
            let negated = unop("OpNeg", &value).expect("real negation");
            assert!(matches!(negated, SmtValue::Real(_)));
            assert_bool_value(binop("OpEq", &negated, &real_val(-1, 3)).unwrap(), true);
            assert_bool_value(binop("OpEq", &negated, &real_val(1, 3)).unwrap(), false);
        }
        solver::set_active_solver_family(SolverFamily::Z3).unwrap();
    }

    #[test]
    fn unop_rejects_unknown_operator_before_type_dispatch() {
        let err = unop("OpNoot", &bool_val(false))
            .expect_err("typo-cased unary operator should be rejected canonically");
        assert!(
            err.contains("unknown IR unary operator `OpNoot`"),
            "unexpected typo rejection error: {err}"
        );
    }

    #[test]
    fn binop_coerces_int_operands_for_mixed_real_comparisons() {
        let result = binop("OpGe", &real_var("mixed_cmp_real"), &int_val(0))
            .expect("real >= int should encode");
        assert!(
            matches!(result, SmtValue::Bool(_)),
            "mixed real/int comparison should return Bool: {result:?}"
        );

        let result = binop("OpLt", &int_val(0), &real_var("mixed_cmp_real_rhs"))
            .expect("int < real should encode");
        assert!(
            matches!(result, SmtValue::Bool(_)),
            "mixed int/real comparison should return Bool: {result:?}"
        );
    }

    #[test]
    fn binop_coerces_int_operands_for_mixed_real_arithmetic() {
        let result = binop("OpAdd", &real_var("mixed_arith_real"), &int_val(2))
            .expect("real + int should encode");
        assert!(
            matches!(result, SmtValue::Real(_)),
            "mixed real/int arithmetic should return Real: {result:?}"
        );

        let result = binop("OpMul", &int_val(3), &real_var("mixed_arith_real_rhs"))
            .expect("int * real should encode");
        assert!(
            matches!(result, SmtValue::Real(_)),
            "mixed int/real arithmetic should return Real: {result:?}"
        );
    }
}

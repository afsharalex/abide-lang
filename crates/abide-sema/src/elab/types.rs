//! Semantic AST types for the Abide elaborator.
//!
//! These types represent the elaborated (resolved, type-checked) form of
//! Abide declarations. The parsed AST (`crate::ast`) is the parse
//! representation; these types carry semantic information.

use std::collections::HashMap;

pub type VariantRecordFields = Vec<(String, Ty)>;
pub type EnumVariantFields = Vec<(String, VariantRecordFields)>;
pub type VariantFieldsMap = HashMap<String, EnumVariantFields>;

/// Elaborated relation-comprehension binding: `var: domain [in source]`.
#[derive(Clone, Debug)]
pub struct ERelCompBinding {
    pub var: String,
    pub domain: Ty,
    pub source: Option<Box<EExpr>>,
}

/// Semantic type representation (resolved from parse-level `TypeRef`/`Name`).
#[derive(Debug, Clone)]
pub enum Ty {
    /// Sum type: name + constructor names
    Enum(String, Vec<String>),
    /// Record type: name + fields (name, type)
    Record(String, Vec<(String, Ty)>),
    /// Type alias: name + underlying type
    Alias(String, Box<Ty>),
    /// Built-in type
    Builtin(BuiltinTy),
    /// Parameterized type: name + args
    Param(String, Vec<Ty>),
    /// Function type: param -> result
    Fn(Box<Ty>, Box<Ty>),
    /// Entity used as type (e.g. in quantifier domains)
    Entity(String),
    /// Name reference awaiting semantic resolution.
    Named(String),
    /// Poison type used after resolution/type-check failure.
    Error,
    /// Set<T>
    Set(Box<Ty>),
    /// Seq<T>
    Seq(Box<Ty>),
    /// Map<K, V>
    Map(Box<Ty>, Box<Ty>),
    /// Store<E> — finite store of entity instances.
    Store(String),
    /// Rel<A, B, ...> — finite n-ary tuple relation.
    Relation(Vec<Ty>),
    /// (A, B,...)
    Tuple(Vec<Ty>),
    /// Refinement type: base type + predicate (Int { $ > 0 })
    Refinement(Box<Ty>, Box<EExpr>),
    /// Newtype wrapper: distinct type wrapping an inner type.
    /// `type UserId(string)` creates Newtype("UserId", Box(Builtin(String))).
    Newtype(String, Box<Ty>),
}

impl Ty {
    pub fn word_width(&self) -> Option<u16> {
        match self {
            Self::Builtin(BuiltinTy::BitVector(width)) => Some(*width),
            Self::Alias(_, inner) | Self::Refinement(inner, _) => inner.word_width(),
            _ => None,
        }
    }

    /// Get the name of a type (for error messages).
    pub fn name(&self) -> &str {
        match self {
            Self::Enum(n, _)
            | Self::Record(n, _)
            | Self::Alias(n, _)
            | Self::Newtype(n, _)
            | Self::Param(n, _)
            | Self::Entity(n)
            | Self::Named(n) => n,
            Self::Builtin(b) => b.name(),
            Self::Error => "<error>",
            Self::Fn(_, _) => "->",
            Self::Set(_) => "Set",
            Self::Seq(_) => "Seq",
            Self::Map(_, _) => "Map",
            Self::Store(_) => "Store",
            Self::Relation(_) => "Rel",
            Self::Tuple(_) => "Tuple",
            Self::Refinement(base, _) => base.name(),
        }
    }
}

/// Built-in scalar types.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BuiltinTy {
    /// A word whose width is part of its static identity.
    BitVector(u16),
    /// `int` — arbitrary-precision integer (encoded as `i64` in IR).
    Int,
    /// `bool`.
    Bool,
    /// `string`.
    String,
    /// `identity` — opaque entity identity.
    Identity,
    /// `real` — mathematical reals; literals have exact rational representations.
    Real,
    /// `float` — IEEE-754 double.
    Float,
}

impl BuiltinTy {
    pub fn name(self) -> &'static str {
        match self {
            Self::BitVector(_) => "bv",
            Self::Int => "int",
            Self::Bool => "bool",
            Self::String => "string",
            Self::Identity => "identity",
            Self::Real => "real",
            Self::Float => "float",
        }
    }
}

// ── Elaborated declarations ──────────────────────────────────────────

/// Elaborated type declaration.
#[derive(Debug, Clone)]
/// Elaborated `type` declaration — record or enum.
pub struct EType {
    pub name: String,
    pub variants: Vec<EVariant>,
    pub ty: Ty,
    pub span: Option<crate::span::Span>,
}

/// One variant of an [`EType`]. Mirrors `ast::TypeVariant` after
/// resolution (constructor field types are real [`Ty`] values, not
/// surface [`TypeRef`](crate::ast::TypeRef)s).
#[derive(Debug, Clone)]
pub enum EVariant {
    /// Bare constructor, no payload.
    Simple(String),
    /// Named-field record constructor.
    Record(String, VariantRecordFields),
    /// Parameterized variant (used for generic passthroughs).
    Param(String, Vec<Ty>),
}

/// A generic enum definition that can be monomorphized on demand.
/// Stored in `Env::generic_types`, NOT in `Env::types`.
#[derive(Debug, Clone)]
pub struct GenericTypeDef {
    pub name: String,
    pub type_params: Vec<String>,
    /// Constructor names
    pub variant_names: Vec<String>,
    /// Per-variant field info with `Ty::Named("T")` for type parameters
    pub variant_fields: EnumVariantFields,
    pub visibility: crate::ast::Visibility,
    pub span: crate::span::Span,
}

/// Elaborated entity.
#[derive(Debug, Clone)]
pub struct EEntity {
    pub name: String,
    pub fields: Vec<EField>,
    pub actions: Vec<EAction>,
    /// derived fields declared on this entity.
    /// Each is a zero-argument pure expression that closes over the
    /// entity instance state.
    pub derived_fields: Vec<EDerived>,
    /// invariants declared on this entity. Each
    /// invariant is a Boolean expression that must hold in every
    /// reachable state for every instance of the entity. Per  /// entity invariants travel with the entity type into any system
    /// that pools it.
    pub invariants: Vec<EInvariant>,
    /// fsm declarations on this entity. Each fsm
    /// names one enum-typed field plus a transition table whose atoms
    /// have already been resolved to enum variant names.
    pub fsm_decls: Vec<EFsm>,
    pub span: Option<crate::span::Span>,
}

/// an elaborated fsm declaration. The `field` and
/// `enum_name` are resolved (the field exists on the entity and is
/// enum-typed); each row's `from` and `targets` are validated as
/// variants of `enum_name`. The `initial` state is the field's default
/// value (if statically determinable) and is used by the structural
/// reachability check.
#[derive(Debug, Clone)]
pub struct EFsm {
    pub field: String,
    pub enum_name: String,
    pub rows: Vec<EFsmRow>,
    pub initial: Option<String>,
    pub span: Option<crate::span::Span>,
}

/// one elaborated transition row. `from` and
/// `targets` are bare variant names of the enum the parent fsm
/// references; the `@` prefix is stripped at parse time.
#[derive(Debug, Clone)]
pub struct EFsmRow {
    pub from: String,
    pub targets: Vec<String>,
    pub span: Option<crate::span::Span>,
}

/// an elaborated invariant declaration. Lives on
/// `EEntity::invariants` (entity-level) or `ESystem::invariants`
/// (system-level). The body is a Boolean expression in the same
/// expression language as derived fields and theorem bodies.
#[derive(Debug, Clone)]
pub struct EInvariant {
    pub name: String,
    pub body: EExpr,
    pub span: Option<crate::span::Span>,
}

/// an elaborated `derived` field declaration.
/// Lives on `EEntity::derived_fields` (entity-level) or
/// `ESystem::derived_fields` (system-level). The body's type is
/// inferred from the elaborated expression — `body.ty()` is the
/// derived field's type.
#[derive(Debug, Clone)]
pub struct EDerived {
    pub name: String,
    pub body: EExpr,
    pub ty: Ty,
    pub span: Option<crate::span::Span>,
}

/// How a field's initial value is specified at the elaboration level.
#[derive(Debug, Clone)]
pub enum EFieldDefault {
    /// `= expr` — deterministic default
    Value(EExpr),
    /// `in { expr, expr,... }` — nondeterministic choice from a finite set
    In(Vec<EExpr>),
    /// `where expr` — predicate constraint on the initial value ($ = field value)
    Where(EExpr),
}

/// Elaborated field declaration (on an entity or system).
#[derive(Debug, Clone)]
pub struct EField {
    pub is_identity: bool,
    pub name: String,
    pub ty: Ty,
    pub default: Option<EFieldDefault>,
    pub span: Option<crate::span::Span>,
}

/// Elaborated entity-local action.
///
/// `refs` are the entity references (resolved to entity types) the
/// action operates on; `params` are typed value parameters; `body`
/// is the lowered statement sequence. `requires`/`ensures` come from
/// surface `requires`/`ensures` clauses.
#[derive(Debug, Clone)]
pub struct EAction {
    pub body_kind: abide_core::operation::OperationBodyKind,
    /// Caller obligations, never part of enabledness.
    pub preconditions: Vec<EExpr>,
    pub name: String,
    pub refs: Vec<(String, Ty)>,
    pub params: Vec<(String, Ty)>,
    pub guards: Vec<EExpr>,
    pub ensures: Vec<EExpr>,
    pub body: Vec<EExpr>,
    pub span: Option<crate::span::Span>,
}

/// Elaborated system.
#[derive(Debug, Clone)]
pub struct ESystem {
    pub name: String,
    /// Optional interface contract this system claims to satisfy.
    pub implements: Option<String>,
    /// Declared extern dependencies used by this system.
    pub deps: Vec<String>,
    /// flat state fields declared directly on the system.
    pub fields: Vec<EField>,
    /// store params from `system S(x: Store<E>)`.
    pub store_params: Vec<EStoreParam>,
    pub scopes: Vec<EScope>,
    pub commands: Vec<ECommand>,
    pub actions: Vec<ESystemAction>,
    pub queries: Vec<EQuery>,
    /// fsm declarations on direct system fields.
    /// This remains a narrow lifecycle table over enum-typed flat
    /// state fields, not a workflow construct.
    pub fsm_decls: Vec<EFsm>,
    /// derived fields declared on this system.
    /// Each is a zero-argument pure expression that closes over the
    /// system's flat state and pooled entities.
    pub derived_fields: Vec<EDerived>,
    /// invariants declared on this system. Each
    /// invariant is a Boolean expression that must hold in every
    /// reachable state. System invariants are scoped to the declaring
    /// system per — they do not travel with `dep` references.
    pub invariants: Vec<EInvariant>,
    /// /: system-internal predicates.
    pub preds: Vec<EPred>,
    /// let bindings from program declarations.
    /// Programs define their composition topology via let bindings that
    /// instantiate systems with store bindings. Non-program systems have
    /// this field empty.
    pub let_bindings: Vec<ELetBinding>,
    /// proc declarations (only on programs).
    pub procs: Vec<EProc>,
    /// reusable proc applications expanded into this program's procs
    /// during elaboration. Non-program systems keep this empty.
    pub proc_uses: Vec<EProcUse>,
    pub span: Option<crate::span::Span>,
}

/// elaborated store constructor parameter.
#[derive(Debug, Clone)]
pub struct EStoreParam {
    pub name: String,
    pub entity_type: String,
    pub lo: Option<i64>,
    pub hi: Option<i64>,
}

#[derive(Debug, Clone)]
pub struct EProcUse {
    pub proc_name: String,
    pub args: Vec<String>,
    pub alias: Option<String>,
    pub span: Option<crate::span::Span>,
}

/// Elaborated abstract capability contract.
#[derive(Debug, Clone)]
pub struct EInterface {
    pub name: String,
    pub commands: Vec<ECommand>,
    pub queries: Vec<EQuerySig>,
    pub span: Option<crate::span::Span>,
}

/// Elaborated executable boundary declaration.
#[derive(Debug, Clone)]
pub struct EExtern {
    pub name: String,
    /// Optional interface contract this boundary claims to satisfy.
    pub implements: Option<String>,
    pub commands: Vec<ECommand>,
    pub mays: Vec<EMay>,
    pub assumes: Vec<EExternAssume>,
    pub span: Option<crate::span::Span>,
}

/// Elaborated `may CMD -> @r1 | @r2 | ...` declaration inside an
/// `extern` body.
#[derive(Debug, Clone)]
pub struct EMay {
    pub command: String,
    pub returns: Vec<EExpr>,
    pub span: Option<crate::span::Span>,
}

/// One item inside an elaborated extern `assume { ... }` block.
///
/// `Fair` / `StrongFair` paths are kept as segment lists (parallel
/// to [`crate::ast::EventPath`]) until resolution lifts them into
/// concrete [`EventRef`]s.
#[derive(Debug, Clone)]
pub enum EExternAssume {
    /// `fair PATH` — weak fairness on the named extern command.
    Fair(Vec<String>, Option<crate::span::Span>),
    /// `strong fair PATH` — strong fairness on the named extern command.
    StrongFair(Vec<String>, Option<crate::span::Span>),
    /// Bare boolean assumption.
    Expr(EExpr, Option<crate::span::Span>),
}

/// Abstract query signature on an interface.
#[derive(Debug, Clone)]
pub struct EQuerySig {
    pub name: String,
    pub params: Vec<(String, Ty)>,
    pub return_type: Ty,
    pub span: Option<crate::span::Span>,
}

/// elaborated proc declaration.
#[derive(Debug, Clone)]
pub struct EProc {
    pub name: String,
    pub params: Vec<(String, Ty)>,
    pub requires: Option<EExpr>,
    pub nodes: Vec<EProcNode>,
    pub edges: Vec<EProcEdge>,
    pub proc_uses: Vec<EProcUse>,
    pub span: Option<crate::span::Span>,
}

/// proc node — a named command invocation.
#[derive(Debug, Clone)]
pub struct EProcNode {
    pub name: String,
    pub instance: String,
    pub command: String,
    pub args: Vec<EExpr>,
}

/// proc dependency edge.
#[derive(Debug, Clone)]
pub struct EProcEdge {
    pub target: String,
    pub condition: EProcDepCond,
}

/// Elaborated dependency condition on a [`EProcEdge`]. Mirrors the
/// restricted boolean grammar accepted after `needs`.
#[derive(Debug, Clone)]
pub enum EProcDepCond {
    /// Atomic fact: a node finished with an optional outcome qualifier
    /// (e.g. `charge.ok`).
    Fact {
        node: String,
        qualifier: Option<String>,
    },
    /// `not COND`.
    Not(Box<EProcDepCond>),
    /// `LEFT and RIGHT`.
    And(Box<EProcDepCond>, Box<EProcDepCond>),
    /// `LEFT or RIGHT`.
    Or(Box<EProcDepCond>, Box<EProcDepCond>),
}

/// One entity scope: an entity type and the size bounds the verifier
/// should use for its pool. Carried on legacy `for SYS[lo..hi]`
/// surfaces and per-store scopes.
#[derive(Debug, Clone)]
pub struct EScope {
    pub entity: String,
    pub lo: i64,
    pub hi: i64,
}

/// public API declaration on a system. Commands declare the
/// externally callable surface; actions are private executable behavior with guarded bodies.
#[derive(Debug, Clone)]
pub struct ECommand {
    pub guards: Vec<EExpr>,
    pub body_kind: abide_core::operation::OperationBodyKind,
    /// Caller obligations, never part of enabledness.
    pub preconditions: Vec<EExpr>,
    pub name: String,
    pub params: Vec<(String, Ty)>,
    /// Optional return/outcome type: `command charge(o: Order) -> ChargeOutcome`
    pub return_type: Option<Ty>,
    pub span: Option<crate::span::Span>,
}

/// Private executable system behavior. Command bodies lower to actions with
/// the command name; explicit `action` declarations remain private.
#[derive(Debug, Clone)]
pub struct ESystemAction {
    pub body_kind: abide_core::operation::OperationBodyKind,
    /// Caller obligations, never part of enabledness.
    pub preconditions: Vec<EExpr>,
    pub name: String,
    pub params: Vec<(String, Ty)>,
    pub guards: Vec<EExpr>,
    /// Two-state postconditions: bare fields read admission, primed fields
    /// read completion (DDR-064, 2026-12-01).
    pub ensures: Vec<EExpr>,
    pub body: Vec<EEventAction>,
    /// Optional return expression: `return @ok(Receipt {... })`
    pub return_expr: Option<EExpr>,
    pub span: Option<crate::span::Span>,
}

/// public read-only observation on a system.
#[derive(Debug, Clone)]
pub struct EQuery {
    pub name: String,
    pub params: Vec<(String, Ty)>,
    pub body: EExpr,
    pub span: Option<crate::span::Span>,
}

/// Generic structural representation of an event body (commands and
/// internal actions both lower through this shape during checking).
#[derive(Debug, Clone)]
pub struct EEvent {
    pub name: String,
    pub params: Vec<(String, Ty)>,
    pub requires: Vec<EExpr>,
    pub ensures: Vec<EExpr>,
    pub body: Vec<EEventAction>,
    pub span: Option<crate::span::Span>,
}

/// Structured event body actions.
#[derive(Debug, Clone)]
pub enum EEventAction {
    /// choose var: entity where guard { body }
    Choose(String, Ty, EExpr, Vec<EEventAction>),
    /// for var: entity { body }
    ForAll(String, Ty, Vec<EEventAction>),
    /// create `EntityName` [in `store_name`] { field = expr,... }
    Create(String, Option<String>, Vec<(String, EExpr)>),
    /// `let r = Sys::command(args)`
    LetCrossCall(
        String,
        String,
        String,
        Vec<EExpr>,
        crate::ast::PathSeparator,
    ),
    /// `System::event(args)`
    CrossCall(String, String, Vec<EExpr>),
    /// `match r { ... }` or `match Sys::command(args) { ... }`
    Match(EMatchScrutinee, Vec<EMatchArm>),
    /// target.action[refs](args)
    Apply(EExpr, String, Vec<EExpr>, Vec<EExpr>),
    /// Bare expression
    Expr(EExpr),
}

/// What an event-body `match` is scrutinizing — either an already-bound
/// variable (typically a `let r = ...` result) or an inline cross-system
/// call whose return is matched directly.
#[derive(Debug, Clone)]
pub enum EMatchScrutinee {
    /// Bound variable.
    Var(String),
    /// Inline `Sys::cmd(args)` call.
    CrossCall(String, String, Vec<EExpr>),
}

/// One arm of an event-body `match`.
#[derive(Debug, Clone)]
pub struct EMatchArm {
    pub pattern: EPattern,
    pub guard: Option<EExpr>,
    pub body: Vec<EEventAction>,
}

/// Elaborated predicate.
#[derive(Debug, Clone)]
pub struct EPred {
    pub name: String,
    pub params: Vec<(String, Ty)>,
    pub body: EExpr,
    pub span: Option<crate::span::Span>,
    pub file: Option<String>,
}

/// Elaborated property.
#[derive(Debug, Clone)]
pub struct EProp {
    pub name: String,
    pub target: Option<String>,
    pub body: EExpr,
    pub span: Option<crate::span::Span>,
    pub file: Option<String>,
}

// ── Assumption sets ────────────────────────────────────────
//
// Every verify/theorem/lemma site carries an `AssumptionSet` summarizing
// the fairness and stutter assumptions in its `assume {... }` block,
// after construct defaults are applied and normalization is run.
//
// Defaults:
// * verify → stutter = true (TLA+-style idle steps)
// * theorem → stutter = true (refinement-friendly, TLA+-style)
// * lemma → stutter = true
//
// Normalization:
// * sets are sorted alphabetically and deduplicated (BTreeSet)
// * if an event is in `strong_fair`, it is removed from `weak_fair`
// (strong fairness implies weak fairness)
//
// The stub `assume_block: Option<ast::AssumeBlock>` field on
// `EVerify`/`ETheorem`/`ELemma` is the parser source of truth and is
// preserved for diagnostic spans. The `assumption_set` field below is
// populated in the resolve pass once all systems are known.

/// A resolved reference to a command by its (system, command) name pair.
/// Sortable so that `BTreeSet<EventRef>` gives canonical alphabetical
/// A qualified reference to a command on a system.
///
/// This is the elaborator-side counterpart to
/// `IRCommandRef`; `Ord` is derived for deterministic
/// ordering inside `AssumptionSet` normalization.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct EventRef {
    pub instance: Option<String>,
    pub system: String,
    pub command: String,
}

impl EventRef {
    pub fn new(system: impl Into<String>, command: impl Into<String>) -> Self {
        Self {
            instance: None,
            system: system.into(),
            command: command.into(),
        }
    }
}

/// The step component of `[strong] fair* Sys::op`: fairness for the next
/// enabled step of each live invocation. The start component of the same
/// assumption is recorded in `weak_fair`/`strong_fair`, as `fair Sys::op` is.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ProcessFairRef {
    pub event: EventRef,
    pub target: abide_core::operation::FairTarget,
    pub strong: bool,
}

impl std::fmt::Display for EventRef {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if let Some(instance) = &self.instance {
            write!(f, "{instance}.{}", self.command)
        } else {
            write!(f, "{}::{}", self.system, self.command)
        }
    }
}

/// Normalized assumption set for a verification site (verify/theorem/lemma).
/// See the module-level comment above for defaults and normalization rules.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StutterProvenance {
    /// Stutter was enabled by the construct default.
    Default,
    /// The user wrote `stutter`.
    ExplicitStutter,
    /// The user wrote `no stutter`.
    ExplicitNoStutter,
}

/// Normalized assumption set attached to a verification site.
///
/// Construct via [`Self::default_for_verify`] /
/// [`Self::default_for_theorem_or_lemma`] then add fairness via
/// resolution — direct struct literals are discouraged because the
/// stutter default is a locked invariant (CLAUDE.md §"locked
/// invariants" §1).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AssumptionSet {
    /// Whether stutter steps are admitted at this verification site.
    pub stutter: bool,
    /// Whether the effective stutter mode came from a default or source text.
    pub stutter_provenance: StutterProvenance,
    /// Events with weak fairness. After normalization, none of these are
    /// also in `strong_fair`.
    pub weak_fair: std::collections::BTreeSet<EventRef>,
    /// Events with strong fairness.
    pub strong_fair: std::collections::BTreeSet<EventRef>,
    /// Subset of `weak_fair ∪ strong_fair` whose events are parameterized.
    /// Parameterized fair events default to per-tuple fairness: the fairness
    /// obligation is asserted for each `(event, args)` tuple over the reachable
    /// state space, not for the event as a whole. The verifier uses this to
    /// choose the correct lasso-BMC encoding.
    pub per_tuple: std::collections::BTreeSet<EventRef>,
    /// Step components of `fair*` assumptions (their start components are
    /// in `weak_fair`/`strong_fair`).
    pub process_fair: std::collections::BTreeSet<ProcessFairRef>,
}

impl Default for AssumptionSet {
    fn default() -> Self {
        Self::default_for_verify()
    }
}

impl AssumptionSet {
    /// Construct the default `AssumptionSet` for a verify block:
    /// stutter on, no fairness.
    #[must_use]
    pub fn default_for_verify() -> Self {
        Self {
            stutter: true,
            stutter_provenance: StutterProvenance::Default,
            weak_fair: std::collections::BTreeSet::new(),
            strong_fair: std::collections::BTreeSet::new(),
            per_tuple: std::collections::BTreeSet::new(),
            process_fair: std::collections::BTreeSet::new(),
        }
    }

    /// Construct the default `AssumptionSet` for a theorem or lemma:
    /// stutter on, no fairness.
    #[must_use]
    pub fn default_for_theorem_or_lemma() -> Self {
        Self {
            stutter: true,
            stutter_provenance: StutterProvenance::Default,
            weak_fair: std::collections::BTreeSet::new(),
            strong_fair: std::collections::BTreeSet::new(),
            per_tuple: std::collections::BTreeSet::new(),
            process_fair: std::collections::BTreeSet::new(),
        }
    }

    /// Apply the normalization rule from any event in
    /// `strong_fair` is removed from `weak_fair`. Sort/dedup are
    /// already maintained by the `BTreeSet` storage.
    ///
    /// `per_tuple` is preserved across normalization (an event remains
    /// per-tuple regardless of which strength bucket it occupies).
    pub fn normalize(&mut self) {
        for ev in &self.strong_fair {
            self.weak_fair.remove(ev);
        }
        let strong: Vec<ProcessFairRef> = self
            .process_fair
            .iter()
            .filter(|fair| fair.strong)
            .cloned()
            .collect();
        for fair in strong {
            self.process_fair.remove(&ProcessFairRef {
                strong: false,
                ..fair
            });
        }
    }

    /// `lemma_usable(L, T)`: returns true iff lemma `L` can be used inside
    /// theorem `T`'s proof environment. Required:
    /// * every weak-fair event in `L` is weak-fair *or* strong-fair in `T`
    /// * every strong-fair event in `L` is strong-fair in `T`
    /// * if `T.stutter` and `!L.stutter`, reject — `T` admits stuttering
    ///   traces that `L` was never proven over, so `L`'s claim does not
    ///   cover `T`'s trace set. The converse (`L.stutter && !T.stutter`)
    ///   is fine: a lemma proven over the larger trace set still holds
    ///   on the smaller one.
    #[must_use]
    pub fn lemma_usable(lemma: &Self, theorem: &Self) -> bool {
        // T allows stuttering but L was proven without it, so T's traces
        // include stutter steps L never saw and L's claim is too narrow.
        if theorem.stutter && !lemma.stutter {
            return false;
        }
        // Strong fairness must be present at strong strength.
        for ev in &lemma.strong_fair {
            if !theorem.strong_fair.contains(ev) {
                return false;
            }
        }
        // Weak fairness can be satisfied by either weak or strong fairness.
        for ev in &lemma.weak_fair {
            if !theorem.weak_fair.contains(ev) && !theorem.strong_fair.contains(ev) {
                return false;
            }
        }
        true
    }
}

/// elaborated store declaration.
#[derive(Debug, Clone)]
pub struct EStoreDecl {
    pub name: String,
    pub entity_type: String,
    pub lo: i64,
    pub hi: i64,
}

/// elaborated proc pool bound declaration for verify blocks.
#[derive(Debug, Clone)]
pub struct EProcBoundDecl {
    pub system_type: String,
    pub proc: String,
    pub lo: i64,
    pub hi: i64,
}

/// elaborated let binding (system instantiation).
#[derive(Debug, Clone)]
pub struct ELetBinding {
    pub name: String,
    pub system_type: String,
    pub store_bindings: Vec<(String, String)>,
}

/// Elaborated verify block.
#[derive(Debug, Clone)]
pub struct EVerify {
    pub name: String,
    /// optional BMC depth override from `verify name [depth: N]`.
    pub depth: Option<usize>,
    /// store declarations from assume block.
    pub stores: Vec<EStoreDecl>,
    /// proc pool bounds from assume block.
    pub proc_bounds: Vec<EProcBoundDecl>,
    /// let bindings from assume block.
    pub let_bindings: Vec<ELetBinding>,
    /// Activate declarations from assume blocks. Each activation
    /// pre-configures named entity instances in a store at step 0.
    pub activations: Vec<EActivation>,
    /// Bare Boolean expressions from the assume block. These constrain
    /// the initial state of bounded verify checks.
    pub initial_constraints: Vec<EExpr>,
    /// Parsed `assume {... }` block, retained from the AST so the resolve
    /// pass can populate `assumption_set` and so diagnostics can recover
    /// item spans.
    pub assume_block: Option<crate::ast::AssumeBlock>,
    /// Normalized assumption set populated by the resolve pass from
    /// `assume_block` plus the verify-block construct default.
    pub assumption_set: AssumptionSet,
    pub asserts: Vec<EExpr>,
    /// `assert returns Sys::op;` claims as written; the resolve pass fills
    /// `returns` from them.
    pub return_claims: Vec<crate::ast::ReturnClaim>,
    /// Resolved operations of the return claims.
    pub returns: Vec<EventRef>,
    pub span: Option<crate::span::Span>,
    pub file: Option<String>,
}

/// Elaborated scene.
#[derive(Debug, Clone)]
pub struct EScene {
    pub name: String,
    /// store declarations from given blocks.
    pub stores: Vec<EStoreDecl>,
    /// let bindings from given blocks.
    pub let_bindings: Vec<ELetBinding>,
    pub givens: Vec<ESceneGiven>,
    pub whens: Vec<ESceneWhen>,
    pub thens: Vec<EExpr>,
    /// Constraint expressions from given blocks. These are asserted at
    /// step 0 as initial-state assumptions (not end-state assertions).
    pub given_constraints: Vec<EExpr>,
    /// Activate declarations from given blocks. Each activation
    /// pre-configures named entity instances in a store at step 0.
    pub activations: Vec<EActivation>,
    pub span: Option<crate::span::Span>,
    pub file: Option<String>,
}

/// Activation declaration: pre-activate named entity instances in a store.
#[derive(Debug, Clone)]
pub struct EActivation {
    pub instances: Vec<String>,
    pub store_name: String,
}

/// Elaborated scene `given` binding: `var: entity_type [in store]
/// [where cond]`.
#[derive(Debug, Clone)]
pub struct ESceneGiven {
    pub var: String,
    pub entity_type: String,
    /// optional store name from `in store_name` in
    /// entity bindings. When present, the entity slot should be
    /// allocated within the named store's slot range.
    pub store_name: Option<String>,
    pub condition: Option<EExpr>,
}

/// One item in a scene `when` block: either a fired event with
/// cardinality, or a bare boolean assumption.
#[derive(Debug, Clone)]
pub enum ESceneWhen {
    /// `var: Sys::event(args)` with optional cardinality (`one`, `lone`,
    /// `some`, `no`, or `exactly N`).
    Action {
        instance: String,
        store_bindings: Vec<(String, String)>,
        var: String,
        system: String,
        event: String,
        args: Vec<EExpr>,
        card: Option<String>,
    },
    /// `assume expr` clause.
    Assume(EExpr),
}

/// canonical proof-environment object
/// representing an `under { ITEMS }` block. Each member theorem/lemma
/// references one of these by index — the same `EUnderBlock` is shared
/// across all siblings, so its `resolved_set` is computed exactly
/// once with a fixed scope and reused. This is the durable
/// representation: the under block is a *single object*, not raw syntax
/// recopied per member.
#[derive(Debug, Clone)]
pub struct EUnderBlock {
    /// Raw assumption items from the parsed under block, retained so
    /// the resolve pass can re-resolve event paths and so diagnostics
    /// can recover per-item spans.
    pub items: Vec<crate::ast::AssumeItem>,
    /// Shared resolution scope. Computed at collect time as the union
    /// of all member theorem target systems. Empty when the under
    /// block contains only lemmas (which have no `for SystemList`
    /// header) — in that case the resolve pass falls back to the full
    /// system set, the same scope a standalone lemma would use.
    pub scope: Vec<String>,
    /// Span of the `under` keyword + body, for diagnostics.
    pub span: crate::span::Span,
    /// Module that owns this `under` block, captured at collect time
    /// from `env.module_name`. Drives the same module filtering that
    /// `build_working_namespace` applies to theorems/lemmas, so a
    /// foreign-module under block does NOT leak into another module's
    /// resolved env in a multi-module load.
    pub module: Option<String>,
    /// Source file containing this `under` block, captured at collect
    /// time from `env.current_file`. Used for diagnostics and to keep
    /// provenance parallel with `ETheorem::file` / `ELemma::file`.
    pub file: Option<String>,
    /// Canonical resolved assumption set, populated by
    /// `resolve_assumption_sets`. Built from `items` resolved against
    /// `scope`, with the construct default (`stutter: true` for
    /// theorems/lemmas) as the floor. Members use this as their
    /// inherited assumption set; the resolve pass never re-resolves
    /// the raw items per member.
    pub resolved_set: AssumptionSet,
}

/// Elaborated theorem block.
#[derive(Debug, Clone)]
pub struct ETheorem {
    pub name: String,
    pub targets: Vec<String>,
    /// Parsed `assume {... }` block. See `EVerify::assume_block`.
    pub assume_block: Option<crate::ast::AssumeBlock>,
    /// index into the env's / `ElabResult`'s
    /// `under_blocks` vec, if this theorem was declared inside an
    /// `under` block. The resolve pass uses the indexed `EUnderBlock`'s
    /// `resolved_set` as the floor of this theorem's assumption set and runs
    /// the add-only check on the inner `assume_block` against that resolved
    /// floor.
    pub enclosing_under_idx: Option<usize>,
    /// Normalized assumption set populated by the resolve pass.
    pub assumption_set: AssumptionSet,
    pub invariants: Vec<EExpr>,
    pub shows: Vec<EExpr>,
    /// External proof artifact reference from `by "file"`, when present.
    pub by_file: Option<String>,
    /// lemma references from `by L1, L2,...`
    /// body items. The resolve pass enforces subset containment
    /// (`AssumptionSet::lemma_usable`) for each entry.
    pub by_lemmas: Vec<crate::ast::ByLemmaRef>,
    pub span: Option<crate::span::Span>,
    pub file: Option<String>,
}

/// Elaborated axiom declaration.
#[derive(Debug, Clone)]
pub struct EAxiom {
    pub name: String,
    pub body: EExpr,
    /// External proof artifact reference from `by "file"`, when present.
    pub by_file: Option<String>,
    pub span: Option<crate::span::Span>,
    pub file: Option<String>,
}

/// Elaborated lemma block.
#[derive(Debug, Clone)]
pub struct ELemma {
    pub name: String,
    /// Parsed `assume {... }` block. See `EVerify::assume_block`.
    pub assume_block: Option<crate::ast::AssumeBlock>,
    /// index into the env's / `ElabResult`'s
    /// `under_blocks` vec. See `ETheorem::enclosing_under_idx`.
    pub enclosing_under_idx: Option<usize>,
    /// Normalized assumption set populated by the resolve pass.
    pub assumption_set: AssumptionSet,
    pub body: Vec<EExpr>,
    pub span: Option<crate::span::Span>,
    pub file: Option<String>,
}

/// Elaborated const declaration.
#[derive(Debug, Clone)]
pub struct EConst {
    pub name: String,
    pub module: Option<String>,
    pub body: EExpr,
    pub span: Option<crate::span::Span>,
}

/// Elaborated fn declaration.
#[derive(Debug, Clone)]
pub struct EFn {
    /// Compiler-generated exact atomic computation; check its safety even without an ensures clause.
    pub is_atomic_computation: bool,
    /// True only for the wrapper synthesized by a newtype declaration.
    pub is_newtype_constructor: bool,
    pub name: String,
    /// Lexical module of the declaration, retained across imports.
    pub module: Option<String>,
    pub params: Vec<(String, Ty)>,
    pub ret_ty: Ty,
    pub contracts: Vec<EContract>,
    pub body: EExpr,
    pub span: Option<crate::span::Span>,
    pub file: Option<String>,
}

/// Contract clause on fn declarations and while loops.
#[derive(Debug, Clone)]
pub enum EContract {
    /// `requires expr` — precondition.
    Requires(EExpr),
    /// `ensures expr` — postcondition.
    Ensures(EExpr),
    /// `decreases m1, m2, ... [*]` — termination measure.
    Decreases { measures: Vec<EExpr>, star: bool },
    /// `invariant expr` — loop / proof-environment invariant.
    Invariant(EExpr),
}

// ── Elaborated expressions ───────────────────────────────────────────

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ObservationOwner {
    External(String),
    Bound {
        instance: String,
        system: Option<String>,
    },
}

/// Type-annotated expression after elaboration.
///
/// Every variant carries the result [`Ty`] as its first field (so type
/// information is locally available without a separate environment
/// lookup), the structural fields, and an optional source span.
/// `Unresolved` is the poison value produced when name resolution
/// fails — it should be replaced by `Error`-typed forms before lowering
/// proceeds, but is kept here so the elaborator can report multiple
/// errors per pass.
#[derive(Debug, Clone)]
pub enum EExpr {
    Lit(Ty, Literal, Option<crate::span::Span>),
    Var(Ty, String, Option<crate::span::Span>),
    Field(Ty, Box<EExpr>, String, Option<crate::span::Span>),
    Prime(Ty, Box<EExpr>, Option<crate::span::Span>),
    BinOp(Ty, BinOp, Box<EExpr>, Box<EExpr>, Option<crate::span::Span>),
    UnOp(Ty, UnOp, Box<EExpr>, Option<crate::span::Span>),
    Call(Ty, Box<EExpr>, Vec<EExpr>, Option<crate::span::Span>),
    CallR(
        Ty,
        Box<EExpr>,
        Vec<EExpr>,
        Vec<EExpr>,
        Option<crate::span::Span>,
    ),
    Qual(Ty, String, String, Option<crate::span::Span>),
    Quant(
        Ty,
        Quantifier,
        String,
        Ty,
        Box<EExpr>,
        Option<crate::span::Span>,
    ),
    Always(Ty, Box<EExpr>, Option<crate::span::Span>),
    Eventually(Ty, Box<EExpr>, Option<crate::span::Span>),
    Until(Ty, Box<EExpr>, Box<EExpr>, Option<crate::span::Span>),
    /// `historically P` — past-time dual of `always`.
    Historically(Ty, Box<EExpr>, Option<crate::span::Span>),
    /// `once P` — past-time dual of `eventually`.
    Once(Ty, Box<EExpr>, Option<crate::span::Span>),
    /// `previously P` — past-time dual of `next`.
    /// False at trace position 0.
    Previously(Ty, Box<EExpr>, Option<crate::span::Span>),
    /// `P since Q` — past-time dual of `until`.
    Since(Ty, Box<EExpr>, Box<EExpr>, Option<crate::span::Span>),
    Assert(
        Ty,
        Box<EExpr>,
        Option<Box<abide_core::diagnostic::LocalDomain>>,
        Option<crate::span::Span>,
    ),
    Assume(Ty, Box<EExpr>, Option<crate::span::Span>),
    Assign(Ty, Box<EExpr>, Box<EExpr>, Option<crate::span::Span>),
    NamedPair(Ty, String, Box<EExpr>, Option<crate::span::Span>),
    Seq(Ty, Box<EExpr>, Box<EExpr>, Option<crate::span::Span>),
    SameStep(Ty, Box<EExpr>, Box<EExpr>, Option<crate::span::Span>),
    Let(
        Vec<(String, Option<Ty>, EExpr)>,
        Box<EExpr>,
        Option<crate::span::Span>,
    ),
    Lam(
        Vec<(String, Ty)>,
        Option<Ty>,
        Box<EExpr>,
        Option<crate::span::Span>,
    ),
    Unresolved(String, Option<crate::span::Span>),
    TupleLit(Ty, Vec<EExpr>, Option<crate::span::Span>),
    In(Ty, Box<EExpr>, Box<EExpr>, Option<crate::span::Span>),
    Card(Ty, Box<EExpr>, Option<crate::span::Span>),
    Pipe(Ty, Box<EExpr>, Box<EExpr>, Option<crate::span::Span>),
    Match(
        Box<EExpr>,
        Vec<(EPattern, Option<EExpr>, EExpr)>,
        Option<crate::span::Span>,
    ),
    Choose(
        Ty,
        String,
        Ty,
        Option<Box<EExpr>>,
        Option<crate::span::Span>,
    ),
    MapUpdate(
        Ty,
        Box<EExpr>,
        Box<EExpr>,
        Box<EExpr>,
        Option<crate::span::Span>,
    ),
    Index(Ty, Box<EExpr>, Box<EExpr>, Option<crate::span::Span>),
    SetComp(
        Ty,
        Option<Box<EExpr>>,
        ESetCompBinder,
        Ty,
        Option<Box<EExpr>>,
        Box<EExpr>,
        Option<crate::span::Span>,
    ),
    RelComp(
        Ty,
        Box<EExpr>,
        Vec<ERelCompBinding>,
        Box<EExpr>,
        Option<crate::span::Span>,
    ),
    SetLit(Ty, Vec<EExpr>, Option<crate::span::Span>),
    SeqLit(Ty, Vec<EExpr>, Option<crate::span::Span>),
    MapLit(Ty, Vec<(EExpr, EExpr)>, Option<crate::span::Span>),
    /// Built-in qualified call: `Set::union(s1`, s2), `Map::domain(m)`, etc.
    /// `QualCall(result_ty`, `type_name`, `func_name`, args, span)
    QualCall(Ty, String, String, Vec<EExpr>, Option<crate::span::Span>),
    Sorry(Option<crate::span::Span>),
    Todo(Option<crate::span::Span>),
    // Imperative constructs
    Block(Vec<EExpr>, Option<crate::span::Span>),
    /// VarDecl(name, type, init, rest, span)
    VarDecl(
        String,
        Option<Ty>,
        Box<EExpr>,
        Box<EExpr>,
        Option<crate::span::Span>,
    ),
    /// While(cond, contracts, body, span)
    While(
        Box<EExpr>,
        Vec<EContract>,
        Box<EExpr>,
        Option<crate::span::Span>,
    ),
    /// IfElse(cond, then, else, span)
    IfElse(
        Box<EExpr>,
        Box<EExpr>,
        Option<Box<EExpr>>,
        Option<crate::span::Span>,
    ),
    /// arithmetic aggregator.
    /// Aggregate(ty, kind, var, domain_ty, body, in_filter, span)
    /// `in_filter` is the optional `in coll` membership expression:
    /// `EExpr::In(bool_ty, Var(x), coll, sp)`.
    Aggregate(
        Ty,
        crate::ast::AggKind,
        String,
        Ty,
        Box<EExpr>,
        Option<Box<EExpr>>,
        Option<crate::span::Span>,
    ),
    /// `saw Sys::event(args)` — past-time event observation.
    /// Saw(ty, system_name, event_name, args, span)
    /// Each arg is Some(expr) for value match or None for wildcard.
    Saw(
        Ty,
        ObservationOwner,
        String,
        Vec<Option<Box<EExpr>>>,
        Option<crate::span::Span>,
    ),
    /// Record constructor: @Some { value: 1 }
    /// CtorRecord(ty, qualifier, `ctor_name`, fields, span)
    CtorRecord(
        Ty,
        Option<String>,
        String,
        Vec<(String, EExpr)>,
        Option<crate::span::Span>,
    ),
    /// Struct constructor: UiState { screen: @home, mode: @normal }
    /// StructCtor(ty, struct_name, fields, span)
    StructCtor(Ty, String, Vec<(String, EExpr)>, Option<crate::span::Span>),
}

/// Elaborated collection-comprehension binder pattern.
#[derive(Debug, Clone, PartialEq)]
pub enum ESetCompBinder {
    Var(String),
    Wild,
    Tuple(Vec<ESetCompBinder>),
}

impl ESetCompBinder {
    pub fn bound_names(&self) -> Vec<&str> {
        let mut names = Vec::new();
        self.push_bound_names(&mut names);
        names
    }

    pub fn binds(&self, name: &str) -> bool {
        match self {
            Self::Var(var) => var == name,
            Self::Wild => false,
            Self::Tuple(items) => items.iter().any(|item| item.binds(name)),
        }
    }

    fn push_bound_names<'a>(&'a self, names: &mut Vec<&'a str>) {
        match self {
            Self::Var(name) => names.push(name),
            Self::Wild => {}
            Self::Tuple(items) => {
                for item in items {
                    item.push_bound_names(names);
                }
            }
        }
    }
}

/// Elaborated match pattern.
///
/// The surface ambiguity from [`crate::ast::Pattern::Var`] (variable
/// vs. constructor) is resolved here: `Var` is unambiguously a binder
/// and `Ctor` is unambiguously a constructor.
#[derive(Debug, Clone, PartialEq)]
pub enum EPattern {
    /// Variable binder.
    Var(String),
    /// Constructor pattern with named field sub-patterns.
    Ctor(String, Vec<(String, EPattern)>),
    /// `_`.
    Wild,
    /// `p | q`.
    Or(Box<EPattern>, Box<EPattern>),
}

impl EExpr {
    /// Get the type annotation of an expression.
    pub fn ty(&self) -> Ty {
        match self {
            Self::Lit(ty, _, _)
            | Self::Var(ty, _, _)
            | Self::Field(ty, _, _, _)
            | Self::Prime(ty, _, _)
            | Self::BinOp(ty, _, _, _, _)
            | Self::UnOp(ty, _, _, _)
            | Self::Call(ty, _, _, _)
            | Self::CallR(ty, _, _, _, _)
            | Self::QualCall(ty, _, _, _, _)
            | Self::Qual(ty, _, _, _)
            | Self::Quant(ty, _, _, _, _, _)
            | Self::Always(ty, _, _)
            | Self::Eventually(ty, _, _)
            | Self::Until(ty, _, _, _)
            | Self::Historically(ty, _, _)
            | Self::Once(ty, _, _)
            | Self::Previously(ty, _, _)
            | Self::Since(ty, _, _, _)
            | Self::Assert(ty, _, _, _)
            | Self::Assume(ty, _, _)
            | Self::Assign(ty, _, _, _)
            | Self::NamedPair(ty, _, _, _)
            | Self::Seq(ty, _, _, _)
            | Self::SameStep(ty, _, _, _)
            | Self::TupleLit(ty, _, _)
            | Self::In(ty, _, _, _)
            | Self::Card(ty, _, _)
            | Self::Pipe(ty, _, _, _)
            | Self::MapUpdate(ty, _, _, _, _)
            | Self::Index(ty, _, _, _)
            | Self::SetComp(ty, _, _, _, _, _, _)
            | Self::RelComp(ty, _, _, _, _)
            | Self::SetLit(ty, _, _)
            | Self::SeqLit(ty, _, _)
            | Self::MapLit(ty, _, _)
            | Self::Saw(ty, _, _, _, _)
            | Self::Aggregate(ty, _, _, _, _, _, _)
            | Self::Choose(ty, _, _, _, _)
            | Self::StructCtor(ty, _, _, _) => ty.clone(),
            Self::Let(_, body, _) => body.ty(),
            // Match expressions return arm values, never the scrutinee.
            // abide-audit: allow-silent-fallback -- an empty match has no inferred result type
            Self::Match(_, arms, _) => arms.first().map_or(Ty::Error, |(_, _, body)| body.ty()),
            // abide-audit: allow-silent-fallback -- default branch is the documented absent or unresolved-type sentinel
            Self::Block(items, _) => items.last().map_or(Ty::Error, EExpr::ty),
            Self::VarDecl(_, _, _, rest, _) => rest.ty(),
            Self::While(_, _, _, _) => Ty::Error,
            Self::IfElse(_, then_body, _, _) => then_body.ty(),
            Self::CtorRecord(ty, _, _, _, _) => ty.clone(),
            Self::Sorry(_) | Self::Todo(_) | Self::Lam(_, _, _, _) | Self::Unresolved(_, _) => {
                Ty::Error
            }
        }
    }

    /// Get the source span of an expression, if one was recorded.
    pub fn span(&self) -> Option<crate::span::Span> {
        match self {
            Self::Lit(_, _, sp)
            | Self::Var(_, _, sp)
            | Self::BinOp(_, _, _, _, sp)
            | Self::UnOp(_, _, _, sp)
            | Self::Call(_, _, _, sp)
            | Self::CallR(_, _, _, _, sp)
            | Self::Qual(_, _, _, sp)
            | Self::QualCall(_, _, _, _, sp)
            | Self::Field(_, _, _, sp)
            | Self::Prime(_, _, sp)
            | Self::Quant(_, _, _, _, _, sp)
            | Self::Always(_, _, sp)
            | Self::Eventually(_, _, sp)
            | Self::Until(_, _, _, sp)
            | Self::Historically(_, _, sp)
            | Self::Once(_, _, sp)
            | Self::Previously(_, _, sp)
            | Self::Since(_, _, _, sp)
            | Self::Assert(_, _, _, sp)
            | Self::Assume(_, _, sp)
            | Self::Assign(_, _, _, sp)
            | Self::NamedPair(_, _, _, sp)
            | Self::Seq(_, _, _, sp)
            | Self::SameStep(_, _, _, sp)
            | Self::Let(_, _, sp)
            | Self::Lam(_, _, _, sp)
            | Self::Unresolved(_, sp)
            | Self::TupleLit(_, _, sp)
            | Self::In(_, _, _, sp)
            | Self::Card(_, _, sp)
            | Self::Pipe(_, _, _, sp)
            | Self::Match(_, _, sp)
            | Self::Choose(_, _, _, _, sp)
            | Self::MapUpdate(_, _, _, _, sp)
            | Self::Index(_, _, _, sp)
            | Self::SetComp(_, _, _, _, _, _, sp)
            | Self::RelComp(_, _, _, _, sp)
            | Self::SetLit(_, _, sp)
            | Self::SeqLit(_, _, sp)
            | Self::MapLit(_, _, sp)
            | Self::Sorry(sp)
            | Self::Todo(sp)
            | Self::Block(_, sp)
            | Self::VarDecl(_, _, _, _, sp)
            | Self::While(_, _, _, sp)
            | Self::IfElse(_, _, _, sp)
            | Self::Aggregate(_, _, _, _, _, _, sp)
            | Self::Saw(_, _, _, _, sp)
            | Self::CtorRecord(_, _, _, _, sp)
            | Self::StructCtor(_, _, _, sp) => *sp,
        }
    }
}

/// Elaborated literal value. `Real` uses checked exact rational components;
/// `Float` uses IEEE-754 binary64. They remain distinct during dispatch.
#[derive(Debug, Clone, PartialEq)]
pub enum Literal {
    Int(i64),
    BigInt(abide_core::integer::LargeInt),
    Real(abide_core::real::Real),
    Float(f64),
    Str(String),
    Bool(bool),
}

/// Binary operator on elaborated expressions.
///
/// Includes both ordinary arithmetic/logical operators and the
/// composition operators (`Unord`, `Conc`, `Xor`); the elaborator's
/// contract-vs-event distinction rejects composition operators inside
/// contracts.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BinOp {
    /// `+`.
    Add,
    /// `-`.
    Sub,
    /// `*`.
    Mul,
    /// `/`.
    Div,
    /// `mod`.
    Mod,
    /// `=`.
    Eq,
    /// `!=`.
    NEq,
    /// `<`.
    Lt,
    /// `>`.
    Gt,
    /// `<=`.
    Le,
    /// `>=`.
    Ge,
    /// `and`.
    And,
    /// `or`.
    Or,
    /// `implies`.
    Implies,
    /// `||` — concurrent (unordered) composition.
    Unord,
    /// `|` — choice composition.
    Conc,
    /// `^|` — exclusive choice.
    Xor,
    /// `<>` — set union, seq concat, map merge (type-directed)
    Diamond,
    /// Internal slice operations. Both accept the end position.
    SeqPrefix,
    SeqSuffix,
    /// `!*` — set disjointness
    Disjoint,
}

/// Unary operator on elaborated expressions.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnOp {
    /// `not`.
    Not,
    /// `-` (numeric negation).
    Neg,
}

/// Quantifier kind. `Some`, `No`, `One`, `Lone` come from the Alloy-
/// style multiplicities supported alongside ordinary `All` / `Exists`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Quantifier {
    /// `all`.
    All,
    /// `exists`.
    Exists,
    /// `some x: T | P` — at least one.
    Some,
    /// `no x: T | P` — none.
    No,
    /// `one x: T | P` — exactly one.
    One,
    /// `lone x: T | P` — at most one.
    Lone,
}

// ── Elaboration result ───────────────────────────────────────────────

/// Full elaboration result containing all elaborated declarations.
///
/// One [`ElabResult`] represents one elaborated module (or set of
/// modules merged through `include`). It is the input to `abide-ir`'s
/// lowering pass.
#[derive(Debug, Clone)]
pub struct ElabResult {
    pub module_name: Option<String>,
    pub includes: Vec<String>,
    pub use_decls: Vec<crate::ast::UseDecl>,
    /// Alias → canonical name map from use declarations (e.g., `WSlot` → `Slot`).
    /// Used by IR lowering to canonicalize entity/system references.
    pub aliases: std::collections::HashMap<String, String>,
    pub types: Vec<EType>,
    pub entities: Vec<EEntity>,
    pub interfaces: Vec<EInterface>,
    pub externs: Vec<EExtern>,
    pub systems: Vec<ESystem>,
    pub preds: Vec<EPred>,
    pub props: Vec<EProp>,
    pub verifies: Vec<EVerify>,
    pub scenes: Vec<EScene>,
    pub theorems: Vec<ETheorem>,
    pub axioms: Vec<EAxiom>,
    pub lemmas: Vec<ELemma>,
    pub consts: Vec<EConst>,
    pub fns: Vec<EFn>,
    /// canonical proof-environment objects
    /// (`under { }` blocks). Each member theorem/lemma references
    /// one of these by `enclosing_under_idx`. Indices are stable
    /// across `Env` → `ElabResult` cloning.
    pub under_blocks: Vec<EUnderBlock>,
}

/// Built-in word operations resolve only when no lexical declaration exists.
pub const WORD_SCOPE: &str = "$word";
pub const WORD_CONVERSION_SCOPE: &str = "$word_conversion";

/// The target is fixed by the source syntax. Only transparent refinements
/// and aliases preserve the operand's underlying arithmetic domain.
pub fn check_word_conversion(op: &str, width: u16, value: &Ty) -> Result<(), String> {
    let mut source = value;
    while let Ty::Alias(_, inner) | Ty::Refinement(inner, _) = source {
        source = inner;
    }
    let integer = matches!(source, Ty::Builtin(BuiltinTy::Int));
    let expected = match op {
        "bv" if integer => return Ok(()),
        "bv" => "a mathematical integer (use signed or unsigned for a word)",
        "truncate" if integer || source.word_width().is_some_and(|n| n > width) => return Ok(()),
        "truncate" => "an integer or a strictly wider word",
        "zero_extend" | "sign_extend" if source.word_width().is_some_and(|n| n < width) => {
            return Ok(())
        }
        "zero_extend" | "sign_extend" => "a strictly narrower word",
        _ => return Err(format!("unknown bitvector conversion {op}")),
    };
    let actual = match source.word_width() {
        Some(n) => format!("bv<{n}>"),
        None => source.name().to_owned(),
    };
    Err(format!(
        "bitvector conversion {op}<{width}> expects {expected}, found {actual}"
    ))
}

pub fn word_result(name: &str, args: &[EExpr]) -> Option<Result<Ty, String>> {
    let arity = match name {
        "signed" | "unsigned" | "bit_not" => 1,
        "bit_and" | "bit_or" | "bit_xor" | "shr" | "shl" | "ashr" | "rotl" | "rotr" => 2,
        _ => return None,
    };
    if args.len() != arity {
        return Some(Err(format!(
            "bitvector operation {name} expects {arity} arguments"
        )));
    }
    let Some(width) = args[0].ty().word_width() else {
        return Some(Err(format!(
            "bitvector operation {name} requires a word as its first argument"
        )));
    };
    let word = Ty::Builtin(BuiltinTy::BitVector(width));
    Some(match name {
        "signed" | "unsigned" => Ok(Ty::Builtin(BuiltinTy::Int)),
        "bit_not" => Ok(word),
        "bit_and" | "bit_or" | "bit_xor" if width > 256 => Err(format!(
            "bitvector {name} supports widths up to 256 in this backend"
        )),
        "bit_and" | "bit_or" | "bit_xor" if args[1].ty().word_width() != Some(width) => {
            Err(format!("bitvector {name} expects two bv<{width}> operands"))
        }
        "bit_and" | "bit_or" | "bit_xor" => Ok(word),
        _ => match &args[1] {
            EExpr::Lit(Ty::Builtin(BuiltinTy::Int), Literal::Int(n), _)
                if (0..=i64::from(width)).contains(n) =>
            {
                Ok(word)
            }
            _ => Err(format!(
                "bitvector {name} requires a literal count in 0..={width}"
            )),
        },
    })
}
#[cfg(test)]
mod assumption_set_tests {
    use super::*;

    fn ev(sys: &str, name: &str) -> EventRef {
        EventRef::new(sys, name)
    }

    #[test]
    fn collect_event_ref_display_uses_system_scope_separator() {
        assert_eq!(
            EventRef::new("Workflow", "advance").to_string(),
            "Workflow::advance"
        );
    }

    #[test]
    fn defaults_enable_stutter_for_verify_and_theorem() {
        assert!(AssumptionSet::default_for_verify().stutter);
        assert!(AssumptionSet::default_for_theorem_or_lemma().stutter);
        assert!(
            AssumptionSet::default().stutter,
            "Default must not silently mean `no stutter`; use explicit constructors for site defaults"
        );
    }

    #[test]
    fn normalize_drops_weak_when_strong_present() {
        let mut a = AssumptionSet::default_for_verify();
        a.weak_fair.insert(ev("S", "tick"));
        a.strong_fair.insert(ev("S", "tick"));
        a.normalize();
        assert!(a.weak_fair.is_empty());
        assert!(a.strong_fair.contains(&ev("S", "tick")));
    }

    #[test]
    fn normalize_keeps_weak_when_no_strong() {
        let mut a = AssumptionSet::default_for_verify();
        a.weak_fair.insert(ev("S", "tick"));
        a.weak_fair.insert(ev("S", "tock"));
        a.normalize();
        assert_eq!(a.weak_fair.len(), 2);
    }

    #[test]
    fn btreeset_provides_alphabetical_order_and_dedup() {
        let mut a = AssumptionSet::default_for_verify();
        a.weak_fair.insert(ev("S", "z"));
        a.weak_fair.insert(ev("S", "a"));
        a.weak_fair.insert(ev("S", "a")); // duplicate
        let names: Vec<&str> = a.weak_fair.iter().map(|e| e.command.as_str()).collect();
        assert_eq!(names, vec!["a", "z"]);
    }

    #[test]
    fn lemma_usable_subset_accepted() {
        let mut t = AssumptionSet::default_for_theorem_or_lemma();
        t.weak_fair.insert(ev("S", "a"));
        t.weak_fair.insert(ev("S", "b"));

        let mut l = AssumptionSet::default_for_theorem_or_lemma();
        l.weak_fair.insert(ev("S", "a"));

        assert!(AssumptionSet::lemma_usable(&l, &t));
    }

    #[test]
    fn lemma_usable_extra_event_rejected() {
        let mut t = AssumptionSet::default_for_theorem_or_lemma();
        t.weak_fair.insert(ev("S", "a"));

        let mut l = AssumptionSet::default_for_theorem_or_lemma();
        l.weak_fair.insert(ev("S", "a"));
        l.weak_fair.insert(ev("S", "b")); // not in T

        assert!(!AssumptionSet::lemma_usable(&l, &t));
    }

    #[test]
    fn lemma_usable_strong_satisfies_weak() {
        // Lemma needs weak fairness on `tick`; theorem provides strong.
        // Strong implies weak, so this is fine.
        let mut t = AssumptionSet::default_for_theorem_or_lemma();
        t.strong_fair.insert(ev("S", "tick"));

        let mut l = AssumptionSet::default_for_theorem_or_lemma();
        l.weak_fair.insert(ev("S", "tick"));

        assert!(AssumptionSet::lemma_usable(&l, &t));
    }

    #[test]
    fn lemma_usable_weak_does_not_satisfy_strong() {
        let mut t = AssumptionSet::default_for_theorem_or_lemma();
        t.weak_fair.insert(ev("S", "tick"));

        let mut l = AssumptionSet::default_for_theorem_or_lemma();
        l.strong_fair.insert(ev("S", "tick"));

        assert!(!AssumptionSet::lemma_usable(&l, &t));
    }

    #[test]
    fn lemma_usable_stutter_rule() {
        // T allows stutter, L was proven without it — REJECT.
        // L's claim only covers no-stutter traces; T's trace set is
        // strictly bigger, so L's promise doesn't reach all of T.
        let l_no_stutter = AssumptionSet {
            stutter: false,
            ..Default::default()
        };
        let t_with_stutter = AssumptionSet {
            stutter: true,
            ..Default::default()
        };
        assert!(!AssumptionSet::lemma_usable(&l_no_stutter, &t_with_stutter));

        // L allows stutter, T does not — ACCEPT.
        // L was proven over the bigger trace set, so it still holds on
        // T's smaller (no-stutter) trace set.
        let l_with_stutter = AssumptionSet {
            stutter: true,
            ..Default::default()
        };
        let t_no_stutter = AssumptionSet {
            stutter: false,
            ..Default::default()
        };
        assert!(AssumptionSet::lemma_usable(&l_with_stutter, &t_no_stutter));

        // Both stutter — fine.
        let l_with = AssumptionSet {
            stutter: true,
            ..Default::default()
        };
        let t_with = AssumptionSet {
            stutter: true,
            ..Default::default()
        };
        assert!(AssumptionSet::lemma_usable(&l_with, &t_with));

        // Neither stutter — fine.
        let l_no = AssumptionSet {
            stutter: false,
            ..Default::default()
        };
        let t_no = AssumptionSet {
            stutter: false,
            ..Default::default()
        };
        assert!(AssumptionSet::lemma_usable(&l_no, &t_no));
    }

    #[test]
    fn event_ref_display() {
        assert_eq!(
            format!("{}", ev("Commerce", "mark_paid")),
            "Commerce::mark_paid"
        );
    }
}

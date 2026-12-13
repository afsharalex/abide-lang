//! Abide AST.
//!
//! The AST stays close to the surface form: composition operators
//! survive as [`Expr::Compose`], qualified paths as [`Expr::PathRef`],
//! and refinement predicates as [`TypeRef`] / [`TypeVariant::Refinement`]
//! children. Later passes in `abide-sema` and `abide-ir` resolve these
//! into typed and flat forms.
//!
//! Every node carries a [`Span`] so error reporting and IDE features
//! can map back to source. `ErrorNode` is the parser's recovery
//! placeholder when local resync skipped tokens.
//!
//! The 90+ public types here are organized in sections (Module / Const /
//! Type / Entity / System / Verify / Theorem / Scene / Expr / Type).
//! Each section's grouping enum carries its own doc comment; individual
//! `*Decl` structs mirror their named surface form.

pub use abide_core::operation::OperationBodyKind;

use crate::span::Span;

// ── Program ──────────────────────────────────────────────────────────

/// Root of a parsed `.ab` file: the ordered list of top-level
/// declarations plus the file's full span.
#[derive(Debug, Clone)]
pub struct Program {
    pub decls: Vec<TopDecl>,
    pub span: Span,
}

/// Placeholder left in the AST when the parser skipped one or more
/// tokens during error recovery. The `skipped_tokens` field is kept
/// for diagnostic context — it is not interpreted.
#[derive(Debug, Clone)]
pub struct ErrorNode {
    pub skipped_tokens: Vec<String>,
    pub span: Span,
}

/// A top-level declaration. The variant order is documentation, not
/// significance — the parser preserves source order via the
/// surrounding `Vec<TopDecl>`.
#[derive(Debug, Clone)]
pub enum TopDecl {
    Module(ModuleDecl),
    Include(IncludeDecl),
    Use(UseDecl),
    Const(ConstDecl),
    Fn(FnDecl),
    Type(TypeDecl),
    Record(RecordDecl),
    Alias(AliasDecl),
    Newtype(NewtypeDecl),
    Entity(EntityDecl),
    Interface(InterfaceDecl),
    Extern(ExternDecl),
    System(SystemDecl),
    Proc(ProcDecl),
    Program(ProgramDecl),
    Pred(PredDecl),
    Prop(PropDecl),
    Verify(VerifyDecl),
    Theorem(TheoremDecl),
    Lemma(LemmaDecl),
    Scene(SceneDecl),
    Axiom(AxiomDecl),
    Under(UnderBlock),
    Error(ErrorNode),
}

// ── Module / Include / Use ────────────────────────────────────────────

#[derive(Debug, Clone)]
pub struct ModuleDecl {
    pub name: String,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct IncludeDecl {
    pub path: String,
    pub span: Span,
}

/// Visibility marker for declarations that support `pub`.
///
/// `Private` is the default; `Public` is set when the declaration was
/// preceded by the `pub` keyword.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Visibility {
    /// `pub` declaration — accessible from outside the module.
    Public,
    /// Module-local default.
    Private,
}

/// A `use` import. The variants distinguish the four shapes the surface
/// syntax accepts: `use M::*`, `use M::{a, b}`, `use M::name`, and
/// `use M::name as alias`.
#[derive(Debug, Clone)]
pub enum UseDecl {
    All {
        module: String,
        span: Span,
    },
    Items {
        module: String,
        items: Vec<UseItem>,
        span: Span,
    },
    Single {
        module: String,
        name: String,
        span: Span,
    },
    Alias {
        module: String,
        name: String,
        alias: String,
        span: Span,
    },
}

#[derive(Debug, Clone)]
pub enum UseItem {
    Name {
        name: String,
        span: Span,
    },
    Alias {
        name: String,
        alias: String,
        span: Span,
    },
}

// ── Constants and Pure Functions ─────────────────────────────────────

/// `[pub] const NAME = expr` — a top-level constant.
#[derive(Debug, Clone)]
pub struct ConstDecl {
    pub name: String,
    pub visibility: Visibility,
    pub value: Expr,
    pub span: Span,
}

/// `[pub] fn NAME(params): Ret { body }` — a pure function.
///
/// The `body` is a single expression (block bodies are
/// [`Expr::Block`]). `contracts` carries any `requires` / `ensures` /
/// `decreases` clauses attached at the surface.
#[derive(Debug, Clone)]
pub struct FnDecl {
    pub name: String,
    pub visibility: Visibility,
    pub params: Vec<TypedParam>,
    pub ret_type: TypeRef,
    pub contracts: Vec<Contract>,
    pub body: Expr,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct TypedParam {
    pub name: String,
    pub ty: TypeRef,
    pub span: Span,
}

// ── Type Declarations ────────────────────────────────────────────────

/// `[pub] type Name[T, …] { variants }` — an algebraic type.
///
/// `RecordDecl` covers the struct/record form; this type covers the
/// enum/sum form. `type_params` carries any leading `[T, ...]`
/// declaration.
#[derive(Debug, Clone)]
pub struct TypeDecl {
    pub name: String,
    pub visibility: Visibility,
    /// Type parameters: `["T"]` for `Option<T>`, `["T", "E"]` for `Result<T, E>`.
    pub type_params: Vec<String>,
    pub variants: Vec<TypeVariant>,
    pub span: Span,
}

/// One variant inside a [`TypeDecl`]. Mirrors the four surface forms a
/// constructor can take: bare, positional fields, named fields, or a
/// type-parameter pass-through used by generics.
#[derive(Debug, Clone)]
pub enum TypeVariant {
    /// `Name` — no payload.
    Simple { name: String, span: Span },
    /// Tuple payload variant: `ok(Int)`, `ok(Int, String)`
    Tuple {
        name: String,
        fields: Vec<TypeRef>,
        span: Span,
    },
    /// `Name { f: T, ... }` — named-field constructor.
    Record {
        name: String,
        fields: Vec<RecField>,
        span: Span,
    },
    /// `Name<T1, T2, ...>` — parameterized variant (used in generic
    /// type passthroughs).
    Param {
        name: String,
        types: Vec<TypeRef>,
        span: Span,
    },
}

/// `[pub] struct Name { fields }` — a record/struct declaration.
#[derive(Debug, Clone)]
pub struct RecordDecl {
    pub name: String,
    pub visibility: Visibility,
    pub fields: Vec<RecField>,
    pub span: Span,
}

/// One field of a record (struct decl or named-variant constructor).
#[derive(Debug, Clone)]
pub struct RecField {
    pub name: String,
    pub ty: TypeRef,
    pub span: Span,
}

/// Type alias declaration: `type Name = TypeRef`
#[derive(Debug, Clone)]
pub struct AliasDecl {
    pub name: String,
    pub visibility: Visibility,
    pub target: TypeRef,
    pub span: Span,
}

/// Newtype wrapper: `type UserId(string)`.
/// Creates a distinct type wrapping an inner type with a constructor.
#[derive(Debug, Clone)]
pub struct NewtypeDecl {
    pub name: String,
    pub visibility: Visibility,
    pub inner: TypeRef,
    pub span: Span,
}

// ── Type References ──────────────────────────────────────────────────

/// A reference to a type at a use site. Wraps a [`TypeRefKind`] with
/// a [`Span`] for diagnostic mapping.
#[derive(Debug, Clone)]
pub struct TypeRef {
    pub kind: TypeRefKind,
    pub span: Span,
}

/// The shape of a [`TypeRef`]. Function types are right-associative
/// (`A -> B -> C` ≡ `A -> (B -> C)`); refinement forms close over `$`
/// (or a named binder) for the underlying value.
#[derive(Debug, Clone)]
pub enum TypeRefKind {
    /// A positive literal width. General value arguments are separate.
    BitVector(u16),
    /// `A -> B` (right-associative function type)
    Fn(Box<TypeRef>, Box<TypeRef>),
    /// `Name`
    Simple(String),
    /// `Name[A, B]`
    Param(String, Vec<TypeRef>),
    /// `(A, B,...)` — 2+ elements
    Tuple(Vec<TypeRef>),
    /// `(A)` — grouping
    Paren(Box<TypeRef>),
    /// `T { pred }` — refinement type (uses `$` placeholder)
    Refine(Box<TypeRef>, Box<Expr>),
    /// `T<A> { pred }` — refined parameterized type
    RefineParam(Box<TypeRef>, Box<Expr>),
    /// `name: T { pred }` — named refinement (name bound in pred)
    NamedRefine(String, Box<TypeRef>, Box<Expr>),
}

// ── Entity Declarations ──────────────────────────────────────────────

/// `[pub] entity Name { items }` — an entity type declaration. Items
/// preserve source order so the elaborator can rebuild the entity
/// surface verbatim for diagnostics.
#[derive(Debug, Clone)]
pub struct EntityDecl {
    pub name: String,
    pub visibility: Visibility,
    pub items: Vec<EntityItem>,
    pub span: Span,
}

/// One declaration inside an `entity` body.
#[derive(Debug, Clone)]
pub enum EntityItem {
    Field(FieldDecl),
    Action(EntityAction),
    /// a `derived NAME = EXPR` declaration on an
    /// entity. The body is an arbitrary pure expression that closes
    /// over the entity instance state.
    Derived(DerivedDecl),
    /// an `invariant NAME { EXPR }` declaration
    /// on an entity. The body is a Boolean expression that must hold
    /// in every reachable state for every instance of the entity.
    Invariant(InvariantDecl),
    /// an `fsm FIELD { ROWS }` declaration on an
    /// entity. The field name picks an existing enum-typed field on
    /// the entity; rows declare the legal transition table. Per Item
    /// 50, fsm declarations are entity-only — there is no system-level
    /// counterpart.
    Fsm(FsmDecl),
    Error(ErrorNode),
}

/// a finite-state-machine declaration attached to
/// an entity field. The `field` name resolves (in elab) to a field of
/// the containing entity; the field's type must be an enum. Each row
/// names one source state and zero or more target states; a row with
/// zero targets denotes a terminal state ().
#[derive(Debug, Clone)]
pub struct FsmDecl {
    pub field: String,
    pub rows: Vec<FsmRow>,
    pub span: Span,
}

/// one row of an fsm transition table. `from` is a
/// single source-state atom name (the bare variant identifier without
/// the `@` prefix). `targets` is the right-hand-side list — possibly
/// empty for terminal rows like `@delivered ->`.
#[derive(Debug, Clone)]
pub struct FsmRow {
    pub from: String,
    pub targets: Vec<String>,
    pub span: Span,
}

/// a named invariant declaration. Used inside
/// `EntityItem::Invariant` and `SystemItem::Invariant`. Per /// invariants take no parameters; the parser rejects parameterized
/// forms with `INVARIANT_PARAM_REJECTED`.
#[derive(Debug, Clone)]
pub struct InvariantDecl {
    pub name: String,
    pub body: Expr,
    pub span: Span,
}

/// a `derived` field declaration. Used inside
/// `EntityItem::Derived` and `SystemItem::Derived`. The body is an
/// arbitrary expression — single form (`= expr`) and block form
/// (`= { let x =...;... }`) both produce a single `Expr` since the
/// existing expression parser already handles both.
#[derive(Debug, Clone)]
pub struct DerivedDecl {
    pub name: String,
    pub body: Expr,
    pub span: Span,
}

/// How a field's initial value is specified.
#[derive(Debug, Clone)]
pub enum FieldDefault {
    /// `= expr` — deterministic default
    Value(Expr),
    /// `in { expr, expr,... }` — nondeterministic choice from a finite set
    In(Vec<Expr>),
    /// `where expr` — predicate constraint on the initial value
    Where(Expr),
}

/// A field declaration inside an entity or system body. The optional
/// `default` matches one of the surface forms — `= expr`, `in { … }`,
/// or `where expr`.
#[derive(Debug, Clone)]
pub struct FieldDecl {
    /// `identity NAME` exposes intrinsic identity; `NAME: identity` is a reference value.
    pub is_identity: bool,
    pub name: String,
    pub ty: TypeRef,
    pub default: Option<FieldDefault>,
    pub span: Span,
}

/// An `action NAME(refs)(params) { body }` declaration inside an
/// entity. `ref_params` are the entity references the action operates
/// on; `params` are the value parameters; `contracts` carries any
/// `requires` / `ensures`.
#[derive(Debug, Clone)]
pub struct EntityAction {
    pub body_kind: OperationBodyKind,
    pub body_span: Span,
    pub guards: Vec<Expr>,
    pub name: String,
    pub ref_params: Vec<Param>,
    pub params: Vec<Param>,
    pub contracts: Vec<Contract>,
    pub body: Vec<Expr>,
    pub span: Span,
}

/// Parameter with a full type reference: `name: Type` (supports generics, refinements, etc.).
#[derive(Debug, Clone)]
pub struct Param {
    pub name: String,
    pub ty: TypeRef,
    pub mutable: bool,
    pub span: Span,
}

/// One contract clause: `requires`, `ensures`, or `decreases`.
///
/// `Decreases`'s `star` flag is set when the user wrote
/// `decreases *` (the catch-all that defers to lexicographic ordering).
#[derive(Debug, Clone)]
pub enum Contract {
    /// `requires expr` — precondition.
    Requires { expr: Expr, span: Span },
    /// `ensures expr` — postcondition.
    Ensures { expr: Expr, span: Span },
    /// `decreases m1, m2, ... [*]` — termination measure for recursive
    /// functions.
    Decreases {
        measures: Vec<Expr>,
        star: bool,
        span: Span,
    },
    /// `invariant expr` — appears on theorem/lemma contracts as a
    /// hypothesis (state invariant assumed across the proof).
    Invariant { expr: Expr, span: Span },
}

// ── System Declarations ──────────────────────────────────────────────

/// a `Store<T>` constructor parameter on a system.
/// `system Billing(orders: Store<Order>)` declares that the system
/// depends on a store of Order entities.
#[derive(Debug, Clone)]
pub struct StoreParam {
    pub name: String,
    pub entity_type: String,
    pub bounds: Option<StoreBounds>,
    pub span: Span,
}

/// a `store` declaration in an assume or given block.
/// `store orders: Order[0..3]` creates a named entity pool with bounded size.
#[derive(Debug, Clone)]
pub struct StoreDecl {
    pub name: String,
    pub entity_type: String,
    pub lo: i64,
    pub hi: i64,
    pub span: Span,
}

/// Inclusive size bounds `[lo..hi]` attached to a [`StoreParam`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StoreBounds {
    pub lo: i64,
    pub hi: i64,
}

/// a proc pool bound declaration in a verify assume block.
/// `proc shop.fulfill[0..3]` bounds the hidden proc-instance pool used
/// when verifying `shop.fulfill`.
#[derive(Debug, Clone)]
pub struct ProcBoundDecl {
    pub path: EventPath,
    pub lo: i64,
    pub hi: i64,
    pub span: Span,
}

/// a `let` binding in an assume or given block.
/// `let billing = Billing { orders: orders }` instantiates a system
/// with store bindings.
#[derive(Debug, Clone)]
pub struct LetBindingDecl {
    pub name: String,
    pub system_type: String,
    pub fields: Vec<(String, String)>,
    pub span: Span,
}

/// an `activate` declaration in a scene given block.
/// `activate {o1} in orders` pre-configures named entity instances
/// in a store.
#[derive(Debug, Clone)]
pub struct ActivateDecl {
    pub instances: Vec<String>,
    pub store_name: String,
    pub span: Span,
}

/// `[pub] system Name(params) [implements I] { items }` — a system
/// declaration.
///
/// `params` are the system's `Store<T>` constructor parameters; the
/// optional `implements` names an interface the system claims to
/// implement (verified by the elaborator).
#[derive(Debug, Clone)]
pub struct SystemDecl {
    pub name: String,
    /// constructor parameters — `system S(x: Store<E>)`.
    /// Empty for flat-state systems with no entity dependencies.
    pub params: Vec<StoreParam>,
    /// Optional abstract capability contract implemented by this system.
    pub implements: Option<String>,
    pub items: Vec<SystemItem>,
    pub span: Span,
}

/// `interface Name { items }` — abstract capability surface a system
/// can `implements`. Items are signature-only (no executable bodies).
#[derive(Debug, Clone)]
pub struct InterfaceDecl {
    pub name: String,
    pub items: Vec<InterfaceItem>,
    pub span: Span,
}

/// `extern Name [implements I] { items }` — boundary surface for
/// capabilities owned by something outside the spec. May declarations
/// describe possible returns; assume items pin down fairness/behavior
/// at the boundary. The optional `implements` names an interface the
/// boundary claims to satisfy.
#[derive(Debug, Clone)]
pub struct ExternDecl {
    pub name: String,
    pub implements: Option<String>,
    pub items: Vec<ExternItem>,
    pub span: Span,
}

/// One item inside an `interface` body.
#[derive(Debug, Clone)]
pub enum InterfaceItem {
    /// Command signature.
    Command(Box<CommandDecl>),
    /// Query signature.
    QuerySig(QuerySigDecl),
    /// Parser error recovery placeholder.
    Error(ErrorNode),
}

/// One item inside an `extern` body. `CommandDecl` here is
/// signature-only — the body field is left `None` by the parser.
#[derive(Debug, Clone)]
#[allow(clippy::large_enum_variant)]
pub enum ExternItem {
    /// Command signature.
    Command(CommandDecl),
    /// `may Cmd -> @ok | @err` — enumeration of possible returns.
    May(MayDecl),
    /// `assume { ... }` — boundary assumptions (fairness, behavior).
    Assume(ExternAssumeBlock),
    /// Parser error recovery placeholder.
    Error(ErrorNode),
}

/// `may CMD -> @r1 | @r2 | ...` — declares the possible return atoms
/// of an `extern` command.
#[derive(Debug, Clone)]
pub struct MayDecl {
    pub command: String,
    pub returns: Vec<Expr>,
    pub span: Span,
}

/// `assume { items }` body inside an `extern` declaration.
#[derive(Debug, Clone)]
pub struct ExternAssumeBlock {
    pub items: Vec<ExternAssumeItem>,
    pub span: Span,
}

/// One item inside an [`ExternAssumeBlock`].
#[derive(Debug, Clone)]
pub enum ExternAssumeItem {
    /// `fair PATH` — weak fairness on the named extern command.
    Fair { path: EventPath, span: Span },
    /// `strong fair PATH` — strong fairness on the named extern command.
    StrongFair { path: EventPath, span: Span },
    /// Bare boolean assumption.
    Expr { expr: Expr, span: Span },
}

/// Abstract read-only observation signature on an interface.
#[derive(Debug, Clone)]
pub struct QuerySigDecl {
    pub name: String,
    pub params: Vec<Param>,
    pub return_type: TypeRef,
    pub span: Span,
}

/// R4: a `program` is the composition root. It has Store<T> params,
/// `let` bindings for system instantiation, and invariants.
/// Programs have no commands/steps/queries. They serve as the top-level
/// coordination point and can be targeted by `theorem t for MyProgram`.
#[derive(Debug, Clone)]
pub struct ProgramDecl {
    pub name: String,
    /// Constructor parameters — `program P(x: Store<E>)`.
    pub params: Vec<StoreParam>,
    pub items: Vec<ProgramItem>,
    pub span: Span,
}

/// Items legal inside a `program` block: let bindings, invariants, and procs.
#[derive(Debug, Clone)]
pub enum ProgramItem {
    Let(LetBindingDecl),
    UseProc(ProcUseDecl),
    Invariant(InvariantDecl),
    Proc(ProcDecl),
    Error(ErrorNode),
}

#[derive(Debug, Clone)]
pub struct ProcUseDecl {
    pub proc_name: String,
    pub args: Vec<String>,
    pub alias: Option<String>,
    pub span: Span,
}

/// Proc declaration: a named DAG of command invocations with dependency edges.
#[derive(Debug, Clone)]
pub struct ProcDecl {
    pub name: String,
    pub params: Vec<Param>,
    pub requires: Option<Expr>,
    pub items: Vec<ProcItem>,
    pub span: Span,
}

/// Items inside a proc body.
#[derive(Debug, Clone)]
pub enum ProcItem {
    /// Node declaration: `charge = billing.charge(order)`
    Node {
        name: String,
        instance: String,
        command: String,
        args: Vec<Expr>,
        span: Span,
    },
    /// Dependency condition: `reserve needs charge.ok and pack.ok`
    NeedsEdge {
        target: String,
        condition: ProcDepCond,
        span: Span,
    },
    /// Static proc composition: `use child(order) as flow`
    UseProc(ProcUseDecl),
    Error(ErrorNode),
}

/// Restricted proc dependency condition syntax accepted after `needs`.
#[derive(Debug, Clone)]
pub enum ProcDepCond {
    Fact {
        node: String,
        qualifier: Option<String>,
    },
    Not(Box<ProcDepCond>),
    And(Box<ProcDepCond>, Box<ProcDepCond>),
    Or(Box<ProcDepCond>, Box<ProcDepCond>),
}

/// One declaration inside a `system` body. Cf. [`ProgramItem`] for
/// the more restricted set legal in `program` bodies.
#[derive(Debug, Clone)]
pub enum SystemItem {
    /// Flat state field.
    Field(FieldDecl),
    /// `dep Other` — declares a dependency on another system (used by
    /// program composition).
    Dep(DepDecl),
    /// Public command (`command name(...)`).
    Command(CommandDecl),
    /// Private internal action (`action name(...)`).
    Action(SystemActionDecl),
    /// Public query.
    Query(QueryDecl),
    /// System-internal predicate (). Not cross-system callable.
    Pred(PredDecl),
    /// System-owned process DAG (`proc name(...) { ... }`).
    Proc(ProcDecl),
    /// an `fsm FIELD { ROWS }` declaration on a
    /// direct system field. This remains a narrow field-lifecycle
    /// contract, not a workflow/process construct.
    Fsm(FsmDecl),
    /// `derived NAME = expr`.
    Derived(DerivedDecl),
    /// `invariant NAME { expr }`.
    Invariant(InvariantDecl),
    /// Parser error recovery placeholder.
    Error(ErrorNode),
}

/// `dep Other` — declares this system depends on another system.
/// Used by program composition.
#[derive(Debug, Clone)]
pub struct DepDecl {
    pub name: String,
    pub span: Span,
}

/// Public API declaration on a system. The cross-system callable surface.
/// Commands are what `saw` references and what procs/scenes invoke.
#[derive(Debug, Clone)]
pub struct CommandDecl {
    pub guards: Vec<Expr>,
    pub contracts: Vec<Contract>,
    pub name: String,
    pub params: Vec<Param>,
    /// Optional return/outcome type: `command charge(o: Order) -> ChargeOutcome`
    pub return_type: Option<TypeRef>,
    /// Optional executable clause body for system commands. Interface and
    /// extern commands remain declaration-only.
    pub body: Option<CommandBodyDecl>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct CommandBodyDecl {
    pub body_kind: OperationBodyKind,
    pub body_span: Span,
    pub items: Vec<EventItem>,
    /// Optional return expression: `return @ok(...)`
    pub return_expr: Option<Expr>,
    pub span: Span,
}

/// Private executable system behavior. System actions are part of the
/// system transition relation, but are not part of the public command/query
/// surface and are not cross-system callable.
#[derive(Debug, Clone)]
pub struct SystemActionDecl {
    pub body_kind: OperationBodyKind,
    pub body_span: Span,
    pub guards: Vec<Expr>,
    pub name: String,
    pub params: Vec<Param>,
    pub contracts: Vec<Contract>,
    pub items: Vec<EventItem>,
    /// Optional return expression: `return @ok(Receipt {... })`
    pub return_expr: Option<Expr>,
    pub span: Span,
}

/// Public read-only observation on a system. The public counterpart
/// to `pred` (which stays internal).
#[derive(Debug, Clone)]
pub struct QueryDecl {
    pub name: String,
    pub params: Vec<Param>,
    pub body: Expr,
    pub span: Span,
}

/// One statement inside a command/action body — the operational
/// surface.
#[derive(Debug, Clone)]
pub enum EventItem {
    /// `choose x: T where p { body }`.
    Choose(ChooseBlock),
    /// `for x: T { body }`.
    For(ForBlock),
    /// `create T { f: v, ... }`.
    Create(CreateBlock),
    /// `let name = Sys::cmd(args)`.
    LetCall(EventLetCall),
    /// Body-level `match` over a command result or local variable.
    Match(EventMatchBlock),
    /// Bare expression statement.
    Expr(Expr),
    /// Parser error recovery placeholder.
    Error(ErrorNode),
}

#[derive(Debug, Clone)]
pub struct EventLetCall {
    pub name: String,
    pub system: String,
    pub command: String,
    pub args: Vec<Expr>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct EventMatchBlock {
    pub scrutinee: EventMatchScrutinee,
    pub arms: Vec<EventMatchArm>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum EventMatchScrutinee {
    Var(String, Span),
    Call {
        system: String,
        command: String,
        args: Vec<Expr>,
        span: Span,
    },
}

impl EventMatchScrutinee {
    pub fn span(&self) -> Span {
        match self {
            Self::Var(_, span) => *span,
            Self::Call { span, .. } => *span,
        }
    }
}

#[derive(Debug, Clone)]
pub struct EventMatchArm {
    pub pattern: Pattern,
    pub guard: Option<Box<Expr>>,
    pub items: Vec<EventItem>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct ChooseBlock {
    pub var: String,
    pub ty: String,
    pub condition: Expr,
    pub body: Vec<EventItem>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct ForBlock {
    pub var: String,
    pub ty: String,
    pub body: Vec<EventItem>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct CreateBlock {
    pub ty: String,
    /// Optional store target: `create User in users {... }`.
    /// When present, indicates which store the entity is created in.
    pub store: Option<String>,
    pub fields: Vec<CreateField>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct CreateField {
    pub name: String,
    pub value: Expr,
    pub span: Span,
}

// ── Predicates and Properties ────────────────────────────────────────

/// `[pub] pred NAME(params) = body` — a boolean function used inside
/// contracts and verification blocks.
#[derive(Debug, Clone)]
pub struct PredDecl {
    pub name: String,
    pub visibility: Visibility,
    pub params: Vec<Param>,
    pub body: Expr,
    pub span: Span,
}

/// `[pub] prop NAME for Sys1, Sys2, ... = body` — a temporal
/// property scoped to one or more systems.
#[derive(Debug, Clone)]
pub struct PropDecl {
    pub name: String,
    pub visibility: Visibility,
    pub systems: Vec<String>,
    pub body: Expr,
    pub span: Span,
}

// ── Verification ─────────────────────────────────────────────────────

/// `assume {... }` block on a verify/theorem/lemma construct
/// ( REPLACED, unified `assume` contract). Carries
/// fairness annotations and the stutter opt-in/out flag.
///
/// only parses this; normalizes it into an `AssumptionSet`
/// and wires it into the verifier.
#[derive(Debug, Clone)]
pub struct AssumeBlock {
    pub items: Vec<AssumeItem>,
    pub span: Span,
}

/// Individual item inside an `assume { }` block.
#[derive(Debug, Clone)]
pub enum AssumeItem {
    /// `fair Sys::event` — weak fairness on the named event.
    Fair { path: EventPath, span: Span },
    /// `[strong] fair* Sys::event` — start fairness for the operation
    /// together with step fairness for each of its live invocations.
    FairStar {
        strong: bool,
        path: EventPath,
        span: Span,
    },
    /// `strong fair Sys::event` — strong fairness on the named event.
    StrongFair { path: EventPath, span: Span },
    /// `stutter` — explicit stutter marker for this verification site.
    /// Stutter is the default; this is accepted for clarity.
    Stutter { span: Span },
    /// `no stutter` — opt-out of stutter steps for this verification site.
    NoStutter { span: Span },
    /// `store name: Type[lo..hi]` — named store
    /// declaration inside assume/given blocks.
    Store(StoreDecl),
    /// `proc path[lo..hi]` — hidden proc-instance pool bound.
    Proc(ProcBoundDecl),
    /// `let name = SystemType { field: store,... }`
    /// — system instantiation via let binding in assume/given blocks.
    Let(LetBindingDecl),
    /// `activate {instances} in store` — named initial entity setup.
    Activate(ActivateDecl),
    /// Bare Boolean expression inside `assume { ... }`.
    /// Interpreted by verify blocks as an initial-state predicate.
    Constraint { expr: Expr, span: Span },
}

/// A reference to an event in an `assume { }` block. stores the
/// raw segments; resolves these to actual events.
#[derive(Debug, Clone)]
pub struct EventPath {
    /// Path segments, e.g. `["Commerce", "mark_paid"]` or `["mark_paid"]`.
    pub segments: Vec<String>,
    /// The separator written before each segment after the first, so
    /// `separators.len() + 1 == segments.len()`. `Sys::op` names the
    /// operation of a system type; `inst.op` the operation of a bound
    /// instance, which matters when the instance's name is also a type.
    pub separators: Vec<PathSeparator>,
    pub span: Span,
}

/// How two segments of an [`EventPath`] were joined.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PathSeparator {
    /// `::` — type-level scope.
    Qualified,
    /// `.` — instance member.
    Member,
}

impl EventPath {
    /// A path whose segments are all joined by `::`.
    #[must_use]
    pub fn qualified(segments: Vec<String>, span: Span) -> Self {
        let separators = vec![PathSeparator::Qualified; segments.len().saturating_sub(1)];
        Self {
            segments,
            separators,
            span,
        }
    }

    /// The path as written, with its separators.
    #[must_use]
    pub fn display(&self) -> String {
        let mut out = String::new();
        for (index, segment) in self.segments.iter().enumerate() {
            if index > 0 {
                out.push_str(match self.separators.get(index - 1) {
                    Some(PathSeparator::Member) => ".",
                    _ => "::",
                });
            }
            out.push_str(segment);
        }
        out
    }
}

/// verify blocks no longer use `for System[0..N]`.
/// Stores and let bindings live inside the assume block.
#[derive(Debug, Clone)]
pub struct VerifyDecl {
    pub name: String,
    /// Optional BMC depth override: `verify name [depth: N] {... }`
    pub depth: Option<usize>,
    /// `assume { store...; let...; fair X; stutter;... }` block.
    pub assume_block: Option<AssumeBlock>,
    pub asserts: Vec<Expr>,
    /// `assert returns Sys::op;` return claims: every admitted invocation of
    /// the operation eventually reaches its own successful completion.
    pub returns: Vec<ReturnClaim>,
    pub span: Span,
}

/// `assert returns Sys::op;` in a verify block. `returns` is contextual: it
/// is a return claim only when an operation path follows it.
#[derive(Debug, Clone)]
pub struct ReturnClaim {
    pub path: EventPath,
    pub span: Span,
}

// ── Theorem Blocks () ─────────────────────────────────────────

/// `theorem NAME for Sys [assume { ... }] { invariant ...; show ...; by file/lemmas }`
/// — an unbounded proof obligation.
#[derive(Debug, Clone)]
pub struct TheoremDecl {
    pub name: String,
    pub systems: Vec<String>,
    /// `assume { fair X;... }` block. See `VerifyDecl::assume_block`.
    pub assume_block: Option<AssumeBlock>,
    pub invariants: Vec<Expr>,
    pub shows: Vec<Expr>,
    pub by_file: Option<String>,
    /// lemma references introduced by a `by L1, L2,...`
    /// body item in block-form theorems. The compiler enforces subset
    /// containment between the theorem's effective `AssumptionSet` and
    /// each referenced lemma's effective `AssumptionSet` ().
    pub by_lemmas: Vec<ByLemmaRef>,
    pub span: Span,
}

/// a single lemma reference in a `by L1, L2,...`
/// body item. Carries a multi-segment path (`Mod::name` qualified or
/// bare `name`) parallel to `EventPath`, so resolution can route
/// through the canonical declaration registry rather than a hand-rolled
/// bare-name table. The span covers the entire path for diagnostics.
#[derive(Debug, Clone)]
pub struct ByLemmaRef {
    pub segments: Vec<String>,
    pub span: Span,
}

/// an `under { ITEMS }` block grouping theorems
/// and lemmas that share the same proof environment. The body items
/// reuse `AssumeItem` (Variant A: same shape as an `assume { }` block,
/// but at the top level without the `assume` keyword).
///
/// Theorems and lemmas inside the under block inherit its assumption
/// set as the *floor* of their environment (add-only inheritance).
/// Per-construct `assume { }` blocks may extend the floor but never
/// weaken it.
#[derive(Debug, Clone)]
pub struct UnderBlock {
    pub items: Vec<AssumeItem>,
    pub theorems: Vec<TheoremDecl>,
    pub lemmas: Vec<LemmaDecl>,
    pub span: Span,
}

/// `lemma NAME [assume { ... }] { body }` — a reusable proof step,
/// attached to theorems via `by NAME`.
#[derive(Debug, Clone)]
pub struct LemmaDecl {
    pub name: String,
    /// `assume { fair X;... }` block. See `VerifyDecl::assume_block`.
    pub assume_block: Option<AssumeBlock>,
    pub body: Vec<Expr>,
    pub span: Span,
}

// ── Axiom Declarations () ─────────────────────────────────────

/// `axiom NAME { body } [by "file"]` — a trusted hypothesis, optionally
/// backed by an external proof artifact.
#[derive(Debug, Clone)]
pub struct AxiomDecl {
    pub name: String,
    pub body: Expr,
    pub by_file: Option<String>,
    pub span: Span,
}

// ── Scene Blocks ─────────────────────────────────────────────────────

/// scene blocks no longer use `for System`.
/// Stores and let bindings live inside given blocks.
#[derive(Debug, Clone)]
pub struct SceneDecl {
    pub name: String,
    pub items: Vec<SceneItem>,
    pub span: Span,
}

/// scene items simplified. Old inline Given/WhenAction
/// removed; everything goes through block forms.
#[derive(Debug, Clone)]
pub enum SceneItem {
    WhenAssume { expr: Expr, span: Span },
    ThenAssert { expr: Expr, span: Span },
    GivenBlock { items: Vec<GivenItem>, span: Span },
    WhenBlock { items: Vec<WhenItem>, span: Span },
    ThenBlock { items: Vec<ThenItem>, span: Span },
    Error(ErrorNode),
}

/// extended given item supporting store, let,
/// activate, and entity bindings.
#[derive(Debug, Clone)]
pub enum GivenItem {
    /// `let x = one Entity [in store] [where cond]` — entity binding
    EntityBinding {
        name: String,
        entity_type: String,
        store_name: Option<String>,
        condition: Option<Expr>,
        span: Span,
    },
    /// `store name: Type[lo..hi]` — store declaration in given block
    Store(StoreDecl),
    /// `let name = System { field: store,... }` — system instantiation
    Let(LetBindingDecl),
    /// `activate {instances} in store` — entity pre-configuration
    Activate(ActivateDecl),
    /// `expr` — constraint expression (e.g., `o1.status = 0`)
    Constraint {
        expr: Expr,
        span: Span,
    },
    Error(ErrorNode),
}

/// scene when items use instance-qualified calls.
/// `billing.charge(o)` instead of `action a = Billing::charge(o){one}`.
#[derive(Debug, Clone)]
pub enum WhenItem {
    /// `instance.command(args)` — instance-qualified call
    InstanceCall {
        instance: String,
        command: String,
        args: Vec<InvocArg>,
        card: Option<String>,
        span: Span,
    },
    /// `let name = instance.command(args){card}` — bind a scene event family
    LetCall {
        name: String,
        instance: String,
        command: String,
        args: Vec<InvocArg>,
        card: Option<String>,
        span: Span,
    },
    Assume {
        expr: Expr,
        span: Span,
    },
    Error(ErrorNode),
}

#[derive(Debug, Clone)]
pub struct ActionInvoc {
    pub qualifier: Option<String>,
    pub name: String,
    pub args: Vec<InvocArg>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum InvocArg {
    Field {
        obj: String,
        field: String,
        span: Span,
    },
    Simple {
        name: String,
        span: Span,
    },
    Int {
        value: i64,
        span: Span,
    },
    Real {
        value: abide_core::real::Real,
        span: Span,
    },
    Float {
        value: String,
        span: Span,
    },
    Str {
        value: String,
        span: Span,
    },
    State {
        name: String,
        span: Span,
    },
    Expr {
        expr: Expr,
        span: Span,
    },
}

#[derive(Debug, Clone)]
pub enum CardValue {
    One,
    Lone,
    Some,
    No,
    Num(i64),
}

#[derive(Debug, Clone)]
pub struct ThenItem {
    pub expr: Expr,
    pub span: Span,
}

// ── Expressions ──────────────────────────────────────────────────────

/// An expression: kind plus its source span.
#[derive(Debug, Clone)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

/// Surface aggregator kind. Mirrors the IR-level
/// [`IRAggKind`](crate::ast).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AggKind {
    /// `sum x: T | body`.
    Sum,
    /// `product x: T | body`.
    Product,
    /// `min x: T | body`.
    Min,
    /// `max x: T | body`.
    Max,
    /// `count x: T | predicate`.
    Count,
}

/// Argument in a `saw E::f(arg,...)` expression.
/// `Wild` matches any value; `Expr(e)` matches the value of `e`.
#[derive(Debug, Clone)]
pub enum SawArg {
    Wild(Span),
    Expr(Expr),
}

/// Binder pattern accepted by finite collection comprehensions.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SetCompBinder {
    Name(String),
    Wildcard,
    Tuple(Vec<SetCompBinder>),
}

/// Surface expression vocabulary.
///
/// Variants are grouped by precedence level (Level 0 = loosest), which
/// mirrors the parser's recursive descent layering. Most variants are
/// directly the parsed form — desugaring happens in `abide-sema` and
/// `abide-ir`. The composition operators (`Pipe`, `Unord`, `Conc`,
/// `Xor`, `Seq`, `SameStep`) are illegal inside contracts; the
/// elaborator enforces that constraint.
#[derive(Debug, Clone)]
pub enum ExprKind {
    /// Explicit literal-width word construction or width change.
    WordConversion {
        operation: String,
        width: u16,
        value: Box<Expr>,
    },
    /// Parser error recovery placeholder.
    Error(ErrorNode),
    // Level 0: composition, pipe
    /// `a |> b` — pipeline operator.
    Pipe(Box<Expr>, Box<Expr>),
    /// `a || b` — concurrent (unordered) composition.
    Unord(Box<Expr>, Box<Expr>),
    /// `a | b` — choice composition.
    Conc(Box<Expr>, Box<Expr>),
    /// `a ^| b` — exclusive choice.
    Xor(Box<Expr>, Box<Expr>),
    /// `name: expr` — named pair (used inside composition forms).
    NamedPair(String, Box<Expr>),

    // Level 1: sequence
    /// `a -> b` — sequence composition. **Not implication**; use
    /// `Impl` for that.
    Seq(Box<Expr>, Box<Expr>),

    // Level 2: same-step
    /// `a & b` — same-step composition.
    SameStep(Box<Expr>, Box<Expr>),

    // Level 3: implies, temporal, quantifiers, let, lambda
    Impl(Box<Expr>, Box<Expr>),
    Always(Box<Expr>),
    Eventually(Box<Expr>),
    Until(Box<Expr>, Box<Expr>),
    /// `historically P` — P held at every past state
    /// (including the current one). Past-time dual of `always`.
    Historically(Box<Expr>),
    /// `once P` — P held at some past state (including the
    /// current one). Past-time dual of `eventually`.
    Once(Box<Expr>),
    /// `previously P` — P held in the immediately previous
    /// state. False at trace position 0. Past-time dual of `next`.
    Previously(Box<Expr>),
    /// `P since Q` — Q held at some past state and P held
    /// continuously from that point to now. Past-time dual of `until`.
    Since(Box<Expr>, Box<Expr>),
    /// `sum x: T | expr` or `sum x in coll | expr` —.
    /// Aggregate(kind, var, domain, in_expr, body)
    /// `in_expr` is Some when `in collection` restricts the domain.
    Aggregate(AggKind, String, TypeRef, Option<Box<Expr>>, Box<Expr>),
    /// `saw E::f(args)` — past-time event firing observation.
    /// True at step n iff E::f was fired with matching args at some step ≤ n.
    /// First field: scoped event path segments (e.g., `["Shop", "charge"]`).
    /// Second field: argument expressions (wildcard or value match).
    Saw(EventPath, Vec<SawArg>),
    AssertExpr(Box<Expr>),
    AssumeExpr(Box<Expr>),
    /// Quantifiers: `all x: T | body` or `all x: T in coll | body`
    /// or `all x in coll | body` (shorthand, Type inferred).
    /// The optional in_expr restricts the domain to a collection.
    All(String, TypeRef, Option<Box<Expr>>, Box<Expr>),
    Exists(String, TypeRef, Option<Box<Expr>>, Box<Expr>),
    SomeQ(String, TypeRef, Option<Box<Expr>>, Box<Expr>),
    NoQ(String, TypeRef, Option<Box<Expr>>, Box<Expr>),
    OneQ(String, TypeRef, Option<Box<Expr>>, Box<Expr>),
    LoneQ(String, TypeRef, Option<Box<Expr>>, Box<Expr>),
    Let(Vec<LetBind>, Box<Expr>),
    Lambda(Vec<TypedParam>, Box<Expr>),
    LambdaT(Vec<TypedParam>, TypeRef, Box<Expr>),
    Match(Box<Expr>, Vec<MatchArm>),
    Choose(String, TypeRef, Option<Box<Expr>>),

    // Level 4: assignment
    Assign(Box<Expr>, Box<Expr>),

    // Level 5–6: boolean
    Or(Box<Expr>, Box<Expr>),
    And(Box<Expr>, Box<Expr>),

    // Level 7: not
    Not(Box<Expr>),

    // Level 8: equality, membership
    Eq(Box<Expr>, Box<Expr>),
    NEq(Box<Expr>, Box<Expr>),
    In(Box<Expr>, Box<Expr>),

    // Level 9: comparison
    Lt(Box<Expr>, Box<Expr>),
    Gt(Box<Expr>, Box<Expr>),
    Le(Box<Expr>, Box<Expr>),
    Ge(Box<Expr>, Box<Expr>),

    // Level 10: additive
    Add(Box<Expr>, Box<Expr>),
    Sub(Box<Expr>, Box<Expr>),

    // Level 11: multiplicative
    Mul(Box<Expr>, Box<Expr>),
    Div(Box<Expr>, Box<Expr>),
    Mod(Box<Expr>, Box<Expr>),
    /// `a <> b` — set union, seq concat, map merge (type-directed)
    Diamond(Box<Expr>, Box<Expr>),
    /// `a !* b` — set disjointness
    Disjoint(Box<Expr>, Box<Expr>),

    // Level 12: unary
    Neg(Box<Expr>),
    Card(Box<Expr>),

    // Level 13: postfix
    Prime(Box<Expr>),
    Field(Box<Expr>, String),
    CallR(Box<Expr>, Vec<Expr>, Vec<Expr>),
    Call(Box<Expr>, Vec<Expr>),

    // Map/collection operations
    /// Map update: m[k:= v] — produces new map
    MapUpdate(Box<Expr>, Box<Expr>, Box<Expr>),
    /// Index access: m[k] — reads from map/seq
    Index(Box<Expr>, Box<Expr>),
    /// Zero-based sequence slice. One endpoint may be omitted.
    Slice(Box<Expr>, Option<Box<Expr>>, Option<Box<Expr>>),
    /// Set comprehension: `{ expr | var: Type in source where filter }`
    /// or `{ var in source where filter }`.
    SetComp {
        projection: Option<Box<Expr>>,
        binder: SetCompBinder,
        domain: Option<TypeRef>,
        source: Option<Box<Expr>>,
        filter: Box<Expr>,
    },
    /// Relation comprehension:
    /// `Rel((a, b) | a: A in as, b: B in bs where predicate)`.
    RelComp {
        projection: Box<Expr>,
        bindings: Vec<RelCompBinding>,
        filter: Box<Expr>,
    },

    // Imperative constructs (fn body)
    Block(Vec<Expr>),
    VarDecl {
        name: String,
        ty: Option<TypeRef>,
        init: Box<Expr>,
    },
    While {
        cond: Box<Expr>,
        contracts: Vec<Contract>,
        body: Box<Expr>,
    },
    IfElse {
        cond: Box<Expr>,
        then_body: Box<Expr>,
        else_body: Option<Box<Expr>>,
    },

    // Struct constructor: Name { field: expr,... }
    StructCtor(String, Vec<(String, Expr)>),

    // Level 14: atoms
    State1(String),
    /// @Name { field: expr,... } — constructor with fields
    State1Record(String, Vec<(String, Expr)>),
    State2(String, String),
    /// @`Enum::Name` { field: expr,... } — qualified constructor with fields
    State2Record(String, String, Vec<(String, Expr)>),
    State3(String, String, String),
    Qual2(String, String),
    Qual3(String, String, String),
    TupleLit(Vec<Expr>),
    Var(String),
    Int(i64),
    BigInt(abide_core::integer::LargeInt),
    Real(abide_core::real::Real),
    Float(String),
    Str(String),
    True,
    False,
    Sorry,
    Todo,
}

#[derive(Debug, Clone)]
pub struct RelCompBinding {
    pub var: String,
    pub domain: TypeRef,
    pub source: Option<Box<Expr>>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct LetBind {
    pub name: String,
    pub ty: Option<TypeRef>,
    pub value: Expr,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct MatchArm {
    pub pattern: Pattern,
    pub guard: Option<Box<Expr>>,
    pub body: Expr,
    pub span: Span,
}

/// Surface pattern used in `match` arms.
///
/// `Var(name)` is intentionally ambiguous at parse time: it may bind
/// `name` or match the constructor named `name`. The elaborator
/// disambiguates by checking whether `name` resolves to a constructor
/// in scope. `Ctor`'s trailing `bool` marks the `..` rest-pattern.
#[derive(Debug, Clone)]
pub enum Pattern {
    /// Variable or simple constructor name (disambiguated during elaboration)
    Var(String, Span),
    /// Record constructor: `Name { field: pat,... }` with optional `..`
    Ctor(String, Vec<FieldPat>, bool, Span),
    /// Wildcard: `_`
    Wild(Span),
    /// Or-pattern: `P1 | P2`
    Or(Box<Pattern>, Box<Pattern>, Span),
}

impl Pattern {
    pub fn span(&self) -> Span {
        match self {
            Pattern::Var(_, s)
            | Pattern::Wild(s)
            | Pattern::Ctor(_, _, _, s)
            | Pattern::Or(_, _, s) => *s,
        }
    }
}

#[derive(Debug, Clone)]
pub struct FieldPat {
    pub name: String,
    pub pattern: Pattern,
    pub span: Span,
}

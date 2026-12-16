//! Core IR types for Abide.
//!
//! Fully resolved, fully typed, desugared representation.
//! Consumed by: model checker, SMT solver, Agda emitter, simulator.

pub use abide_core::operation::OperationBodyKind;

use serde::{Deserialize, Serialize};

use crate::span::Span;

thread_local! {
    static TRANSPORT_ENCODING: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Include diagnostic locations and exact float bits in internal transport, retaining the
/// compact public IR export by default. Nested calls and unwinding restore it.
pub fn with_transport_encoding<R>(f: impl FnOnce() -> R) -> R {
    struct Restore(bool);
    impl Drop for Restore {
        fn drop(&mut self) {
            TRANSPORT_ENCODING.with(|flag| flag.set(self.0));
        }
    }
    let _restore = Restore(TRANSPORT_ENCODING.with(|flag| flag.replace(true)));
    f()
}

fn omit_source_location<T>(value: &Option<T>) -> bool {
    value.is_none() || !TRANSPORT_ENCODING.with(std::cell::Cell::get)
}

mod float_transport {
    use serde::{Deserialize, Deserializer, Serializer};

    pub fn serialize<S: Serializer>(value: &f64, serializer: S) -> Result<S::Ok, S::Error> {
        // JSON numbers cannot represent infinities or NaNs: serde_json would
        // silently emit null. The existing exact-bit representation also works
        // in public exports, while finite values retain their numeric shape.
        if !value.is_finite() || super::TRANSPORT_ENCODING.with(std::cell::Cell::get) {
            use serde::ser::SerializeMap;
            let mut map = serializer.serialize_map(Some(1))?;
            map.serialize_entry("binary64_bits", &value.to_bits().to_string())?;
            map.end()
        } else {
            serializer.serialize_f64(*value)
        }
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(deserializer: D) -> Result<f64, D::Error> {
        let value = serde_json::Value::deserialize(deserializer)?;
        if let Some(bits) = value
            .get("binary64_bits")
            .and_then(serde_json::Value::as_str)
        {
            return bits
                .parse::<u64>()
                .map(f64::from_bits)
                .map_err(serde::de::Error::custom);
        }
        value
            .as_f64()
            .ok_or_else(|| serde::de::Error::custom("expected binary64 bits or a float"))
    }
}

// ── Types ────────────────────────────────────────────────────────────

/// Lowered, fully-resolved Abide type.
///
/// IR types are erased of surface sugar (generics, path qualifiers).
/// `Refinement` is the only variant whose semantics involves an
/// expression — the contained predicate evaluates over a fresh `$`
/// binding of the base type.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(tag = "tag")]
pub enum IRType {
    Int,
    Bool,
    String,
    Identity,
    Real,
    Float,
    Enum {
        name: std::string::String,
        variants: Vec<IRVariant>,
    },
    Record {
        name: std::string::String,
        fields: Vec<IRRecordField>,
    },
    Fn {
        param: Box<IRType>,
        result: Box<IRType>,
    },
    Entity {
        name: std::string::String,
    },
    Set {
        element: Box<IRType>,
    },
    Seq {
        element: Box<IRType>,
    },
    Map {
        key: Box<IRType>,
        value: Box<IRType>,
    },
    Tuple {
        elements: Vec<IRType>,
    },
    Refinement {
        base: Box<IRType>,
        predicate: Box<IRExpr>,
    },
}

/// Field of a record/struct type.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct IRRecordField {
    /// Field name.
    pub name: std::string::String,
    /// Field type.
    #[serde(rename = "type")]
    pub ty: IRType,
}

/// A constructor variant of an enum type.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct IRVariant {
    pub name: std::string::String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub fields: Vec<IRVariantField>,
}

/// A field within a constructor variant.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct IRVariantField {
    pub name: std::string::String,
    #[serde(rename = "type")]
    pub ty: IRType,
}

impl IRVariant {
    /// Create a fieldless variant (simple enum constructor).
    pub fn simple(name: impl Into<std::string::String>) -> Self {
        Self {
            name: name.into(),
            fields: vec![],
        }
    }
}

/// Positional field used for a tuple component in lowered expressions.
pub fn tuple_field_index(field: &str) -> Option<usize> {
    field.strip_prefix('_')?.parse().ok()
}

impl IRType {
    /// For Enum types, return variant names as strings (convenience accessor).
    pub fn enum_variant_names(&self) -> Vec<&str> {
        match self {
            IRType::Enum { variants, .. } => variants.iter().map(|v| v.name.as_str()).collect(),
            _ => vec![],
        }
    }

    /// For Enum types, check if any variant has fields.
    pub fn has_variant_fields(&self) -> bool {
        match self {
            IRType::Enum { variants, .. } => variants.iter().any(|v| !v.fields.is_empty()),
            _ => false,
        }
    }
}

/// Canonical lowered binary operators.
///
/// `IRExpr::BinOp` stores the operator name as a string for wire/back-compat
/// with existing serialized IR and hand-written tests. Verifier code should
/// parse that string through this enum before dispatching, so typo-cased names
/// such as `OpNeq` cannot accidentally drift into partially-supported paths.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[allow(clippy::enum_variant_names)]
pub enum IRBinOp {
    OpAdd,
    OpSub,
    OpMul,
    OpDiv,
    OpMod,
    OpEq,
    OpNEq,
    OpLt,
    OpGt,
    OpLe,
    OpGe,
    OpAnd,
    OpOr,
    OpImplies,
    OpUnord,
    OpConc,
    OpSameStep,
    OpSeq,
    OpXor,
    OpDiamond,
    OpDisjoint,
    OpAssign,
    OpMapHas,
    OpMapMerge,
    OpSetUnion,
    OpSetIntersect,
    OpSetDiff,
    OpSetSubset,
    OpSetDisjoint,
    OpSetMember,
    OpSeqPrefix,
    OpSeqSuffix,
    OpSeqContains,
    OpSeqConcat,
    OpSeqCons,
    OpRelJoin,
    OpRelProduct,
    OpRelProject,
    OpRelTranspose,
    OpRelReach,
    OpRelationField,
    OpRelationJoin,
    OpRelationProduct,
    OpRelationProject,
    OpRelationTranspose,
    OpRelationReach,
}

impl IRBinOp {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::OpAdd => "OpAdd",
            Self::OpSub => "OpSub",
            Self::OpMul => "OpMul",
            Self::OpDiv => "OpDiv",
            Self::OpMod => "OpMod",
            Self::OpEq => "OpEq",
            Self::OpNEq => "OpNEq",
            Self::OpLt => "OpLt",
            Self::OpGt => "OpGt",
            Self::OpLe => "OpLe",
            Self::OpGe => "OpGe",
            Self::OpAnd => "OpAnd",
            Self::OpOr => "OpOr",
            Self::OpImplies => "OpImplies",
            Self::OpUnord => "OpUnord",
            Self::OpConc => "OpConc",
            Self::OpSameStep => "OpSameStep",
            Self::OpSeq => "OpSeq",
            Self::OpXor => "OpXor",
            Self::OpDiamond => "OpDiamond",
            Self::OpDisjoint => "OpDisjoint",
            Self::OpAssign => "OpAssign",
            Self::OpMapHas => "OpMapHas",
            Self::OpMapMerge => "OpMapMerge",
            Self::OpSetUnion => "OpSetUnion",
            Self::OpSetIntersect => "OpSetIntersect",
            Self::OpSetDiff => "OpSetDiff",
            Self::OpSetSubset => "OpSetSubset",
            Self::OpSetDisjoint => "OpSetDisjoint",
            Self::OpSetMember => "OpSetMember",
            Self::OpSeqPrefix => "OpSeqPrefix",
            Self::OpSeqSuffix => "OpSeqSuffix",
            Self::OpSeqContains => "OpSeqContains",
            Self::OpSeqConcat => "OpSeqConcat",
            Self::OpSeqCons => "OpSeqCons",
            Self::OpRelJoin => "OpRelJoin",
            Self::OpRelProduct => "OpRelProduct",
            Self::OpRelProject => "OpRelProject",
            Self::OpRelTranspose => "OpRelTranspose",
            Self::OpRelReach => "OpRelReach",
            Self::OpRelationField => "OpRelationField",
            Self::OpRelationJoin => "OpRelationJoin",
            Self::OpRelationProduct => "OpRelationProduct",
            Self::OpRelationProject => "OpRelationProject",
            Self::OpRelationTranspose => "OpRelationTranspose",
            Self::OpRelationReach => "OpRelationReach",
        }
    }
}

impl std::fmt::Display for IRBinOp {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.as_str())
    }
}

impl TryFrom<&str> for IRBinOp {
    type Error = String;

    fn try_from(value: &str) -> Result<Self, Self::Error> {
        match value {
            "OpAdd" => Ok(Self::OpAdd),
            "OpSub" => Ok(Self::OpSub),
            "OpMul" => Ok(Self::OpMul),
            "OpDiv" => Ok(Self::OpDiv),
            "OpMod" => Ok(Self::OpMod),
            "OpEq" => Ok(Self::OpEq),
            "OpNEq" => Ok(Self::OpNEq),
            "OpLt" => Ok(Self::OpLt),
            "OpGt" => Ok(Self::OpGt),
            "OpLe" => Ok(Self::OpLe),
            "OpGe" => Ok(Self::OpGe),
            "OpAnd" => Ok(Self::OpAnd),
            "OpOr" => Ok(Self::OpOr),
            "OpImplies" => Ok(Self::OpImplies),
            "OpUnord" => Ok(Self::OpUnord),
            "OpConc" => Ok(Self::OpConc),
            "OpSameStep" => Ok(Self::OpSameStep),
            "OpSeq" => Ok(Self::OpSeq),
            "OpXor" => Ok(Self::OpXor),
            "OpDiamond" => Ok(Self::OpDiamond),
            "OpDisjoint" => Ok(Self::OpDisjoint),
            "OpAssign" => Ok(Self::OpAssign),
            "OpMapHas" => Ok(Self::OpMapHas),
            "OpMapMerge" => Ok(Self::OpMapMerge),
            "OpSetUnion" => Ok(Self::OpSetUnion),
            "OpSetIntersect" => Ok(Self::OpSetIntersect),
            "OpSetDiff" => Ok(Self::OpSetDiff),
            "OpSetSubset" => Ok(Self::OpSetSubset),
            "OpSetDisjoint" => Ok(Self::OpSetDisjoint),
            "OpSetMember" => Ok(Self::OpSetMember),
            "OpSeqPrefix" => Ok(Self::OpSeqPrefix),
            "OpSeqSuffix" => Ok(Self::OpSeqSuffix),
            "OpSeqContains" => Ok(Self::OpSeqContains),
            "OpSeqConcat" => Ok(Self::OpSeqConcat),
            "OpSeqCons" => Ok(Self::OpSeqCons),
            "OpRelJoin" => Ok(Self::OpRelJoin),
            "OpRelProduct" => Ok(Self::OpRelProduct),
            "OpRelProject" => Ok(Self::OpRelProject),
            "OpRelTranspose" => Ok(Self::OpRelTranspose),
            "OpRelReach" => Ok(Self::OpRelReach),
            "OpRelationField" => Ok(Self::OpRelationField),
            "OpRelationJoin" => Ok(Self::OpRelationJoin),
            "OpRelationProduct" => Ok(Self::OpRelationProduct),
            "OpRelationProject" => Ok(Self::OpRelationProject),
            "OpRelationTranspose" => Ok(Self::OpRelationTranspose),
            "OpRelationReach" => Ok(Self::OpRelationReach),
            other => Err(format!("unknown IR binary operator `{other}`")),
        }
    }
}

/// Canonical lowered unary operators.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[allow(clippy::enum_variant_names)]
pub enum IRUnOp {
    OpNot,
    OpNeg,
    OpMapDomain,
    OpMapRange,
    OpSeqEmpty,
    OpSeqHead,
    OpSeqTail,
    OpSeqLength,
    OpSetEmpty,
    OpSetSize,
    OpRelTranspose,
    OpRelReach,
    OpRelationTranspose,
    OpRelationReach,
}

impl IRUnOp {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::OpNot => "OpNot",
            Self::OpNeg => "OpNeg",
            Self::OpMapDomain => "OpMapDomain",
            Self::OpMapRange => "OpMapRange",
            Self::OpSeqEmpty => "OpSeqEmpty",
            Self::OpSeqHead => "OpSeqHead",
            Self::OpSeqTail => "OpSeqTail",
            Self::OpSeqLength => "OpSeqLength",
            Self::OpSetEmpty => "OpSetEmpty",
            Self::OpSetSize => "OpSetSize",
            Self::OpRelTranspose => "OpRelTranspose",
            Self::OpRelReach => "OpRelReach",
            Self::OpRelationTranspose => "OpRelationTranspose",
            Self::OpRelationReach => "OpRelationReach",
        }
    }
}

impl std::fmt::Display for IRUnOp {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.as_str())
    }
}

impl TryFrom<&str> for IRUnOp {
    type Error = String;

    fn try_from(value: &str) -> Result<Self, Self::Error> {
        match value {
            "OpNot" => Ok(Self::OpNot),
            "OpNeg" => Ok(Self::OpNeg),
            "OpMapDomain" => Ok(Self::OpMapDomain),
            "OpMapRange" => Ok(Self::OpMapRange),
            "OpSeqEmpty" => Ok(Self::OpSeqEmpty),
            "OpSeqHead" => Ok(Self::OpSeqHead),
            "OpSeqTail" => Ok(Self::OpSeqTail),
            "OpSeqLength" => Ok(Self::OpSeqLength),
            "OpSetEmpty" => Ok(Self::OpSetEmpty),
            "OpSetSize" => Ok(Self::OpSetSize),
            "OpRelTranspose" => Ok(Self::OpRelTranspose),
            "OpRelReach" => Ok(Self::OpRelReach),
            "OpRelationTranspose" => Ok(Self::OpRelationTranspose),
            "OpRelationReach" => Ok(Self::OpRelationReach),
            other => Err(format!("unknown IR unary operator `{other}`")),
        }
    }
}

// ── Expressions ──────────────────────────────────────────────────────

/// Lowered Abide expression.
///
/// `IRExpr` is the post-elaboration expression form. Variable
/// references carry their resolved type; surface sugar like `|>`,
/// `where`, and qualified names has been desugared. Logical operators
/// flow through `BinOp { op: "and" | "or" | "implies", … }` rather
/// than dedicated variants.
///
/// `Span` is omitted from the public export (retained in worker transport) so the
/// verifier can map counterexamples back to source locations.
///
/// Note the deliberate split between [`Self::App`] (pure call) and the
/// operational nodes in [`IRAction`]: only the former is legal in
/// contracts and queries.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(tag = "tag")]
pub enum IRExpr {
    Lit {
        #[serde(rename = "type")]
        ty: IRType,
        value: LitVal,
        #[serde(default, skip_serializing_if = "omit_source_location")]
        span: Option<Span>,
    },
    Var {
        name: std::string::String,
        #[serde(rename = "type")]
        ty: IRType,
        #[serde(default, skip_serializing_if = "omit_source_location")]
        span: Option<Span>,
    },
    Ctor {
        #[serde(rename = "enum")]
        enum_name: std::string::String,
        ctor: std::string::String,
        /// Field arguments for record constructors (e.g., `@Some { value: 1 }`).
        /// Empty for fieldless constructors.
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        args: Vec<(std::string::String, IRExpr)>,
        #[serde(default, skip_serializing_if = "omit_source_location")]
        span: Option<Span>,
    },
    BinOp {
        op: std::string::String,
        left: Box<IRExpr>,
        right: Box<IRExpr>,
        #[serde(rename = "type")]
        ty: IRType,
        #[serde(default, skip_serializing_if = "omit_source_location")]
        span: Option<Span>,
    },
    UnOp {
        op: std::string::String,
        operand: Box<IRExpr>,
        #[serde(rename = "type")]
        ty: IRType,
        #[serde(default, skip_serializing_if = "omit_source_location")]
        span: Option<Span>,
    },
    /// Expression-level application.
    ///
    /// This is the generic IR node for pure call-like expression forms:
    ///
    /// - top-level `fn` / `pred` application
    /// - system-local predicate application after qualification
    /// - query evaluation
    ///
    /// It is intentionally **not** used for operational event/command
    /// occurrence. Those lower through dedicated operational nodes such as
    /// `IRAction::{Apply,CrossCall,...}` and `IRSceneEvent`.
    App {
        func: Box<IRExpr>,
        /// None is an explicit nullary application. A bare value uses Var.
        arg: Option<Box<IRExpr>>,
        #[serde(rename = "type")]
        ty: IRType,
        #[serde(default, skip_serializing_if = "omit_source_location")]
        span: Option<Span>,
    },
    Lam {
        param: std::string::String,
        #[serde(rename = "paramType")]
        param_type: IRType,
        body: Box<IRExpr>,
        #[serde(default, skip_serializing_if = "omit_source_location")]
        span: Option<Span>,
    },
    Let {
        bindings: Vec<LetBinding>,
        body: Box<IRExpr>,
        #[serde(default, skip_serializing_if = "omit_source_location")]
        span: Option<Span>,
    },
    Forall {
        var: std::string::String,
        domain: IRType,
        body: Box<IRExpr>,
        #[serde(default, skip_serializing_if = "omit_source_location")]
        span: Option<Span>,
    },
    Exists {
        var: std::string::String,
        domain: IRType,
        body: Box<IRExpr>,
        #[serde(default, skip_serializing_if = "omit_source_location")]
        span: Option<Span>,
    },
    /// `one x: T | P(x)` — exactly one x satisfies P.
    One {
        var: std::string::String,
        domain: IRType,
        body: Box<IRExpr>,
        #[serde(default, skip_serializing_if = "omit_source_location")]
        span: Option<Span>,
    },
    /// `lone x: T | P(x)` — at most one x satisfies P.
    Lone {
        var: std::string::String,
        domain: IRType,
        body: Box<IRExpr>,
        #[serde(default, skip_serializing_if = "omit_source_location")]
        span: Option<Span>,
    },
    Field {
        expr: Box<IRExpr>,
        field: std::string::String,
        #[serde(rename = "type")]
        ty: IRType,
        #[serde(default, skip_serializing_if = "omit_source_location")]
        span: Option<Span>,
    },
    Prime {
        expr: Box<IRExpr>,
        #[serde(default, skip_serializing_if = "omit_source_location")]
        span: Option<Span>,
    },
    Always {
        body: Box<IRExpr>,
        #[serde(default, skip_serializing_if = "omit_source_location")]
        span: Option<Span>,
    },
    Eventually {
        body: Box<IRExpr>,
        #[serde(default, skip_serializing_if = "omit_source_location")]
        span: Option<Span>,
    },
    /// `P until Q` — P holds at every step until Q becomes true.
    Until {
        left: Box<IRExpr>,
        right: Box<IRExpr>,
        #[serde(default, skip_serializing_if = "omit_source_location")]
        span: Option<Span>,
    },
    /// `historically P` — P held at every past
    /// step (including the current one). Past-time dual of `always`.
    Historically {
        body: Box<IRExpr>,
        #[serde(default, skip_serializing_if = "omit_source_location")]
        span: Option<Span>,
    },
    /// `once P` — P held at some past step
    /// (including the current one). Past-time dual of `eventually`.
    Once {
        body: Box<IRExpr>,
        #[serde(default, skip_serializing_if = "omit_source_location")]
        span: Option<Span>,
    },
    /// `previously P` — P held in the immediately
    /// previous step. False at trace position 0. Past-time dual of `next`.
    Previously {
        body: Box<IRExpr>,
        #[serde(default, skip_serializing_if = "omit_source_location")]
        span: Option<Span>,
    },
    /// `P since Q` — Q held at some past step and
    /// P held continuously from that point to now. Past-time dual of `until`.
    Since {
        left: Box<IRExpr>,
        right: Box<IRExpr>,
        #[serde(default, skip_serializing_if = "omit_source_location")]
        span: Option<Span>,
    },
    /// arithmetic aggregator over a domain.
    Aggregate {
        kind: IRAggKind,
        var: std::string::String,
        domain: IRType,
        body: Box<IRExpr>,
        in_filter: Option<Box<IRExpr>>,
        #[serde(default, skip_serializing_if = "omit_source_location")]
        span: Option<Span>,
    },
    /// `saw Sys::event(args)` — past-time event observation.
    /// True at step n iff the event fired with matching args at some step ≤ n.
    /// Each arg is Some(expr) for value match or None for wildcard.
    Saw {
        #[serde(default, skip_serializing_if = "Option::is_none")]
        instance: Option<String>,
        system_name: std::string::String,
        event_name: std::string::String,
        args: Vec<Option<Box<IRExpr>>>,
        #[serde(default, skip_serializing_if = "omit_source_location")]
        span: Option<Span>,
    },
    Match {
        scrutinee: Box<IRExpr>,
        arms: Vec<IRMatchArm>,
        #[serde(default, skip_serializing_if = "omit_source_location")]
        span: Option<Span>,
    },
    Choose {
        var: std::string::String,
        domain: IRType,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        predicate: Option<Box<IRExpr>>,
        #[serde(rename = "type")]
        ty: IRType,
        #[serde(default, skip_serializing_if = "omit_source_location")]
        span: Option<Span>,
    },
    MapUpdate {
        map: Box<IRExpr>,
        key: Box<IRExpr>,
        value: Box<IRExpr>,
        #[serde(rename = "type")]
        ty: IRType,
        #[serde(default, skip_serializing_if = "omit_source_location")]
        span: Option<Span>,
    },
    Index {
        map: Box<IRExpr>,
        key: Box<IRExpr>,
        #[serde(rename = "type")]
        ty: IRType,
        #[serde(default, skip_serializing_if = "omit_source_location")]
        span: Option<Span>,
    },
    SetLit {
        elements: Vec<IRExpr>,
        #[serde(rename = "type")]
        ty: IRType,
        #[serde(default, skip_serializing_if = "omit_source_location")]
        span: Option<Span>,
    },
    SeqLit {
        elements: Vec<IRExpr>,
        #[serde(rename = "type")]
        ty: IRType,
        #[serde(default, skip_serializing_if = "omit_source_location")]
        span: Option<Span>,
    },
    /// Product literal. Record elements follow declaration order; `ty` retains
    /// nominal record identity and field names, or positional tuple types.
    Tuple {
        elements: Vec<IRExpr>,
        #[serde(rename = "type")]
        ty: IRType,
        #[serde(default, skip_serializing_if = "omit_source_location")]
        span: Option<Span>,
    },
    MapLit {
        entries: Vec<(IRExpr, IRExpr)>,
        #[serde(rename = "type")]
        ty: IRType,
        #[serde(default, skip_serializing_if = "omit_source_location")]
        span: Option<Span>,
    },
    SetComp {
        var: std::string::String,
        domain: IRType,
        source: Option<Box<IRExpr>>,
        filter: Box<IRExpr>,
        projection: Option<Box<IRExpr>>,
        #[serde(rename = "type")]
        ty: IRType,
        #[serde(default, skip_serializing_if = "omit_source_location")]
        span: Option<Span>,
    },
    RelComp {
        projection: Box<IRExpr>,
        bindings: Vec<IRRelCompBinding>,
        filter: Box<IRExpr>,
        #[serde(rename = "type")]
        ty: IRType,
        #[serde(default, skip_serializing_if = "omit_source_location")]
        span: Option<Span>,
    },
    /// Cardinality: `#S` — count of elements in a set/collection.
    Card {
        expr: Box<IRExpr>,
        #[serde(default, skip_serializing_if = "omit_source_location")]
        span: Option<Span>,
    },
    Sorry {
        #[serde(default, skip_serializing_if = "omit_source_location")]
        span: Option<Span>,
    },
    Todo {
        #[serde(default, skip_serializing_if = "omit_source_location")]
        span: Option<Span>,
    },
    /// `assert expr` — verification condition: prove expr holds at this point.
    /// After the assert, expr can be assumed true for subsequent code.
    Assert {
        expr: Box<IRExpr>,
        #[serde(default, skip_serializing_if = "omit_source_location")]
        local_domain: Option<Box<abide_core::diagnostic::LocalDomain>>,
        #[serde(default, skip_serializing_if = "omit_source_location")]
        span: Option<Span>,
    },
    /// `assume expr` — add expr as an assumption without proof.
    /// The user takes responsibility for its truth. Emits a warning.
    Assume {
        expr: Box<IRExpr>,
        #[serde(default, skip_serializing_if = "omit_source_location")]
        span: Option<Span>,
    },
    // Imperative constructs
    Block {
        exprs: Vec<IRExpr>,
        #[serde(default, skip_serializing_if = "omit_source_location")]
        span: Option<Span>,
    },
    VarDecl {
        name: std::string::String,
        #[serde(rename = "type")]
        ty: IRType,
        init: Box<IRExpr>,
        rest: Box<IRExpr>,
        #[serde(default, skip_serializing_if = "omit_source_location")]
        span: Option<Span>,
    },
    While {
        cond: Box<IRExpr>,
        invariants: Vec<IRExpr>,
        #[serde(skip_serializing_if = "Option::is_none")]
        decreases: Option<IRDecreases>,
        body: Box<IRExpr>,
        #[serde(default, skip_serializing_if = "omit_source_location")]
        span: Option<Span>,
    },
    IfElse {
        cond: Box<IRExpr>,
        #[serde(rename = "then")]
        then_body: Box<IRExpr>,
        #[serde(rename = "else")]
        #[serde(skip_serializing_if = "Option::is_none")]
        else_body: Option<Box<IRExpr>>,
        #[serde(default, skip_serializing_if = "omit_source_location")]
        span: Option<Span>,
    },
}

#[cfg(test)]
mod operator_tests {
    use super::{IRBinOp, IRUnOp};

    #[test]
    fn public_float_literals_roundtrip_exact_special_values() {
        for value in [
            f64::INFINITY,
            f64::NEG_INFINITY,
            f64::NAN,
            f64::from_bits(0xfff8_0000_0000_0042),
            -0.0,
            0.0,
            0.5,
            f64::MIN_POSITIVE,
        ] {
            let encoded = serde_json::to_value(super::LitVal::Float { value }).unwrap();
            assert!(!encoded["value"].is_null(), "lost {value}: {encoded}");
            let super::LitVal::Float { value: decoded } =
                serde_json::from_value(encoded.clone()).unwrap()
            else {
                panic!("lost float type");
            };
            assert_eq!(decoded.to_bits(), value.to_bits(), "{encoded}");
            if value.is_finite() {
                assert!(encoded["value"].is_number(), "finite export compatibility");
            }
        }
    }

    #[test]
    fn canonical_binary_operator_names_roundtrip_through_display_and_parse() {
        let cases = [
            (IRBinOp::OpAdd, "OpAdd"),
            (IRBinOp::OpSub, "OpSub"),
            (IRBinOp::OpMul, "OpMul"),
            (IRBinOp::OpDiv, "OpDiv"),
            (IRBinOp::OpMod, "OpMod"),
            (IRBinOp::OpEq, "OpEq"),
            (IRBinOp::OpNEq, "OpNEq"),
            (IRBinOp::OpLt, "OpLt"),
            (IRBinOp::OpGt, "OpGt"),
            (IRBinOp::OpLe, "OpLe"),
            (IRBinOp::OpGe, "OpGe"),
            (IRBinOp::OpAnd, "OpAnd"),
            (IRBinOp::OpOr, "OpOr"),
            (IRBinOp::OpImplies, "OpImplies"),
            (IRBinOp::OpUnord, "OpUnord"),
            (IRBinOp::OpConc, "OpConc"),
            (IRBinOp::OpSameStep, "OpSameStep"),
            (IRBinOp::OpSeq, "OpSeq"),
            (IRBinOp::OpXor, "OpXor"),
            (IRBinOp::OpDiamond, "OpDiamond"),
            (IRBinOp::OpDisjoint, "OpDisjoint"),
            (IRBinOp::OpAssign, "OpAssign"),
            (IRBinOp::OpMapHas, "OpMapHas"),
            (IRBinOp::OpMapMerge, "OpMapMerge"),
            (IRBinOp::OpSetUnion, "OpSetUnion"),
            (IRBinOp::OpSetIntersect, "OpSetIntersect"),
            (IRBinOp::OpSetDiff, "OpSetDiff"),
            (IRBinOp::OpSetSubset, "OpSetSubset"),
            (IRBinOp::OpSetDisjoint, "OpSetDisjoint"),
            (IRBinOp::OpSetMember, "OpSetMember"),
            (IRBinOp::OpSeqPrefix, "OpSeqPrefix"),
            (IRBinOp::OpSeqSuffix, "OpSeqSuffix"),
            (IRBinOp::OpSeqContains, "OpSeqContains"),
            (IRBinOp::OpSeqConcat, "OpSeqConcat"),
            (IRBinOp::OpSeqCons, "OpSeqCons"),
            (IRBinOp::OpRelJoin, "OpRelJoin"),
            (IRBinOp::OpRelProduct, "OpRelProduct"),
            (IRBinOp::OpRelProject, "OpRelProject"),
            (IRBinOp::OpRelTranspose, "OpRelTranspose"),
            (IRBinOp::OpRelReach, "OpRelReach"),
            (IRBinOp::OpRelationField, "OpRelationField"),
            (IRBinOp::OpRelationJoin, "OpRelationJoin"),
            (IRBinOp::OpRelationProduct, "OpRelationProduct"),
            (IRBinOp::OpRelationProject, "OpRelationProject"),
            (IRBinOp::OpRelationTranspose, "OpRelationTranspose"),
            (IRBinOp::OpRelationReach, "OpRelationReach"),
        ];

        for (op, name) in cases {
            assert_eq!(op.as_str(), name);
            assert_eq!(op.to_string(), name);
            assert_eq!(IRBinOp::try_from(name), Ok(op));
        }
    }

    #[test]
    fn canonical_binary_operator_names_reject_typo_variants() {
        assert_eq!(IRBinOp::try_from("OpNEq"), Ok(IRBinOp::OpNEq));
        assert!(
            IRBinOp::try_from("OpNeq").is_err(),
            "canonical operator parsing must reject typo-cased spellings"
        );
    }

    #[test]
    fn canonical_unary_operator_names_roundtrip_through_display_and_parse() {
        let cases = [
            (IRUnOp::OpNot, "OpNot"),
            (IRUnOp::OpNeg, "OpNeg"),
            (IRUnOp::OpMapDomain, "OpMapDomain"),
            (IRUnOp::OpMapRange, "OpMapRange"),
            (IRUnOp::OpSeqEmpty, "OpSeqEmpty"),
            (IRUnOp::OpSeqHead, "OpSeqHead"),
            (IRUnOp::OpSeqTail, "OpSeqTail"),
            (IRUnOp::OpSeqLength, "OpSeqLength"),
            (IRUnOp::OpSetEmpty, "OpSetEmpty"),
            (IRUnOp::OpSetSize, "OpSetSize"),
            (IRUnOp::OpRelTranspose, "OpRelTranspose"),
            (IRUnOp::OpRelReach, "OpRelReach"),
            (IRUnOp::OpRelationTranspose, "OpRelationTranspose"),
            (IRUnOp::OpRelationReach, "OpRelationReach"),
        ];

        for (op, name) in cases {
            assert_eq!(op.as_str(), name);
            assert_eq!(op.to_string(), name);
            assert_eq!(IRUnOp::try_from(name), Ok(op));
        }
    }

    #[test]
    fn canonical_unary_operator_names_reject_typo_variants() {
        assert_eq!(IRUnOp::try_from("OpNot"), Ok(IRUnOp::OpNot));
        assert!(
            IRUnOp::try_from("OpNoot").is_err(),
            "canonical unary operator parsing must reject typo spellings"
        );
    }
}

/// Arithmetic aggregator kind in IR.
///
/// Mirrors the surface aggregators (`sum`, `product`, `min`, `max`,
/// `count`); `Count` differs in that its body is constrained to
/// produce a boolean predicate over the domain.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum IRAggKind {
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

/// One arm of an [`IRExpr::Match`] expression: an optional guard
/// `if cond` plus a body.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct IRMatchArm {
    pub pattern: IRPattern,
    pub guard: Option<IRExpr>,
    pub body: IRExpr,
}

/// Pattern in a `match` arm.
///
/// `POr` is reserved for surface `p | q` patterns; the elaborator
/// expands record patterns into a fixed `fields` order so the verifier
/// can encode them positionally.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(tag = "tag")]
pub enum IRPattern {
    /// Variable binding (`x`).
    PVar { name: std::string::String },
    /// Constructor pattern with optional record-field patterns.
    PCtor {
        name: std::string::String,
        fields: Vec<IRFieldPat>,
    },
    /// `_` wildcard.
    PWild,
    /// `left | right` — matches if either side matches.
    POr {
        left: Box<IRPattern>,
        right: Box<IRPattern>,
    },
}

/// One `field: pattern` entry inside an [`IRPattern::PCtor`].
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct IRFieldPat {
    pub name: std::string::String,
    pub pattern: IRPattern,
}

/// One binding inside an [`IRExpr::Let`].
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct LetBinding {
    pub name: std::string::String,
    #[serde(rename = "type")]
    pub ty: IRType,
    pub expr: IRExpr,
}

/// One binding inside an [`IRExpr::RelComp`] (relation
/// comprehension): `var ∈ domain` (or `var ∈ source` when present).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct IRRelCompBinding {
    pub var: std::string::String,
    pub domain: IRType,
    pub source: Option<Box<IRExpr>>,
}

/// Literal value carried by [`IRExpr::Lit`].
///
/// `Real` and `Float` are split because Abide treats them as separate
/// numeric types: `Real` is exact, `Float` is IEEE-754. They are
/// stored as a checked exact rational and binary64 respectively.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(tag = "tag")]
pub enum LitVal {
    /// Integer literal.
    Int { value: i64 },
    BigInt {
        value: abide_core::integer::LargeInt,
    },
    /// Real-number literal.
    Real { value: abide_core::real::Real },
    /// IEEE float literal.
    Float {
        #[serde(with = "float_transport")]
        value: f64,
    },
    /// Boolean literal.
    Bool { value: bool },
    /// String literal.
    Str { value: std::string::String },
}

// ── Entities ─────────────────────────────────────────────────────────

/// Lowered `entity` declaration.
///
/// Holds the entity's flat fields, its entity-local transitions
/// (`action`), and any contracts (`invariant`, `derived`, `fsm`)
/// declared inside the body. Per-entity invariants travel with the
/// entity into every system that pools it via `Store<E>`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct IREntity {
    pub name: std::string::String,
    pub fields: Vec<IRField>,
    pub transitions: Vec<IRTransition>,
    /// derived fields declared on this entity.
    /// Each is a zero-argument pure expression evaluated against the
    /// entity instance state. The verifier expands references to
    /// derived fields via the DefEnv mechanism (task #268).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub derived_fields: Vec<IRDerivedField>,
    /// invariants declared on this entity. Each
    /// invariant body is a Boolean expression that must hold in every
    /// reachable state for every instance of the entity. Per  /// entity invariants travel with the entity type into any system
    /// that pools it.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub invariants: Vec<IRInvariant>,
    /// fsm declarations on this entity. Each fsm
    /// names one enum-typed field plus a transition table; the
    /// verifier consults this metadata when encoding actions that
    /// mutate the named field, asserting `(old, new)` is in the
    /// table ( / 50.6).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub fsm_decls: Vec<IRFsm>,
}

/// a finite-state-machine declaration attached to
/// an entity field. `field` is the entity field this fsm constrains;
/// `enum_name` is the field's enum type; `transitions` is the
/// flattened transition table (one entry per `(from, to)` pair from
/// the source rows). Empty `transitions` denotes a fully-terminal fsm
/// (every state is terminal — pathological but legal).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct IRFsm {
    pub field: std::string::String,
    pub enum_name: std::string::String,
    pub transitions: Vec<IRFsmTransition>,
}

/// one `(from, to)` transition pair in an fsm
/// table. The original row form `@from -> @to1 | @to2` is flattened
/// into separate `IRFsmTransition` entries (one per target).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct IRFsmTransition {
    pub from: std::string::String,
    pub to: std::string::String,
}

/// a derived field on an entity or system.
/// `name` is the declaration name, `body` is the lowered expression,
/// and `ty` is the field's type (inferred from `body` at elab time).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct IRDerivedField {
    pub name: std::string::String,
    pub body: IRExpr,
    #[serde(rename = "type")]
    pub ty: IRType,
}

/// a named invariant on an entity or system.
/// `name` is mandatory. `body` is the lowered Boolean expression that must be
/// preserved by every event boundary in the verification scope.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct IRInvariant {
    pub name: std::string::String,
    pub body: IRExpr,
}

/// A state field on an entity or system.
///
/// The `default`/`initial_constraint` pair encodes the surface
/// initialization forms: a deterministic default (`= expr`), a
/// nondeterministic set membership (`in {a, b}`), or a refinement
/// constraint (`where expr` using `$` as the bound variable). The
/// verifier uses `initial_constraint` for IC3's initial-state encoding
/// when present.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct IRField {
    /// Read-only projection of the entity's intrinsic identity, not a reference field.
    #[serde(default)]
    pub is_identity: bool,
    pub name: std::string::String,
    #[serde(rename = "type")]
    pub ty: IRType,
    /// Deterministic default value (`= expr`). For `in {a, b,...}`, this is
    /// the first value (representative for IC3 initial state encoding).
    /// `None` when no deterministic default exists (e.g., `where` constraint only).
    pub default: Option<IRExpr>,
    /// Nondeterministic initial constraint from `in {...}` or `where expr`.
    /// When present, the create encoding asserts this constraint on the field
    /// value instead of (or in addition to) the deterministic default.
    /// Uses `$` as the bound variable for the field value.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub initial_constraint: Option<IRExpr>,
}

/// An entity-local transition (`action` on an `entity`).
///
/// `refs` names the entity instances the action operates on, `guard`
/// is the precondition, `updates` is the list of `field' = expr`
/// rewrites, and `postcondition` is an optional explicit `requires` /
/// `ensures` clause.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct IRTransition {
    /// Original process statements, preserved for generated continuations.
    /// Atomic transitions must leave this absent.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub process_body: Option<Vec<IRExpr>>,
    pub body_kind: abide_core::operation::OperationBodyKind,
    /// Caller obligations, never part of enabledness.
    pub preconditions: Vec<IRExpr>,
    /// Declared parameter-domain predicates (refinements), checked before
    /// `preconditions` at every call. Root admission treats them as the
    /// environment's input domain; nested calls must establish them.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub param_domains: Vec<IRExpr>,
    pub name: std::string::String,
    pub refs: Vec<IRTransRef>,
    pub params: Vec<IRTransParam>,
    pub guard: IRExpr,
    pub updates: Vec<IRUpdate>,
    pub postcondition: Option<IRExpr>,
}

/// One named entity reference in an entity-local transition.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct IRTransRef {
    pub name: std::string::String,
    pub entity: std::string::String,
}

/// One typed parameter of a transition, action, query, or proc.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct IRTransParam {
    pub name: std::string::String,
    #[serde(rename = "type")]
    pub ty: IRType,
}

/// One `field' = value` rewrite inside a transition's update set.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct IRUpdate {
    pub field: std::string::String,
    pub value: IRExpr,
}

// ── Queries ──────────────────────────────────────────────────────────

/// a public read-only observation on a system.
/// `query name(params) = body` declares a pure expression that can
/// be referenced by external tools and verification blocks.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct IRQuery {
    pub name: std::string::String,
    pub params: Vec<IRTransParam>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub requires: Vec<IRExpr>,
    pub body: IRExpr,
}

// ── Interfaces ──────────────────────────────────────────────────────

/// Lowered interface declaration metadata.
///
/// Interfaces are contract metadata over concrete systems and externs.
/// They are not executable verifier systems; downstream tools can use
/// them to discover capability surfaces and implementation boundaries.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct IRInterface {
    pub name: std::string::String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub commands: Vec<IRInterfaceCommand>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub queries: Vec<IRInterfaceQuery>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub implementors: Vec<IRInterfaceImplementor>,
}

/// Command signature declared by an interface.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct IRInterfaceCommand {
    pub body_kind: abide_core::operation::OperationBodyKind,
    pub guards: Vec<IRExpr>,
    pub preconditions: Vec<IRExpr>,
    pub name: std::string::String,
    pub params: Vec<IRTransParam>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub return_type: Option<IRType>,
}

/// Query signature declared by an interface.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct IRInterfaceQuery {
    pub name: std::string::String,
    pub params: Vec<IRTransParam>,
    pub return_type: IRType,
}

/// Kind of concrete declaration that implements an interface.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum IRInterfaceImplementorKind {
    System,
    Extern,
}

/// Concrete declaration that claims conformance to an interface.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IRInterfaceImplementor {
    pub name: std::string::String,
    pub kind: IRInterfaceImplementorKind,
}

/// R4: a let binding in a program system. Each let binding instantiates a
/// composed system with store bindings that wire the program's stores to
/// the composed system's store parameters.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct IRLetBinding {
    pub name: std::string::String,
    pub system_type: std::string::String,
    pub store_bindings: Vec<(std::string::String, std::string::String)>,
}

// ── Systems ──────────────────────────────────────────────────────────

/// Lowered `system` / `program` declaration.
///
/// `IRSystem` is the operational unit the verifier reasons about:
/// state fields, pooled entity stores, executable commands, internal
/// actions, contracts, and queries. Programs (top-level composition
/// units) carry `let_bindings` and `procs` for the composition
/// topology; non-program systems leave both empty.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct IRSystem {
    pub name: std::string::String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub store_params: Vec<IRStoreParam>,
    /// State fields retain their declared types and complete initializers.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub fields: Vec<IRField>,
    pub entities: Vec<std::string::String>,
    /// command declarations with return types.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub commands: Vec<IRCommand>,
    pub actions: Vec<IRSystemAction>,
    /// fsm declarations on direct system fields.
    /// These constrain allowed transitions for enum-typed flat state
    /// fields mutated by system actions.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub fsm_decls: Vec<IRFsm>,
    /// derived fields declared on this system.
    /// Each is a zero-argument pure expression evaluated against the
    /// system's flat state and pooled entities.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub derived_fields: Vec<IRDerivedField>,
    /// invariants declared on this system.
    /// Each invariant body is a Boolean expression that must hold in
    /// every reachable state. System invariants are scoped to the
    /// declaring system per — they do not travel.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub invariants: Vec<IRInvariant>,
    /// query declarations lowered from the system.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub queries: Vec<IRQuery>,
    /// /: system-local predicates. Same shape as
    /// top-level IRFunction preds but scoped to the declaring system.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub preds: Vec<IRFunction>,
    /// R4: let bindings from program declarations. Programs define their
    /// composition topology via let bindings that instantiate systems with
    /// store bindings. Non-program systems have this field empty.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub let_bindings: Vec<IRLetBinding>,
    /// proc declarations (only on programs).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub procs: Vec<IRProc>,
}

/// A `Store<E>` parameter on a system: the system pools entity type
/// `entity_type` under the local name `name`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct IRStoreParam {
    pub name: std::string::String,
    pub entity_type: std::string::String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub lo: Option<i64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub hi: Option<i64>,
}

/// proc declaration in IR — a named DAG of command invocations.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct IRProc {
    pub name: std::string::String,
    pub params: Vec<IRTransParam>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub requires: Option<IRExpr>,
    pub nodes: Vec<IRProcNode>,
    pub edges: Vec<IRProcEdge>,
}

/// proc node — a named command invocation via an instance handle.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct IRProcNode {
    pub name: std::string::String,
    pub instance: std::string::String,
    pub command: std::string::String,
    pub args: Vec<IRExpr>,
}

/// proc dependency edge.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct IRProcEdge {
    pub target: std::string::String,
    pub condition: IRProcDepCond,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(tag = "tag")]
pub enum IRProcDepCond {
    Fact {
        node: std::string::String,
        #[serde(skip_serializing_if = "Option::is_none")]
        qualifier: Option<std::string::String>,
    },
    Not {
        condition: Box<IRProcDepCond>,
    },
    And {
        left: Box<IRProcDepCond>,
        right: Box<IRProcDepCond>,
    },
    Or {
        left: Box<IRProcDepCond>,
        right: Box<IRProcDepCond>,
    },
}

/// command declaration metadata in IR.
/// Carries the command name, parameter types, and optional return type
/// so downstream proc outcome port resolution can validate
/// outcome ports and payload shapes.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct IRCommand {
    pub guards: Vec<IRExpr>,
    pub body_kind: abide_core::operation::OperationBodyKind,
    /// Caller obligations, never part of enabledness.
    pub preconditions: Vec<IRExpr>,
    pub name: std::string::String,
    pub params: Vec<IRTransParam>,
    /// Optional return/outcome type.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub return_type: Option<IRType>,
}

// Fairness is not a step-level property. It lives in `AssumptionSet`
// data attached to the verification site.

/// A system-level `command` or `action` body.
///
/// `body` is a sequence of operational [`IRAction`] steps executed
/// under the precondition `guard`. `return_expr` carries an outcome
/// variant used by `proc` composition; the verifier itself ignores
/// return values.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct IRSystemAction {
    pub body_kind: abide_core::operation::OperationBodyKind,
    /// Caller obligations, never part of enabledness.
    pub preconditions: Vec<IRExpr>,
    /// Declared parameter-domain predicates (refinements), checked before
    /// `preconditions` at every call. Root admission treats them as the
    /// environment's input domain; nested calls must establish them.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub param_domains: Vec<IRExpr>,
    pub name: std::string::String,
    pub params: Vec<IRTransParam>,
    pub guard: IRExpr,
    pub body: Vec<IRAction>,
    /// Two-state postcondition: bare fields read admission, primed fields read
    /// completion, `result` the returned value. Checked, never assumed.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub postcondition: Option<IRExpr>,
    /// Optional return expression, evaluated at atomic completion even when
    /// the caller discards its value. Also used by proc outcome port resolution.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub return_expr: Option<IRExpr>,
}

/// One operational step in a system action/command body.
///
/// `IRAction` is the imperative IR — it is *not* legal inside
/// contracts. The split between [`IRExpr::App`] and the call-shaped
/// variants here (`Apply`, `CrossCall`, `LetCrossCall`) preserves the
/// pure/effectful distinction across lowering.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(tag = "tag")]
pub enum IRAction {
    /// One simultaneous private-state update group. All RHS values read its
    /// entry snapshot; the entire group is framed and FSM-checked together.
    UpdateGroup { ops: Vec<IRAction> },
    /// `choose x: Entity where filter` — bind a nondeterministically
    /// chosen entity instance.
    Choose {
        var: std::string::String,
        entity: std::string::String,
        filter: Box<IRExpr>,
        ops: Vec<IRAction>,
    },
    /// `for x: Entity { ops }` — iterate ops over every member of the
    /// store.
    ForAll {
        var: std::string::String,
        entity: std::string::String,
        ops: Vec<IRAction>,
    },
    /// `create Entity [in store] { ... }` — activate an inactive pool member.
    Create {
        /// Local store parameter named by an explicit `in` clause.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        store: Option<std::string::String>,
        entity: std::string::String,
        fields: Vec<IRCreateField>,
    },
    /// `let name = Sys::cmd(args)` — invoke a cross-system command
    /// and bind its return value.
    LetCrossCall {
        name: std::string::String,
        system: std::string::String,
        command: std::string::String,
        args: Vec<IRExpr>,
    },
    /// `target.transition(refs, args)` — fire an entity-local
    /// transition.
    Apply {
        target: std::string::String,
        transition: std::string::String,
        refs: Vec<std::string::String>,
        args: Vec<IRExpr>,
    },
    /// `Sys::cmd(args)` — invoke a cross-system command without
    /// binding its result.
    CrossCall {
        system: std::string::String,
        command: std::string::String,
        args: Vec<IRExpr>,
    },
    /// `match scrutinee { arms }` — body-level match. Scrutinee is
    /// either a bound variable or an inline cross-call result.
    Match {
        scrutinee: IRActionMatchScrutinee,
        arms: Vec<IRActionMatchArm>,
    },
    /// Bare expression statement — evaluated for its effect; the
    /// value is discarded.
    ExprStmt { expr: IRExpr },
}

/// The receiver shared by one contiguous simultaneous atomic update group.
/// Calls, control flow and local computation end a group. Process bodies do
/// not use this grouping: each process statement has its own boundary.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IRAtomicUpdateReceiver<'a> {
    System,
    Entity(&'a str),
}

impl IRAction {
    /// Serialized groups cannot smuggle calls, local mutations, or mixed
    /// receivers into a simultaneous relational update.
    pub fn valid_update_group(ops: &[Self]) -> bool {
        ops.first()
            .and_then(Self::atomic_update_receiver)
            .is_some_and(|receiver| {
                ops.iter()
                    .all(|op| op.atomic_update_receiver() == Some(receiver))
            })
    }

    /// Classify a relational write without interpreting its right-hand side.
    /// The same classification is used by symbolic execution and exact replay.
    pub fn atomic_update_receiver(&self) -> Option<IRAtomicUpdateReceiver<'_>> {
        let Self::ExprStmt {
            expr: IRExpr::BinOp { op, left, .. },
        } = self
        else {
            return None;
        };
        if op != "OpEq" {
            return None;
        }
        let IRExpr::Prime { expr, .. } = left.as_ref() else {
            return None;
        };
        match expr.as_ref() {
            IRExpr::Var { .. } => Some(IRAtomicUpdateReceiver::System),
            IRExpr::Field { expr, .. } if expr.record_root().is_some() => {
                Some(IRAtomicUpdateReceiver::System)
            }
            IRExpr::Field { expr, .. } => match expr.as_ref() {
                IRExpr::Var { name, .. } => Some(IRAtomicUpdateReceiver::Entity(name)),
                _ => None,
            },
            _ => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(tag = "tag")]
pub enum IRActionMatchScrutinee {
    Var {
        name: std::string::String,
    },
    CrossCall {
        system: std::string::String,
        command: std::string::String,
        args: Vec<IRExpr>,
    },
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct IRActionMatchArm {
    pub pattern: IRPattern,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub guard: Option<IRExpr>,
    pub body: Vec<IRAction>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct IRCreateField {
    pub name: std::string::String,
    pub value: IRExpr,
}

// ── Verification ─────────────────────────────────────────────────────

/// Lowered `verify` block — a bounded-model-checking obligation.
///
/// `verify` is a finite, refutational check; the verifier reports
/// `CHECKED` / `COUNTEREXAMPLE` / `DEADLOCK` / `TIMEOUT` /
/// `UNPROVABLE`. The `assumption_set` field carries the post-resolve
/// stutter/fairness context that determines which backends are
/// dispatchable.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct IRVerify {
    pub name: std::string::String,
    /// optional BMC depth override from `verify name [depth: N]`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub depth: Option<usize>,
    pub systems: Vec<IRVerifySystem>,
    /// Per-store active-cardinality bounds: each store declaration carries its
    /// own entity type, lower active floor, and upper capacity.
    /// `compute_verify_scope` sizes entities from these instead of collapsing
    /// all stores into a single max(hi) per system.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub stores: Vec<IRStoreDecl>,
    /// Normalized assumption set populated during elaboration.
    /// Verifier backends read fairness and stutter semantics from this field.
    pub assumption_set: IRAssumptionSet,
    /// Activate declarations from `assume { ... }`. These bind named
    /// entities to concrete store slots and make them active at step 0.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub activations: Vec<IRActivation>,
    /// Initial-state predicates from bare expressions in `assume { ... }`.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub initial_constraints: Vec<IRExpr>,
    pub asserts: Vec<IRExpr>,
    /// Operations of `assert returns X;` claims: every admitted invocation
    /// of each eventually reaches its own successful completion. A block
    /// with a return claim has no other assertions.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub returns: Vec<IRCommandRef>,
    /// Source span of the verify block (not serialized — diagnostic use only).
    #[serde(default, skip_serializing_if = "omit_source_location")]
    pub span: Option<Span>,
    /// Source file path (omitted from public export; retained in worker transport).
    #[serde(default, skip_serializing_if = "omit_source_location")]
    pub file: Option<std::string::String>,
}

/// Per-store bounds declaration.
///
/// `lo` is the required active floor for the store at each checked state;
/// `hi` is the materialized capacity. Each store has its own entity type and
/// range, enabling independent active-cardinality constraints across stores
/// that bind different entity types.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct IRStoreDecl {
    pub name: std::string::String,
    pub entity_type: std::string::String,
    pub lo: i64,
    pub hi: i64,
}

/// One entry in `IRVerify::systems`: the system under check and its
/// scope bounds. The bounds inform how many entity instances the
/// verifier will materialize for that system.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct IRVerifySystem {
    /// Source receiver of a bound system instance. Older IR may omit it.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub instance: Option<std::string::String>,
    pub name: std::string::String,
    pub lo: i64,
    pub hi: i64,
}

// ── AssumptionSet (, populated in ) ────────────────
//
// `IRAssumptionSet` is the normalized fairness/stutter context attached to
// every verify/theorem/lemma site. It is populated by the elab resolve
// pass from the parsed `ast::AssumeBlock` (see `EVerify::assumption_set`)
// and lowered into IR here so the verifier can read it.
//
// Construct defaults are applied during elab collection:
// * verify → stutter = true
// * theorem → stutter = true
// * lemma → stutter = true
//
// Assumption-set normalization:
// * sets are deduplicated and sorted alphabetically by (system, event)
// * if an event is in `strong_fair`, it is removed from `weak_fair`
//
// the verifier reads fairness from
// `IRVerify::assumption_set` at three sites — `fairness_constraints`
// in `verify/harness.rs`, `check_verify_block_tiered` and
// `try_liveness_reduction` in `verify/mod.rs`. Per-tuple lasso
// encoding is wired through `assumption_set.per_tuple`.

/// Qualified reference to a system command — the unit of fairness in
/// assumption sets.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IRCommandRef {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub instance: Option<String>,
    pub system: std::string::String,
    pub command: std::string::String,
}

/// The step component of `[strong] fair* Sys::op` on an interleavable
/// operation; its start component is in `weak_fair`/`strong_fair`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IRProcessFairness {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub instance: Option<String>,
    pub system: std::string::String,
    pub command: std::string::String,
    pub target: abide_core::operation::FairTarget,
    pub strong: bool,
}

/// Source of the stutter setting in an assumption set.
///
/// Distinguishing `Default` from an explicit choice matters for
/// downstream diagnostics: an explicit `no stutter` enables
/// deadlock-sensitive checking, while the default does not. See
/// CLAUDE.md "locked invariants" for the K1 step model.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum IRStutterProvenance {
    /// User did not mention stutter; default is on.
    Default,
    /// User wrote `assume { stutter }`.
    ExplicitStutter,
    /// User wrote `assume { no stutter }`.
    ExplicitNoStutter,
}

/// Normalized fairness/stutter context attached to a verify, theorem,
/// or lemma site.
///
/// Construct only via [`Self::from_elab`] or the
/// `default_for_verify`/`default_for_theorem_or_lemma` constructors —
/// CLAUDE.md locks the stutter defaults to "on" uniformly across all
/// three site kinds.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IRAssumptionSet {
    /// `true` when stutter edges are added to the encoding.
    pub stutter: bool,
    /// Source of the stutter setting (default vs explicit).
    pub stutter_provenance: IRStutterProvenance,
    /// Events under weak fairness (sorted, deduplicated).
    pub weak_fair: Vec<IRCommandRef>,
    /// Events under strong fairness (sorted, deduplicated). Disjoint
    /// from `weak_fair` after normalization.
    pub strong_fair: Vec<IRCommandRef>,
    /// Subset of `weak_fair ∪ strong_fair` whose events are
    /// parameterized. Parameterized fair events default to per-tuple
    /// fairness; this flag selects the lasso-BMC encoding
    /// (per-event vs per-(event, args)-tuple).
    pub per_tuple: Vec<IRCommandRef>,
    /// Step components of `fair*` assumptions on interleavable operations
    /// (their start components are in `weak_fair`/`strong_fair`).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub process_fair: Vec<IRProcessFairness>,
}

impl IRAssumptionSet {
    /// Lower an elab `AssumptionSet` to the IR mirror. The elab side
    /// stores fair sets as `BTreeSet<EventRef>` (sorted, deduplicated);
    /// the IR mirrors these as `Vec<IRCommandRef>` so the type is
    /// trivially serializable while preserving canonical order.
    pub fn from_elab(set: &crate::elab::types::AssumptionSet) -> Self {
        let to_ref = |e: &crate::elab::types::EventRef| IRCommandRef {
            instance: e.instance.clone(),
            system: e.system.clone(),
            command: e.command.clone(),
        };
        let stutter_provenance = match set.stutter_provenance {
            crate::elab::types::StutterProvenance::Default => IRStutterProvenance::Default,
            crate::elab::types::StutterProvenance::ExplicitStutter => {
                IRStutterProvenance::ExplicitStutter
            }
            crate::elab::types::StutterProvenance::ExplicitNoStutter => {
                IRStutterProvenance::ExplicitNoStutter
            }
        };
        Self {
            stutter: set.stutter,
            stutter_provenance,
            weak_fair: set.weak_fair.iter().map(to_ref).collect(),
            strong_fair: set.strong_fair.iter().map(to_ref).collect(),
            per_tuple: set.per_tuple.iter().map(to_ref).collect(),
            process_fair: set
                .process_fair
                .iter()
                .map(|fair| IRProcessFairness {
                    instance: fair.event.instance.clone(),
                    system: fair.event.system.clone(),
                    command: fair.event.command.clone(),
                    target: fair.target,
                    strong: fair.strong,
                })
                .collect(),
        }
    }

    /// Construct the IR-level assumption set default for a `verify`
    /// site: stutter on, no fairness. Mirrors
    /// `elab::types::AssumptionSet::default_for_verify`.
    #[must_use]
    pub fn default_for_verify() -> Self {
        Self {
            stutter: true,
            stutter_provenance: IRStutterProvenance::Default,
            weak_fair: Vec::new(),
            strong_fair: Vec::new(),
            per_tuple: Vec::new(),
            process_fair: Vec::new(),
        }
    }

    /// Construct the IR-level assumption set default for a theorem or
    /// lemma site: stutter on, no fairness. Mirrors
    /// `elab::types::AssumptionSet::default_for_theorem_or_lemma`.
    #[must_use]
    pub fn default_for_theorem_or_lemma() -> Self {
        Self {
            stutter: true,
            stutter_provenance: IRStutterProvenance::Default,
            weak_fair: Vec::new(),
            strong_fair: Vec::new(),
            per_tuple: Vec::new(),
            process_fair: Vec::new(),
        }
    }

    /// Whether this assumption set carries any fairness items.
    /// Used by the verifier to short-circuit dispatch.
    #[must_use]
    pub fn has_fair_events(&self) -> bool {
        !self.weak_fair.is_empty() || !self.strong_fair.is_empty() || !self.process_fair.is_empty()
    }
}

/// Lowered `theorem` block — an unbounded deductive obligation.
///
/// Theorems prove `shows` clauses assuming `invariants`, scoped to the
/// listed `systems`. They report `PROVED` / `COUNTEREXAMPLE` /
/// `TIMEOUT` / `UNPROVABLE`. The optional `by_file` attaches an
/// external proof artifact; `by_lemmas` injects previously-proved
/// lemma conclusions as hypotheses.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct IRTheorem {
    pub name: std::string::String,
    pub systems: Vec<std::string::String>,
    /// Explicit store populations, shared across the selected systems.
    /// Omission requests the inferred theorem scope.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub stores: Vec<IRStoreDecl>,
    /// Normalized assumption set. See `IRVerify::assumption_set`.
    pub assumption_set: IRAssumptionSet,
    pub invariants: Vec<IRExpr>,
    pub shows: Vec<IRExpr>,
    /// External proof artifact reference from `by "file"`, when present.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub by_file: Option<std::string::String>,
    /// Lemma names referenced via `by L1, L2,...`.
    /// Conclusions are injected as assumptions during proof.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub by_lemmas: Vec<std::string::String>,
    /// Source span of the theorem block (not serialized — diagnostic use only).
    #[serde(default, skip_serializing_if = "omit_source_location")]
    pub span: Option<Span>,
    /// Source file path (omitted from public export; retained in worker transport).
    #[serde(default, skip_serializing_if = "omit_source_location")]
    pub file: Option<std::string::String>,
}

/// Lowered `axiom` declaration — a trusted hypothesis.
///
/// Axioms are accepted without proof. When backed by `by "file"`, the
/// artifact is checked by an external prover (Agda / Lean / Rocq); the
/// abide verifier trusts the result either way.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct IRAxiom {
    pub name: std::string::String,
    pub body: IRExpr,
    /// External proof artifact reference from `by "file"`, when present.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub by_file: Option<std::string::String>,
    /// Source span of the axiom declaration (not serialized — diagnostic use only).
    #[serde(default, skip_serializing_if = "omit_source_location")]
    pub span: Option<Span>,
    /// Source file path (omitted from public export; retained in worker transport).
    #[serde(default, skip_serializing_if = "omit_source_location")]
    pub file: Option<std::string::String>,
}

/// Lowered `lemma` declaration — a reusable proof step.
///
/// Lemmas are proved in isolation and then attached to theorems via
/// `by lemma_name`, where their conclusions are injected as
/// hypotheses. Like theorems they default to stutter-on.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct IRLemma {
    pub name: std::string::String,
    /// Normalized assumption set. See `IRVerify::assumption_set`.
    pub assumption_set: IRAssumptionSet,
    pub body: Vec<IRExpr>,
    /// Source span of the lemma block (not serialized — diagnostic use only).
    #[serde(default, skip_serializing_if = "omit_source_location")]
    pub span: Option<Span>,
    /// Source file path (omitted from public export; retained in worker transport).
    #[serde(default, skip_serializing_if = "omit_source_location")]
    pub file: Option<std::string::String>,
}

/// Lowered `scene` declaration — an existential-witness block.
///
/// Unlike `verify` (refute a universal), a scene asks the verifier to
/// *construct* a witness: a state and trace satisfying the `givens`,
/// firing the `events` under `ordering`, and matching the `assertions`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct IRScene {
    /// Wiring for query receivers, including instances with no event in when.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub query_bindings: Vec<IRLetBinding>,
    /// Explicit scene instance aliases mapped to canonical system names.
    #[serde(default, skip_serializing_if = "std::collections::BTreeMap::is_empty")]
    pub system_aliases: std::collections::BTreeMap<std::string::String, std::string::String>,
    pub name: std::string::String,
    pub systems: Vec<std::string::String>,
    /// Per-store bounds from scene given blocks. Mirrors `IRVerify::stores`.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub stores: Vec<IRStoreDecl>,
    pub givens: Vec<IRSceneGiven>,
    pub events: Vec<IRSceneEvent>,
    pub ordering: Vec<IRExpr>,
    pub assertions: Vec<IRExpr>,
    /// Constraint expressions from given blocks, asserted at step 0 as
    /// initial-state assumptions.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub given_constraints: Vec<IRExpr>,
    /// Activate declarations: pre-activate named entity instances at step 0.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub activations: Vec<IRActivation>,
    /// Source span of the scene block (not serialized — diagnostic use only).
    #[serde(default, skip_serializing_if = "omit_source_location")]
    pub span: Option<Span>,
    /// Source file path (omitted from public export; retained in worker transport).
    #[serde(default, skip_serializing_if = "omit_source_location")]
    pub file: Option<std::string::String>,
}

/// Activation declaration in the IR. Maps named instances to a store.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct IRActivation {
    pub instances: Vec<std::string::String>,
    pub store_name: std::string::String,
}

/// One `given x: Entity [in store] [where p]` binding in a scene.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct IRSceneGiven {
    pub var: std::string::String,
    pub entity: std::string::String,
    /// optional store name from `in store_name`.
    /// When present, the entity slot should be allocated within the
    /// named store's slot range instead of the global pool.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub store_name: Option<std::string::String>,
    pub constraint: IRExpr,
}

/// One `when` event firing inside a scene: a system command, its
/// arguments, and an expected cardinality.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct IRSceneEvent {
    /// Source receiver of a bound system instance. Older IR may omit it.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub instance: Option<std::string::String>,
    /// Store parameter to scene store wiring of this event's system instance.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub store_bindings: Vec<(std::string::String, std::string::String)>,
    pub var: std::string::String,
    pub system: std::string::String,
    pub event: std::string::String,
    pub args: Vec<IRExpr>,
    pub cardinality: Cardinality,
}

/// Cardinality constraint on a scene event — either a named multiplicity
/// (`one`, `lone`, `some`, `no`) or an exact integer count.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum Cardinality {
    /// `one`, `lone`, `some`, `no`.
    Named(std::string::String),
    /// `exactly N`.
    Exact { exactly: i64 },
}

// ── Constants and Functions ──────────────────────────────────────────

/// A top-level `const NAME: T = expr` declaration.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct IRConst {
    pub name: std::string::String,
    #[serde(rename = "type")]
    pub ty: IRType,
    pub value: IRExpr,
}

/// Lowered definition of a `fn`, `pred`, `prop` or computed constant.
///
/// These surface forms share one IR shape; the distinguishing
/// piece is `prop_target`: present for `prop` (the system it tracks),
/// `None` for `fn` and `pred`. Imperative functions may carry
/// `requires` / `ensures` / `decreases` clauses.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct IRFunction {
    /// A declared zero-parameter fn still requires an application. Other
    /// parameterless definitions (e.g. propositions) expand as values.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub is_nullary_fn: bool,
    /// Compiler-generated atomic body, verified before actual-body execution.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub is_atomic_computation: bool,
    pub name: std::string::String,
    #[serde(rename = "type")]
    pub ty: IRType,
    pub body: IRExpr,
    /// For props: the target system name (from `prop X for System =...`).
    /// None for preds and fns.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub prop_target: Option<std::string::String>,
    /// Requires clauses.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub requires: Vec<IRExpr>,
    /// Ensures clauses.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub ensures: Vec<IRExpr>,
    /// Decreases clause.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub decreases: Option<IRDecreases>,
    /// Source span (omitted from public export; retained in worker transport).
    #[serde(default, skip_serializing_if = "omit_source_location")]
    pub span: Option<Span>,
    /// Source file path (omitted from public export; retained in worker transport).
    #[serde(default, skip_serializing_if = "omit_source_location")]
    pub file: Option<std::string::String>,
}

/// Decreases clause: termination measure for recursive functions.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct IRDecreases {
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub measures: Vec<IRExpr>,
    pub star: bool,
}

// ── Top-level program ────────────────────────────────────────────────

/// Root of the lowered IR: every top-level declaration in the
/// elaborated program, grouped by kind.
///
/// The field grouping is deliberately flat so external tools (Invaria,
/// JSON consumers) can iterate one section at a time without walking a
/// nested AST. Order within each `Vec` mirrors source order.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct IRProgram {
    /// Type aliases and named records / enums.
    pub types: Vec<IRTypeEntry>,
    /// `const` declarations.
    pub constants: Vec<IRConst>,
    /// `fn`, `pred`, and `prop` declarations.
    pub functions: Vec<IRFunction>,
    /// `entity` declarations.
    pub entities: Vec<IREntity>,
    /// Interface declarations and their concrete implementors.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub interfaces: Vec<IRInterface>,
    /// `system` and `program` declarations.
    pub systems: Vec<IRSystem>,
    /// `verify` blocks.
    pub verifies: Vec<IRVerify>,
    /// `theorem` blocks.
    pub theorems: Vec<IRTheorem>,
    /// `axiom` declarations.
    pub axioms: Vec<IRAxiom>,
    /// `lemma` declarations.
    pub lemmas: Vec<IRLemma>,
    /// `scene` blocks.
    pub scenes: Vec<IRScene>,
}

/// One `type` declaration entry — a name paired with its lowered
/// [`IRType`].
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct IRTypeEntry {
    pub name: std::string::String,
    #[serde(rename = "type")]
    pub ty: IRType,
}

impl IRExpr {
    /// A primed observation needs a pair of adjacent states.
    pub fn contains_prime(&self) -> bool {
        let mut found = matches!(self, Self::Prime { .. });
        self.for_each_child(&mut |child| found = found || child.contains_prime());
        found
    }

    /// Only a direct, empty application names a nullary call.
    pub fn nullary_callee(&self) -> Option<&str> {
        let Self::App {
            func, arg: None, ..
        } = self
        else {
            return None;
        };
        let Self::Var { name, .. } = func.as_ref() else {
            return None;
        };
        Some(name)
    }

    /// Peel a curried application in source order, retaining zero actuals
    /// for an explicit empty call. Only App is a call, even at arity zero.
    pub fn application_parts(&self) -> (&Self, Vec<&Self>) {
        let mut head = self;
        let mut args = Vec::new();
        while let Self::App { func, arg, .. } = head {
            // In f()(x) the head of the second call is itself a call.
            if arg.is_none() && !args.is_empty() {
                break;
            }
            args.extend(arg.as_deref());
            head = func;
        }
        args.reverse();
        (head, args)
    }

    /// Root of a path through a record value. Entity references take a
    /// separate route, even when their fields have the same names.
    pub fn record_root(&self) -> Option<&str> {
        match self {
            Self::Var {
                name,
                ty: IRType::Record { .. },
                ..
            } => Some(name),
            Self::Field { expr, .. } => expr.record_root(),
            _ => None,
        }
    }

    /// Visit every direct subexpression.
    pub fn for_each_child<'a>(&'a self, visit: &mut dyn FnMut(&'a IRExpr)) {
        match self {
            IRExpr::Lit { .. }
            | IRExpr::Var { .. }
            | IRExpr::Sorry { .. }
            | IRExpr::Todo { .. } => {}
            IRExpr::Ctor { args, .. } => args.iter().for_each(|(_, arg)| visit(arg)),
            IRExpr::BinOp { left, right, .. }
            | IRExpr::Until { left, right, .. }
            | IRExpr::Since { left, right, .. } => {
                visit(left);
                visit(right);
            }
            IRExpr::UnOp { operand: e, .. }
            | IRExpr::Lam { body: e, .. }
            | IRExpr::Forall { body: e, .. }
            | IRExpr::Exists { body: e, .. }
            | IRExpr::One { body: e, .. }
            | IRExpr::Lone { body: e, .. }
            | IRExpr::Field { expr: e, .. }
            | IRExpr::Prime { expr: e, .. }
            | IRExpr::Always { body: e, .. }
            | IRExpr::Eventually { body: e, .. }
            | IRExpr::Historically { body: e, .. }
            | IRExpr::Once { body: e, .. }
            | IRExpr::Previously { body: e, .. }
            | IRExpr::Card { expr: e, .. }
            | IRExpr::Assert { expr: e, .. }
            | IRExpr::Assume { expr: e, .. } => visit(e),
            IRExpr::App { func, arg, .. } => {
                visit(func);
                if let Some(arg) = arg {
                    visit(arg);
                }
            }
            IRExpr::Let { bindings, body, .. } => {
                bindings.iter().for_each(|binding| visit(&binding.expr));
                visit(body);
            }
            IRExpr::Aggregate {
                body, in_filter, ..
            } => {
                visit(body);
                if let Some(filter) = in_filter {
                    visit(filter);
                }
            }
            IRExpr::Saw { args, .. } => args.iter().flatten().for_each(|arg| visit(arg)),
            IRExpr::Match {
                scrutinee, arms, ..
            } => {
                visit(scrutinee);
                for arm in arms {
                    if let Some(guard) = &arm.guard {
                        visit(guard);
                    }
                    visit(&arm.body);
                }
            }
            IRExpr::Choose { predicate, .. } => {
                if let Some(predicate) = predicate {
                    visit(predicate);
                }
            }
            IRExpr::MapUpdate {
                map, key, value, ..
            } => {
                visit(map);
                visit(key);
                visit(value);
            }
            IRExpr::Index { map, key, .. } => {
                visit(map);
                visit(key);
            }
            IRExpr::SetLit { elements, .. }
            | IRExpr::SeqLit { elements, .. }
            | IRExpr::Tuple { elements, .. }
            | IRExpr::Block {
                exprs: elements, ..
            } => {
                for element in elements {
                    visit(element);
                }
            }
            IRExpr::MapLit { entries, .. } => entries.iter().for_each(|(key, value)| {
                visit(key);
                visit(value);
            }),
            IRExpr::SetComp {
                source,
                filter,
                projection,
                ..
            } => {
                if let Some(source) = source {
                    visit(source);
                }
                visit(filter);
                if let Some(projection) = projection {
                    visit(projection);
                }
            }
            IRExpr::RelComp {
                projection,
                bindings,
                filter,
                ..
            } => {
                visit(projection);
                for binding in bindings {
                    if let Some(source) = &binding.source {
                        visit(source);
                    }
                }
                visit(filter);
            }
            IRExpr::VarDecl { init, rest, .. } => {
                visit(init);
                visit(rest);
            }
            IRExpr::While {
                cond,
                invariants,
                decreases,
                body,
                ..
            } => {
                visit(cond);
                for invariant in invariants {
                    visit(invariant);
                }
                if let Some(dec) = decreases {
                    for measure in &dec.measures {
                        visit(measure);
                    }
                }
                visit(body);
            }
            IRExpr::IfElse {
                cond,
                then_body,
                else_body,
                ..
            } => {
                visit(cond);
                visit(then_body);
                if let Some(other) = else_body {
                    visit(other);
                }
            }
        }
    }
}

/// An operation: `(system, command)` or `("entity Name", action)`.
pub type OperationKey = (std::string::String, std::string::String);

impl IRProgram {
    pub fn computed_constant_names(&self) -> impl Iterator<Item = &str> {
        self.constants
            .iter()
            .filter(|c| !matches!(c.value, IRExpr::Lit { .. }))
            .map(|c| c.name.as_str())
    }

    /// Check operation metadata before entering a route implementing only the
    /// established atomic fragment. This also protects direct IR consumers.
    pub fn require_atomic_operations(&self) -> Result<(), std::string::String> {
        self.require_atomic_fragment(false, false)
    }

    /// As [`Self::require_atomic_operations`], for a route that records caller
    /// contracts of defined operations as reached-prefix obligations. Contracts
    /// with no body to record them from (interfaces, bodyless commands) remain
    /// unsupported.
    pub fn require_atomic_operation_bodies(&self) -> Result<(), std::string::String> {
        self.require_atomic_fragment(true, false)
    }

    /// As [`Self::require_atomic_operation_bodies`], admitting interleavable
    /// bodies for a dispatcher that sends every check of such a program to the
    /// process route (or rejects it there).
    pub fn require_checked_operation_bodies(&self) -> Result<(), std::string::String> {
        self.require_atomic_fragment(true, true)
    }

    /// Whether any operation has an interleavable process body.
    /// Violations of the operation call rules that hold whatever is checked:
    /// an atomic operation cannot call an interleavable process, and a cycle
    /// of calls through a process is rejected until bounded process stacks
    /// exist. Pure/atomic recursion is left to its own obligations. Each
    /// entry is `(system, operation, message)` naming the offending caller.
    /// Receivers whose entity type is not statically known are skipped here;
    /// the execution route rejects them.
    /// Remove the step component of `fair* X` when `X` is atomic: an atomic
    /// operation has no separately schedulable body step, so its starred
    /// fairness is exactly its start fairness, already recorded in
    /// `weak_fair`/`strong_fair`. Afterwards `fair* X` and `fair X` lower to
    /// the same assumption set for an atomic `X`.
    pub fn drop_atomic_step_fairness(&mut self) {
        use abide_core::operation::OperationBodyKind;
        let atomic: std::collections::HashSet<(String, String)> = self
            .systems
            .iter()
            .flat_map(|s| {
                s.actions
                    .iter()
                    .filter(|a| a.body_kind == OperationBodyKind::Atomic)
                    .map(|a| (s.name.clone(), a.name.clone()))
            })
            .collect();
        let sets = self
            .verifies
            .iter_mut()
            .map(|v| &mut v.assumption_set)
            .chain(self.theorems.iter_mut().map(|t| &mut t.assumption_set))
            .chain(self.lemmas.iter_mut().map(|l| &mut l.assumption_set));
        for set in sets {
            set.process_fair
                .retain(|fair| !atomic.contains(&(fair.system.clone(), fair.command.clone())));
        }
    }

    /// The operations each system operation calls directly: system commands
    /// as `(system, command)` and entity actions as `("entity Name", action)`.
    pub fn operation_calls(&self) -> std::collections::BTreeMap<OperationKey, Vec<OperationKey>> {
        use std::collections::HashMap;
        fn walk(
            actions: &[IRAction],
            scope: &HashMap<String, String>,
            out: &mut Vec<OperationKey>,
        ) {
            for action in actions {
                match action {
                    IRAction::CrossCall {
                        system, command, ..
                    }
                    | IRAction::LetCrossCall {
                        system, command, ..
                    } => out.push((system.clone(), command.clone())),
                    IRAction::Apply {
                        target, transition, ..
                    } => {
                        if let Some(entity) = scope.get(target) {
                            out.push((format!("entity {entity}"), transition.clone()));
                        }
                    }
                    IRAction::UpdateGroup { ops } => walk(ops, scope, out),
                    IRAction::Choose {
                        var, entity, ops, ..
                    }
                    | IRAction::ForAll { var, entity, ops } => {
                        let mut nested = scope.clone();
                        nested.insert(var.clone(), entity.clone());
                        walk(ops, &nested, out);
                    }
                    IRAction::Match { scrutinee, arms } => {
                        if let IRActionMatchScrutinee::CrossCall {
                            system, command, ..
                        } = scrutinee
                        {
                            out.push((system.clone(), command.clone()));
                        }
                        for arm in arms {
                            walk(&arm.body, scope, out);
                        }
                    }
                    IRAction::Create { .. } | IRAction::ExprStmt { .. } => {}
                }
            }
        }
        let mut calls = std::collections::BTreeMap::new();
        for system in &self.systems {
            for action in &system.actions {
                let scope = action
                    .params
                    .iter()
                    .filter_map(|param| match &param.ty {
                        IRType::Entity { name } => Some((param.name.clone(), name.clone())),
                        _ => None,
                    })
                    .collect();
                // All guarded clauses are alternatives of the same operation.
                let targets = calls
                    .entry((system.name.clone(), action.name.clone()))
                    .or_insert_with(Vec::new);
                walk(&action.body, &scope, targets);
            }
        }
        calls
    }

    /// `roots` and every operation they call, transitively.
    pub fn reachable_operations(
        &self,
        roots: impl IntoIterator<Item = OperationKey>,
    ) -> std::collections::BTreeSet<OperationKey> {
        let calls = self.operation_calls();
        let mut reached = std::collections::BTreeSet::new();
        let mut work: Vec<OperationKey> = roots.into_iter().collect();
        while let Some(key) = work.pop() {
            if reached.insert(key.clone()) {
                if let Some(targets) = calls.get(&key) {
                    work.extend(targets.iter().cloned());
                }
            }
        }
        reached
    }

    /// Whether operation `key` states `requires` or `ensures`.
    pub fn operation_has_contract(&self, (owner, name): &OperationKey) -> bool {
        if let Some(entity) = owner.strip_prefix("entity ") {
            return self
                .entities
                .iter()
                .filter(|e| e.name == entity)
                .flat_map(|e| &e.transitions)
                .any(|t| {
                    t.name == *name && (!t.preconditions.is_empty() || t.postcondition.is_some())
                });
        }
        self.systems
            .iter()
            .filter(|s| s.name == *owner)
            .any(|system| {
                system.actions.iter().any(|a| {
                    a.name == *name && (!a.preconditions.is_empty() || a.postcondition.is_some())
                }) || system
                    .commands
                    .iter()
                    .any(|c| c.name == *name && !c.preconditions.is_empty())
            })
    }

    pub fn process_call_errors(&self) -> Vec<(String, String, String)> {
        use abide_core::operation::OperationBodyKind;
        use std::collections::HashMap;
        type Key = OperationKey;
        let mut kinds: HashMap<Key, OperationBodyKind> = HashMap::new();
        for entity in &self.entities {
            for transition in &entity.transitions {
                kinds.insert(
                    (format!("entity {}", entity.name), transition.name.clone()),
                    transition.body_kind,
                );
            }
        }
        for system in &self.systems {
            for action in &system.actions {
                kinds.insert((system.name.clone(), action.name.clone()), action.body_kind);
            }
        }
        let edges: Vec<(Key, Vec<Key>)> = self.operation_calls().into_iter().collect();
        let process = |key: &Key| kinds.get(key) == Some(&OperationBodyKind::Process);
        let display = |(owner, name): &Key| {
            format!("{}::{name}", owner.strip_prefix("entity ").unwrap_or(owner))
        };
        let mut errors = Vec::new();
        for (caller, targets) in &edges {
            if kinds.get(caller) != Some(&OperationBodyKind::Atomic) {
                continue;
            }
            for target in targets.iter().filter(|target| process(target)) {
                errors.push((
                    caller.0.clone(),
                    caller.1.clone(),
                    format!(
                        "atomic operation `{}` cannot call the interleavable process `{}`; make the caller interleavable or the callee atomic with `= {{ ... }}`",
                        display(caller),
                        display(target)
                    ),
                ));
            }
        }
        let graph: HashMap<&Key, &Vec<Key>> = edges.iter().map(|(k, t)| (k, t)).collect();
        fn cycle<'a>(
            node: &'a Key,
            graph: &HashMap<&'a Key, &'a Vec<Key>>,
            stack: &mut Vec<&'a Key>,
            done: &mut std::collections::HashSet<&'a Key>,
            found: &mut Vec<Vec<Key>>,
        ) {
            if done.contains(node) {
                return;
            }
            if let Some(start) = stack.iter().position(|n| *n == node) {
                found.push(stack[start..].iter().map(|k| (*k).clone()).collect());
                return;
            }
            stack.push(node);
            if let Some(targets) = graph.get(node) {
                for target in targets.iter() {
                    cycle(target, graph, stack, done, found);
                }
            }
            stack.pop();
            done.insert(node);
        }
        let mut found = Vec::new();
        let mut done = std::collections::HashSet::new();
        for (key, _) in &edges {
            cycle(key, &graph, &mut Vec::new(), &mut done, &mut found);
        }
        for path in found.into_iter().filter(|path| path.iter().any(process)) {
            let names = path.iter().map(display).collect::<Vec<_>>().join(" -> ");
            errors.push((
                path[0].0.clone(),
                path[0].1.clone(),
                format!(
                    "recursive calls through an interleavable process are not yet supported: {names} -> {}",
                    display(&path[0])
                ),
            ));
        }
        errors
    }

    pub fn has_process_bodies(&self) -> bool {
        let process = |kind: abide_core::operation::OperationBodyKind| {
            kind == abide_core::operation::OperationBodyKind::Process
        };
        self.entities
            .iter()
            .flat_map(|entity| &entity.transitions)
            .any(|action| process(action.body_kind) || action.process_body.is_some())
            || self.systems.iter().any(|system| {
                system
                    .actions
                    .iter()
                    .any(|action| process(action.body_kind))
                    || system
                        .commands
                        .iter()
                        .any(|command| process(command.body_kind))
            })
    }

    fn require_atomic_fragment(
        &self,
        contracts_checked: bool,
        processes_routed: bool,
    ) -> Result<(), std::string::String> {
        self.require_atomic_fragment_within(contracts_checked, processes_routed, None)
    }

    /// As [`Self::require_atomic_operations`], for a route that only ever
    /// runs `reachable` operations (a scene runs its events and their
    /// callees): operations it never reaches are not checked.
    pub fn require_atomic_operations_for(
        &self,
        reachable: &std::collections::BTreeSet<OperationKey>,
    ) -> Result<(), std::string::String> {
        self.require_atomic_fragment_within(false, false, Some(reachable))
    }

    /// Only for routes that check contracts at every reached call prefix.
    pub fn require_atomic_operation_bodies_for(
        &self,
        reachable: &std::collections::BTreeSet<OperationKey>,
    ) -> Result<(), std::string::String> {
        self.require_atomic_fragment_within(true, false, Some(reachable))
    }

    fn require_atomic_fragment_within(
        &self,
        contracts_checked: bool,
        processes_routed: bool,
        only: Option<&std::collections::BTreeSet<OperationKey>>,
    ) -> Result<(), std::string::String> {
        let checked = |owner: &str, name: &str| {
            only.is_none_or(|reachable| reachable.contains(&(owner.to_owned(), name.to_owned())))
        };
        let category = |kind: abide_core::operation::OperationBodyKind, unchecked: bool| {
            if processes_routed && kind == abide_core::operation::OperationBodyKind::Process {
                abide_core::operation::OperationBodyKind::Atomic.require_atomic(unchecked)
            } else {
                kind.require_atomic(unchecked)
            }
        };
        for entity in &self.entities {
            for action in &entity.transitions {
                if !checked(&format!("entity {}", entity.name), &action.name) {
                    continue;
                }
                if action.process_body.is_some() && !processes_routed {
                    return Err("entity process bodies cannot enter an atomic route".into());
                }
                category(
                    action.body_kind,
                    !contracts_checked && !action.preconditions.is_empty(),
                )?;
            }
        }
        for system in &self.systems {
            for action in &system.actions {
                if !checked(&system.name, &action.name) {
                    continue;
                }
                category(
                    action.body_kind,
                    !contracts_checked && !action.preconditions.is_empty(),
                )?;
            }
            for command in &system.commands {
                if !checked(&system.name, &command.name) {
                    continue;
                }
                let defined = system
                    .actions
                    .iter()
                    .any(|action| action.name == command.name);
                category(
                    command.body_kind,
                    !(contracts_checked && defined) && !command.preconditions.is_empty(),
                )?;
                if !command.guards.is_empty() && !defined {
                    return Err(
                        "guards on bodyless commands are not supported by this route".to_owned(),
                    );
                }
            }
        }
        for interface in &self.interfaces {
            for command in &interface.commands {
                if !checked(&interface.name, &command.name) {
                    continue;
                }
                command
                    .body_kind
                    .require_atomic(!command.preconditions.is_empty())?;
                if !command.guards.is_empty() {
                    return Err(
                        "guards on interface commands are not supported by this route".to_owned(),
                    );
                }
            }
        }
        Ok(())
    }
}

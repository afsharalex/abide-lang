//! Lower elaborated AST to Core IR.
//!
//! Desugars, resolves primed variables, computes frame conditions,
//! and produces a flat `IRProgram`.

mod bitvectors;
mod derived;
mod domains;
mod expr;
mod qualify;
#[cfg(test)]
mod relation_expr;
mod system;
pub use system::{proc_instance_entity_name, proc_outcome_name, proc_step_name};

use expr::{card_from_text, lower_expr};
use system::{lower_extern, lower_system, synthesize_proc_entities};

use crate::elab::types as E;
use abide_core::diagnostic::{Diagnostic, DiagnosticSink};
use abide_core::operation::CompileMode;

use super::types::{
    IRAxiom, IRConst, IRDecreases, IREntity, IRExpr, IRField, IRFunction, IRInterface,
    IRInterfaceCommand, IRInterfaceImplementor, IRInterfaceImplementorKind, IRInterfaceQuery,
    IRInvariant, IRLemma, IRProgram, IRRecordField, IRScene, IRSceneEvent, IRSceneGiven, IRTheorem,
    IRTransParam, IRTransRef, IRTransition, IRType, IRTypeEntry, IRUpdate, IRVerify,
    IRVerifySystem, LitVal,
};

/// Unwrap `Ty::Alias` wrappers to get to the underlying type.
///
/// `Alias("Positive", Refinement(Int, pred))` → `Refinement(Int, pred)`
/// This is needed because type aliases like `type Positive = Int { $ > 0 }`
/// are stored as `Alias("Positive", Refinement(...))`, and the lowering
/// needs to see the `Refinement` to extract `requires` clauses.
fn unwrap_alias(ty: &E::Ty) -> &E::Ty {
    let mut current = ty;
    while let E::Ty::Alias(_, inner) | E::Ty::Newtype(_, inner) = current {
        current = inner;
    }
    current
}

// ── Top-level lowering ───────────────────────────────────────────────

/// Resolve an alias to its canonical name, or return the name as-is.
fn canonical<'a>(aliases: &'a std::collections::HashMap<String, String>, name: &'a str) -> &'a str {
    aliases.get(name).map_or(name, String::as_str)
}

/// Diagnostics collected during IR lowering.
#[derive(Debug, Default)]
pub struct LowerDiagnostics {
    pub diagnostics: Vec<Diagnostic>,
}

impl LowerDiagnostics {
    pub fn has_errors(&self) -> bool {
        self.diagnostics.iter().any(Diagnostic::is_error)
    }
}

pub fn lower(er: &E::ElabResult) -> (IRProgram, LowerDiagnostics) {
    lower_with_mode(er, CompileMode::Atomic)
}

/// Preserve process operations for exact execution. Atomic verification entry
/// points still reject their category via `require_atomic_operations`.
pub fn lower_for_execution(er: &E::ElabResult) -> (IRProgram, LowerDiagnostics) {
    lower_with_mode(er, CompileMode::Execution)
}

/// Lower for verification. A program without interleavable bodies lowers
/// exactly as [`lower`]. One with them is consumed only by the process route,
/// which runs every operation with the execution semantics, so it keeps the
/// execution parameter typing (declared domains stay faults, never guards).
pub fn lower_for_verification(er: &E::ElabResult) -> (IRProgram, LowerDiagnostics) {
    lower_with_mode(er, CompileMode::Verification)
}

fn has_process_body(er: &E::ElabResult) -> bool {
    let process = |kind: abide_core::operation::OperationBodyKind| {
        kind == abide_core::operation::OperationBodyKind::Process
    };
    er.entities
        .iter()
        .flat_map(|entity| &entity.actions)
        .any(|action| process(action.body_kind))
        || er.systems.iter().any(|system| {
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

fn lower_with_mode(er: &E::ElabResult, mode: CompileMode) -> (IRProgram, LowerDiagnostics) {
    let a = &er.aliases;

    // Build variant info map from elaborated types so that lower_ty can
    // carry constructor field information into IRType::Enum.
    let variant_info: VariantInfo<'_> = er
        .types
        .iter()
        .filter(|t| matches!(t.ty, E::Ty::Enum(..)))
        .map(|t| (t.name.clone(), t.variants.as_slice()))
        .collect();
    // Collect newtype names so constructor calls can be made transparent.
    let newtypes: std::collections::HashSet<String> = er
        .types
        .iter()
        .filter(|t| matches!(t.ty, E::Ty::Newtype(_, _)))
        .map(|t| t.name.clone())
        .collect();
    let mut ctx = LowerCtx::new(&variant_info, newtypes);
    ctx.nullary_functions.extend(
        er.fns
            .iter()
            .filter(|f| f.params.is_empty())
            .map(|f| f.name.as_str()),
    );
    ctx.mode = mode;
    ctx.refined_params = mode == CompileMode::Execution
        || (mode == CompileMode::Verification && has_process_body(er));
    // Index system AND extern command result types so body-level `match` over a
    // command result can lower its arm patterns type-directed. Externs are
    // included because a cross-call scrutinee can target an extern boundary
    // (`match Gateway::authorize() { … }`), which sema validates against the
    // extern command's result type just like a system command.
    let command_signatures = er
        .systems
        .iter()
        .map(|s| (&s.name, &s.commands))
        .chain(er.externs.iter().map(|e| (&e.name, &e.commands)))
        .chain(er.interfaces.iter().map(|i| (&i.name, &i.commands)));
    let defined: std::collections::HashSet<(&String, &String)> = er
        .systems
        .iter()
        .flat_map(|s| s.actions.iter().map(move |a| (&s.name, &a.name)))
        .collect();
    for (target, commands) in command_signatures {
        for command in commands {
            check_operation_capability(
                command.body_kind,
                !command.preconditions.is_empty() && !defined.contains(&(target, &command.name)),
                command.span,
                &ctx,
            );
            if let Some(ty) = &command.return_type {
                ctx.command_returns
                    .insert((target.clone(), command.name.clone()), ty);
            }
        }
    }
    // All definitions (fn, pred, prop) are lowered uniformly into IRFunction.
    // pred is fn -> Bool with params. prop is nullary fn -> Bool.
    let mut functions: Vec<IRFunction> = Vec::new();
    for f in &er.fns {
        functions.push(lower_fn(f, &ctx));
    }
    for pred in &er.preds {
        functions.push(lower_pred(pred, &ctx));
    }
    for prop in &er.props {
        functions.push(lower_prop(prop, &ctx));
    }

    // Entity transitions execute in a slot scope without a module environment.
    // Only resolved, closed literals can be copied without adding obligations.
    ctx.entity_literals = er
        .consts
        .iter()
        // abide-audit: allow-silent-fallback -- this index is only for closed literal substitutions. All constants still lower into IRProgram.constants and other references stay intact.
        .filter_map(|c| match &c.body {
            E::EExpr::Lit(_, value, _) if c.name.contains("::") => {
                Some((c.name.as_str(), expr::lower_lit(value)))
            }
            _ => None,
        })
        .collect();
    let mut entities: Vec<IREntity> = er.entities.iter().map(|e| lower_entity(e, &ctx)).collect();
    ctx.entity_literals.clear();
    entities.extend(
        er.systems
            .iter()
            .flat_map(|s| synthesize_proc_entities(s, a, &ctx)),
    );
    // Preserve explicit calls before qualification, while each receiver's
    // local query and predicate namespace is known. Do not leak it to other
    // systems, global functions or claims.
    let mut systems = Vec::new();
    for system in &er.systems {
        let locals = system
            .queries
            .iter()
            .filter(|q| q.params.is_empty())
            .map(|q| q.name.as_str())
            .chain(
                system
                    .preds
                    .iter()
                    .filter(|p| p.params.is_empty())
                    .map(|p| p.name.as_str()),
            );
        let added: Vec<_> = locals
            .filter(|name| ctx.nullary_functions.insert(name))
            .collect();
        systems.push(lower_system(system, &er.systems, a, &ctx));
        for name in added {
            ctx.nullary_functions.remove(name);
        }
    }
    systems.extend(er.externs.iter().map(|e| lower_extern(e, &ctx)));
    let theorems = er
        .theorems
        .iter()
        .map(|t| lower_theorem(t, &er.under_blocks, &systems, a, &ctx))
        .collect();
    // Keep the declaration for execution and export. Give a nonliteral
    // initializer a value definition in the ordinary proof dependency graph,
    // with the same canonical name and no assumed result or postcondition.
    let mut constants = Vec::new();
    for declaration in &er.consts {
        let constant = lower_const(declaration, &ctx);
        if !matches!(constant.value, IRExpr::Lit { .. }) {
            functions.push(IRFunction {
                name: constant.name.clone(),
                ty: constant.ty.clone(),
                body: constant.value.clone(),
                is_nullary_fn: false,
                is_atomic_computation: false,
                prop_target: None,
                requires: vec![],
                ensures: vec![],
                decreases: None,
                span: declaration.span,
                file: None,
            });
        }
        constants.push(constant);
    }
    let mut program = IRProgram {
        types: er.types.iter().map(|t| lower_type(t, &ctx)).collect(),
        constants,
        functions,
        entities,
        interfaces: er
            .interfaces
            .iter()
            .map(|interface| lower_interface(interface, er, a, &ctx))
            .collect(),
        systems,
        verifies: er
            .verifies
            .iter()
            .map(|v| lower_verify(v, a, &ctx))
            .collect(),
        theorems,
        axioms: er.axioms.iter().map(|ax| lower_axiom(ax, &ctx)).collect(),
        lemmas: er.lemmas.iter().map(|l| lower_lemma(l, &ctx)).collect(),
        scenes: er.scenes.iter().map(|s| lower_scene(s, a, &ctx)).collect(),
    };

    // Recursive domain predicates are ordinary structurally decreasing
    // definitions. They are emitted only when a source boundary uses one.
    let mut generated = std::collections::HashSet::new();
    loop {
        let next = ctx.domain_helpers.borrow_mut().pop_first();
        let Some(name) = next else {
            break;
        };
        if !generated.insert(name.clone()) {
            continue;
        }
        if let Some(decl) = er.types.iter().find(|declaration| declaration.name == name) {
            if let Some(helper) = lower_domain_helper(decl, &ctx) {
                program.functions.push(helper);
            } else {
                ctx.push_error(
                    format!("missing recursive refinement definition for `{name}`"),
                    decl.span,
                );
            }
        } else {
            ctx.push_error(
                format!("missing recursive type declaration for `{name}`"),
                None,
            );
        }
    }

    // Checked word construction is a partial identity. Emit one private
    // definition for each used width so the ordinary call-domain machinery
    // checks it at the use site, including conditional and temporal paths.
    for &width in ctx.word_constructors.borrow().iter() {
        program.functions.push(bitvectors::constructor(width, &ctx));
    }

    for (scene, source) in program.scenes.iter_mut().zip(&er.scenes) {
        inline_scene_queries(scene, &program.systems);
        let mut receivers = std::collections::HashSet::new();
        for assertion in &scene.assertions {
            query_receivers(assertion, &mut receivers);
        }
        for binding in &source.let_bindings {
            if receivers.contains(binding.name.as_str()) {
                scene.query_bindings.push(crate::ir::types::IRLetBinding {
                    name: binding.name.clone(),
                    system_type: canonical(a, &binding.system_type).to_owned(),
                    store_bindings: binding.store_bindings.clone(),
                });
            }
        }
    }
    for verify in &program.verifies {
        let root_owners: std::collections::HashSet<_> =
            verify.systems.iter().map(|s| &s.name).collect();
        let nested: Vec<_> = verify
            .assumption_set
            .process_fair
            .iter()
            .filter(|f| !root_owners.contains(&f.system))
            .collect();
        if nested.is_empty() {
            continue;
        }
        let reachable = program.reachable_operations(
            program
                .systems
                .iter()
                .filter(|s| root_owners.contains(&s.name))
                .flat_map(|s| s.actions.iter().map(|a| (s.name.clone(), a.name.clone()))),
        );
        for fair in nested {
            let process = program
                .systems
                .iter()
                .filter(|s| s.name == fair.system)
                .flat_map(|s| &s.actions)
                .any(|a| {
                    a.name == fair.command
                        && a.body_kind == abide_core::operation::OperationBodyKind::Process
                });
            if !process || !reachable.contains(&(fair.system.clone(), fair.command.clone())) {
                ctx.push_error(format!("nested fairness target {}::{} must be an interleavable operation reachable from a bound system", fair.system, fair.command), verify.span);
            }
        }
    }
    program.drop_atomic_step_fairness();
    if mode == CompileMode::Verification {
        for (system, operation, message) in program.process_call_errors() {
            let span = er.systems.iter().find(|s| s.name == system).and_then(|s| {
                s.actions
                    .iter()
                    .find(|a| a.name == operation)
                    .and_then(|a| a.span)
                    .or_else(|| {
                        s.commands
                            .iter()
                            .find(|c| c.name == operation)
                            .and_then(|c| c.span)
                    })
            });
            ctx.push_error(message, span);
        }
    }

    (program, ctx.take_diagnostics())
}

fn lower_interface(
    interface: &E::EInterface,
    er: &E::ElabResult,
    aliases: &std::collections::HashMap<String, String>,
    ctx: &LowerCtx<'_>,
) -> IRInterface {
    let mut implementors: Vec<IRInterfaceImplementor> = er
        .systems
        .iter()
        // abide-audit: allow-silent-fallback -- iterator intentionally projects supported variants and drops nonmatching shapes
        .filter_map(|system| {
            let implemented = system.implements.as_deref()?;
            (canonical(aliases, implemented) == interface.name).then(|| IRInterfaceImplementor {
                name: system.name.clone(),
                kind: IRInterfaceImplementorKind::System,
            })
        })
        .collect();
    // abide-audit: allow-silent-fallback -- iterator intentionally projects supported variants and drops nonmatching shapes
    implementors.extend(er.externs.iter().filter_map(|external| {
        let implemented = external.implements.as_deref()?;
        (canonical(aliases, implemented) == interface.name).then(|| IRInterfaceImplementor {
            name: external.name.clone(),
            kind: IRInterfaceImplementorKind::Extern,
        })
    }));
    implementors.sort_by(|left, right| {
        left.name
            .cmp(&right.name)
            .then_with(|| left.kind.cmp(&right.kind))
    });

    IRInterface {
        name: interface.name.clone(),
        commands: interface
            .commands
            .iter()
            .map(|command| IRInterfaceCommand {
                body_kind: command.body_kind,
                guards: command.guards.iter().map(|e| lower_expr(e, ctx)).collect(),
                preconditions: command
                    .preconditions
                    .iter()
                    .map(|e| lower_expr(e, ctx))
                    .collect(),
                name: command.name.clone(),
                params: lower_params(&command.params, ctx),
                return_type: command.return_type.as_ref().map(|ty| lower_ty(ty, ctx)),
            })
            .collect(),
        queries: interface
            .queries
            .iter()
            .map(|query| IRInterfaceQuery {
                name: query.name.clone(),
                params: lower_params(&query.params, ctx),
                return_type: lower_ty(&query.return_type, ctx),
            })
            .collect(),
        implementors,
    }
}

fn lower_params(params: &[(String, E::Ty)], ctx: &LowerCtx<'_>) -> Vec<IRTransParam> {
    params
        .iter()
        .map(|(name, ty)| {
            let base_ty = match unwrap_alias(ty) {
                E::Ty::Refinement(base, _) => base.as_ref(),
                _ => ty,
            };
            IRTransParam {
                name: name.clone(),
                ty: lower_ty(base_ty, ctx),
            }
        })
        .collect()
}

// ── Lowering context ────────────────────────────────────────────────

type VariantInfo<'a> = std::collections::HashMap<String, &'a [E::EVariant]>;

/// Context threaded through all lowering functions. Carries variant
/// metadata for enum field lowering and accumulates diagnostics for
/// any issues discovered during lowering (e.g. unresolved types that
/// survived elaboration).
/// Maps `(system, command)` to the command's declared result type, so a
/// body-level `match` over a command result can be lowered type-directed
/// (resolving nested constructor patterns to `PCtor` rather than `PVar`).
pub type CommandReturns<'a> = std::collections::HashMap<(String, String), &'a E::Ty>;

pub struct LowerCtx<'a> {
    entity_literals: std::collections::HashMap<&'a str, LitVal>,
    nullary_functions: std::collections::HashSet<&'a str>,
    mode: CompileMode,
    /// Parameters keep their refinement types (execution typing).
    refined_params: bool,
    pub variants: &'a VariantInfo<'a>,
    word_constructors: std::cell::RefCell<std::collections::BTreeSet<u16>>,
    domain_helpers: std::cell::RefCell<std::collections::BTreeSet<String>>,
    active_enums: std::cell::RefCell<std::collections::HashSet<String>>,
    /// Names of newtype declarations. Used to detect newtype constructor
    /// calls during lowering and make them transparent (identity).
    pub newtypes: std::collections::HashSet<String>,
    /// Declared result types of system commands, keyed by `(system, command)`.
    /// Empty when not populated (e.g. unit tests that lower expressions in
    /// isolation); body-level command-result `match` then falls back to
    /// non-type-directed pattern lowering.
    pub command_returns: CommandReturns<'a>,
    pub diagnostics: std::cell::RefCell<DiagnosticSink>,
}

impl<'a> LowerCtx<'a> {
    fn new(variants: &'a VariantInfo<'a>, newtypes: std::collections::HashSet<String>) -> Self {
        Self {
            mode: CompileMode::Atomic,
            nullary_functions: Default::default(),
            entity_literals: Default::default(),
            refined_params: false,
            variants,
            active_enums: Default::default(),
            word_constructors: Default::default(),
            domain_helpers: Default::default(),
            newtypes,
            command_returns: CommandReturns::new(),
            diagnostics: std::cell::RefCell::new(DiagnosticSink::new()),
        }
    }

    pub fn push_error(&self, message: String, span: Option<crate::span::Span>) {
        let mut diagnostic = Diagnostic::error(message).with_code("abide::lower");
        if let Some(span) = span {
            diagnostic = diagnostic.with_span(span);
        }
        self.diagnostics.borrow_mut().push(diagnostic);
    }

    fn take_diagnostics(self) -> LowerDiagnostics {
        LowerDiagnostics {
            diagnostics: self.diagnostics.into_inner().into_sorted_deduped(),
        }
    }
}

fn lower_type(et: &E::EType, ctx: &LowerCtx<'_>) -> IRTypeEntry {
    IRTypeEntry {
        name: et.name.clone(),
        ty: lower_ty(&et.ty, ctx),
    }
}

fn lower_ty(ty: &E::Ty, ctx: &LowerCtx<'_>) -> IRType {
    match ty {
        E::Ty::Enum(n, cs) => {
            // Recursive edges retain the nominal reference shape already used
            // for named enum payloads instead of expanding an infinite tree.
            if !ctx.active_enums.borrow_mut().insert(n.clone()) {
                return IRType::Enum {
                    name: n.clone(),
                    variants: cs.iter().map(super::types::IRVariant::simple).collect(),
                };
            }
            // Look up field info from the elab variant map
            let variants = if let Some(elab_variants) = ctx.variants.get(n.as_str()) {
                elab_variants
                    .iter()
                    .map(|ev| match ev {
                        E::EVariant::Simple(name) => super::types::IRVariant::simple(name),
                        E::EVariant::Record(name, fields) => super::types::IRVariant {
                            name: name.clone(),
                            fields: fields
                                .iter()
                                .map(|(fname, fty)| super::types::IRVariantField {
                                    name: fname.clone(),
                                    ty: lower_ty(fty, ctx),
                                })
                                .collect(),
                        },
                        E::EVariant::Param(name, _tys) => super::types::IRVariant::simple(name),
                    })
                    .collect()
            } else {
                // Fallback: no elab info, treat all constructors as fieldless
                cs.iter().map(super::types::IRVariant::simple).collect()
            };
            ctx.active_enums.borrow_mut().remove(n);
            IRType::Enum {
                name: n.clone(),
                variants,
            }
        }
        E::Ty::Record(n, fs) => IRType::Record {
            name: n.clone(),
            fields: fs
                .iter()
                .map(|(fn_, ft)| IRRecordField {
                    name: fn_.clone(),
                    ty: lower_ty(ft, ctx),
                })
                .collect(),
        },
        E::Ty::Alias(_, t) | E::Ty::Newtype(_, t) => lower_ty(t, ctx),
        E::Ty::Builtin(b) => lower_builtin(*b),
        E::Ty::Param(n, _) => {
            // After monomorphization, all generic type references should
            // be resolved to concrete Ty::Enum. If we reach here, either a generic
            // was used with wrong arity (already diagnosed) or monomorphization
            // missed a case. Emit a placeholder so compilation continues.
            ctx.push_error(
                format!("Ty::Param(`{n}`) reached IR lowering — should have been monomorphized"),
                None,
            );
            IRType::Record {
                name: n.clone(),
                fields: Vec::new(),
            }
        }
        E::Ty::Fn(a, b) => IRType::Fn {
            param: Box::new(lower_ty(a, ctx)),
            result: Box::new(lower_ty(b, ctx)),
        },
        E::Ty::Entity(n) => IRType::Entity { name: n.clone() },
        E::Ty::Named(n) => {
            if let Some(elab_variants) = ctx.variants.get(n.as_str()) {
                let variants = elab_variants
                    .iter()
                    .map(|variant| match variant {
                        E::EVariant::Simple(name)
                        | E::EVariant::Record(name, _)
                        | E::EVariant::Param(name, _) => super::types::IRVariant::simple(name),
                    })
                    .collect();
                return IRType::Enum {
                    name: n.clone(),
                    variants,
                };
            }
            ctx.push_error(format!("named type `{n}` reached IR lowering"), None);
            IRType::Int
        }
        E::Ty::Error => IRType::Int,
        E::Ty::Set(a) => IRType::Set {
            element: Box::new(lower_ty(a, ctx)),
        },
        E::Ty::Seq(a) => IRType::Seq {
            element: Box::new(lower_ty(a, ctx)),
        },
        E::Ty::Map(k, v) => IRType::Map {
            key: Box::new(lower_ty(k, ctx)),
            value: Box::new(lower_ty(v, ctx)),
        },
        E::Ty::Store(entity) => IRType::Set {
            element: Box::new(IRType::Entity {
                name: entity.clone(),
            }),
        },
        E::Ty::Relation(columns) => IRType::Set {
            element: Box::new(IRType::Tuple {
                elements: columns.iter().map(|column| lower_ty(column, ctx)).collect(),
            }),
        },
        E::Ty::Tuple(ts) => IRType::Tuple {
            elements: ts.iter().map(|t| lower_ty(t, ctx)).collect(),
        },
        E::Ty::Refinement(base, pred) => IRType::Refinement {
            base: Box::new(lower_ty(base, ctx)),
            predicate: Box::new(lower_expr(pred, ctx)),
        },
    }
}

fn lower_builtin(b: E::BuiltinTy) -> IRType {
    match b {
        E::BuiltinTy::BitVector(_) | E::BuiltinTy::Int => IRType::Int,
        E::BuiltinTy::Bool => IRType::Bool,
        E::BuiltinTy::String => IRType::String,
        E::BuiltinTy::Identity => IRType::Identity,
        E::BuiltinTy::Real => IRType::Real,
        E::BuiltinTy::Float => IRType::Float,
    }
}

// ── Constants and Functions ──────────────────────────────────────────

fn lower_const(ec: &E::EConst, ctx: &LowerCtx<'_>) -> IRConst {
    IRConst {
        name: ec.name.clone(),
        ty: lower_ty(&ec.body.ty(), ctx),
        value: lower_expr(&ec.body, ctx),
    }
}

fn lower_contracts(
    contracts: &[E::EContract],
    ctx: &LowerCtx<'_>,
) -> (Vec<IRExpr>, Vec<IRExpr>, Option<IRDecreases>) {
    let mut requires = Vec::new();
    let mut ensures = Vec::new();
    let mut decreases = None;
    for c in contracts {
        match c {
            E::EContract::Requires(e) => requires.push(lower_expr(e, ctx)),
            E::EContract::Ensures(e) => ensures.push(lower_expr(e, ctx)),
            E::EContract::Decreases { measures, star } => {
                decreases = Some(IRDecreases {
                    measures: measures.iter().map(|m| lower_expr(m, ctx)).collect(),
                    star: *star,
                });
            }
            E::EContract::Invariant(_) => {
                // Invariant contracts are handled separately (while loops)
            }
        }
    }
    (requires, ensures, decreases)
}

/// Extract invariants and decreases from while-loop contracts.
fn lower_while_contracts(
    contracts: &[E::EContract],
    ctx: &LowerCtx<'_>,
) -> (Vec<IRExpr>, Option<IRDecreases>) {
    let mut invariants = Vec::new();
    let mut decreases = None;
    for c in contracts {
        match c {
            E::EContract::Invariant(e) => invariants.push(lower_expr(e, ctx)),
            E::EContract::Decreases { measures, star } => {
                decreases = Some(IRDecreases {
                    measures: measures.iter().map(|m| lower_expr(m, ctx)).collect(),
                    star: *star,
                });
            }
            _ => {}
        }
    }
    (invariants, decreases)
}

fn lower_fn(ef: &E::EFn, ctx: &LowerCtx<'_>) -> IRFunction {
    // Extract refinement predicates from params, strip refinement from types.
    // Unwrap Alias wrappers so that alias-based refinements like `x: Positive`
    // (where `type Positive = Int { $ > 0 }`) are handled the same as inline
    // refinements like `x: Int { $ > 0 }`.
    let stripped_params: Vec<(String, E::Ty)> = ef
        .params
        .iter()
        .map(|(n, t)| match unwrap_alias(t) {
            E::Ty::Refinement(base, _) => (n.clone(), (**base).clone()),
            _ => (n.clone(), t.clone()),
        })
        .collect();
    // Each parameter's full declared domain (direct refinements and those
    // nested in records, payloads and collections) is a precondition: an
    // assumption inside the body and an obligation at every call site.
    let domains = domains::DomainCtx::new(ctx.variants);
    let refinement_requires: Vec<IRExpr> = ef
        .params
        .iter()
        // abide-audit: allow-silent-fallback -- parameters whose type places no restriction contribute no precondition
        .filter_map(|(name, ty)| {
            let value = E::EExpr::Var(ty.clone(), name.clone(), None);
            domains::domain_predicate(ty, &value, &domains).map(|domain| lower_expr(&domain, ctx))
        })
        .collect();
    // The declared result domain is an obligation of this definition; callers
    // rely on it only through the function's checked postcondition.
    let result_domain = {
        let value = E::EExpr::Var(ef.ret_ty.clone(), "result".to_owned(), None);
        domains::domain_predicate(&ef.ret_ty, &value, &domains)
            .map(|domain| lower_expr(&domain, ctx))
    };
    let ret_ty = lower_ty(&ef.ret_ty, ctx);
    let fn_ty = stripped_params
        .iter()
        .rev()
        .fold(ret_ty.clone(), |acc, (_, pt)| IRType::Fn {
            param: Box::new(lower_ty(pt, ctx)),
            result: Box::new(acc),
        });
    // Stores into typed locals and parameters must stay in their domain.
    let mut local_scope: domains::LocalScope = ef
        .params
        .iter()
        .map(|(name, ty)| (name.clone(), Some(ty.clone())))
        .collect();
    let checked_body = domains::enforce_local_domains(&ef.body, &mut local_scope, &domains);
    let body =
        stripped_params
            .iter()
            .rev()
            .fold(lower_expr(&checked_body, ctx), |acc, (pn, pt)| {
                IRExpr::Lam {
                    param: pn.clone(),
                    param_type: lower_ty(pt, ctx),
                    body: Box::new(acc),
                    span: ef.span,
                }
            });
    ctx.domain_helpers
        .borrow_mut()
        .extend(domains.take_helpers());
    if let Some(binder) = domains.take_captured_binder() {
        ctx.push_error(
            crate::messages::refinement_binder_captures_value(&binder),
            ef.span,
        );
    }
    let (mut requires, mut ensures, decreases) = lower_contracts(&ef.contracts, ctx);
    // Prepend refinement-derived requires before explicit contracts
    let mut all_requires = refinement_requires;
    all_requires.append(&mut requires);
    ensures.extend(result_domain);
    IRFunction {
        name: ef.name.clone(),
        ty: fn_ty,
        body,
        is_atomic_computation: ef.is_atomic_computation,
        is_nullary_fn: ef.params.is_empty(),
        prop_target: None,
        requires: all_requires,
        ensures,
        decreases,
        span: ef.span,
        file: ef.file.clone(),
    }
}

fn lower_domain_helper(declaration: &E::EType, ctx: &LowerCtx<'_>) -> Option<IRFunction> {
    let parameter = "$domain_value".to_owned();
    let value = E::EExpr::Var(declaration.ty.clone(), parameter.clone(), declaration.span);
    let domains = domains::DomainCtx::new(ctx.variants);
    let membership = domains::domain_predicate(&declaration.ty, &value, &domains)?;
    ctx.domain_helpers
        .borrow_mut()
        .extend(domains.take_helpers());
    if let Some(binder) = domains.take_captured_binder() {
        ctx.push_error(
            crate::messages::refinement_binder_captures_value(&binder),
            declaration.span,
        );
    }
    let carrier = lower_ty(&declaration.ty, ctx);
    Some(IRFunction {
        name: domains::helper_name(&declaration.name),
        ty: IRType::Fn {
            param: Box::new(carrier.clone()),
            result: Box::new(IRType::Bool),
        },
        body: IRExpr::Lam {
            param: parameter,
            param_type: carrier,
            body: Box::new(lower_expr(&membership, ctx)),
            span: declaration.span,
        },
        requires: vec![],
        ensures: vec![],
        decreases: Some(IRDecreases {
            measures: vec![lower_expr(&value, ctx)],
            star: false,
        }),
        is_nullary_fn: false,
        is_atomic_computation: false,
        prop_target: None,
        span: declaration.span,
        file: None,
    })
}

/// Lower a pred to an `IRFunction`. `pred p(x: T) = body` becomes a curried
/// function returning Bool: `Lam(x, T, body)` with type `T -> Bool`.
fn lower_pred(ep: &E::EPred, ctx: &LowerCtx<'_>) -> IRFunction {
    let fn_ty = ep
        .params
        .iter()
        .rev()
        .fold(IRType::Bool, |acc, (_, pt)| IRType::Fn {
            param: Box::new(lower_ty(pt, ctx)),
            result: Box::new(acc),
        });
    let body = ep
        .params
        .iter()
        .rev()
        .fold(lower_expr(&ep.body, ctx), |acc, (pn, pt)| IRExpr::Lam {
            param: pn.clone(),
            param_type: lower_ty(pt, ctx),
            body: Box::new(acc),
            span: ep.span,
        });
    IRFunction {
        name: ep.name.clone(),
        ty: fn_ty,
        body,
        is_nullary_fn: false,
        is_atomic_computation: false,
        prop_target: None,
        requires: vec![],
        ensures: vec![],
        decreases: None,
        span: ep.span,
        file: ep.file.clone(),
    }
}

/// Lower a prop to an `IRFunction`. `prop p = body` becomes a nullary function
/// returning Bool: body is the expression, type is `Bool`.
fn lower_prop(ep: &E::EProp, ctx: &LowerCtx<'_>) -> IRFunction {
    IRFunction {
        name: ep.name.clone(),
        ty: IRType::Bool,
        body: lower_expr(&ep.body, ctx),
        is_nullary_fn: false,
        is_atomic_computation: false,
        prop_target: ep.target.clone(),
        requires: vec![],
        ensures: vec![],
        decreases: None,
        span: ep.span,
        file: ep.file.clone(),
    }
}

// ── Entities ─────────────────────────────────────────────────────────

fn lower_entity(ee: &E::EEntity, ctx: &LowerCtx<'_>) -> IREntity {
    IREntity {
        name: ee.name.clone(),
        fields: ee.fields.iter().map(|f| lower_field(f, ctx)).collect(),
        transitions: ee.actions.iter().map(|a| lower_action(a, ctx)).collect(),
        // lower entity-level derived fields.
        derived_fields: ee
            .derived_fields
            .iter()
            .map(|d| lower_derived_field(d, ctx))
            .collect(),
        // lower entity-level invariants.
        invariants: ee
            .invariants
            .iter()
            .map(|inv| lower_invariant(inv, ctx))
            .chain(
                ee.fields
                    .iter()
                    // abide-audit: allow-silent-fallback -- only fields with nested refinement predicates generate additional invariants
                    .filter_map(|field| nested_field_invariant(field, ctx)),
            )
            .collect(),
        // lower fsm declarations. The verifier
        // consults `IREntity::fsm_decls` when encoding actions to
        // assert transition validity.
        fsm_decls: ee.fsm_decls.iter().map(lower_fsm).collect(),
    }
}

/// lower an elaborated derived field to its IR
/// form. The body lowering is identical to function-body lowering since
/// derived field bodies are pure expressions in the same expression
/// language as fn bodies.
fn lower_derived_field(d: &E::EDerived, ctx: &LowerCtx<'_>) -> crate::ir::types::IRDerivedField {
    crate::ir::types::IRDerivedField {
        name: d.name.clone(),
        body: lower_expr(&d.body, ctx),
        ty: lower_ty(&d.ty, ctx),
    }
}

/// lower an elaborated invariant to its IR form.
/// The body is a Boolean expression and is lowered with the same
/// machinery as derived field bodies and theorem invariants.
fn lower_invariant(inv: &E::EInvariant, ctx: &LowerCtx<'_>) -> crate::ir::types::IRInvariant {
    crate::ir::types::IRInvariant {
        name: inv.name.clone(),
        body: lower_expr(&inv.body, ctx),
    }
}

/// lower an elaborated fsm declaration to its IR
/// form. The elab-level row form (one source, N targets) is flattened
/// into separate `(from, to)` pairs so the verifier's per-action
/// validity check can iterate them as a flat allowlist.
fn lower_fsm(fsm: &E::EFsm) -> crate::ir::types::IRFsm {
    let mut transitions: Vec<crate::ir::types::IRFsmTransition> = Vec::new();
    for row in &fsm.rows {
        for tgt in &row.targets {
            transitions.push(crate::ir::types::IRFsmTransition {
                from: row.from.clone(),
                to: tgt.clone(),
            });
        }
    }
    crate::ir::types::IRFsm {
        field: fsm.field.clone(),
        enum_name: fsm.enum_name.clone(),
        transitions,
    }
}

fn field_domain(field: &E::EField, ty: &E::Ty, ctx: &LowerCtx<'_>) -> Option<IRExpr> {
    let domains = domains::DomainCtx::new(ctx.variants);
    let value = E::EExpr::Var(field.ty.clone(), field.name.clone(), None);
    let predicate = domains::domain_predicate(ty, &value, &domains);
    register_domain_helpers(&domains, ctx);
    predicate.map(|expr| lower_expr(&expr, ctx))
}

fn nested_field_invariant(field: &E::EField, ctx: &LowerCtx<'_>) -> Option<IRInvariant> {
    // The verifier already checks the outer refinement of a state field.
    let ty = match unwrap_alias(&field.ty) {
        E::Ty::Refinement(base, _) => base.as_ref(),
        ty => ty,
    };
    Some(IRInvariant {
        name: format!("$domain_{}", field.name),
        body: field_domain(field, ty, ctx)?,
    })
}

fn lower_field(ef: &E::EField, ctx: &LowerCtx<'_>) -> IRField {
    use crate::elab::types::EFieldDefault;
    let (default, initial_constraint) = match &ef.default {
        Some(EFieldDefault::Value(e)) => (Some(lower_expr(e, ctx)), None),
        Some(EFieldDefault::In(es)) => {
            // default = None: nondeterministic, so induction/IC3 treat as unconstrained
            // (stronger: proves safety for ALL possible initial values)
            // constraint = $ == a || $ == b ||...
            let dollar_var = IRExpr::Var {
                name: "$".to_owned(),
                ty: lower_ty(&ef.ty, ctx),
                span: None,
            };
            let mut disj: Option<IRExpr> = None;
            for e in es {
                let eq = IRExpr::BinOp {
                    op: "OpEq".to_owned(),
                    left: Box::new(dollar_var.clone()),
                    right: Box::new(lower_expr(e, ctx)),
                    ty: crate::ir::types::IRType::Bool,
                    span: None,
                };
                disj = Some(match disj {
                    None => eq,
                    Some(prev) => IRExpr::BinOp {
                        op: "OpOr".to_owned(),
                        left: Box::new(prev),
                        right: Box::new(eq),
                        ty: crate::ir::types::IRType::Bool,
                        span: None,
                    },
                });
            }
            (None, disj)
        }
        Some(EFieldDefault::Where(e)) => (None, Some(lower_expr(e, ctx))),
        // An unspecified initial value ranges over its declared domain.
        // Explicit defaults and writes must establish that domain themselves.
        None => (None, field_domain(ef, &ef.ty, ctx)),
    };
    IRField {
        is_identity: ef.is_identity,
        name: ef.name.clone(),
        ty: lower_ty(&ef.ty, ctx),
        default,
        initial_constraint,
    }
}

fn lower_action(ea: &E::EAction, ctx: &LowerCtx<'_>) -> IRTransition {
    check_operation_capability(ea.body_kind, false, ea.span, ctx);
    // Extract refinement predicates from params and add to guard
    let refinement_reqs = extract_param_refinements(&ea.params, ctx);
    let mut all_requires: Vec<&E::EExpr> = refinement_reqs.iter().collect();
    all_requires.extend(ea.guards.iter());
    IRTransition {
        process_body: (ea.body_kind == abide_core::operation::OperationBodyKind::Process)
            .then(|| ea.body.iter().map(|expr| lower_expr(expr, ctx)).collect()),
        body_kind: ea.body_kind,
        preconditions: ea
            .preconditions
            .iter()
            .map(|e| lower_expr(e, ctx))
            .collect(),
        param_domains: refinement_reqs.iter().map(|e| lower_expr(e, ctx)).collect(),
        name: ea.name.clone(),
        refs: ea
            .refs
            .iter()
            .map(|(rn, rt)| IRTransRef {
                name: rn.clone(),
                entity: rt.name().to_owned(),
            })
            .collect(),
        params: ea
            .params
            .iter()
            .map(|(pn, pt)| {
                let base_ty = match unwrap_alias(pt) {
                    E::Ty::Refinement(base, _) => base.as_ref(),
                    _ => pt,
                };
                IRTransParam {
                    name: pn.clone(),
                    ty: lower_ty(if ctx.refined_params { pt } else { base_ty }, ctx),
                }
            })
            .collect(),
        guard: lower_guard_refs(&all_requires, ctx),
        updates: if ea.body_kind == abide_core::operation::OperationBodyKind::Atomic {
            extract_updates(&ea.body, ctx)
        } else {
            Vec::new()
        },
        postcondition: if ea.ensures.is_empty() {
            None
        } else {
            Some(lower_guard_refs(
                &ea.ensures.iter().collect::<Vec<_>>(),
                ctx,
            ))
        },
    }
}

/// The declared domain of each parameter, as a predicate over the parameter.
fn extract_param_refinements(params: &[(String, E::Ty)], ctx: &LowerCtx<'_>) -> Vec<E::EExpr> {
    let domains = domains::DomainCtx::new(ctx.variants);
    let predicates = params
        .iter()
        // abide-audit: allow-silent-fallback -- parameters whose type places no restriction contribute no domain
        .filter_map(|(name, ty)| {
            let value = E::EExpr::Var(ty.clone(), name.clone(), None);
            domains::domain_predicate(ty, &value, &domains)
        })
        .collect();
    register_domain_helpers(&domains, ctx);
    predicates
}

fn register_domain_helpers(domains: &domains::DomainCtx<'_>, ctx: &LowerCtx<'_>) {
    ctx.domain_helpers
        .borrow_mut()
        .extend(domains.take_helpers());
    if let Some(binder) = domains.take_captured_binder() {
        ctx.push_error(
            crate::messages::refinement_binder_captures_value(&binder),
            None,
        );
    }
}

/// What the refinement placeholder `$` stands for.
#[derive(Clone, Copy)]
enum DollarTarget<'a> {
    /// A named variable; the occurrence keeps its own type and span.
    Name(&'a str),
    /// An arbitrary value expression (an element, field or payload).
    Value(&'a E::EExpr),
}

/// One substitution: replace free occurrences of `placeholder` by `target`
/// without letting a binder inside the expression capture a name the target
/// mentions.
#[derive(Clone, Copy)]
struct Subst<'a> {
    placeholder: &'a str,
    target: DollarTarget<'a>,
    /// Set to the binder name when capture could not be avoided by renaming.
    captured: &'a std::cell::RefCell<Option<String>>,
}

impl Subst<'_> {
    /// Variable names the target mentions.
    fn target_names(&self) -> Vec<String> {
        fn collect(expr: &E::EExpr, names: &mut Vec<String>) {
            match expr {
                E::EExpr::Var(_, name, _) => names.push(name.clone()),
                E::EExpr::Index(_, base, index, _) => {
                    collect(base, names);
                    collect(index, names);
                }
                E::EExpr::Field(_, base, _, _) => collect(base, names),
                _ => {}
            }
        }
        match self.target {
            DollarTarget::Name(name) => vec![name.to_owned()],
            DollarTarget::Value(value) => {
                let mut names = Vec::new();
                collect(value, &mut names);
                names
            }
        }
    }
}

/// Whether this node itself binds `name` for (part of) its subexpressions.
/// Quantifiers are handled separately by renaming.
fn node_binds(expr: &E::EExpr, name: &str) -> bool {
    match expr {
        E::EExpr::Let(bindings, _, _) => bindings.iter().any(|(bound, _, _)| bound == name),
        E::EExpr::Lam(params, _, _, _) => params.iter().any(|(param, _)| param == name),
        E::EExpr::Match(_, arms, _) => arms
            .iter()
            .any(|(pattern, _, _)| pattern_binds_elab_var(pattern, name)),
        E::EExpr::Choose(_, var, _, _, _)
        | E::EExpr::VarDecl(var, _, _, _, _)
        | E::EExpr::Aggregate(_, _, var, _, _, _, _) => var == name,
        E::EExpr::SetComp(_, _, binder, _, _, _, _) => binder.binds(name),
        E::EExpr::RelComp(_, _, bindings, _, _) => {
            bindings.iter().any(|binding| binding.var == name)
        }
        _ => false,
    }
}

/// Substitute `$` with a value expression. A plain variable keeps the
/// established renaming form. `captured` reports a binder that would have
/// captured the value and could not be renamed.
fn subst_dollar_value(
    value: &E::EExpr,
    expr: &E::EExpr,
    captured: &std::cell::RefCell<Option<String>>,
) -> E::EExpr {
    let target = match value {
        E::EExpr::Var(_, name, _) => DollarTarget::Name(name),
        _ => DollarTarget::Value(value),
    };
    subst_dollar(
        Subst {
            placeholder: "$",
            target,
            captured,
        },
        expr,
    )
}

fn subst_dollar(name: Subst<'_>, expr: &E::EExpr) -> E::EExpr {
    // A quantifier that binds a name the target mentions is renamed first,
    // so the substituted value is never read as the quantified variable.
    if let E::EExpr::Quant(ty, quant, var, domain_ty, body, span) = expr {
        if var != name.placeholder && name.target_names().iter().any(|n| n == var) {
            let fresh = format!("$bound_{var}");
            let renamed_body = subst_dollar(
                Subst {
                    placeholder: var,
                    target: DollarTarget::Name(&fresh),
                    captured: name.captured,
                },
                body,
            );
            let renamed = E::EExpr::Quant(
                ty.clone(),
                *quant,
                fresh,
                domain_ty.clone(),
                Box::new(renamed_body),
                *span,
            );
            return subst_dollar(name, &renamed);
        }
    }
    // Other binders are not renamed: report the capture instead of
    // producing a predicate about the wrong variable.
    for mentioned in name.target_names() {
        if mentioned != name.placeholder && node_binds(expr, &mentioned) {
            name.captured.borrow_mut().get_or_insert(mentioned);
        }
    }
    match expr {
        E::EExpr::Var(ty, n, sp) if n == name.placeholder => match name.target {
            DollarTarget::Name(name) => E::EExpr::Var(ty.clone(), name.to_owned(), *sp),
            DollarTarget::Value(value) => value.clone(),
        },
        E::EExpr::Lit(_, _, _)
        | E::EExpr::Var(_, _, _)
        | E::EExpr::Qual(_, _, _, _)
        | E::EExpr::Sorry(_)
        | E::EExpr::Todo(_) => expr.clone(),
        E::EExpr::Field(ty, inner, field, span) => E::EExpr::Field(
            ty.clone(),
            Box::new(subst_dollar(name, inner)),
            field.clone(),
            *span,
        ),
        E::EExpr::Prime(ty, inner, span) => {
            E::EExpr::Prime(ty.clone(), Box::new(subst_dollar(name, inner)), *span)
        }
        E::EExpr::BinOp(ty, op, a, b, sp) => E::EExpr::BinOp(
            ty.clone(),
            *op,
            Box::new(subst_dollar(name, a)),
            Box::new(subst_dollar(name, b)),
            *sp,
        ),
        E::EExpr::UnOp(ty, op, inner, span) => {
            E::EExpr::UnOp(ty.clone(), *op, Box::new(subst_dollar(name, inner)), *span)
        }
        E::EExpr::Call(ty, func, args, span) => E::EExpr::Call(
            ty.clone(),
            Box::new(subst_dollar(name, func)),
            args.iter().map(|arg| subst_dollar(name, arg)).collect(),
            *span,
        ),
        E::EExpr::CallR(ty, func, args, refs, span) => E::EExpr::CallR(
            ty.clone(),
            Box::new(subst_dollar(name, func)),
            args.iter().map(|arg| subst_dollar(name, arg)).collect(),
            refs.iter()
                .map(|reference| subst_dollar(name, reference))
                .collect(),
            *span,
        ),
        E::EExpr::Quant(ty, quant, var, domain_ty, body, span) => E::EExpr::Quant(
            ty.clone(),
            *quant,
            var.clone(),
            domain_ty.clone(),
            if var == name.placeholder {
                body.clone()
            } else {
                Box::new(subst_dollar(name, body))
            },
            *span,
        ),
        E::EExpr::Always(ty, inner, span) => {
            E::EExpr::Always(ty.clone(), Box::new(subst_dollar(name, inner)), *span)
        }
        E::EExpr::Eventually(ty, inner, span) => {
            E::EExpr::Eventually(ty.clone(), Box::new(subst_dollar(name, inner)), *span)
        }
        E::EExpr::Until(ty, left, right, span) => E::EExpr::Until(
            ty.clone(),
            Box::new(subst_dollar(name, left)),
            Box::new(subst_dollar(name, right)),
            *span,
        ),
        E::EExpr::Historically(ty, inner, span) => {
            E::EExpr::Historically(ty.clone(), Box::new(subst_dollar(name, inner)), *span)
        }
        E::EExpr::Once(ty, inner, span) => {
            E::EExpr::Once(ty.clone(), Box::new(subst_dollar(name, inner)), *span)
        }
        E::EExpr::Previously(ty, inner, span) => {
            E::EExpr::Previously(ty.clone(), Box::new(subst_dollar(name, inner)), *span)
        }
        E::EExpr::Since(ty, left, right, span) => E::EExpr::Since(
            ty.clone(),
            Box::new(subst_dollar(name, left)),
            Box::new(subst_dollar(name, right)),
            *span,
        ),
        E::EExpr::Assert(ty, inner, local_domain, span) => E::EExpr::Assert(
            ty.clone(),
            Box::new(subst_dollar(name, inner)),
            local_domain.clone(),
            *span,
        ),
        E::EExpr::Assume(ty, inner, span) => {
            E::EExpr::Assume(ty.clone(), Box::new(subst_dollar(name, inner)), *span)
        }
        E::EExpr::Assign(ty, left, right, span) => E::EExpr::Assign(
            ty.clone(),
            Box::new(subst_dollar(name, left)),
            Box::new(subst_dollar(name, right)),
            *span,
        ),
        E::EExpr::NamedPair(ty, pair_name, inner, span) => E::EExpr::NamedPair(
            ty.clone(),
            pair_name.clone(),
            Box::new(subst_dollar(name, inner)),
            *span,
        ),
        E::EExpr::Seq(ty, left, right, span) => E::EExpr::Seq(
            ty.clone(),
            Box::new(subst_dollar(name, left)),
            Box::new(subst_dollar(name, right)),
            *span,
        ),
        E::EExpr::SameStep(ty, left, right, span) => E::EExpr::SameStep(
            ty.clone(),
            Box::new(subst_dollar(name, left)),
            Box::new(subst_dollar(name, right)),
            *span,
        ),
        E::EExpr::Let(bindings, body, span) => {
            let mut shadowed = false;
            let bindings = bindings
                .iter()
                .map(|(binding_name, ty, value)| {
                    let value = if shadowed {
                        value.clone()
                    } else {
                        subst_dollar(name, value)
                    };
                    if binding_name == name.placeholder {
                        shadowed = true;
                    }
                    (binding_name.clone(), ty.clone(), value)
                })
                .collect();
            E::EExpr::Let(
                bindings,
                if shadowed {
                    body.clone()
                } else {
                    Box::new(subst_dollar(name, body))
                },
                *span,
            )
        }
        E::EExpr::Lam(params, ret_ty, body, span) => E::EExpr::Lam(
            params.clone(),
            ret_ty.clone(),
            if params.iter().any(|(param, _)| param == name.placeholder) {
                body.clone()
            } else {
                Box::new(subst_dollar(name, body))
            },
            *span,
        ),
        E::EExpr::Unresolved(unresolved, span) if unresolved == name.placeholder => {
            match name.target {
                DollarTarget::Name(name) => E::EExpr::Unresolved(name.to_owned(), *span),
                DollarTarget::Value(value) => value.clone(),
            }
        }
        E::EExpr::Unresolved(_, _) => expr.clone(),
        E::EExpr::TupleLit(ty, elements, span) => E::EExpr::TupleLit(
            ty.clone(),
            elements
                .iter()
                .map(|element| subst_dollar(name, element))
                .collect(),
            *span,
        ),
        E::EExpr::In(ty, left, right, span) => E::EExpr::In(
            ty.clone(),
            Box::new(subst_dollar(name, left)),
            Box::new(subst_dollar(name, right)),
            *span,
        ),
        E::EExpr::Card(ty, inner, span) => {
            E::EExpr::Card(ty.clone(), Box::new(subst_dollar(name, inner)), *span)
        }
        E::EExpr::Pipe(ty, left, right, span) => E::EExpr::Pipe(
            ty.clone(),
            Box::new(subst_dollar(name, left)),
            Box::new(subst_dollar(name, right)),
            *span,
        ),
        E::EExpr::Match(scrutinee, arms, span) => E::EExpr::Match(
            Box::new(subst_dollar(name, scrutinee)),
            arms.iter()
                .map(|(pattern, guard, body)| {
                    if pattern_binds_elab_var(pattern, name.placeholder) {
                        (pattern.clone(), guard.clone(), body.clone())
                    } else {
                        (
                            pattern.clone(),
                            guard.as_ref().map(|guard| subst_dollar(name, guard)),
                            subst_dollar(name, body),
                        )
                    }
                })
                .collect(),
            *span,
        ),
        E::EExpr::Choose(ty, var, domain_ty, filter, span) => E::EExpr::Choose(
            ty.clone(),
            var.clone(),
            domain_ty.clone(),
            if var == name.placeholder {
                filter.clone()
            } else {
                filter
                    .as_ref()
                    .map(|filter| Box::new(subst_dollar(name, filter)))
            },
            *span,
        ),
        E::EExpr::MapUpdate(ty, map, key, value, span) => E::EExpr::MapUpdate(
            ty.clone(),
            Box::new(subst_dollar(name, map)),
            Box::new(subst_dollar(name, key)),
            Box::new(subst_dollar(name, value)),
            *span,
        ),
        E::EExpr::Index(ty, map, key, span) => E::EExpr::Index(
            ty.clone(),
            Box::new(subst_dollar(name, map)),
            Box::new(subst_dollar(name, key)),
            *span,
        ),
        E::EExpr::SetComp(ty, projection, binder, domain_ty, source, filter, span) => {
            let source = source
                .as_ref()
                .map(|source| Box::new(subst_dollar(name, source)));
            let shadows_dollar = binder.binds(name.placeholder);
            E::EExpr::SetComp(
                ty.clone(),
                if shadows_dollar {
                    projection.clone()
                } else {
                    projection
                        .as_ref()
                        .map(|projection| Box::new(subst_dollar(name, projection)))
                },
                binder.clone(),
                domain_ty.clone(),
                source,
                Box::new(if shadows_dollar {
                    filter.as_ref().clone()
                } else {
                    subst_dollar(name, filter)
                }),
                *span,
            )
        }
        E::EExpr::RelComp(ty, projection, bindings, filter, span) => {
            let mut shadowed = false;
            let bindings = bindings
                .iter()
                .map(|binding| {
                    let source = if shadowed {
                        binding.source.clone()
                    } else {
                        binding
                            .source
                            .as_ref()
                            .map(|source| Box::new(subst_dollar(name, source)))
                    };
                    if binding.var == name.placeholder {
                        shadowed = true;
                    }
                    E::ERelCompBinding {
                        var: binding.var.clone(),
                        domain: binding.domain.clone(),
                        source,
                    }
                })
                .collect();
            E::EExpr::RelComp(
                ty.clone(),
                if shadowed {
                    projection.clone()
                } else {
                    Box::new(subst_dollar(name, projection))
                },
                bindings,
                if shadowed {
                    filter.clone()
                } else {
                    Box::new(subst_dollar(name, filter))
                },
                *span,
            )
        }
        E::EExpr::SetLit(ty, elements, span) => E::EExpr::SetLit(
            ty.clone(),
            elements
                .iter()
                .map(|element| subst_dollar(name, element))
                .collect(),
            *span,
        ),
        E::EExpr::SeqLit(ty, elements, span) => E::EExpr::SeqLit(
            ty.clone(),
            elements
                .iter()
                .map(|element| subst_dollar(name, element))
                .collect(),
            *span,
        ),
        E::EExpr::MapLit(ty, entries, span) => E::EExpr::MapLit(
            ty.clone(),
            entries
                .iter()
                .map(|(key, value)| (subst_dollar(name, key), subst_dollar(name, value)))
                .collect(),
            *span,
        ),
        E::EExpr::QualCall(ty, qualifier, func, args, span) => E::EExpr::QualCall(
            ty.clone(),
            qualifier.clone(),
            func.clone(),
            args.iter().map(|arg| subst_dollar(name, arg)).collect(),
            *span,
        ),
        E::EExpr::Block(expressions, span) => E::EExpr::Block(
            expressions
                .iter()
                .map(|expression| subst_dollar(name, expression))
                .collect(),
            *span,
        ),
        E::EExpr::VarDecl(var, ty, init, rest, span) => E::EExpr::VarDecl(
            var.clone(),
            ty.clone(),
            Box::new(subst_dollar(name, init)),
            if var == name.placeholder {
                rest.clone()
            } else {
                Box::new(subst_dollar(name, rest))
            },
            *span,
        ),
        E::EExpr::While(cond, contracts, body, span) => E::EExpr::While(
            Box::new(subst_dollar(name, cond)),
            contracts
                .iter()
                .map(|contract| subst_dollar_elab_contract(name, contract))
                .collect(),
            Box::new(subst_dollar(name, body)),
            *span,
        ),
        E::EExpr::IfElse(cond, then_body, else_body, span) => E::EExpr::IfElse(
            Box::new(subst_dollar(name, cond)),
            Box::new(subst_dollar(name, then_body)),
            else_body
                .as_ref()
                .map(|else_body| Box::new(subst_dollar(name, else_body))),
            *span,
        ),
        E::EExpr::Aggregate(ty, kind, var, domain_ty, body, in_filter, span) => {
            E::EExpr::Aggregate(
                ty.clone(),
                *kind,
                var.clone(),
                domain_ty.clone(),
                if var == name.placeholder {
                    body.clone()
                } else {
                    Box::new(subst_dollar(name, body))
                },
                if var == name.placeholder {
                    in_filter.clone()
                } else {
                    in_filter
                        .as_ref()
                        .map(|in_filter| Box::new(subst_dollar(name, in_filter)))
                },
                *span,
            )
        }
        E::EExpr::Saw(ty, system, event, args, span) => E::EExpr::Saw(
            ty.clone(),
            system.clone(),
            event.clone(),
            args.iter()
                .map(|arg| arg.as_ref().map(|arg| Box::new(subst_dollar(name, arg))))
                .collect(),
            *span,
        ),
        E::EExpr::CtorRecord(ty, qualifier, ctor, fields, span) => E::EExpr::CtorRecord(
            ty.clone(),
            qualifier.clone(),
            ctor.clone(),
            fields
                .iter()
                .map(|(field, value)| (field.clone(), subst_dollar(name, value)))
                .collect(),
            *span,
        ),
        E::EExpr::StructCtor(ty, struct_name, fields, span) => E::EExpr::StructCtor(
            ty.clone(),
            struct_name.clone(),
            fields
                .iter()
                .map(|(field, value)| (field.clone(), subst_dollar(name, value)))
                .collect(),
            *span,
        ),
    }
}

fn subst_dollar_elab_contract(name: Subst<'_>, contract: &E::EContract) -> E::EContract {
    match contract {
        E::EContract::Requires(expr) => E::EContract::Requires(subst_dollar(name, expr)),
        E::EContract::Ensures(expr) => E::EContract::Ensures(subst_dollar(name, expr)),
        E::EContract::Invariant(expr) => E::EContract::Invariant(subst_dollar(name, expr)),
        E::EContract::Decreases { measures, star } => E::EContract::Decreases {
            measures: measures
                .iter()
                .map(|measure| subst_dollar(name, measure))
                .collect(),
            star: *star,
        },
    }
}

fn pattern_binds_elab_var(pattern: &E::EPattern, name: &str) -> bool {
    match pattern {
        E::EPattern::Var(var) => var == name,
        E::EPattern::Ctor(_, fields) => fields
            .iter()
            .any(|(_, pattern)| pattern_binds_elab_var(pattern, name)),
        E::EPattern::Wild => false,
        E::EPattern::Or(left, right) => {
            pattern_binds_elab_var(left, name) || pattern_binds_elab_var(right, name)
        }
    }
}

/// Lower a list of expression references (not owned) to a conjunction guard.
fn lower_guard_refs(reqs: &[&E::EExpr], ctx: &LowerCtx<'_>) -> IRExpr {
    match reqs {
        [] => IRExpr::Lit {
            ty: IRType::Bool,
            value: LitVal::Bool { value: true },
            span: None,
        },
        [e] => lower_expr(e, ctx),
        [e, rest @ ..] => IRExpr::BinOp {
            op: "OpAnd".to_owned(),
            left: Box::new(lower_expr(e, ctx)),
            right: Box::new(lower_guard_refs(rest, ctx)),
            ty: IRType::Bool,
            span: None,
        },
    }
}

fn extract_updates(body: &[E::EExpr], ctx: &LowerCtx<'_>) -> Vec<IRUpdate> {
    // Sema's `check_action_bodies_supported` rejects any entity action
    // body statement that is not a top-level `Assign(Prime(Var), rhs)`
    // before lowering runs, so by this point every statement is a
    // supported primed field update. The projection below is therefore a
    // defensive backstop — it never silently drops a reachable mutation.
    body.iter()
        // abide-audit: allow-silent-fallback -- statements are pre-gated by sema check_action_bodies_supported; this only projects the already-validated primed-update shape
        .filter_map(|e| {
            if let E::EExpr::Assign(_, lhs, rhs, _) = e {
                if let E::EExpr::Prime(_, inner, _) = lhs.as_ref() {
                    if let E::EExpr::Var(_, field, _) = inner.as_ref() {
                        return Some(IRUpdate {
                            field: field.clone(),
                            value: lower_expr(rhs, ctx),
                        });
                    }
                }
            }
            None
        })
        .collect()
}

// ── Verification ─────────────────────────────────────────────────────

fn lower_verify(
    ev: &E::EVerify,
    aliases: &std::collections::HashMap<String, String>,
    ctx: &LowerCtx<'_>,
) -> IRVerify {
    // derive systems from let bindings. The system
    // list records which systems are in scope; entity pool sizing is
    // driven by the per-store `IRStoreDecl` entries, not by a collapsed
    // max(hi) on the system.
    let mut systems = Vec::new();
    for lb in &ev.let_bindings {
        let sys_name = canonical(aliases, &lb.system_type).to_owned();
        systems.push(IRVerifySystem {
            instance: Some(lb.name.clone()),
            name: sys_name,
            lo: 0,
            hi: 1, // placeholder — real bounds come from stores
        });
    }
    // Populate per-store bounds so compute_verify_scope can size each
    // entity type independently.
    let mut stores: Vec<crate::ir::types::IRStoreDecl> = ev
        .stores
        .iter()
        .map(|s| crate::ir::types::IRStoreDecl {
            name: s.name.clone(),
            entity_type: canonical(aliases, &s.entity_type).to_owned(),
            lo: s.lo,
            hi: s.hi,
        })
        .collect();
    stores.extend(
        ev.proc_bounds
            .iter()
            .map(|p| crate::ir::types::IRStoreDecl {
                name: format!("__abide_procbound__{}__{}", p.system_type, p.proc),
                entity_type: format!(
                    "__abide_procinst__{}__{}",
                    canonical(aliases, &p.system_type),
                    p.proc
                ),
                lo: p.lo,
                hi: p.hi,
            }),
    );
    IRVerify {
        name: ev.name.clone(),
        depth: ev.depth,
        systems,
        stores,
        assumption_set: crate::ir::types::IRAssumptionSet::from_elab(&ev.assumption_set),
        activations: ev
            .activations
            .iter()
            .map(|a| crate::ir::types::IRActivation {
                instances: a.instances.clone(),
                store_name: a.store_name.clone(),
            })
            .collect(),
        initial_constraints: ev
            .initial_constraints
            .iter()
            .map(|e| lower_expr(e, ctx))
            .collect(),
        asserts: ev.asserts.iter().map(|e| lower_expr(e, ctx)).collect(),
        span: ev.span,
        file: ev.file.clone(),
        returns: ev
            .returns
            .iter()
            .map(|event| super::types::IRCommandRef {
                instance: event.instance.clone(),
                system: event.system.clone(),
                command: event.command.clone(),
            })
            .collect(),
    }
}

fn lower_theorem(
    et: &E::ETheorem,
    under_blocks: &[E::EUnderBlock],
    systems: &[super::types::IRSystem],
    aliases: &std::collections::HashMap<String, String>,
    ctx: &LowerCtx<'_>,
) -> IRTheorem {
    use abide_syntax::ast::AssumeItem;
    let targets: Vec<_> = et
        .targets
        .iter()
        .map(|t| canonical(aliases, t).to_owned())
        .collect();
    let inherited = et
        .enclosing_under_idx
        .and_then(|index| under_blocks.get(index));
    let items = inherited
        .into_iter()
        .flat_map(|block| &block.items)
        .chain(et.assume_block.iter().flat_map(|block| &block.items));
    let mut stores = Vec::<super::types::IRStoreDecl>::new();
    let mut bindings = std::collections::HashMap::new();
    for item in items {
        match item {
            AssumeItem::Store(store) => {
                let entity = canonical(aliases, &store.entity_type);
                // The induction encoder shares a pool by entity type. Distinct
                // stores of the same type need explicit transition routing.
                if store.lo < 0
                    || store.lo > store.hi
                    || usize::try_from(store.hi).is_err()
                    || stores
                        .iter()
                        .any(|s| s.name == store.name || s.entity_type == entity)
                {
                    ctx.push_error(format!("theorem requires valid bounds and one distinct store per entity type for `{}`", store.name), Some(store.span));
                    continue;
                }
                stores.push(super::types::IRStoreDecl {
                    name: store.name.clone(),
                    entity_type: entity.to_owned(),
                    lo: store.lo,
                    hi: store.hi,
                });
            }
            AssumeItem::Let(binding) => {
                let target = canonical(aliases, &binding.system_type);
                if !targets.iter().any(|name| name == target)
                    || bindings.insert(target, binding).is_some()
                {
                    ctx.push_error(
                        format!("theorem requires one binding per selected system `{target}`"),
                        Some(binding.span),
                    );
                }
            }
            AssumeItem::Activate(_) | AssumeItem::Constraint { .. } => {
                ctx.push_error(
                    "theorem initial predicates and activations are unsupported".into(),
                    et.span,
                );
            }
            _ => {}
        }
    }
    if !stores.is_empty() || !bindings.is_empty() {
        for system in systems
            .iter()
            .filter(|system| targets.contains(&system.name))
        {
            let binding = bindings.get(system.name.as_str());
            if binding.is_some_and(|b| b.fields.len() != system.store_params.len()) {
                ctx.push_error(
                    format!("incomplete or extra store bindings for `{}`", system.name),
                    et.span,
                );
            }
            for param in &system.store_params {
                let name = match binding {
                    Some(b) => b
                        .fields
                        .iter()
                        .find(|(field, _)| field == &param.name)
                        .map(|(_, name)| name),
                    None => Some(&param.name),
                };
                if !stores.iter().any(|s| {
                    Some(&s.name) == name
                        && s.entity_type == param.entity_type
                        && param.lo.is_none_or(|lo| s.lo >= lo)
                        && param.hi.is_none_or(|hi| s.hi <= hi)
                }) {
                    ctx.push_error(
                        format!(
                            "missing or incompatible theorem store for `{}::{}`",
                            system.name, param.name
                        ),
                        et.span,
                    );
                }
            }
        }
    }
    IRTheorem {
        name: et.name.clone(),
        systems: targets,
        stores,
        assumption_set: crate::ir::types::IRAssumptionSet::from_elab(&et.assumption_set),
        invariants: et.invariants.iter().map(|e| lower_expr(e, ctx)).collect(),
        shows: et.shows.iter().map(|e| lower_expr(e, ctx)).collect(),
        by_file: et.by_file.clone(),
        by_lemmas: et.by_lemmas.iter().map(|r| r.segments.join("::")).collect(),
        span: et.span,
        file: et.file.clone(),
    }
}

fn lower_axiom(ea: &E::EAxiom, ctx: &LowerCtx<'_>) -> IRAxiom {
    IRAxiom {
        name: ea.name.clone(),
        body: lower_expr(&ea.body, ctx),
        by_file: ea.by_file.clone(),
        span: ea.span,
        file: ea.file.clone(),
    }
}

fn lower_lemma(el: &E::ELemma, ctx: &LowerCtx<'_>) -> IRLemma {
    IRLemma {
        name: el.name.clone(),
        assumption_set: crate::ir::types::IRAssumptionSet::from_elab(&el.assumption_set),
        body: el.body.iter().map(|e| lower_expr(e, ctx)).collect(),
        span: el.span,
        file: el.file.clone(),
    }
}

fn lower_scene(
    es: &E::EScene,
    aliases: &std::collections::HashMap<String, String>,
    ctx: &LowerCtx<'_>,
) -> IRScene {
    let (actions, assumes): (Vec<_>, Vec<_>) = es
        .whens
        .iter()
        .partition(|w| !matches!(w, E::ESceneWhen::Assume(_)));
    let events: Vec<_> = actions
        .iter()
        .map(|w| lower_scene_action(w, aliases, ctx))
        .collect();
    let mut ordering: Vec<_> = assumes
        .iter()
        // abide-audit: allow-silent-fallback -- iterator intentionally projects supported variants and drops nonmatching shapes
        .filter_map(|w| match w {
            E::ESceneWhen::Assume(e) => Some(lower_expr(e, ctx)),
            E::ESceneWhen::Action { .. } => None,
        })
        .collect();
    if ordering.is_empty() {
        if let Some(textual_ordering) = lower_scene_textual_ordering(&events) {
            ordering.push(textual_ordering);
        }
    }

    // derive systems from let bindings.
    let systems: Vec<String> = es
        .let_bindings
        .iter()
        .map(|lb| canonical(aliases, &lb.system_type).to_owned())
        .collect();

    IRScene {
        query_bindings: vec![],
        system_aliases: es
            .let_bindings
            .iter()
            .map(|lb| {
                (
                    lb.name.clone(),
                    canonical(aliases, &lb.system_type).to_owned(),
                )
            })
            .collect(),
        name: es.name.clone(),
        systems,
        stores: es
            .stores
            .iter()
            .map(|s| crate::ir::types::IRStoreDecl {
                name: s.name.clone(),
                entity_type: canonical(aliases, &s.entity_type).to_owned(),
                lo: s.lo,
                hi: s.hi,
            })
            .collect(),
        givens: es
            .givens
            .iter()
            .map(|g| lower_given(g, aliases, ctx))
            .collect(),
        events,
        ordering,
        assertions: es.thens.iter().map(|e| lower_expr(e, ctx)).collect(),
        given_constraints: es
            .given_constraints
            .iter()
            .map(|e| lower_expr(e, ctx))
            .collect(),
        activations: es
            .activations
            .iter()
            .map(|a| crate::ir::types::IRActivation {
                instances: a.instances.clone(),
                store_name: a.store_name.clone(),
            })
            .collect(),
        span: es.span,
        file: es.file.clone(),
    }
}

fn query_receivers<'a>(expr: &'a IRExpr, receivers: &mut std::collections::HashSet<&'a str>) {
    if let IRExpr::Var { name, .. } = expr {
        if let Some((alias, _)) = name
            .strip_prefix(abide_core::operation::SCENE_QUERY_PREFIX)
            .and_then(|path| path.split_once("::"))
        {
            receivers.insert(alias);
        }
    }
    expr.for_each_child(&mut |child| query_receivers(child, receivers));
}

/// Apply simultaneous, lexical renames to the free names of a definition.
pub fn rename_free_names(
    expr: &IRExpr,
    names: &std::collections::HashMap<String, String>,
    bound: &std::collections::HashSet<String>,
) -> IRExpr {
    qualify::qualify_query_vars_scoped(expr, names, bound)
}

/// Simple nullary queries can also execute in process scenes. Keep their
/// field reads on the replica and leave other calls for checked expansion.
fn inline_scene_queries(scene: &mut IRScene, systems: &[crate::ir::types::IRSystem]) {
    let aliases = scene.system_aliases.clone();
    for assertion in &mut scene.assertions {
        inline_queries(assertion, &aliases, systems);
    }
}

fn inline_queries(
    expr: &mut IRExpr,
    aliases: &std::collections::BTreeMap<String, String>,
    systems: &[crate::ir::types::IRSystem],
) {
    if let Some((alias, member)) = expr
        .nullary_callee()
        .and_then(|name| name.strip_prefix(abide_core::operation::SCENE_QUERY_PREFIX))
        .and_then(|path| path.split_once("::"))
    {
        if let Some(system) = aliases
            .get(alias)
            .and_then(|owner| systems.iter().find(|s| s.name == *owner))
        {
            if let Some(query) = system
                .queries
                .iter()
                .find(|q| q.name == member && q.params.is_empty() && q.requires.is_empty())
            {
                let target = IRExpr::Var {
                    name: alias.to_owned(),
                    ty: IRType::Int,
                    span: None,
                };
                if let Some(body) = through_alias(&query.body, &target, system) {
                    *expr = body;
                }
            }
        }
        return;
    }
    if let IRExpr::Field {
        expr: target,
        field,
        ..
    } = expr
    {
        if let IRExpr::Var { name, .. } = target.as_ref() {
            if let Some(system) = aliases
                .get(name)
                .and_then(|system| systems.iter().find(|s| s.name == *system))
            {
                let query = system
                    .queries
                    .iter()
                    .find(|q| q.name == *field && q.params.is_empty() && q.requires.is_empty());
                if let (false, Some(query)) =
                    (system.fields.iter().any(|f| f.name == *field), query)
                {
                    if let Some(body) = through_alias(&query.body, target, system) {
                        *expr = body;
                    }
                }
                return;
            }
        }
    }
    match expr {
        IRExpr::BinOp { left, right, .. } => {
            inline_queries(left, aliases, systems);
            inline_queries(right, aliases, systems);
        }
        IRExpr::UnOp { operand, .. } => inline_queries(operand, aliases, systems),
        _ => {}
    }
}

fn through_alias(
    body: &IRExpr,
    alias: &IRExpr,
    system: &crate::ir::types::IRSystem,
) -> Option<IRExpr> {
    Some(match body {
        IRExpr::Var { name, ty, span } => {
            let field = match name.rsplit_once("::") {
                Some((owner, field)) if owner == system.name => field,
                Some(_) => return None,
                None => name.as_str(),
            };
            let stored = system.fields.iter().find(|f| f.name == field)?;
            IRExpr::Field {
                expr: Box::new(alias.clone()),
                field: stored.name.clone(),
                ty: ty.clone(),
                span: *span,
            }
        }
        IRExpr::Lit { .. } => body.clone(),
        IRExpr::BinOp {
            op,
            left,
            right,
            ty,
            span,
        } => IRExpr::BinOp {
            op: op.clone(),
            left: Box::new(through_alias(left, alias, system)?),
            right: Box::new(through_alias(right, alias, system)?),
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
            operand: Box::new(through_alias(operand, alias, system)?),
            ty: ty.clone(),
            span: *span,
        },
        _ => return None,
    })
}

fn lower_scene_textual_ordering(events: &[IRSceneEvent]) -> Option<IRExpr> {
    let mut vars = events.iter().map(|event| IRExpr::Var {
        ty: IRType::Bool,
        name: event.var.clone(),
        span: None,
    });
    let first = vars.next()?;
    vars.next().map(|second| {
        vars.fold(
            IRExpr::BinOp {
                ty: IRType::Bool,
                op: "OpSeq".to_owned(),
                left: Box::new(first),
                right: Box::new(second),
                span: None,
            },
            |left, right| IRExpr::BinOp {
                ty: IRType::Bool,
                op: "OpSeq".to_owned(),
                left: Box::new(left),
                right: Box::new(right),
                span: None,
            },
        )
    })
}

fn lower_given(
    g: &E::ESceneGiven,
    aliases: &std::collections::HashMap<String, String>,
    ctx: &LowerCtx<'_>,
) -> IRSceneGiven {
    let constraint = match &g.condition {
        Some(e) => lower_expr(e, ctx),
        None => IRExpr::Lit {
            ty: IRType::Bool,
            value: LitVal::Bool { value: true },
            span: None,
        },
    };
    IRSceneGiven {
        var: g.var.clone(),
        entity: canonical(aliases, &g.entity_type).to_owned(),
        store_name: g.store_name.clone(),
        constraint,
    }
}

fn lower_scene_action(
    w: &E::ESceneWhen,
    aliases: &std::collections::HashMap<String, String>,
    ctx: &LowerCtx<'_>,
) -> IRSceneEvent {
    match w {
        E::ESceneWhen::Action {
            instance,
            store_bindings,
            var,
            system,
            event,
            args,
            card,
        } => IRSceneEvent {
            instance: Some(instance.clone()),
            store_bindings: store_bindings.clone(),
            var: var.clone(),
            system: canonical(aliases, system).to_owned(),
            event: event.clone(),
            args: args.iter().map(|a| lower_expr(a, ctx)).collect(),
            cardinality: card_from_text(card.as_deref()),
        },
        E::ESceneWhen::Assume(_) => unreachable!("assumes partitioned out"),
    }
}

#[cfg(test)]
mod tests;

/// Caller contracts of defined operations are verification obligations
/// (abide-69cg.6); routes that cannot check them reject them themselves.
fn check_operation_capability(
    kind: abide_core::operation::OperationBodyKind,
    unchecked_contracts: bool,
    span: Option<crate::span::Span>,
    ctx: &LowerCtx<'_>,
) {
    if ctx.mode == CompileMode::Execution {
        return;
    }
    if kind == abide_core::operation::OperationBodyKind::Process
        && !ctx.mode.admits_process_bodies()
    {
        ctx.push_error("interleavable process bodies are not yet supported; use `= { ... }` only if the operation is intended to be atomic".to_owned(), span);
    }
    if unchecked_contracts {
        ctx.push_error("caller contracts (`requires`) on interface or extern command signatures are not yet supported".to_owned(), span);
    }
}

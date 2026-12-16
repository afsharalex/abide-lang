//! Pass 2: Resolve names to fully-qualified references.
//!
//! Resolves `TyUnresolved` references to actual types from the environment.
//! Resolves constructor names (e.g., `EVar "Pending"` → constructor of `OrderStatus`).

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};

use super::env::Env;
use super::error::{ElabError, ErrorKind};
use super::types::{
    BuiltinTy, EContract, EEventAction, EExpr, ELetBinding, EMatchArm, EMatchScrutinee, EProc,
    EProcDepCond, EProcEdge, EProcNode, EProcUse, EQuerySig, ESceneWhen, EStoreDecl, ESystem,
    GenericTypeDef, Literal, Ty, VariantFieldsMap,
};
use crate::ast::UseDecl;

mod expr;
mod modules;
use expr::{collect_epattern_vars, resolve_expr, resolve_expr_with_expected_type};
mod collection;
mod monomorphize;
use monomorphize::{
    collect_all_param_uses, format_mono_name, monomorphize_generics, monomorphize_inline,
};
mod constructor;
use constructor::resolve_ctor_type_from_context;
mod assumptions;
use assumptions::{resolve_assumption_sets, resolve_by_lemmas_subset_containment};
pub(crate) mod validate;
use validate::{
    validate_aggregate_bodies, validate_remaining_type_params, validate_saw_expressions,
    validate_set_comprehension_sources, validate_unresolved_types,
};

/// Namespace snapshot for expression resolution, cloned once from Env.
pub(super) struct Ctx {
    observation_instances: HashMap<String, String>,
    scene_queries: HashMap<(String, String), EQuerySig>,
    // Verify reads name state cells. Scenes keep their own alias/given scope.
    verify_owners: HashMap<String, String>,
    unresolved_scope: Option<String>,
    types: HashMap<String, Ty>,
    functions: HashMap<String, Ty>,
    // A zero-argument fn, unlike a proposition, requires explicit application.
    // Both appear in functions with just their result sort.
    nullary_fns: HashSet<String>,
    missing_calls: RefCell<Vec<ElabError>>,
    constants: HashMap<String, Ty>,
    system_state: HashMap<String, HashMap<String, Ty>>,
    command_returns: HashMap<(String, String), Ty>,
    entities: HashMap<String, crate::elab::types::EEntity>,
    /// Map from entity key (possibly alias) → canonical entity name.
    /// Used by `resolve_ty` to create `Ty::Entity` with canonical names.
    entity_canonical: HashMap<String, String>,
    /// Alias → canonical name map for rewriting aliased references.
    aliases: HashMap<String, String>,
    /// Constructor field info for enums with record variants.
    variant_fields: VariantFieldsMap,
    /// extern command parameter arities, keyed by
    /// `(extern_name, command_name)` → param count. Used to validate
    /// `saw Extern::command(args)` at resolution time.
    event_arities: HashMap<(String, String), usize>,
    /// generic type definitions for monomorphization in resolve_ty.
    generic_types: HashMap<String, GenericTypeDef>,
}

impl Ctx {
    fn report_missing_calls(&self, errors: &mut Vec<ElabError>, file: Option<&str>) {
        for mut error in self.missing_calls.take() {
            error.file = file.map(str::to_owned);
            errors.push(error);
        }
    }

    fn check_bare_name(&self, name: &str, canonical: &str, span: Option<crate::span::Span>) {
        if !self.nullary_fns.contains(canonical)
            || self.constants.contains_key(canonical)
            || self.observation_instances.contains_key(name)
        {
            return;
        }
        // Query inference and expected-type resolution can visit one use more
        // than once. Deduplicate only within its enclosing declaration.
        let mut errors = self.missing_calls.borrow_mut();
        if errors
            .iter()
            .any(|error| error.span == span && error.context == name)
        {
            return;
        }
        let mut error = ElabError::new(
            ErrorKind::UndefinedRef,
            format!("no value named `{name}` in scope. Use `{name}()` to call the function"),
            name,
        )
        .with_help(
            "Zero-argument functions need parentheses even when the call has no preconditions.",
        );
        error.span = span;
        errors.push(error);
    }

    fn set_observation_instances(&mut self, instances: &[ELetBinding]) {
        self.observation_instances = instances
            .iter()
            .map(|binding| {
                (
                    binding.name.clone(),
                    self.canonical_name(&binding.system_type).to_owned(),
                )
            })
            .collect();
    }

    fn set_verify_instances(&mut self, instances: &[ELetBinding]) {
        self.set_observation_instances(instances);
        let mut seen = HashSet::new();
        let repeated: HashSet<_> = self
            .observation_instances
            .values()
            .filter(|ty| !seen.insert(*ty))
            .collect();
        self.verify_owners = self
            .observation_instances
            .iter()
            .map(|(alias, ty)| {
                let owner = if repeated.contains(ty) {
                    abide_core::operation::replica_owner(ty, alias)
                } else {
                    ty.clone()
                };
                (alias.clone(), owner)
            })
            .collect();
    }

    fn from_env(env: &Env) -> Self {
        let entity_canonical: HashMap<String, String> = env
            .entities
            .iter()
            .flat_map(|(key, entity)| {
                [
                    (key.clone(), entity.name.clone()),
                    (entity.name.clone(), entity.name.clone()),
                ]
            })
            .collect();
        let mut event_arities = HashMap::new();
        for ext in env.externs.values() {
            for cmd in &ext.commands {
                event_arities.insert((ext.name.clone(), cmd.name.clone()), cmd.params.len());
            }
        }
        let mut ctx = Self {
            nullary_fns: HashSet::new(),
            missing_calls: RefCell::default(),
            constants: HashMap::new(),
            system_state: HashMap::new(),
            command_returns: HashMap::new(),
            observation_instances: HashMap::new(),
            scene_queries: HashMap::new(),
            verify_owners: HashMap::new(),
            unresolved_scope: None,
            types: env
                .types
                .iter()
                .flat_map(|(key, ty)| {
                    [
                        (key.clone(), ty.clone()),
                        (ty.name().to_owned(), ty.clone()),
                    ]
                })
                .collect(),
            functions: env
                .fns
                .iter()
                .map(|(name, f)| {
                    let ty = f
                        .params
                        .iter()
                        .rev()
                        .fold(f.ret_ty.clone(), |result, (_, param)| {
                            Ty::Fn(Box::new(param.clone()), Box::new(result))
                        });
                    (
                        name.clone(),
                        resolve_ty(&env.types, &entity_canonical, &env.generic_types, &ty),
                    )
                })
                .collect(),
            entities: env
                .entities
                .iter()
                .flat_map(|(key, entity)| {
                    [
                        (key.clone(), entity.clone()),
                        (entity.name.clone(), entity.clone()),
                    ]
                })
                .collect(),
            entity_canonical,
            aliases: env.aliases.clone(),
            variant_fields: env.variant_fields.clone(),
            event_arities,
            generic_types: env
                .generic_types
                .iter()
                .flat_map(|(key, definition)| {
                    [
                        (key.clone(), definition.clone()),
                        (definition.name.clone(), definition.clone()),
                    ]
                })
                .collect(),
        };
        for (name, pred) in &env.preds {
            let ty = pred
                .params
                .iter()
                .rev()
                .fold(Ty::Builtin(BuiltinTy::Bool), |result, (_, param)| {
                    Ty::Fn(Box::new(ctx.resolve_ty(param)), Box::new(result))
                });
            ctx.functions.insert(name.clone(), ty);
        }
        for name in env.props.keys() {
            ctx.functions
                .insert(name.clone(), Ty::Builtin(BuiltinTy::Bool));
        }
        // Infer value sorts without evaluating constants or expanding execution
        // support. At most one dependency edge is propagated per pass. Cycles
        // retain poison and are still rejected by constant expansion downstream.
        for _ in 0..env.consts.len() {
            let inferred = env
                .consts
                .iter()
                .map(|(name, constant)| {
                    (
                        name.clone(),
                        resolve_expr(&ctx, &HashMap::new(), &constant.body).ty(),
                    )
                })
                .collect();
            ctx.constants = inferred;
        }
        // Only diagnose after the speculative constant inference passes.
        ctx.nullary_fns.extend(
            env.fns
                .iter()
                .filter(|(_, f)| f.params.is_empty())
                .map(|(name, _)| name.clone()),
        );
        for (owner, commands) in env
            .systems
            .values()
            .map(|system| (&system.name, &system.commands))
            .chain(
                env.externs
                    .values()
                    .map(|external| (&external.name, &external.commands)),
            )
        {
            for command in commands {
                if let Some(ty) = &command.return_type {
                    ctx.command_returns
                        .insert((owner.clone(), command.name.clone()), ctx.resolve_ty(ty));
                }
            }
        }
        for system in env.systems.values() {
            let mut state: HashMap<_, _> = system
                .fields
                .iter()
                .map(|field| (field.name.clone(), ctx.resolve_ty(&field.ty)))
                .collect();
            for store in &system.store_params {
                state.insert(
                    store.name.clone(),
                    ctx.resolve_ty(&Ty::Store(store.entity_type.clone())),
                );
            }
            for derived in &system.derived_fields {
                state.insert(derived.name.clone(), ctx.resolve_ty(&derived.ty));
            }
            ctx.system_state.insert(system.name.clone(), state);
        }
        ctx
    }

    fn resolve_ty(&self, ty: &Ty) -> Ty {
        resolve_ty(&self.types, &self.entity_canonical, &self.generic_types, ty)
    }

    fn canonical_type_scope<'a>(&'a self, name: &'a str) -> &'a str {
        if let Some(ty) = self.types.get(name) {
            let mut ty = ty;
            while let Ty::Alias(_, inner) | Ty::Refinement(inner, _) = ty {
                ty = inner;
            }
            return ty.name();
        }
        self.generic_types
            .get(name)
            .map_or(name, |definition| definition.name.as_str())
    }

    /// Resolve an alias to its canonical name, or return the name as-is.
    fn canonical_name<'a>(&'a self, name: &'a str) -> &'a str {
        self.aliases.get(name).map_or(name, String::as_str)
    }
}

fn expected_real_ty(ty: &Ty) -> bool {
    match ty {
        Ty::Builtin(BuiltinTy::Real) => true,
        Ty::Alias(_, inner) | Ty::Refinement(inner, _) => expected_real_ty(inner),
        _ => false,
    }
}

fn coerce_int_literal_to_real_if_expected(expr: &mut EExpr, expected: &Ty) {
    if !expected_real_ty(expected) {
        return;
    }
    if let EExpr::Lit(Ty::Builtin(BuiltinTy::Int), Literal::Int(value), span) = expr {
        *expr = EExpr::Lit(
            Ty::Builtin(BuiltinTy::Real),
            Literal::Real(abide_core::real::Real::from_int(*value)),
            *span,
        );
    }
}

fn can_embed_in_real(ty: &Ty) -> bool {
    match ty {
        Ty::Builtin(BuiltinTy::Int | BuiltinTy::Real) => true,
        Ty::Alias(_, inner) | Ty::Refinement(inner, _) => can_embed_in_real(inner),
        _ => false,
    }
}

/// Make mathematical-real value boundaries explicit in the common expression
/// tree. Exact addition of real zero embeds integers without introducing a new
/// surface operator; all proof and execution consumers see the same operation.
fn embed_real_result(expr: &mut EExpr, expected: &Ty) {
    if !expected_real_ty(expected) {
        return;
    }
    match expr {
        EExpr::Let(_, body, _) | EExpr::VarDecl(_, _, _, body, _) => {
            embed_real_result(body, expected)
        }
        EExpr::Block(items, _) => {
            if let Some(last) = items.last_mut() {
                embed_real_result(last, expected);
            }
        }
        EExpr::IfElse(_, yes, no, _) => {
            embed_real_result(yes, expected);
            if let Some(no) = no {
                embed_real_result(no, expected);
            }
        }
        EExpr::Match(_, arms, _) => {
            for (_, _, body) in arms {
                embed_real_result(body, expected);
            }
        }
        EExpr::Lit(Ty::Builtin(BuiltinTy::Int), _, _) => {
            coerce_int_literal_to_real_if_expected(expr, expected)
        }
        EExpr::Lit(Ty::Builtin(BuiltinTy::Real), _, _) => {}
        // Signed real literals already execute in the real domain. Keep their
        // literal form for initial-state evaluators, including the i128 edge.
        EExpr::UnOp(Ty::Builtin(BuiltinTy::Real), super::types::UnOp::Neg, operand, _)
            if matches!(
                operand.as_ref(),
                EExpr::Lit(Ty::Builtin(BuiltinTy::Real), _, _)
            ) => {}
        _ if can_embed_in_real(&expr.ty()) => {
            let span = expr.span();
            let real = Ty::Builtin(BuiltinTy::Real);
            *expr = EExpr::BinOp(
                real.clone(),
                super::types::BinOp::Add,
                Box::new(EExpr::Lit(
                    real,
                    Literal::Real(abide_core::real::Real::from_int(0)),
                    span,
                )),
                Box::new(expr.clone()),
                span,
            );
        }
        _ => {}
    }
}

/// Resolve all names in the collected environment.
pub fn resolve(env: &mut Env) {
    resolve_use_declarations(env);
    modules::canonicalize_declarations(env, env.module_name.clone().as_deref());
    expand_proc_uses(env);
    resolve_proc_bounds(env);
    resolve_all_types(env);
    monomorphize_generics(env);
    resolve_type_refinement_predicates(env);

    let mut ctx = Ctx::from_env(env);
    resolve_entities(env, &ctx);
    resolve_systems(env, &ctx);
    resolve_externs(env, &ctx);
    resolve_interfaces(env, &ctx);
    resolve_verifies(env, &mut ctx);
    resolve_scenes(env, &mut ctx);
    resolve_theorems(env, &ctx);
    resolve_lemmas(env, &ctx);
    resolve_axioms(env, &ctx);
    modules::resolve_functions(env, &ctx);

    // populate normalized `AssumptionSet` from each
    // verify/theorem/lemma's parsed `assume_block`. Runs late so all
    // systems are visible for event-path resolution.
    resolve_assumption_sets(env);

    // subset-containment check for `by L` lemma
    // references on theorems. Runs after `resolve_assumption_sets` so
    // every theorem and lemma has its effective assumption set.
    resolve_by_lemmas_subset_containment(env);

    // validate `saw Extern::command(args)` expressions —
    // check extern path resolves and arity matches.
    validate_saw_expressions(env, &ctx);

    // validate aggregate body types —
    // count body must be bool, sum/product/min/max body must be numeric.
    validate_aggregate_bodies(env);
    validate::validate_nominal_comparisons(env);

    // validate source-less set comprehensions over non-enumerable domains.
    validate_set_comprehension_sources(env);

    // catch any Ty::Param that survived resolution — wrong-arity
    // generics or non-generic types used with type args in expression-level
    // positions (let bindings, lambda params, etc.) that the pre-pass missed.
    validate_remaining_type_params(env);

    validate_store_bounds(env);

    validate_unresolved_types(env);
}

fn validate_store_bounds(env: &mut Env) {
    let mut errors = Vec::new();

    for verify in &env.verifies {
        validate_store_decl_bounds("verify", &verify.name, &verify.stores, &mut errors);
        validate_store_binding_bounds(
            "verify",
            &verify.name,
            &verify.stores,
            &verify.let_bindings,
            env,
            &mut errors,
        );
    }
    for scene in &env.scenes {
        validate_store_decl_bounds("scene", &scene.name, &scene.stores, &mut errors);
        validate_store_binding_bounds(
            "scene",
            &scene.name,
            &scene.stores,
            &scene.let_bindings,
            env,
            &mut errors,
        );
    }
    for system in env.systems.values() {
        validate_store_param_binding_bounds(system, env, &mut errors);
    }

    env.errors.extend(errors);
}

fn validate_store_decl_bounds(
    owner_kind: &str,
    owner_name: &str,
    stores: &[EStoreDecl],
    errors: &mut Vec<ElabError>,
) {
    // Stores of one entity share a slot index space. Valid individual
    // bounds do not guarantee that the last range is representable.
    let mut capacities = HashMap::new();
    for store in stores {
        if store.lo < 0 || store.hi < 0 || store.lo > store.hi {
            errors.push(ElabError::new(
                ErrorKind::TypeMismatch,
                format!(
                    "{owner_kind} `{owner_name}` store `{}` has invalid finite bounds [{}..{}]",
                    store.name, store.lo, store.hi
                ),
                owner_kind,
            ));
            continue;
        }
        let capacity = capacities.entry(&store.entity_type).or_insert(0usize);
        if let Some(total) = usize::try_from(store.hi)
            .ok()
            .and_then(|hi| capacity.checked_add(hi))
        {
            *capacity = total;
        } else {
            errors.push(ElabError::new(
                ErrorKind::TypeMismatch,
                format!(
                    "{owner_kind} `{owner_name}` combined store capacity for `{}` exceeds the slot index range",
                    store.entity_type
                ),
                owner_kind,
            ));
        }
    }
}

fn validate_store_binding_bounds(
    owner_kind: &str,
    owner_name: &str,
    stores: &[EStoreDecl],
    let_bindings: &[ELetBinding],
    env: &Env,
    errors: &mut Vec<ElabError>,
) {
    for binding in let_bindings {
        let Some(system) = env.lookup_system(&binding.system_type) else {
            continue;
        };
        for (param_name, store_name) in &binding.store_bindings {
            let Some(param) = system
                .store_params
                .iter()
                .find(|param| param.name == *param_name)
            else {
                continue;
            };
            let Some(store) = stores.iter().find(|store| store.name == *store_name) else {
                continue;
            };
            if let Some(min) = param.lo {
                if store.lo < min {
                    errors.push(ElabError::new(
                        ErrorKind::TypeMismatch,
                        format!(
                            "{owner_kind} `{owner_name}` binds store `{store_name}` with lower bound {} to `{}::{param_name}`, which requires at least {min} active entity slot(s)",
                            store.lo, system.name
                        ),
                        owner_kind,
                    ));
                }
            }
            if let Some(max) = param.hi {
                if store.hi > max {
                    errors.push(ElabError::new(
                        ErrorKind::TypeMismatch,
                        format!(
                            "{owner_kind} `{owner_name}` binds store `{store_name}` with upper bound {} to `{}::{param_name}`, which allows at most {max} slot(s)",
                            store.hi, system.name
                        ),
                        owner_kind,
                    ));
                }
            }
        }
    }
}

fn validate_store_param_binding_bounds(system: &ESystem, env: &Env, errors: &mut Vec<ElabError>) {
    if system.let_bindings.is_empty() {
        return;
    }

    for binding in &system.let_bindings {
        let Some(child_system) = env.lookup_system(&binding.system_type) else {
            continue;
        };
        for (child_param_name, parent_param_name) in &binding.store_bindings {
            let Some(child_param) = child_system
                .store_params
                .iter()
                .find(|param| param.name == *child_param_name)
            else {
                continue;
            };
            let Some(parent_param) = system
                .store_params
                .iter()
                .find(|param| param.name == *parent_param_name)
            else {
                continue;
            };
            if let Some(min) = child_param.lo {
                match parent_param.lo {
                    Some(parent_min) if parent_min >= min => {}
                    Some(parent_min) => errors.push(ElabError::new(
                        ErrorKind::TypeMismatch,
                        format!(
                            "program/system `{}` binds store parameter `{parent_param_name}` with lower bound {parent_min} to `{}::{child_param_name}`, which requires at least {min} active entity slot(s)",
                            system.name, child_system.name
                        ),
                        "system store binding",
                    )),
                    None => errors.push(ElabError::new(
                        ErrorKind::TypeMismatch,
                        format!(
                            "program/system `{}` binds unbounded store parameter `{parent_param_name}` to `{}::{child_param_name}`, which requires at least {min} active entity slot(s)",
                            system.name, child_system.name
                        ),
                        "system store binding",
                    )),
                }
            }
            if let Some(max) = child_param.hi {
                match parent_param.hi {
                    Some(parent_max) if parent_max <= max => {}
                    Some(parent_max) => errors.push(ElabError::new(
                        ErrorKind::TypeMismatch,
                        format!(
                            "program/system `{}` binds store parameter `{parent_param_name}` with upper bound {parent_max} to `{}::{child_param_name}`, which allows at most {max} active entity slot(s)",
                            system.name, child_system.name
                        ),
                        "system store binding",
                    )),
                    None => errors.push(ElabError::new(
                        ErrorKind::TypeMismatch,
                        format!(
                            "program/system `{}` binds unbounded store parameter `{parent_param_name}` to `{}::{child_param_name}`, which allows at most {max} active entity slot(s)",
                            system.name, child_system.name
                        ),
                        "system store binding",
                    )),
                }
            }
        }
    }
}

// Bounds refer to the expanded proc namespace, including top-level `use`.
fn resolve_proc_bounds(env: &mut Env) {
    let pending: Vec<_> = env
        .verifies
        .iter()
        .enumerate()
        .flat_map(|(index, verify)| {
            verify
                .assume_block
                .iter()
                .flat_map(|block| &block.items)
                // abide-audit: allow-silent-fallback -- project only proc bounds; other assume items retain their existing resolution paths
                .filter_map(move |item| {
                    if let crate::ast::AssumeItem::Proc(bound) = item {
                        Some((index, bound.clone(), verify.let_bindings.clone()))
                    } else {
                        None
                    }
                })
        })
        .collect();
    for (index, bound, bindings) in pending {
        if let Some(bound) = super::collect::resolve_proc_bound(env, &bound, &bindings) {
            env.verifies[index].proc_bounds.push(bound);
        }
    }
}

fn expand_proc_uses(env: &mut Env) {
    let proc_defs = modules::reusable_procs(env);
    let mut errors = Vec::new();

    for system in env.systems.values_mut() {
        let let_bindings: HashMap<String, String> = system
            .let_bindings
            .iter()
            .map(|binding| {
                let owner = env
                    .aliases
                    .get(&binding.system_type)
                    .unwrap_or(&binding.system_type);
                (binding.name.clone(), owner.clone())
            })
            .collect();
        let mut expanded_program_uses = Vec::new();

        for proc_use in &system.proc_uses {
            let Some(proc_def) = proc_defs.get(&proc_use.proc_name).cloned() else {
                errors.push(ElabError::with_span(
                    ErrorKind::UndefinedRef,
                    format!(
                        "program `{}` uses unknown proc `{}`",
                        system.name, proc_use.proc_name
                    ),
                    "unknown proc",
                    proc_use
                        .span
                        .or(system.span)
                        .unwrap_or(crate::span::Span { start: 0, end: 0 }),
                ));
                continue;
            };

            if proc_use.args.len() > proc_def.params.len() {
                errors.push(ElabError::with_span(
                    ErrorKind::ParamMismatch,
                    format!(
                        "proc `{}` exposes {} parameter(s) but program `{}` passed {} binding argument(s)",
                        proc_def.name,
                        proc_def.params.len(),
                        system.name,
                        proc_use.args.len()
                    ),
                    "proc use argument count mismatch",
                    proc_use
                        .span
                        .or(system.span)
                        .unwrap_or(crate::span::Span { start: 0, end: 0 }),
                ));
                continue;
            }

            let mut binding_map = HashMap::new();
            let mut use_failed = false;
            for ((formal_name, formal_type), actual_name) in
                proc_def.params.iter().zip(proc_use.args.iter())
            {
                let Some(actual_type) = let_bindings.get(actual_name) else {
                    errors.push(ElabError::with_span(
                        ErrorKind::UndefinedRef,
                        format!(
                            "proc `{}` argument `{actual_name}` is not a let binding in program `{}`",
                            proc_def.name, system.name
                        ),
                        "unknown proc argument",
                        proc_use
                            .span
                            .or(system.span)
                            .unwrap_or(crate::span::Span { start: 0, end: 0 }),
                    ));
                    use_failed = true;
                    continue;
                };

                if formal_type.name() != actual_type {
                    errors.push(ElabError::with_span(
                        ErrorKind::TypeMismatch,
                        format!(
                            "proc `{}` expects `{formal_name}: {}` but program `{}` passed let binding `{actual_name}` of type `{actual_type}`",
                            proc_def.name,
                            formal_type.name(),
                            system.name
                        ),
                        "proc argument type mismatch",
                        proc_use
                            .span
                            .or(system.span)
                            .unwrap_or(crate::span::Span { start: 0, end: 0 }),
                    ));
                    use_failed = true;
                }

                binding_map.insert(formal_name.clone(), actual_name.clone());
            }

            if use_failed {
                continue;
            }

            let expanded_proc = instantiate_reusable_proc(
                &proc_def,
                &binding_map,
                None,
                &proc_defs,
                &let_bindings,
                system.span,
                &mut errors,
            );
            if let Some(expanded_proc) = expanded_proc {
                if system
                    .procs
                    .iter()
                    .chain(expanded_program_uses.iter())
                    .any(|existing: &EProc| existing.name == expanded_proc.name)
                {
                    errors.push(ElabError::with_span(
                        ErrorKind::DuplicateDecl,
                        format!(
                            "program `{}` already has a proc named `{}`; proc reuse would collide",
                            system.name, expanded_proc.name
                        ),
                        "duplicate proc after proc expansion",
                        proc_use
                            .span
                            .or(system.span)
                            .unwrap_or(crate::span::Span { start: 0, end: 0 }),
                    ));
                    continue;
                }
                expanded_program_uses.push(expanded_proc);
            }
        }

        let original_procs = std::mem::take(&mut system.procs);
        let mut rewritten_procs = Vec::new();
        for proc_decl in original_procs {
            let proc_param_types: HashMap<String, Ty> = proc_decl.params.iter().cloned().collect();
            if let Some(expanded_proc) = expand_nested_proc_uses(
                proc_decl,
                &proc_defs,
                &let_bindings,
                &proc_param_types,
                system.span,
                &mut errors,
            ) {
                rewritten_procs.push(expanded_proc);
            }
        }

        rewritten_procs.extend(expanded_program_uses);
        system.procs = rewritten_procs;
        system.proc_uses.clear();
    }

    env.errors.extend(errors);
}

fn instantiate_reusable_proc(
    proc_def: &EProc,
    bindings: &HashMap<String, String>,
    alias_prefix: Option<&str>,
    proc_defs: &HashMap<String, EProc>,
    let_bindings: &HashMap<String, String>,
    fallback_span: Option<crate::span::Span>,
    errors: &mut Vec<ElabError>,
) -> Option<EProc> {
    let remaining_params = proc_def
        .params
        .iter()
        .filter(|(name, _)| !bindings.contains_key(name))
        .cloned()
        .collect::<Vec<_>>();

    let instantiated = EProc {
        name: proc_def.name.clone(),
        params: remaining_params,
        requires: proc_def
            .requires
            .as_ref()
            .map(|expr| substitute_expr(expr, bindings)),
        nodes: proc_def
            .nodes
            .iter()
            .map(|node| EProcNode {
                name: namespaced_node_name(alias_prefix, &node.name),
                instance: bindings
                    .get(&node.instance)
                    .cloned()
                    .unwrap_or_else(|| node.instance.clone()),
                command: node.command.clone(),
                args: node
                    .args
                    .iter()
                    .map(|arg| substitute_expr(arg, bindings))
                    .collect(),
            })
            .collect(),
        edges: proc_def
            .edges
            .iter()
            .map(|edge| EProcEdge {
                target: namespaced_node_name(alias_prefix, &edge.target),
                condition: namespace_dep_cond(
                    &substitute_proc_dep_cond(&edge.condition, bindings),
                    alias_prefix,
                ),
            })
            .collect(),
        proc_uses: proc_def
            .proc_uses
            .iter()
            .map(|proc_use| EProcUse {
                proc_name: proc_use.proc_name.clone(),
                args: proc_use
                    .args
                    .iter()
                    .map(|arg| bindings.get(arg).cloned().unwrap_or_else(|| arg.clone()))
                    .collect(),
                alias: proc_use
                    .alias
                    .as_ref()
                    .map(|alias| namespaced_node_name(alias_prefix, alias)),
                span: proc_use.span,
            })
            .collect(),
        span: proc_def.span,
    };

    let remaining_param_types: HashMap<String, Ty> = instantiated.params.iter().cloned().collect();

    expand_nested_proc_uses(
        instantiated,
        proc_defs,
        let_bindings,
        &remaining_param_types,
        fallback_span,
        errors,
    )
}

fn expand_nested_proc_uses(
    mut proc_decl: EProc,
    proc_defs: &HashMap<String, EProc>,
    let_bindings: &HashMap<String, String>,
    available_param_types: &HashMap<String, Ty>,
    fallback_span: Option<crate::span::Span>,
    errors: &mut Vec<ElabError>,
) -> Option<EProc> {
    if proc_decl.proc_uses.is_empty() {
        return Some(proc_decl);
    }

    let mut expanded_nodes = Vec::new();
    let mut expanded_edges = Vec::new();
    let use_items = std::mem::take(&mut proc_decl.proc_uses);
    for proc_use in use_items {
        let Some(alias) = proc_use.alias.as_ref() else {
            errors.push(ElabError::with_span(
                ErrorKind::ParamMismatch,
                format!(
                    "proc `{}` must use `as alias` when composing proc `{}`",
                    proc_decl.name, proc_use.proc_name
                ),
                "proc composition requires an alias",
                proc_use
                    .span
                    .or(proc_decl.span)
                    .or(fallback_span)
                    .unwrap_or(crate::span::Span { start: 0, end: 0 }),
            ));
            continue;
        };
        let Some(child_proc) = proc_defs.get(&proc_use.proc_name).cloned() else {
            errors.push(ElabError::with_span(
                ErrorKind::UndefinedRef,
                format!(
                    "proc `{}` composes unknown proc `{}`",
                    proc_decl.name, proc_use.proc_name
                ),
                "unknown proc",
                proc_use
                    .span
                    .or(proc_decl.span)
                    .or(fallback_span)
                    .unwrap_or(crate::span::Span { start: 0, end: 0 }),
            ));
            continue;
        };
        if proc_use.args.len() != child_proc.params.len() {
            errors.push(ElabError::with_span(
                ErrorKind::ParamMismatch,
                format!(
                    "proc `{}` composes `{}` with {} argument(s), but `{}` expects {}",
                    proc_decl.name,
                    proc_use.proc_name,
                    proc_use.args.len(),
                    proc_use.proc_name,
                    child_proc.params.len()
                ),
                "proc composition argument count mismatch",
                proc_use
                    .span
                    .or(proc_decl.span)
                    .or(fallback_span)
                    .unwrap_or(crate::span::Span { start: 0, end: 0 }),
            ));
            continue;
        }

        let mut child_bindings = HashMap::new();
        let mut bad_use = false;
        for ((formal_name, formal_ty), actual_name) in
            child_proc.params.iter().zip(proc_use.args.iter())
        {
            if let Some(actual_ty) = available_param_types.get(actual_name) {
                if !proc_param_types_compatible(formal_ty, actual_ty) {
                    errors.push(ElabError::with_span(
                        ErrorKind::TypeMismatch,
                        format!(
                            "proc `{}` expects `{formal_name}: {}` but composition passed parameter `{actual_name}: {}`",
                            proc_use.proc_name,
                            formal_ty.name(),
                            actual_ty.name()
                        ),
                        "proc composition argument type mismatch",
                        proc_use
                            .span
                            .or(proc_decl.span)
                            .or(fallback_span)
                            .unwrap_or(crate::span::Span { start: 0, end: 0 }),
                    ));
                    bad_use = true;
                }
                child_bindings.insert(formal_name.clone(), actual_name.clone());
                continue;
            }
            if let Some(actual_system_type) = let_bindings.get(actual_name) {
                if formal_ty.name() != actual_system_type {
                    errors.push(ElabError::with_span(
                        ErrorKind::TypeMismatch,
                        format!(
                            "proc `{}` expects `{formal_name}: {}` but composition passed let binding `{actual_name}` of type `{actual_system_type}`",
                            proc_use.proc_name,
                            formal_ty.name()
                        ),
                        "proc composition argument type mismatch",
                        proc_use
                            .span
                            .or(proc_decl.span)
                            .or(fallback_span)
                            .unwrap_or(crate::span::Span { start: 0, end: 0 }),
                    ));
                    bad_use = true;
                }
                child_bindings.insert(formal_name.clone(), actual_name.clone());
                continue;
            }
            errors.push(ElabError::with_span(
                ErrorKind::UndefinedRef,
                format!(
                    "proc `{}` composition argument `{actual_name}` is neither a proc parameter nor a let binding",
                    proc_use.proc_name
                ),
                "unknown proc composition argument",
                proc_use
                    .span
                    .or(proc_decl.span)
                    .or(fallback_span)
                    .unwrap_or(crate::span::Span { start: 0, end: 0 }),
            ));
            bad_use = true;
        }

        if bad_use {
            continue;
        }

        if let Some(child_expanded) = instantiate_reusable_proc(
            &child_proc,
            &child_bindings,
            Some(alias),
            proc_defs,
            let_bindings,
            proc_use.span.or(proc_decl.span).or(fallback_span),
            errors,
        ) {
            expanded_nodes.extend(child_expanded.nodes);
            expanded_edges.extend(child_expanded.edges);
        }
    }

    for edge in &mut proc_decl.edges {
        edge.condition = rewrite_composed_proc_refs(&edge.condition);
    }

    proc_decl.nodes.extend(expanded_nodes);
    proc_decl.edges.extend(expanded_edges);
    proc_decl.proc_uses.clear();
    Some(proc_decl)
}

fn namespaced_node_name(prefix: Option<&str>, name: &str) -> String {
    match prefix {
        Some(prefix) => format!("{prefix}__{name}"),
        None => name.to_string(),
    }
}

fn flatten_proc_ref(node: &str, prefix: Option<&str>) -> String {
    if let Some((alias, inner)) = node.split_once("::") {
        let alias = namespaced_node_name(prefix, alias);
        format!("{alias}__{inner}")
    } else {
        namespaced_node_name(prefix, node)
    }
}

fn namespace_dep_cond(cond: &EProcDepCond, prefix: Option<&str>) -> EProcDepCond {
    match cond {
        EProcDepCond::Fact { node, qualifier } => EProcDepCond::Fact {
            node: flatten_proc_ref(node, prefix),
            qualifier: qualifier.clone(),
        },
        EProcDepCond::Not(inner) => EProcDepCond::Not(Box::new(namespace_dep_cond(inner, prefix))),
        EProcDepCond::And(left, right) => EProcDepCond::And(
            Box::new(namespace_dep_cond(left, prefix)),
            Box::new(namespace_dep_cond(right, prefix)),
        ),
        EProcDepCond::Or(left, right) => EProcDepCond::Or(
            Box::new(namespace_dep_cond(left, prefix)),
            Box::new(namespace_dep_cond(right, prefix)),
        ),
    }
}

fn rewrite_composed_proc_refs(cond: &EProcDepCond) -> EProcDepCond {
    namespace_dep_cond(cond, None)
}

fn substitute_proc_dep_cond(
    cond: &EProcDepCond,
    _bindings: &HashMap<String, String>,
) -> EProcDepCond {
    cond.clone()
}

fn substitute_expr(expr: &EExpr, bindings: &HashMap<String, String>) -> EExpr {
    match expr {
        EExpr::Var(ty, name, span) => EExpr::Var(
            ty.clone(),
            bindings.get(name).cloned().unwrap_or_else(|| name.clone()),
            *span,
        ),
        EExpr::Field(ty, base, field, span) => EExpr::Field(
            ty.clone(),
            Box::new(substitute_expr(base, bindings)),
            field.clone(),
            *span,
        ),
        EExpr::Prime(ty, inner, span) => EExpr::Prime(
            ty.clone(),
            Box::new(substitute_expr(inner, bindings)),
            *span,
        ),
        EExpr::BinOp(ty, op, left, right, span) => EExpr::BinOp(
            ty.clone(),
            *op,
            Box::new(substitute_expr(left, bindings)),
            Box::new(substitute_expr(right, bindings)),
            *span,
        ),
        EExpr::UnOp(ty, op, inner, span) => EExpr::UnOp(
            ty.clone(),
            *op,
            Box::new(substitute_expr(inner, bindings)),
            *span,
        ),
        EExpr::Call(ty, func, args, span) => EExpr::Call(
            ty.clone(),
            Box::new(substitute_expr(func, bindings)),
            args.iter()
                .map(|arg| substitute_expr(arg, bindings))
                .collect(),
            *span,
        ),
        EExpr::CallR(ty, func, refs, args, span) => EExpr::CallR(
            ty.clone(),
            Box::new(substitute_expr(func, bindings)),
            refs.iter()
                .map(|arg| substitute_expr(arg, bindings))
                .collect(),
            args.iter()
                .map(|arg| substitute_expr(arg, bindings))
                .collect(),
            *span,
        ),
        EExpr::Quant(ty, quant, name, domain_ty, body, span) => EExpr::Quant(
            ty.clone(),
            *quant,
            name.clone(),
            domain_ty.clone(),
            Box::new(substitute_expr(
                body,
                &bindings_without(bindings, &[name.as_str()]),
            )),
            *span,
        ),
        EExpr::Always(ty, inner, span) => EExpr::Always(
            ty.clone(),
            Box::new(substitute_expr(inner, bindings)),
            *span,
        ),
        EExpr::Eventually(ty, inner, span) => EExpr::Eventually(
            ty.clone(),
            Box::new(substitute_expr(inner, bindings)),
            *span,
        ),
        EExpr::Until(ty, left, right, span) => EExpr::Until(
            ty.clone(),
            Box::new(substitute_expr(left, bindings)),
            Box::new(substitute_expr(right, bindings)),
            *span,
        ),
        EExpr::Historically(ty, inner, span) => EExpr::Historically(
            ty.clone(),
            Box::new(substitute_expr(inner, bindings)),
            *span,
        ),
        EExpr::Once(ty, inner, span) => EExpr::Once(
            ty.clone(),
            Box::new(substitute_expr(inner, bindings)),
            *span,
        ),
        EExpr::Previously(ty, inner, span) => EExpr::Previously(
            ty.clone(),
            Box::new(substitute_expr(inner, bindings)),
            *span,
        ),
        EExpr::Since(ty, left, right, span) => EExpr::Since(
            ty.clone(),
            Box::new(substitute_expr(left, bindings)),
            Box::new(substitute_expr(right, bindings)),
            *span,
        ),
        EExpr::Assert(ty, inner, local_domain, span) => EExpr::Assert(
            ty.clone(),
            Box::new(substitute_expr(inner, bindings)),
            local_domain.clone(),
            *span,
        ),
        EExpr::Assume(ty, inner, span) => EExpr::Assume(
            ty.clone(),
            Box::new(substitute_expr(inner, bindings)),
            *span,
        ),
        EExpr::Assign(ty, left, right, span) => EExpr::Assign(
            ty.clone(),
            Box::new(substitute_expr(left, bindings)),
            Box::new(substitute_expr(right, bindings)),
            *span,
        ),
        EExpr::NamedPair(ty, name, inner, span) => EExpr::NamedPair(
            ty.clone(),
            name.clone(),
            Box::new(substitute_expr(inner, bindings)),
            *span,
        ),
        EExpr::Seq(ty, left, right, span) => EExpr::Seq(
            ty.clone(),
            Box::new(substitute_expr(left, bindings)),
            Box::new(substitute_expr(right, bindings)),
            *span,
        ),
        EExpr::SameStep(ty, left, right, span) => EExpr::SameStep(
            ty.clone(),
            Box::new(substitute_expr(left, bindings)),
            Box::new(substitute_expr(right, bindings)),
            *span,
        ),
        EExpr::Let(bindings_decl, body, span) => EExpr::Let(
            bindings_decl
                .iter()
                .map(|(name, ty, value)| {
                    (name.clone(), ty.clone(), substitute_expr(value, bindings))
                })
                .collect(),
            Box::new(substitute_expr(
                body,
                &bindings_without(
                    bindings,
                    &bindings_decl
                        .iter()
                        .map(|(name, _, _)| name.as_str())
                        .collect::<Vec<_>>(),
                ),
            )),
            *span,
        ),
        EExpr::Lam(params, ret_ty, body, span) => EExpr::Lam(
            params.clone(),
            ret_ty.clone(),
            Box::new(substitute_expr(
                body,
                &bindings_without(
                    bindings,
                    &params
                        .iter()
                        .map(|(name, _)| name.as_str())
                        .collect::<Vec<_>>(),
                ),
            )),
            *span,
        ),
        EExpr::TupleLit(ty, items, span) => EExpr::TupleLit(
            ty.clone(),
            items
                .iter()
                .map(|item| substitute_expr(item, bindings))
                .collect(),
            *span,
        ),
        EExpr::In(ty, left, right, span) => EExpr::In(
            ty.clone(),
            Box::new(substitute_expr(left, bindings)),
            Box::new(substitute_expr(right, bindings)),
            *span,
        ),
        EExpr::Card(ty, inner, span) => EExpr::Card(
            ty.clone(),
            Box::new(substitute_expr(inner, bindings)),
            *span,
        ),
        EExpr::Pipe(ty, left, right, span) => EExpr::Pipe(
            ty.clone(),
            Box::new(substitute_expr(left, bindings)),
            Box::new(substitute_expr(right, bindings)),
            *span,
        ),
        EExpr::Match(scrutinee, arms, span) => EExpr::Match(
            Box::new(substitute_expr(scrutinee, bindings)),
            arms.iter()
                .map(|(pat, guard, body)| {
                    (
                        pat.clone(),
                        guard.as_ref().map(|g| substitute_expr(g, bindings)),
                        substitute_expr(body, bindings),
                    )
                })
                .collect(),
            *span,
        ),
        EExpr::Choose(ty, name, domain_ty, pred, span) => EExpr::Choose(
            ty.clone(),
            name.clone(),
            domain_ty.clone(),
            pred.as_ref().map(|expr| {
                Box::new(substitute_expr(
                    expr,
                    &bindings_without(bindings, &[name.as_str()]),
                ))
            }),
            *span,
        ),
        EExpr::MapUpdate(ty, map, key, value, span) => EExpr::MapUpdate(
            ty.clone(),
            Box::new(substitute_expr(map, bindings)),
            Box::new(substitute_expr(key, bindings)),
            Box::new(substitute_expr(value, bindings)),
            *span,
        ),
        EExpr::Index(ty, map, key, span) => EExpr::Index(
            ty.clone(),
            Box::new(substitute_expr(map, bindings)),
            Box::new(substitute_expr(key, bindings)),
            *span,
        ),
        EExpr::SetComp(ty, body, binder, domain_ty, source, pred, span) => {
            let bound_names = binder.bound_names();
            let inner_bindings = bindings_without(bindings, &bound_names);
            EExpr::SetComp(
                ty.clone(),
                body.as_ref()
                    .map(|expr| Box::new(substitute_expr(expr, &inner_bindings))),
                binder.clone(),
                domain_ty.clone(),
                source
                    .as_ref()
                    .map(|expr| Box::new(substitute_expr(expr, bindings))),
                Box::new(substitute_expr(pred, &inner_bindings)),
                *span,
            )
        }
        EExpr::RelComp(ty, projection, rel_bindings, filter, span) => {
            let bound_names = rel_bindings
                .iter()
                .map(|binding| binding.var.as_str())
                .collect::<Vec<_>>();
            let scoped_bindings = bindings_without(bindings, &bound_names);
            EExpr::RelComp(
                ty.clone(),
                Box::new(substitute_expr(projection, &scoped_bindings)),
                rel_bindings
                    .iter()
                    .map(|binding| crate::elab::types::ERelCompBinding {
                        var: binding.var.clone(),
                        domain: binding.domain.clone(),
                        source: binding
                            .source
                            .as_ref()
                            .map(|source| Box::new(substitute_expr(source, bindings))),
                    })
                    .collect(),
                Box::new(substitute_expr(filter, &scoped_bindings)),
                *span,
            )
        }
        EExpr::SetLit(ty, items, span) => EExpr::SetLit(
            ty.clone(),
            items
                .iter()
                .map(|item| substitute_expr(item, bindings))
                .collect(),
            *span,
        ),
        EExpr::SeqLit(ty, items, span) => EExpr::SeqLit(
            ty.clone(),
            items
                .iter()
                .map(|item| substitute_expr(item, bindings))
                .collect(),
            *span,
        ),
        EExpr::MapLit(ty, items, span) => EExpr::MapLit(
            ty.clone(),
            items
                .iter()
                .map(|(key, value)| {
                    (
                        substitute_expr(key, bindings),
                        substitute_expr(value, bindings),
                    )
                })
                .collect(),
            *span,
        ),
        EExpr::QualCall(ty, q, name, args, span) => EExpr::QualCall(
            ty.clone(),
            q.clone(),
            name.clone(),
            args.iter()
                .map(|arg| substitute_expr(arg, bindings))
                .collect(),
            *span,
        ),
        EExpr::Block(items, span) => EExpr::Block(
            items
                .iter()
                .map(|item| substitute_expr(item, bindings))
                .collect(),
            *span,
        ),
        EExpr::VarDecl(name, ty, init, rest, span) => EExpr::VarDecl(
            name.clone(),
            ty.clone(),
            Box::new(substitute_expr(init, bindings)),
            Box::new(substitute_expr(
                rest,
                &bindings_without(bindings, &[name.as_str()]),
            )),
            *span,
        ),
        EExpr::While(cond, contracts, body, span) => EExpr::While(
            Box::new(substitute_expr(cond, bindings)),
            contracts
                .iter()
                .map(|contract| match contract {
                    EContract::Requires(expr) => {
                        EContract::Requires(substitute_expr(expr, bindings))
                    }
                    EContract::Ensures(expr) => EContract::Ensures(substitute_expr(expr, bindings)),
                    EContract::Invariant(expr) => {
                        EContract::Invariant(substitute_expr(expr, bindings))
                    }
                    EContract::Decreases { measures, star } => EContract::Decreases {
                        measures: measures
                            .iter()
                            .map(|expr| substitute_expr(expr, bindings))
                            .collect(),
                        star: *star,
                    },
                })
                .collect(),
            Box::new(substitute_expr(body, bindings)),
            *span,
        ),
        EExpr::IfElse(cond, then_body, else_body, span) => EExpr::IfElse(
            Box::new(substitute_expr(cond, bindings)),
            Box::new(substitute_expr(then_body, bindings)),
            else_body
                .as_ref()
                .map(|expr| Box::new(substitute_expr(expr, bindings))),
            *span,
        ),
        EExpr::Aggregate(ty, kind, var, domain_ty, body, filter, span) => EExpr::Aggregate(
            ty.clone(),
            *kind,
            var.clone(),
            domain_ty.clone(),
            Box::new(substitute_expr(
                body,
                &bindings_without(bindings, &[var.as_str()]),
            )),
            filter.as_ref().map(|expr| {
                Box::new(substitute_expr(
                    expr,
                    &bindings_without(bindings, &[var.as_str()]),
                ))
            }),
            *span,
        ),
        EExpr::Saw(ty, system, event, args, span) => EExpr::Saw(
            ty.clone(),
            system.clone(),
            event.clone(),
            args.iter()
                .map(|arg| {
                    arg.as_ref()
                        .map(|expr| Box::new(substitute_expr(expr, bindings)))
                })
                .collect(),
            *span,
        ),
        EExpr::CtorRecord(ty, qualifier, ctor, fields, span) => EExpr::CtorRecord(
            ty.clone(),
            qualifier.clone(),
            ctor.clone(),
            fields
                .iter()
                .map(|(name, value)| (name.clone(), substitute_expr(value, bindings)))
                .collect(),
            *span,
        ),
        EExpr::StructCtor(ty, name, fields, span) => EExpr::StructCtor(
            ty.clone(),
            name.clone(),
            fields
                .iter()
                .map(|(field, value)| (field.clone(), substitute_expr(value, bindings)))
                .collect(),
            *span,
        ),
        other => other.clone(),
    }
}

fn bindings_without(bindings: &HashMap<String, String>, names: &[&str]) -> HashMap<String, String> {
    let mut filtered = bindings.clone();
    for name in names {
        filtered.remove(*name);
    }
    filtered
}

fn proc_param_types_compatible(formal: &Ty, actual: &Ty) -> bool {
    formal.name() == actual.name()
}

// ── Use declaration validation ──────────────────────────────────────

/// Validate use declarations and populate the working namespace.
///
/// For each `use` declaration:
/// 1. Validate the target module and names exist
/// 2. Check the target module and declaration exist
/// 3. Import declarations into the bare-name working namespace
///    (types, entities, systems, preds, props maps) so downstream
///    resolve/check/lower passes can find them by unqualified name.
fn resolve_use_declarations(env: &mut Env) {
    // Clear aliases from any prior resolve pass (idempotent reset).
    env.aliases.clear();

    let known_modules = env.known_modules.clone();
    let root_module = env.module_name.clone();

    // Check for circular use dependencies reachable from the root module.
    // Scoped so unrelated cycles in other workspace modules don't block
    // compilation of the target module.
    check_use_cycles(env, root_module.as_deref());

    // Only process use declarations from the current root module.
    // Use declarations from other loaded modules should not affect
    // the root module's namespace.
    let use_decls: Vec<_> = env
        .use_decls
        .iter()
        .filter(|entry| entry.source_module == root_module)
        .cloned()
        .collect();

    // Collect imports to apply: (local_name, source_module, source_name)
    let mut imports: Vec<(String, String, String)> = Vec::new();
    let mut namespaces = HashSet::new();
    let root_decl = |name: &str| {
        env.decls
            .get(&Env::qualified_key(root_module.as_deref(), name))
    };
    let mut errors: Vec<ElabError> = Vec::new();

    for entry in &use_decls {
        let ud = &entry.decl;
        let importing = entry.source_module.as_deref();
        let use_file = entry.source_file.as_deref();

        match ud {
            UseDecl::All {
                module,
                alias,
                span,
            } => {
                if let Some(prefix) = alias {
                    if !namespaces.insert(prefix.clone())
                        || root_decl(prefix).is_some()
                        || (known_modules.contains(prefix) && prefix != module)
                        || matches!(prefix.as_str(), "Set" | "Seq" | "Map" | "Rel")
                    {
                        errors.push(ElabError::with_span(
                            ErrorKind::DuplicateDecl,
                            format!("ambiguous namespace alias `{prefix}`"),
                            "use declaration",
                            *span,
                        ));
                        continue;
                    }
                    if !known_modules.contains(module) {
                        errors.push(ElabError::with_span(
                            ErrorKind::UndefinedRef,
                            format!("unknown module `{module}` for namespace `{prefix}`"),
                            "use declaration",
                            *span,
                        ));
                        continue;
                    }
                }
                if !known_modules.contains(module) {
                    // In multi-module mode (at least one module declaration exists),
                    // an unknown module is likely a typo or missing file — warn.
                    // In single-file / no-module mode, skip silently.
                    if !known_modules.is_empty() {
                        let mut warn = ElabError::with_span(
                            ErrorKind::UndefinedRef,
                            format!("unknown module '{module}' in use declaration"),
                            "module not found".to_owned(),
                            *span,
                        )
                        .with_help(format!(
                            "no module '{module}' was loaded — check the module name or ensure the file is included"
                        ));
                        warn.severity = super::error::Severity::Warning;
                        if let Some(f) = use_file {
                            warn.file = Some(f.to_owned());
                        }
                        env.errors.push(warn);
                    }
                    continue;
                }
                let imported_decls: Vec<String> = env
                    .decls_in_module(module)
                    .iter()
                    .filter(|d| import_is_visible(d, importing))
                    .map(|d| d.name.clone())
                    .collect();
                for name in imported_decls {
                    let local = alias
                        .as_ref()
                        .map_or_else(|| name.clone(), |prefix| format!("{prefix}::{name}"));
                    imports.push((local, module.clone(), name));
                }
                let _ = span;
            }
            UseDecl::Single { module, name, span } => {
                if let Some(mut err) =
                    check_import_target(env, &known_modules, module, name, importing, *span)
                {
                    if err.file.is_none() {
                        err.file = use_file.map(str::to_owned);
                    }
                    errors.push(err);
                } else {
                    imports.push((name.clone(), module.clone(), name.clone()));
                }
            }
            UseDecl::Alias {
                module,
                name,
                alias,
                span,
            } => {
                if let Some(mut err) =
                    check_import_target(env, &known_modules, module, name, importing, *span)
                {
                    if err.file.is_none() {
                        err.file = use_file.map(str::to_owned);
                    }
                    errors.push(err);
                } else {
                    imports.push((alias.clone(), module.clone(), name.clone()));
                }
            }
            UseDecl::Items {
                module,
                items,
                span,
            } => {
                for item in items {
                    let (name, local, item_span) = match item {
                        crate::ast::UseItem::Name { name, span: s } => {
                            (name.as_str(), name.clone(), *s)
                        }
                        crate::ast::UseItem::Alias {
                            name,
                            alias,
                            span: s,
                        } => (name.as_str(), alias.clone(), *s),
                    };
                    if let Some(mut err) =
                        check_import_target(env, &known_modules, module, name, importing, item_span)
                    {
                        if err.file.is_none() {
                            err.file = use_file.map(str::to_owned);
                        }
                        errors.push(err);
                    } else {
                        imports.push((local, module.clone(), name.to_string()));
                    }
                }
                let _ = span;
            }
        }
    }

    // Never let import order silently change which declaration is verified.
    // Proof block names are independently selectable by target kind.
    let mut seen = HashMap::new();
    for (local, module, name) in &imports {
        use super::env::DeclKind;
        let collision = root_decl(local).is_some_and(|d| {
            !matches!(
                d.kind,
                DeclKind::Verify
                    | DeclKind::Scene
                    | DeclKind::Theorem
                    | DeclKind::Lemma
                    | DeclKind::Axiom
            ) && (d.module.as_ref() != Some(module) || name != local)
        });
        if collision
            || namespaces.contains(local)
            || seen
                .insert(local, (module, name))
                .is_some_and(|other| other != (module, name))
        {
            errors.push(ElabError::new(
                ErrorKind::DuplicateDecl,
                format!("ambiguous import `{local}` from `{module}::{name}`"),
                "use a distinct import alias",
            ));
        }
    }
    env.errors.extend(errors);

    // Apply imports: use import_into_namespace which handles all decl kinds
    // (types, entities, systems, preds, props, consts, fns) via qualified key lookup.
    for (local_name, source_module, source_name) in &imports {
        env.import_into_namespace(local_name, source_module, source_name);
        // Track alias → canonical name mapping so resolve_expr can rewrite
        // aliased variable references to canonical names for lowering.
        if local_name != source_name && !local_name.contains("::") {
            env.aliases.insert(local_name.clone(), source_name.clone());
        }
    }
}

fn import_is_visible(_decl: &super::env::DeclInfo, _importing_module: Option<&str>) -> bool {
    true
}

/// Check for circular dependencies in `use` declarations between modules.
///
/// Builds a module dependency graph (`source_module` → `target_module`) from all
/// use declarations and detects cycles reachable from the root module via DFS.
/// Scoped to the root so unrelated cycles elsewhere in the workspace don't
/// block compilation of unaffected modules.
///
/// Currently a **warning** — the flat qualified-store resolution does not
/// recurse and cannot loop. This will be upgraded to an error if/when
/// transitive re-export semantics are added.
fn check_use_cycles(env: &mut Env, root_module: Option<&str>) {
    use std::collections::{BTreeMap as Map, BTreeSet as Set};

    // When root_module is None (directory-load / QA / REPL), no use
    // declarations are actually materialized (the filter at line ~97
    // matches source_module == None, which no loaded module has).
    // Skip the check to stay consistent with resolution behavior.
    let Some(root) = root_module else {
        return;
    };

    // Build adjacency: module → sorted set of modules it imports from.
    // BTreeMap/BTreeSet for deterministic iteration order.
    let mut deps: Map<String, Set<String>> = Map::new();
    let mut first_span: Map<(String, String), (crate::span::Span, Option<String>)> = Map::new();

    for entry in &env.use_decls {
        let Some(ref src) = entry.source_module else {
            continue;
        };
        let target = match &entry.decl {
            UseDecl::All { module, .. }
            | UseDecl::Single { module, .. }
            | UseDecl::Alias { module, .. }
            | UseDecl::Items { module, .. } => module,
        };
        if src == target {
            continue; // same-module import, not a cross-module dependency
        }
        if !env.known_modules.contains(target) {
            continue; // unknown module, already warned about elsewhere
        }
        deps.entry(src.clone()).or_default().insert(target.clone());
        let edge_key = (src.clone(), target.clone());
        first_span.entry(edge_key).or_insert_with(|| {
            let span = match &entry.decl {
                UseDecl::All { span, .. }
                | UseDecl::Single { span, .. }
                | UseDecl::Alias { span, .. }
                | UseDecl::Items { span, .. } => *span,
            };
            (span, entry.source_file.clone())
        });
    }

    if deps.is_empty() {
        return;
    }

    // DFS cycle detection — only from the root module.
    let mut visited = Set::new();
    let mut in_stack = Set::new();

    if let Some(cycle) = dfs_use_cycle(root, &deps, &mut visited, &mut in_stack, &mut Vec::new()) {
        let chain = cycle.join(" → ");
        let (span, file) = if cycle.len() >= 2 {
            first_span
                .get(&(cycle[0].clone(), cycle[1].clone()))
                .cloned()
                .unwrap_or((crate::span::Span { start: 0, end: 0 }, None))
        } else {
            (crate::span::Span { start: 0, end: 0 }, None)
        };
        let mut warn = ElabError::with_span(
            ErrorKind::CyclicImport,
            format!("circular use dependency: {chain}"),
            "use declaration creates cycle".to_owned(),
            span,
        )
        .with_help(crate::messages::HELP_CIRCULAR_USE);
        warn.severity = super::error::Severity::Warning;
        if let Some(f) = file {
            warn.file = Some(f);
        }
        env.errors.push(warn);
    }
}

fn dfs_use_cycle(
    node: &str,
    deps: &std::collections::BTreeMap<String, std::collections::BTreeSet<String>>,
    visited: &mut std::collections::BTreeSet<String>,
    in_stack: &mut std::collections::BTreeSet<String>,
    path: &mut Vec<String>,
) -> Option<Vec<String>> {
    visited.insert(node.to_owned());
    in_stack.insert(node.to_owned());
    path.push(node.to_owned());

    if let Some(neighbors) = deps.get(node) {
        // BTreeSet iterates in sorted order — deterministic cycle reporting.
        for neighbor in neighbors {
            if in_stack.contains(neighbor.as_str()) {
                // abide-audit: allow-silent-fallback -- bounded count or slot conversion intentionally collapses invalid capacity to zero
                let pos = path.iter().position(|p| p == neighbor).unwrap_or(0);
                let mut cycle: Vec<String> = path[pos..].to_vec();
                cycle.push(neighbor.clone());
                return Some(cycle);
            }
            if !visited.contains(neighbor.as_str()) {
                if let Some(cycle) = dfs_use_cycle(neighbor, deps, visited, in_stack, path) {
                    return Some(cycle);
                }
            }
        }
    }

    path.pop();
    in_stack.remove(node);
    None
}

/// Check that an import target exists and belongs to the right module.
/// Returns `Some(error)` if validation fails, `None` if OK.
fn check_import_target(
    env: &Env,
    known_modules: &std::collections::HashSet<String>,
    target_module: &str,
    target_name: &str,
    _importing_module: Option<&str>,
    use_span: crate::span::Span,
) -> Option<ElabError> {
    if !known_modules.contains(target_module) {
        // In multi-module mode, warn about unknown module references.
        // In single-file / no-module mode, skip silently.
        // This is a warning (not error) because the module may simply
        // not be loaded in this compilation unit.
        if !known_modules.is_empty() {
            let mut warn = ElabError::with_span(
                ErrorKind::UndefinedRef,
                format!("unknown module '{target_module}' in use declaration"),
                "module not found".to_owned(),
                use_span,
            )
            .with_help(format!(
                "no module '{target_module}' was loaded — check the module name or ensure the file is included"
            ));
            warn.severity = super::error::Severity::Warning;
            return Some(warn);
        }
        return None;
    }

    if let Some(decl) = env.lookup_decl_qualified(target_module, target_name) {
        let _ = (decl, _importing_module);
        None
    } else {
        // Suggest closest name in the target module
        let module_names: Vec<String> = env
            .decls_in_module(target_module)
            .iter()
            .map(|d| d.name.clone())
            .collect();
        let mut err = ElabError::with_span(
            ErrorKind::UndefinedRef,
            format!("module '{target_module}' does not export '{target_name}'"),
            String::new(),
            use_span,
        );
        if let Some(closest) = super::check::find_closest_name(target_name, &module_names) {
            err = err.with_help(format!("did you mean '{closest}'?"));
        }
        Some(err)
    }
}

// ── Type resolution ──────────────────────────────────────────────────

fn resolve_all_types(env: &mut Env) {
    let entity_canonical: HashMap<String, String> = env
        .entities
        .iter()
        .map(|(key, entity)| (key.clone(), entity.name.clone()))
        .collect();
    env.types = resolve_declarations(
        &env.types,
        &entity_canonical,
        &env.generic_types,
        &mut env.errors,
    );
}

pub(super) fn resolve_declarations(
    declarations: &HashMap<String, Ty>,
    entities: &HashMap<String, String>,
    generics: &HashMap<String, GenericTypeDef>,
    errors: &mut Vec<ElabError>,
) -> HashMap<String, Ty> {
    // Resolve declarations in dependency order. Substituting a raw Tree into
    // Commit would otherwise leave Tree's Oid fields unresolved inside Commit.
    let mut resolved = HashMap::new();
    let mut visiting = std::collections::HashSet::new();
    let mut names: Vec<_> = declarations.keys().collect();
    names.sort_unstable();
    for name in names {
        if let Err(cycle) = resolve_type_declaration(
            name,
            declarations,
            entities,
            generics,
            &mut visiting,
            &mut resolved,
        ) {
            errors.push(ElabError::new(
                ErrorKind::TypeMismatch,
                format!("cyclic structural type definition involving `{cycle}`"),
                "record and alias fields must have a finite structural type".to_owned(),
            ));
        }
    }
    resolved
}

fn resolve_type_declaration(
    name: &str,
    declarations: &HashMap<String, Ty>,
    entities: &HashMap<String, String>,
    generics: &HashMap<String, GenericTypeDef>,
    visiting: &mut std::collections::HashSet<String>,
    resolved: &mut HashMap<String, Ty>,
) -> Result<(), String> {
    let Some(ty) = declarations.get(name) else {
        return Ok(());
    };
    if resolved.contains_key(name) {
        return Ok(());
    }
    if !visiting.insert(name.to_owned()) {
        return Err(name.to_owned());
    }
    let mut dependencies = Vec::new();
    validate::collect_named_in_ty(ty, &mut dependencies);
    for dependency in dependencies {
        if let Err(cycle) = resolve_type_declaration(
            &dependency,
            declarations,
            entities,
            generics,
            visiting,
            resolved,
        ) {
            visiting.remove(name);
            resolved.insert(name.to_owned(), Ty::Error);
            return Err(cycle);
        }
    }
    visiting.remove(name);
    resolved.insert(
        name.to_owned(),
        resolve_ty(resolved, entities, generics, ty),
    );
    Ok(())
}

/// Bind the placeholder to the carrier after generic substitution. Concrete
/// enum payloads live outside the nominal types in the variant field table.
fn resolve_type_refinement_predicates(env: &mut Env) {
    fn resolve(ctx: &Ctx, ty: &mut Ty) {
        match ty {
            Ty::Refinement(base, pred) => {
                let bound = HashMap::from([("$".to_owned(), (**base).clone())]);
                **pred = resolve_expr(ctx, &bound, pred);
            }
            Ty::Seq(t) | Ty::Set(t) => resolve(ctx, t),
            Ty::Map(k, v) | Ty::Fn(k, v) => {
                resolve(ctx, k);
                resolve(ctx, v);
            }
            Ty::Tuple(ts) | Ty::Relation(ts) => {
                for t in ts {
                    resolve(ctx, t);
                }
            }
            _ => {}
        }
    }
    let ctx = Ctx::from_env(env);
    for ty in env.types.values_mut() {
        resolve(&ctx, ty);
    }
    for (_, fields) in env.variant_fields.values_mut().flatten() {
        for (_, ty) in fields {
            resolve(&ctx, ty);
        }
    }
    ctx.report_missing_calls(&mut env.errors, None);
}

fn resolve_ty(
    types: &HashMap<String, Ty>,
    entities: &HashMap<String, String>,
    generic_types: &HashMap<String, GenericTypeDef>,
    ty: &Ty,
) -> Ty {
    match ty {
        Ty::Entity(n) => Ty::Entity(entities.get(n).cloned().unwrap_or_else(|| n.clone())),
        Ty::Named(n) => {
            if let Some(t) = types.get(n.as_str()) {
                t.clone()
            } else if let Some(canonical) = entities.get(n.as_str()) {
                // Use the entity's canonical name (from its declaration),
                // not the possibly-aliased import key.
                Ty::Entity(canonical.clone())
            } else {
                ty.clone()
            }
        }
        Ty::Record(n, fs) => Ty::Record(
            n.clone(),
            fs.iter()
                .map(|(fn_, ft)| (fn_.clone(), resolve_ty(types, entities, generic_types, ft)))
                .collect(),
        ),
        Ty::Param(n, args) => {
            let resolved_args: Vec<Ty> = args
                .iter()
                .map(|a| resolve_ty(types, entities, generic_types, a))
                .collect();
            // if this names a generic enum, monomorphize
            if let Some(gdef) = generic_types.get(n.as_str()) {
                if resolved_args.len() == gdef.type_params.len() {
                    let mono_name = format_mono_name(&gdef.name, &resolved_args);
                    // If already registered from pre-pass, use it
                    if let Some(t) = types.get(&mono_name) {
                        return t.clone();
                    }
                    // Otherwise build inline (may happen during expression resolution)
                    return monomorphize_inline(gdef, &resolved_args);
                }
            }
            Ty::Param(n.clone(), resolved_args)
        }
        Ty::Alias(n, t) => Ty::Alias(
            n.clone(),
            Box::new(resolve_ty(types, entities, generic_types, t)),
        ),
        Ty::Newtype(n, t) => Ty::Newtype(
            n.clone(),
            Box::new(resolve_ty(types, entities, generic_types, t)),
        ),
        Ty::Fn(a, b) => Ty::Fn(
            Box::new(resolve_ty(types, entities, generic_types, a)),
            Box::new(resolve_ty(types, entities, generic_types, b)),
        ),
        Ty::Set(a) => Ty::Set(Box::new(resolve_ty(types, entities, generic_types, a))),
        Ty::Seq(a) => Ty::Seq(Box::new(resolve_ty(types, entities, generic_types, a))),
        Ty::Map(k, v) => Ty::Map(
            Box::new(resolve_ty(types, entities, generic_types, k)),
            Box::new(resolve_ty(types, entities, generic_types, v)),
        ),
        Ty::Store(entity) => Ty::Store(
            entities
                .get(entity.as_str())
                .cloned()
                .unwrap_or_else(|| entity.clone()),
        ),
        Ty::Relation(columns) => Ty::Relation(
            columns
                .iter()
                .map(|column| resolve_ty(types, entities, generic_types, column))
                .collect(),
        ),
        Ty::Tuple(ts) => Ty::Tuple(
            ts.iter()
                .map(|t| resolve_ty(types, entities, generic_types, t))
                .collect(),
        ),
        Ty::Refinement(base, pred) => {
            let resolved_base = resolve_ty(types, entities, generic_types, base);
            Ty::Refinement(Box::new(resolved_base), pred.clone())
        }
        _ => ty.clone(),
    }
}

// ── Entity resolution ────────────────────────────────────────────────

fn resolve_entities(env: &mut Env, ctx: &Ctx) {
    let contexts = modules::declaration_contexts(env);
    let origins = env.origins.clone();
    for (local, entity) in &mut env.entities {
        let origin = origins.get(&(super::env::DeclKind::Entity, local.clone()));
        let ctx = origin
            .and_then(|key| key.rsplit_once("::"))
            .and_then(|(module, _)| contexts.get(module))
            .unwrap_or(ctx);
        for field in &mut entity.fields {
            field.ty = ctx.resolve_ty(&field.ty);
            match &mut field.default {
                Some(crate::elab::types::EFieldDefault::Value(ref mut e)) => {
                    *e = resolve_expr_with_expected_type(ctx, &HashMap::new(), e, &field.ty);
                    coerce_int_literal_to_real_if_expected(e, &field.ty);
                }
                Some(crate::elab::types::EFieldDefault::In(ref mut es)) => {
                    for e in es.iter_mut() {
                        *e = resolve_expr_with_expected_type(ctx, &HashMap::new(), e, &field.ty);
                        coerce_int_literal_to_real_if_expected(e, &field.ty);
                    }
                }
                Some(crate::elab::types::EFieldDefault::Where(ref mut e)) => {
                    *e = resolve_expr(ctx, &HashMap::new(), e);
                }
                None => {}
            }
        }
        for fsm in &mut entity.fsm_decls {
            if let Some(field) = entity.fields.iter().find(|field| field.name == fsm.field) {
                if let Ty::Enum(name, _) = unwrap_alias_ty(&field.ty) {
                    fsm.enum_name.clone_from(name);
                }
            }
        }
        let mut entity_bound: HashMap<String, Ty> = entity
            .fields
            .iter()
            .map(|field| (field.name.clone(), field.ty.clone()))
            .collect();
        for derived in &entity.derived_fields {
            entity_bound.insert(derived.name.clone(), ctx.resolve_ty(&derived.ty));
        }
        for derived in &mut entity.derived_fields {
            derived.body = resolve_expr(ctx, &entity_bound, &derived.body);
            derived.ty = ctx.resolve_ty(&derived.ty);
        }
        for invariant in &mut entity.invariants {
            invariant.body = resolve_expr(ctx, &entity_bound, &invariant.body);
        }
        for action in &mut entity.actions {
            action.refs = action
                .refs
                .iter()
                .map(|(n, t)| (n.clone(), ctx.resolve_ty(t)))
                .collect();
            let mut ref_bound = entity_bound.clone();
            ref_bound.extend(action.refs.iter().map(|(n, t)| (n.clone(), t.clone())));
            let (resolved_params, action_bound) = resolve_params_lr(ctx, &action.params, ref_bound);
            action.params = resolved_params;
            action.preconditions = action
                .preconditions
                .iter()
                .map(|e| resolve_expr(ctx, &action_bound, e))
                .collect();
            action.guards = action
                .guards
                .iter()
                .map(|e| resolve_expr(ctx, &action_bound, e))
                .collect();
            action.ensures = action
                .ensures
                .iter()
                .map(|e| resolve_expr(ctx, &action_bound, e))
                .collect();
            action.body = action
                .body
                .iter()
                .map(|e| resolve_expr(ctx, &action_bound, e))
                .collect();
        }
        ctx.report_missing_calls(
            &mut env.errors,
            env.decls
                .get(origin.unwrap_or(local))
                .and_then(|d| d.file.as_deref()),
        );
    }
}

// ── System resolution ────────────────────────────────────────────────

fn resolve_systems(env: &mut Env, ctx: &Ctx) {
    let contexts = modules::declaration_contexts(env);
    let origins = env.origins.clone();
    for (local, system) in &mut env.systems {
        let origin = origins.get(&(super::env::DeclKind::System, local.clone()));
        let ctx = origin
            .and_then(|key| key.rsplit_once("::"))
            .and_then(|(module, _)| contexts.get(module))
            .unwrap_or(ctx);
        for store in &mut system.store_params {
            store.entity_type = ctx.canonical_name(&store.entity_type).to_owned();
        }
        for binding in &mut system.let_bindings {
            binding.system_type = ctx.canonical_name(&binding.system_type).to_owned();
        }
        for dependency in &mut system.deps {
            *dependency = ctx.canonical_name(dependency).to_owned();
        }
        if let Some(interface) = &mut system.implements {
            *interface = ctx.canonical_name(interface).to_owned();
        }
        // resolve system flat state field types and defaults
        for field in &mut system.fields {
            field.ty = ctx.resolve_ty(&field.ty);
            match &mut field.default {
                Some(crate::elab::types::EFieldDefault::Value(ref mut e)) => {
                    *e = resolve_expr_with_expected_type(ctx, &HashMap::new(), e, &field.ty);
                    coerce_int_literal_to_real_if_expected(e, &field.ty);
                }
                Some(crate::elab::types::EFieldDefault::In(ref mut es)) => {
                    for e in es.iter_mut() {
                        *e = resolve_expr_with_expected_type(ctx, &HashMap::new(), e, &field.ty);
                        coerce_int_literal_to_real_if_expected(e, &field.ty);
                    }
                }
                Some(crate::elab::types::EFieldDefault::Where(ref mut e)) => {
                    *e = resolve_expr(ctx, &HashMap::new(), e);
                }
                None => {}
            }
        }
        for fsm in &mut system.fsm_decls {
            if let Some(field) = system.fields.iter().find(|field| field.name == fsm.field) {
                if let Ty::Enum(name, _) = unwrap_alias_ty(&field.ty) {
                    fsm.enum_name.clone_from(name);
                }
            }
        }
        let system_bound = system_expr_bound(ctx, system);
        for derived in &mut system.derived_fields {
            derived.body = resolve_expr(ctx, &system_bound, &derived.body);
            derived.ty = ctx.resolve_ty(&derived.ty);
        }
        for invariant in &mut system.invariants {
            invariant.body = resolve_expr(ctx, &system_bound, &invariant.body);
        }
        for cmd in &mut system.commands {
            let (resolved_params, command_bound) =
                resolve_params_lr(ctx, &cmd.params, system_bound.clone());
            cmd.preconditions = cmd
                .preconditions
                .iter()
                .map(|e| resolve_expr(ctx, &command_bound, e))
                .collect();
            cmd.guards = cmd
                .guards
                .iter()
                .map(|e| resolve_expr(ctx, &command_bound, e))
                .collect();
            cmd.params = resolved_params;
            // resolve command return type
            if let Some(ref mut rt) = cmd.return_type {
                *rt = ctx.resolve_ty(rt);
            }
        }
        for step in &mut system.actions {
            let (resolved_params, mut step_bound) =
                resolve_params_lr(ctx, &step.params, system_bound.clone());
            step.params = resolved_params;
            step.preconditions = step
                .preconditions
                .iter()
                .map(|e| resolve_expr(ctx, &step_bound, e))
                .collect();
            step.guards = step
                .guards
                .iter()
                .map(|e| resolve_expr(ctx, &step_bound, e))
                .collect();
            // Postconditions see the invocation's parameters, not body locals.
            step.ensures = step
                .ensures
                .iter()
                .map(|e| resolve_expr(ctx, &step_bound, e))
                .collect();
            step.body = resolve_event_actions(ctx, &mut step_bound, &step.body);
            if let Some(value) = &mut step.return_expr {
                let expected = system
                    .commands
                    .iter()
                    .find(|cmd| cmd.name == step.name)
                    .and_then(|cmd| cmd.return_type.as_ref());
                *value = match expected {
                    Some(ty) => {
                        expr::ExpectedTypeMode::CommandReturn.resolve(ctx, &step_bound, value, ty)
                    }
                    None => resolve_expr(ctx, &step_bound, value),
                };
            }
        }
        for query in &mut system.queries {
            let (resolved_params, query_bound) =
                resolve_params_lr(ctx, &query.params, system_bound.clone());
            query.params = resolved_params;
            query.body = resolve_expr(ctx, &query_bound, &query.body);
        }
        for proc in &mut system.procs {
            let (params, bound) = resolve_params_lr(ctx, &proc.params, system_bound.clone());
            proc.params = params;
            proc.requires = proc
                .requires
                .as_ref()
                .map(|expr| resolve_expr(ctx, &bound, expr));
            for node in &mut proc.nodes {
                node.args = node
                    .args
                    .iter()
                    .map(|expr| resolve_expr(ctx, &bound, expr))
                    .collect();
            }
        }
        // resolve system-local preds
        for pred in &mut system.preds {
            let (resolved_params, pred_bound) =
                resolve_params_lr(ctx, &pred.params, system_bound.clone());
            pred.params = resolved_params;
            pred.body = resolve_expr(ctx, &pred_bound, &pred.body);
        }
        ctx.report_missing_calls(
            &mut env.errors,
            env.decls
                .get(origin.unwrap_or(local))
                .and_then(|d| d.file.as_deref()),
        );
    }
}

fn system_expr_bound(ctx: &Ctx, system: &ESystem) -> HashMap<String, Ty> {
    let mut bound: HashMap<String, Ty> = system
        .fields
        .iter()
        .map(|field| (field.name.clone(), field.ty.clone()))
        .collect();
    for store in &system.store_params {
        let entity = ctx
            .entity_canonical
            .get(store.entity_type.as_str())
            .cloned()
            .unwrap_or_else(|| store.entity_type.clone());
        bound.insert(store.name.clone(), Ty::Store(entity));
    }
    for binding in &system.let_bindings {
        bound.insert(binding.name.clone(), Ty::Named(binding.system_type.clone()));
    }
    for derived in &system.derived_fields {
        bound.insert(derived.name.clone(), ctx.resolve_ty(&derived.ty));
    }
    for pred in &system.preds {
        let ty = pred
            .params
            .iter()
            .rev()
            .fold(Ty::Builtin(BuiltinTy::Bool), |result, (_, param)| {
                Ty::Fn(Box::new(ctx.resolve_ty(param)), Box::new(result))
            });
        bound.insert(pred.name.clone(), ty);
    }
    // System-local queries are lexical members, not unresolved module names.
    // Infer their result sorts while retaining poison for recursive cycles.
    for query in &system.queries {
        bound.insert(query.name.clone(), Ty::Error);
    }
    for _ in 0..system.queries.len() {
        for query in &system.queries {
            let (params, query_bound) = resolve_params_lr(ctx, &query.params, bound.clone());
            let result = resolve_expr(ctx, &query_bound, &query.body).ty();
            let ty = params.iter().rev().fold(result, |result, (_, param)| {
                Ty::Fn(Box::new(param.clone()), Box::new(result))
            });
            bound.insert(query.name.clone(), ty);
        }
    }
    bound
}

fn resolve_interfaces(env: &mut Env, ctx: &Ctx) {
    let contexts = modules::declaration_contexts(env);
    let origins = env.origins.clone();
    for (local, interface) in &mut env.interfaces {
        let origin = origins.get(&(super::env::DeclKind::Interface, local.clone()));
        let ctx = origin
            .and_then(|key| key.rsplit_once("::"))
            .and_then(|(module, _)| contexts.get(module))
            .unwrap_or(ctx);
        for command in &mut interface.commands {
            let (params, bound) = resolve_params_lr(ctx, &command.params, HashMap::new());
            command.params = params;
            command.preconditions = command
                .preconditions
                .iter()
                .map(|e| resolve_expr(ctx, &bound, e))
                .collect();
            command.guards = command
                .guards
                .iter()
                .map(|e| resolve_expr(ctx, &bound, e))
                .collect();
            if let Some(ty) = &mut command.return_type {
                *ty = ctx.resolve_ty(ty);
            }
        }
        ctx.report_missing_calls(
            &mut env.errors,
            env.decls
                .get(origin.unwrap_or(local))
                .and_then(|d| d.file.as_deref()),
        );
    }
}

fn resolve_externs(env: &mut Env, ctx: &Ctx) {
    let contexts = modules::declaration_contexts(env);
    let origins = env.origins.clone();
    for (local, ext) in &mut env.externs {
        let origin = origins.get(&(super::env::DeclKind::Extern, local.clone()));
        let ctx = origin
            .and_then(|key| key.rsplit_once("::"))
            .and_then(|(module, _)| contexts.get(module))
            .unwrap_or(ctx);
        if let Some(interface) = &mut ext.implements {
            *interface = ctx.canonical_name(interface).to_owned();
        }
        let mut command_bindings = HashMap::new();
        for cmd in &mut ext.commands {
            let (resolved_params, bound) = resolve_params_lr(ctx, &cmd.params, HashMap::new());
            cmd.params = resolved_params;
            cmd.preconditions = cmd
                .preconditions
                .iter()
                .map(|e| resolve_expr(ctx, &bound, e))
                .collect();
            cmd.guards = cmd
                .guards
                .iter()
                .map(|e| resolve_expr(ctx, &bound, e))
                .collect();
            command_bindings.insert(cmd.name.clone(), bound);
            if let Some(ref mut rt) = cmd.return_type {
                *rt = ctx.resolve_ty(rt);
            }
        }

        let command_return_types: HashMap<String, Option<Ty>> = ext
            .commands
            .iter()
            .map(|cmd| (cmd.name.clone(), cmd.return_type.clone()))
            .collect();

        for may in &mut ext.mays {
            let empty_bound = HashMap::new();
            let bound = command_bindings.get(&may.command).unwrap_or(&empty_bound);
            let expected_return = command_return_types
                .get(&may.command)
                .and_then(|ty| ty.as_ref());
            for ret in &mut may.returns {
                *ret = resolve_expr(ctx, bound, ret);
                if let Some(expected) = expected_return {
                    resolve_ctor_type_from_context(ret, expected);
                }
            }
        }

        for assume in &mut ext.assumes {
            if let crate::elab::types::EExternAssume::Expr(expr, _) = assume {
                *expr = resolve_expr(ctx, &HashMap::new(), expr);
            }
        }
        ctx.report_missing_calls(
            &mut env.errors,
            env.decls
                .get(origin.unwrap_or(local))
                .and_then(|d| d.file.as_deref()),
        );
    }
}

/// Each call-result binder is visible to subsequent actions in its own block.
/// Nested choices, iterations and match arms get independent lexical scopes.
fn resolve_event_actions(
    ctx: &Ctx,
    bound: &mut HashMap<String, Ty>,
    actions: &[EEventAction],
) -> Vec<EEventAction> {
    actions
        .iter()
        .map(|action| {
            let mut resolved = resolve_event_action(ctx, bound, action);
            if let EEventAction::LetCrossCall(name, system, event, _, _) = &resolved {
                let owner = match bound.get(system) {
                    Some(Ty::Named(owner)) => owner.as_str(),
                    _ => ctx.canonical_name(system),
                };
                // Missing/invalid call signatures retain poison; downstream command
                // checks diagnose them. They must never become module-global names.
                let ty = ctx
                    .command_returns
                    .get(&(owner.to_owned(), event.clone()))
                    .cloned()
                    .unwrap_or(Ty::Error);
                bound.insert(name.clone(), ty);
            }
            if let EEventAction::Expr(EExpr::VarDecl(name, Some(ty), init, ..)) = &mut resolved {
                constructor::normalize_local_payload(ctx, ty, init);
                *ty = resolve_binding_ty(ctx, name, ty, bound);
                bound.insert(name.clone(), ty.clone());
            }
            if let EEventAction::Expr(EExpr::Let(bindings, body, _)) = &mut resolved {
                if matches!(body.as_ref(), EExpr::TupleLit(_, values, _) if values.is_empty()) {
                    for (name, ty, value) in bindings {
                        if let Some(declared) = ty.as_ref() {
                            constructor::normalize_local_payload(ctx, declared, value);
                        }
                        let resolved_ty = resolve_binding_ty(
                            ctx,
                            name,
                            &ty.clone().unwrap_or_else(|| value.ty()),
                            bound,
                        );
                        *ty = Some(resolved_ty.clone());
                        bound.insert(name.clone(), resolved_ty);
                    }
                }
            }
            resolved
        })
        .collect()
}

fn resolve_event_action(ctx: &Ctx, bound: &HashMap<String, Ty>, ea: &EEventAction) -> EEventAction {
    match ea {
        EEventAction::Choose(v, ty, guard, body) => {
            let resolved_ty = ctx.resolve_ty(ty);
            let mut inner_bound = bound.clone();
            inner_bound.insert(v.clone(), resolved_ty.clone());
            EEventAction::Choose(
                v.clone(),
                resolved_ty,
                resolve_expr(ctx, &inner_bound, guard),
                resolve_event_actions(ctx, &mut inner_bound, body),
            )
        }
        EEventAction::ForAll(v, ty, body) => {
            let resolved_ty = ctx.resolve_ty(ty);
            let mut inner_bound = bound.clone();
            inner_bound.insert(v.clone(), resolved_ty.clone());
            EEventAction::ForAll(
                v.clone(),
                resolved_ty,
                resolve_event_actions(ctx, &mut inner_bound, body),
            )
        }
        EEventAction::Create(entity, store, fields) => EEventAction::Create(
            ctx.canonical_name(entity).to_owned(),
            store.clone(),
            fields
                .iter()
                .map(|(n, e)| (n.clone(), resolve_expr(ctx, bound, e)))
                .collect(),
        ),
        // The parser cannot distinguish a qualified pure helper from a
        // command when it sees `let x = M::f(...);`. Decide in lexical scope.
        EEventAction::LetCrossCall(name, sys, ev, args, crate::ast::PathSeparator::Qualified)
            if ctx
                .functions
                .contains_key(ctx.canonical_name(&format!("{sys}::{ev}"))) =>
        {
            let head = EExpr::Var(Ty::Error, format!("{sys}::{ev}"), None);
            let call = EExpr::Call(Ty::Error, Box::new(head), args.clone(), None);
            let value = resolve_expr(ctx, bound, &call);
            EEventAction::Expr(EExpr::Let(
                vec![(name.clone(), None, value)],
                Box::new(EExpr::TupleLit(Ty::Tuple(vec![]), vec![], None)),
                None,
            ))
        }
        EEventAction::LetCrossCall(name, sys, ev, args, separator) => EEventAction::LetCrossCall(
            name.clone(),
            if bound.contains_key(sys) {
                sys.clone()
            } else {
                ctx.canonical_name(sys).to_owned()
            },
            ev.clone(),
            args.iter().map(|e| resolve_expr(ctx, bound, e)).collect(),
            *separator,
        ),
        EEventAction::CrossCall(sys, ev, args) => EEventAction::CrossCall(
            if bound.contains_key(sys) {
                sys.clone()
            } else {
                ctx.canonical_name(sys).to_owned()
            },
            ev.clone(),
            args.iter().map(|e| resolve_expr(ctx, bound, e)).collect(),
        ),
        EEventAction::Match(scrutinee, arms) => EEventAction::Match(
            match scrutinee {
                EMatchScrutinee::Var(name) => EMatchScrutinee::Var(name.clone()),
                EMatchScrutinee::CrossCall(sys, ev, args) => EMatchScrutinee::CrossCall(
                    if bound.contains_key(sys) {
                        sys.clone()
                    } else {
                        ctx.canonical_name(sys).to_owned()
                    },
                    ev.clone(),
                    args.iter().map(|e| resolve_expr(ctx, bound, e)).collect(),
                ),
            },
            arms.iter()
                .map(|arm| {
                    let mut arm_bound = bound.clone();
                    collect_epattern_vars(&arm.pattern, &mut arm_bound);
                    EMatchArm {
                        pattern: arm.pattern.clone(),
                        guard: arm.guard.as_ref().map(|g| resolve_expr(ctx, &arm_bound, g)),
                        body: resolve_event_actions(ctx, &mut arm_bound, &arm.body),
                    }
                })
                .collect(),
        ),
        EEventAction::Apply(target, act, refs, args) => EEventAction::Apply(
            resolve_expr(ctx, bound, target),
            act.clone(),
            refs.iter().map(|e| resolve_expr(ctx, bound, e)).collect(),
            args.iter().map(|e| resolve_expr(ctx, bound, e)).collect(),
        ),
        EEventAction::Expr(e) => EEventAction::Expr(resolve_expr(ctx, bound, e)),
    }
}

// ── Pred/Prop/Verify/Scene/Theorem/Lemma resolution ─────────────────

/// Bare state names in a property belong to its selected systems. Lexical
/// binders (stores, givens and quantifiers) are added afterwards and shadow them.
fn property_state_bindings(ctx: &Ctx, instances: &[ELetBinding]) -> HashMap<String, Ty> {
    state_bindings_for_targets(
        ctx,
        instances
            .iter()
            .map(|instance| ctx.canonical_name(&instance.system_type)),
    )
}

fn state_bindings_for_targets<'a>(
    ctx: &Ctx,
    targets: impl Iterator<Item = &'a str>,
) -> HashMap<String, Ty> {
    let mut bound = HashMap::new();
    for target in targets {
        if let Some(fields) = ctx.system_state.get(target) {
            for (name, ty) in fields {
                bound
                    .entry(name.clone())
                    .and_modify(|t| *t = Ty::Error)
                    .or_insert_with(|| ty.clone());
            }
        }
    }
    bound
}

// A named activation introduces an entity receiver in the whole block.
// Preserve its field sorts even when the first use is in an assumption.
fn bind_property_stores(
    ctx: &Ctx,
    bound: &mut HashMap<String, Ty>,
    stores: &[EStoreDecl],
    activations: &[super::types::EActivation],
) {
    for store in stores {
        bound.insert(
            store.name.clone(),
            ctx.resolve_ty(&Ty::Store(store.entity_type.clone())),
        );
    }
    for activation in activations {
        if let Some(store) = stores.iter().find(|s| s.name == activation.store_name) {
            let ty = ctx.resolve_ty(&Ty::Entity(store.entity_type.clone()));
            for name in &activation.instances {
                bound.insert(name.clone(), ty.clone());
            }
        }
    }
}

fn resolve_verifies(env: &mut Env, ctx: &mut Ctx) {
    for verify in &mut env.verifies {
        let mut bound = property_state_bindings(ctx, &verify.let_bindings);
        bind_property_stores(ctx, &mut bound, &verify.stores, &verify.activations);
        ctx.set_verify_instances(&verify.let_bindings);
        verify.asserts = verify
            .asserts
            .iter()
            .map(|e| resolve_expr(ctx, &bound, e))
            .collect();
        verify.initial_constraints = verify
            .initial_constraints
            .iter()
            .map(|e| resolve_expr(ctx, &bound, e))
            .collect();
        ctx.observation_instances.clear();
        ctx.verify_owners.clear();
        ctx.report_missing_calls(&mut env.errors, verify.file.as_deref());
    }
}

fn resolve_scenes(env: &mut Env, ctx: &mut Ctx) {
    for scene in &mut env.scenes {
        // Collect given variables as binders — they scope over when/then sections.
        // Given vars get Ty::Entity so that field accesses (o.status) carry the
        // entity type, enabling downstream checks like match exhaustiveness.
        ctx.set_observation_instances(&scene.let_bindings);
        let mut scene_bound = property_state_bindings(ctx, &scene.let_bindings);
        bind_property_stores(ctx, &mut scene_bound, &scene.stores, &scene.activations);
        for given in &mut scene.givens {
            let resolved_ty = ctx.resolve_ty(&Ty::Named(given.entity_type.clone()));
            scene_bound.insert(given.var.clone(), resolved_ty);
            if let Some(c) = &given.condition {
                // Given conditions can reference prior given vars
                given.condition = Some(resolve_expr(ctx, &scene_bound, c));
            }
        }
        scene.given_constraints = scene
            .given_constraints
            .iter()
            .map(|expr| resolve_expr(ctx, &scene_bound, expr))
            .collect();
        for when in &mut scene.whens {
            match when {
                ESceneWhen::Action { var, args, .. } => {
                    // Resolve args BEFORE adding the action var to scope —
                    // args establish the binding, they don't reference it.
                    *args = args
                        .iter()
                        .map(|e| resolve_expr(ctx, &scene_bound, e))
                        .collect();
                    // Now add the action binding var for subsequent whens/thens
                    scene_bound.insert(var.clone(), Ty::Error);
                }
                ESceneWhen::Assume(e) => {
                    *e = resolve_expr(ctx, &scene_bound, e);
                }
            }
        }
        for (alias, owner) in &ctx.observation_instances {
            if let Some(system) = env.systems.values().find(|s| s.name == *owner) {
                for q in &system.queries {
                    ctx.scene_queries.insert(
                        (alias.clone(), q.name.clone()),
                        EQuerySig {
                            name: q.name.clone(),
                            params: q.params.clone(),
                            return_type: q.body.ty(),
                            span: q.span,
                        },
                    );
                }
            }
        }
        scene.thens = scene
            .thens
            .iter()
            .map(|e| resolve_expr(ctx, &scene_bound, e))
            .collect();
        ctx.scene_queries.clear();
        ctx.observation_instances.clear();
        ctx.report_missing_calls(&mut env.errors, scene.file.as_deref());
    }
}

fn theorem_expr_bound(env: &Env, ctx: &Ctx, targets: &[String]) -> HashMap<String, Ty> {
    let mut bound = HashMap::new();
    for target in targets {
        let Some(system) = env.lookup_system(target) else {
            continue;
        };
        if let Some(state) = ctx.system_state.get(&system.name) {
            for (name, ty) in state {
                bound
                    .entry(name.clone())
                    .and_modify(|t| *t = Ty::Error)
                    .or_insert_with(|| ty.clone());
            }
        }
    }
    bound
}

fn resolve_theorems(env: &mut Env, ctx: &Ctx) {
    let theorem_bounds = env
        .theorems
        .iter()
        .map(|theorem| theorem_expr_bound(env, ctx, &theorem.targets))
        .collect::<Vec<_>>();
    for (theorem, bound) in env.theorems.iter_mut().zip(theorem_bounds) {
        theorem.invariants = theorem
            .invariants
            .iter()
            .map(|e| resolve_expr(ctx, &bound, e))
            .collect();
        theorem.shows = theorem
            .shows
            .iter()
            .map(|e| resolve_expr(ctx, &bound, e))
            .collect();
        ctx.report_missing_calls(&mut env.errors, theorem.file.as_deref());
    }
}

fn resolve_lemmas(env: &mut Env, ctx: &Ctx) {
    for lemma in &mut env.lemmas {
        lemma.body = lemma
            .body
            .iter()
            .map(|e| resolve_expr(ctx, &HashMap::new(), e))
            .collect();
        ctx.report_missing_calls(&mut env.errors, lemma.file.as_deref());
    }
}

/// The system whose operation a two-segment path names. `inst.op` names
/// the operation of the bound instance `inst` and `Sys::op` that of the
/// system type `Sys`, so a name that is both an instance and a type
/// resolves by its separator.
pub(super) fn path_owner(
    path: &crate::ast::EventPath,
    is_system: impl Fn(&str) -> bool,
    instance_system: impl Fn(&str) -> Option<String>,
) -> Option<String> {
    use crate::ast::PathSeparator::{Member, Qualified};
    match (path.segments.as_slice(), path.separators.as_slice()) {
        ([instance, _], [Member]) => instance_system(instance),
        ([system, _], [Qualified]) => is_system(system).then(|| system.clone()),
        ([module, system, _], [Qualified, Qualified]) => {
            let owner = format!("{module}::{system}");
            is_system(&owner).then_some(owner)
        }
        _ => None,
    }
}

/// A binding is equivalent to its nominal owner only for a singleton.
fn bound_event_ref(
    path: &crate::ast::EventPath,
    system: String,
    command: &str,
    bindings: &HashMap<String, String>,
) -> crate::elab::types::EventRef {
    let mut target = crate::elab::types::EventRef::new(system, command);
    if path.separators.first() == Some(&crate::ast::PathSeparator::Member)
        && bindings.values().filter(|ty| **ty == target.system).count() > 1
    {
        target.instance = path.segments.first().cloned();
    }
    target
}

/// Resolve a parsed event path to a `(system, event)` reference and a
/// flag indicating whether the event is parameterized (per ).
/// Emits a diagnostic and returns `None` on failure.
fn resolve_event_path(
    path: &crate::ast::EventPath,
    scope: &[String],
    system_events: &HashMap<String, HashMap<String, bool>>,
    let_bindings: &HashMap<String, String>,
    errors: &mut Vec<ElabError>,
    span: crate::span::Span,
) -> Option<(crate::elab::types::EventRef, bool)> {
    use crate::elab::types::EventRef;
    let segments: &[String] = &path.segments;
    match segments {
        [_, event] | [_, _, event] => {
            let sys = if let Some(sys) = path_owner(
                path,
                |name| scope.iter().any(|s| s == name),
                |name| let_bindings.get(name).cloned(),
            ) {
                sys
            } else {
                let first = segments[..segments.len() - 1].join("::");
                errors.push(
                    ElabError::with_span(
                        ErrorKind::InvalidScope,
                        format!(
                            "{}: `{first}` is not a system name or let-binding instance in this verification site's scope (in scope: {})",
                            crate::messages::UNKNOWN_FAIR_EVENT,
                            if scope.is_empty() {
                                "<none>".to_owned()
                            } else {
                                scope.join(", ")
                            }
                        ),
                        "assumption set",
                        span,
                    )
                    .with_help(crate::messages::HINT_UNKNOWN_FAIR_EVENT),
                );
                return None;
            };

            if let Some(events) = system_events.get(&sys) {
                if let Some(&is_param) = events.get(event) {
                    return Some((bound_event_ref(path, sys, event, let_bindings), is_param));
                }
            }
            errors.push(
                ElabError::with_span(
                    ErrorKind::UndefinedRef,
                    format!(
                        "{}: `{}` is not a declared event in system `{sys}`",
                        crate::messages::UNKNOWN_FAIR_EVENT,
                        path.display()
                    ),
                    "assumption set",
                    span,
                )
                .with_help(crate::messages::HINT_UNKNOWN_FAIR_EVENT),
            );
            None
        }
        [event] => {
            // Search across the verification site's scope for any system
            // declaring this event. Each match also carries the
            // parameterized flag from the event's signature.
            let matches: Vec<(String, bool)> = scope
                .iter()
                // abide-audit: allow-silent-fallback -- iterator intentionally projects supported variants and drops nonmatching shapes
                .filter_map(|sys| {
                    system_events
                        .get(sys.as_str())
                        .and_then(|events| events.get(event))
                        .map(|&is_param| (sys.clone(), is_param))
                })
                .collect();
            match matches.len() {
                0 => {
                    errors.push(
                        ElabError::with_span(
                            ErrorKind::UndefinedRef,
                            format!(
                                "{}: `{event}` is not declared in any system in scope",
                                crate::messages::UNKNOWN_FAIR_EVENT
                            ),
                            "assumption set",
                            span,
                        )
                        .with_help(crate::messages::HINT_UNKNOWN_FAIR_EVENT),
                    );
                    None
                }
                1 => {
                    let (sys, is_param) = matches.into_iter().next().unwrap();
                    Some((EventRef::new(sys, event.clone()), is_param))
                }
                _ => {
                    let names: Vec<String> = matches.iter().map(|(s, _)| s.clone()).collect();
                    errors.push(
                        ElabError::with_span(
                            ErrorKind::AmbiguousRef,
                            format!(
                                "{}: `{event}` matches: {}",
                                crate::messages::AMBIGUOUS_FAIR_EVENT,
                                names.join(", ")
                            ),
                            "assumption set",
                            span,
                        )
                        .with_help(crate::messages::HINT_UNKNOWN_FAIR_EVENT),
                    );
                    None
                }
            }
        }
        _ => {
            errors.push(
                ElabError::with_span(
                    ErrorKind::UndefinedRef,
                    format!(
                        "{}: event path must be `Sys::event` or `event`, got {} segments",
                        crate::messages::UNKNOWN_FAIR_EVENT,
                        segments.len()
                    ),
                    "assumption set",
                    span,
                )
                .with_help(crate::messages::HINT_UNKNOWN_FAIR_EVENT),
            );
            None
        }
    }
}

fn resolve_axioms(env: &mut Env, ctx: &Ctx) {
    for axiom in &mut env.axioms {
        axiom.body = resolve_expr(ctx, &HashMap::new(), &axiom.body);
        ctx.report_missing_calls(&mut env.errors, axiom.file.as_deref());
    }
}

/// Resolve parameters left-to-right with refinement predicate binding.
/// Each param's refinement predicate can reference params declared to its left.
/// `$` and the param name are both bound to the base type inside predicates.
/// Returns (`resolved_params`, `bound_map`).
/// Unwrap `Ty::Alias` wrappers to get to the underlying type.
fn unwrap_alias_ty(ty: &Ty) -> &Ty {
    let mut current = ty;
    while let Ty::Alias(_, inner) | Ty::Newtype(_, inner) = current {
        current = inner;
    }
    current
}

pub(super) fn unwrap_parameter_alias(ty: &Ty) -> &Ty {
    match ty {
        Ty::Alias(_, inner) => unwrap_parameter_alias(inner),
        _ => ty,
    }
}

fn resolve_binding_ty(ctx: &Ctx, name: &str, ty: &Ty, bound: &HashMap<String, Ty>) -> Ty {
    let resolved_ty = ctx.resolve_ty(ty);
    // Unwrap Alias wrappers so alias-based refinements like `x: Positive`
    // (where `type Positive = int { $ > 0 }`) are resolved correctly.
    match unwrap_parameter_alias(&resolved_ty) {
        Ty::Refinement(base, pred) => {
            let mut pred_bound = bound.clone();
            pred_bound.insert("$".to_owned(), (**base).clone());
            pred_bound.insert(name.to_owned(), (**base).clone());
            let resolved_pred = resolve_expr(ctx, &pred_bound, pred);
            Ty::Refinement(base.clone(), Box::new(resolved_pred))
        }
        _ => resolved_ty.clone(),
    }
}

fn resolve_params_lr(
    ctx: &Ctx,
    params: &[(String, Ty)],
    initial_bound: HashMap<String, Ty>,
) -> (Vec<(String, Ty)>, HashMap<String, Ty>) {
    let mut bound = initial_bound;
    let mut resolved_params = Vec::new();
    for (name, ty) in params {
        let final_ty = resolve_binding_ty(ctx, name, ty, &bound);
        let base_ty = match unwrap_parameter_alias(&final_ty) {
            Ty::Refinement(base, _) => (**base).clone(),
            t => t.clone(),
        };
        bound.insert(name.clone(), base_ty);
        resolved_params.push((name.clone(), final_ty));
    }
    (resolved_params, bound)
}

fn resolve_fn(f: &mut super::types::EFn, ctx: &Ctx) {
    let (resolved_params, bound) = resolve_params_lr(ctx, &f.params, HashMap::new());
    // The body still sees the carrier and the checked predicate still uses
    // the left-to-right bindings. Retain the declared alias on the signature
    // so an assignment to a parameter can report its source type.
    f.params = resolved_params
        .into_iter()
        .zip(&f.params)
        .map(|((name, resolved), (_, declared))| {
            let ty = match declared {
                Ty::Named(alias) | Ty::Alias(alias, _)
                    if matches!(resolved, Ty::Refinement(..)) =>
                {
                    Ty::Alias(alias.clone(), Box::new(resolved))
                }
                _ => resolved,
            };
            (name, ty)
        })
        .collect();
    f.ret_ty = ctx.resolve_ty(&f.ret_ty);
    let mut bound_with_result = bound.clone();
    bound_with_result.insert("result".to_owned(), f.ret_ty.clone());
    f.contracts = f
        .contracts
        .iter()
        .map(|c| resolve_contract(ctx, &bound, &bound_with_result, c))
        .collect();
    f.body = resolve_expr_with_expected_type(ctx, &bound, &f.body, &f.ret_ty);
}

fn resolve_contract(
    ctx: &Ctx,
    bound: &HashMap<String, Ty>,
    bound_with_result: &HashMap<String, Ty>,
    c: &EContract,
) -> EContract {
    match c {
        EContract::Requires(e) => EContract::Requires(resolve_expr(ctx, bound, e)),
        EContract::Ensures(e) => {
            // 'result' is already in bound_with_result with the correct return type,
            // so resolve_expr will pick it up via the bound map.
            EContract::Ensures(resolve_expr(ctx, bound_with_result, e))
        }
        EContract::Decreases { measures, star } => EContract::Decreases {
            measures: measures
                .iter()
                .map(|e| resolve_expr(ctx, bound, e))
                .collect(),
            star: *star,
        },
        EContract::Invariant(e) => EContract::Invariant(resolve_expr(ctx, bound, e)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::Visibility;
    use crate::elab::collect;
    use crate::elab::types::{BinOp, EExpr, EFieldDefault, ESetCompBinder};
    use crate::lex;
    use crate::parse::Parser;

    fn elaborate_src(src: &str) -> Env {
        let tokens = lex::lex(src).expect("lex error");
        let mut parser = Parser::new(tokens);
        let prog = parser.parse_program().expect("parse error");
        let mut env = collect::collect(&prog);
        // Match the real elaborate_env pipeline: build working namespace first
        env.build_working_namespace();
        resolve(&mut env);
        env
    }

    #[test]
    fn nullary_bare_value_error_points_at_the_unbound_use_only() {
        for body in [
            "system S { n: int = 0; command tick() = { n' = fit; } }",
            "fn bad(x: int): int { x + fit }",
            "system S { n: int = 0; } verify bad { assume { let s = S {}; } assert always n == fit; }",
        ] {
            let src = format!("fn fit(): int requires false {{ 42 }} fn ok(fit: int): int {{ fit + fit() }} {body}");
            let env = elaborate_src(&src);
            assert_eq!(env.errors.len(), 1, "{src}: {:?}", env.errors);
            let error = &env.errors[0];
            assert_eq!(error.kind, ErrorKind::UndefinedRef);
            let span = error.span.unwrap();
            assert_eq!(span.start, src.rfind("fit").unwrap());
            assert_eq!(span.end - span.start, 3);
            assert!(error.message.contains("fit()"), "{error:?}");
        }
    }

    #[test]
    fn nullary_diagnostic_preserves_value_and_function_bindings() {
        let env = elaborate_src(
            "fn fit(): int requires false { 42 }
             const limit = 7;
             prop ready = true;
             fn inc(x: int): int { x + 1 }
             fn ok(fit: int): int { fit + limit }
             system S { fit: int = 0; command tick() when ready = { fit' = fit + limit; } }
             verify v { assume { let s = S {}; } assert always fit >= 0; }",
        );
        assert!(env.errors.is_empty(), "{:?}", env.errors);
        let ctx = Ctx::from_env(&env);
        let function = resolve_expr(
            &ctx,
            &HashMap::new(),
            &EExpr::Var(Ty::Error, "inc".into(), None),
        );
        assert!(matches!(function.ty(), Ty::Fn(..)), "{function:?}");
        assert!(ctx.missing_calls.borrow().is_empty());
    }

    #[test]
    fn initial_system_alias_preserves_exact_real_type() {
        let env = elaborate_src("system S { x: real; }
            verify initial { assume { let s = S {}; assume s.x == 1.0 / 3.0; } assert always true; }");
        assert!(env.errors.is_empty(), "{:?}", env.errors);
        let mut constraint = &env.verifies[0].initial_constraints[0];
        if let EExpr::Assume(_, inner, _) = constraint {
            constraint = inner;
        }
        let EExpr::BinOp(_, _, left, _, _) = constraint else {
            panic!("{constraint:?}")
        };
        assert!(
            matches!(left.as_ref(),EExpr::Var(Ty::Builtin(BuiltinTy::Real), key,_) if key == "S::x"),
            "{left:?}"
        );
    }

    #[test]
    fn verify_alias_binds_typed_fields_without_capturing_a_local() {
        let env = elaborate_src(
            "system Bank { x: real = 0.0; }
             verify v { assume { let k = Bank {}; } assert k.x == 0.0; }
             verify both { assume { let l = Bank {}; let r = Bank {}; } assert l.x == r.x; }",
        );
        assert!(env.errors.is_empty(), "{:?}", env.errors);
        let EExpr::BinOp(_, _, left, _, _) = &env.verifies[0].asserts[0] else {
            panic!()
        };
        assert!(
            matches!(left.as_ref(), EExpr::Var(Ty::Builtin(BuiltinTy::Real), key, _) if key == "Bank::x"),
            "{left:?}"
        );
        let EExpr::BinOp(_, _, left, right, _) = &env.verifies[1].asserts[0] else {
            panic!()
        };
        for (value, expected) in [(left, "Bank[l]::x"), (right, "Bank[r]::x")] {
            assert!(
                matches!(value.as_ref(), EExpr::Var(_,key,_) if key == expected),
                "{value:?}"
            );
        }
        let mut ctx = Ctx::from_env(&env);
        ctx.set_verify_instances(&env.verifies[0].let_bindings);
        let local = HashMap::from([("k".to_owned(), Ty::Builtin(BuiltinTy::Int))]);
        let read = EExpr::Field(
            Ty::Error,
            Box::new(EExpr::Var(Ty::Error, "k".to_owned(), None)),
            "x".to_owned(),
            None,
        );
        assert!(matches!(
            resolve_expr(&ctx, &local, &read),
            EExpr::Field(..)
        ));
    }

    #[test]
    fn property_membership_resolves_the_selected_system_field_type() {
        let env = elaborate_src(
            "system S { xs: Set<int> = Set(); } verify v { assume { let s = S {}; } assert 1 in xs; }
             scene w { given { let s = S {}; } when {} then { assert 1 in xs; } }",
        );
        for expr in [&env.verifies[0].asserts[0], &env.scenes[0].thens[0]] {
            let EExpr::In(_, _, collection, _) = expr else {
                panic!("{expr:?}")
            };
            assert!(matches!(collection.ty(), Ty::Set(_)), "{collection:?}");
        }
    }

    #[test]
    fn numeric_branch_join_precedes_division_and_local_inference() {
        let env = elaborate_src(
            "
            fn a(b: bool): real { (if b { 1 } else { 2.5 }) / 2 }
            fn b(n: int): real { (match n { k if k == 1 => k
                _ => 2.5 }) / 2 }
            fn c(b: bool): int { (if b { 1 } else { 3 }) / 2 }",
        );
        assert!(env.errors.is_empty(), "{:?}", env.errors);
        for name in ["a", "b", "c"] {
            let mut value = &env.fns[name].body;
            while let EExpr::Block(items, _) = value {
                value = items.last().unwrap();
            }
            if let EExpr::BinOp(_, BinOp::Add, _, rhs, _) = value {
                value = rhs;
            }
            let EExpr::BinOp(ty, BinOp::Div, left, _, _) = value else {
                panic!("{value:?}")
            };
            if name == "c" {
                assert!(matches!(ty, Ty::Builtin(BuiltinTy::Int)));
            } else {
                assert!(
                    matches!(left.ty(), Ty::Builtin(BuiltinTy::Real)),
                    "{value:?}"
                );
                assert!(matches!(ty, Ty::Builtin(BuiltinTy::Real)));
            }
        }
    }

    #[test]
    fn real_function_boundary_resolves_exact_integer_embedding() {
        let env = elaborate_src("fn embed(n: int): real { n }");
        assert!(env.errors.is_empty(), "{:?}", env.errors);
        assert!(
            matches!(env.fns["embed"].body.ty(), Ty::Builtin(BuiltinTy::Real)),
            "{:?}",
            env.fns["embed"].body
        );
    }

    #[test]
    fn match_payloads_retain_declared_value_sorts() {
        let env = elaborate_src(
            r"enum Choice = Value { amount: real } | Empty;
fn payload(v: Choice): int { match v { Value { amount: n } => n
 _ => 0 } }",
        );
        assert!(env.errors.is_empty(), "{:?}", env.errors);
        assert!(
            matches!(env.fns["payload"].body.ty(), Ty::Builtin(BuiltinTy::Real)),
            "{:?}",
            env.fns["payload"].body
        );
    }

    #[test]
    fn process_positional_constructor_collisions_need_an_owner() {
        for init in ["Got(3)", "@Got(3)", "@Answer::Got(3)"] {
            let env = elaborate_src(&format!(
                "enum Answer = Got {{ value: int }};
                fn Got(n: int): Answer {{ @Got {{ value: n + 1 }} }}
                system Counter {{ command run() {{ var answer: Answer = {init}; }} }}"
            ));
            if init == "@Answer::Got(3)" {
                assert!(env.errors.is_empty(), "{:?}", env.errors);
            } else {
                assert!(
                    env.errors.iter().any(|e| e.kind == ErrorKind::AmbiguousRef
                        && e.help
                            .as_deref()
                            .is_some_and(|h| h.contains("@Answer::Got"))),
                    "{init}: {:?}",
                    env.errors
                );
            }
        }
    }

    #[test]
    fn process_positional_constructor_resolves_to_named_fields() {
        let env = elaborate_src("enum Answer = Got { value: int }; system Counter { command run() { let answer: Answer = @Got(3); } }");
        assert!(env.errors.is_empty(), "{:?}", env.errors);
        let statement = &env.systems["Counter"].actions[0].body[0];
        let EEventAction::Expr(EExpr::Let(bindings, ..)) = statement else {
            panic!("{statement:?}")
        };
        assert!(
            matches!(&bindings[0].2, EExpr::CtorRecord(Ty::Enum(owner,_),_,ctor,fields,_) if owner == "Answer" && ctor == "Got" && fields.len()==1 && fields[0].0 == "value"),
            "{statement:?}"
        );
    }

    #[test]
    fn private_system_action_diagnostic_respects_resolved_functions() {
        for (call, helper, blocked) in [
            ("debit", "", true),
            ("Bank::debit", "", true),
            ("debit", "fn debit(n: int): int { n }", false),
        ] {
            let env = elaborate_src(&format!(
                "system Bank {{
                a: int = 100; b: int = 0;
                command transfer() = {{ {call}(10); var amount = 10; b' = b + amount; }}
                action debit(n: int) = {{ a' = a - n; }}
            }} {helper}"
            ));
            let (_, errors) = crate::elab::check::check(&env);
            assert_eq!(
                errors
                    .iter()
                    .any(|e| e.message.contains("private system action `Bank::debit`")),
                blocked,
                "{call} {helper}: {errors:?}"
            );
        }
    }

    #[test]
    fn match_values_determine_local_binding_sort() {
        let env = elaborate_src(
            r"fn flag(n: int): bool { let answer = match n { k if k == 0 => true
 _ => false } in answer }",
        );
        assert!(env.errors.is_empty(), "{:?}", env.errors);
        assert!(
            matches!(env.fns["flag"].body.ty(), Ty::Builtin(BuiltinTy::Bool)),
            "{:?}",
            env.fns["flag"].body
        );
    }

    #[test]
    fn constant_references_retain_value_sorts() {
        for (value, ty) in [
            ("true", BuiltinTy::Bool),
            ("1.5", BuiltinTy::Real),
            ("1.5f", BuiltinTy::Float),
        ] {
            let env = elaborate_src(&format!(
                r"const value = {value};
fn read(): int = value;"
            ));
            assert!(env.errors.is_empty(), "{:?}", env.errors);
            assert!(
                matches!(env.fns["read"].body.ty(), Ty::Builtin(actual) if actual == ty),
                "{:?}",
                env.fns["read"].body
            );
        }
    }

    #[test]
    fn entity_action_scope_retains_collection_fields_and_parameter_shadowing() {
        let env = elaborate_src(
            r"
entity Buffer {
  items: Seq<int> = Seq(3, 4);
  last: int = 0;
  action read() when #items > 0 = { last' = items[0]; }
  action shadow(items: int) when items > 0 = { last' = items; }
}
",
        );
        assert!(env.errors.is_empty(), "{:?}", env.errors);
        let buffer = env.entities.get("Buffer").unwrap();
        let EExpr::BinOp(_, _, left, _, _) = &buffer.actions[0].guards[0] else {
            panic!("guard")
        };
        let EExpr::Card(_, items, _) = left.as_ref() else {
            panic!("cardinality")
        };
        assert!(matches!(items.ty(), Ty::Seq(_)), "{:?}", items);
        let EExpr::Assign(_, _, value, _) = &buffer.actions[0].body[0] else {
            panic!("assignment")
        };
        let EExpr::Index(_, items, _, _) = value.as_ref() else {
            panic!("index")
        };
        assert!(matches!(items.ty(), Ty::Seq(_)), "{:?}", items);
        let EExpr::Assign(_, _, value, _) = &buffer.actions[1].body[0] else {
            panic!("shadow assignment")
        };
        assert!(
            matches!(value.ty(), Ty::Builtin(BuiltinTy::Int)),
            "{:?}",
            value
        );
    }

    #[test]
    fn empty_sequences_use_field_assignment_and_comparison_contexts() {
        let env = elaborate_src(
            r"
enum Opcode = Push | Halt;
entity Machine {
  code: Seq<Opcode> = Seq();
  action clear() = { code' = Seq(); }
}
system Runner(machines: Store<Machine>) {
  code: Seq<Opcode> = Seq();
  command noop() = { }
}
scene empty {
  given {
    store machines: Machine[1];
    let runner = Runner { machines: machines };
    let m = one Machine in machines;
  }
  when { runner.noop(); }
  then { assert m.code == Seq(); }
}
",
        );
        assert!(env.errors.is_empty(), "{:?}", env.errors);
        let typed = |expr: &EExpr| {
            assert!(
                matches!(expr.ty(), Ty::Seq(element) if matches!(*element, Ty::Enum(ref name, _) if name == "Opcode")),
                "{expr:?}"
            );
        };
        let machine = env.entities.get("Machine").unwrap();
        let EFieldDefault::Value(default) = machine.fields[0].default.as_ref().unwrap() else {
            panic!("default")
        };
        typed(default);
        let EExpr::Assign(_, _, rhs, _) = &machine.actions[0].body[0] else {
            panic!("assignment")
        };
        typed(rhs);
        let EFieldDefault::Value(default) = env.systems.get("Runner").unwrap().fields[0]
            .default
            .as_ref()
            .unwrap()
        else {
            panic!("system default")
        };
        typed(default);
        let EExpr::BinOp(_, _, _, rhs, _) = &env.scenes[0].thens[0] else {
            panic!("comparison")
        };
        typed(rhs);
    }

    fn elaborate_all(
        src: &str,
    ) -> (
        crate::elab::types::ElabResult,
        Vec<crate::elab::error::ElabError>,
    ) {
        let tokens = lex::lex(src).expect("lex error");
        let mut parser = Parser::new(tokens);
        let prog = parser.parse_program().expect("parse error");
        crate::elab::elaborate(&prog)
    }

    fn relation_columns(ty: &Ty) -> &[Ty] {
        let Ty::Relation(columns) = ty else {
            panic!("expected Relation result type, got {ty:?}");
        };
        columns
    }

    fn assert_builtin_int(ty: &Ty, context: &str) {
        assert!(
            matches!(ty, Ty::Builtin(BuiltinTy::Int)),
            "{context} should resolve to int, got {ty:?}"
        );
    }

    fn error_var(name: &str) -> EExpr {
        EExpr::Var(Ty::Error, name.to_owned(), None)
    }

    #[test]
    fn proc_parameters_resolve_before_lowering() {
        let (result, errors) = elaborate_all(
            r"module ProcTypes;
entity Item { id: identity; }
system Child { command touch(i: Item) = {} }
program Root {
  let child = Child {};
  proc run(i: Item, permit: bool) when permit { step = child.touch(i); }
}",
        );
        assert!(errors.is_empty(), "{errors:?}");
        let owner = result
            .systems
            .iter()
            .find(|s| s.name.ends_with("Root"))
            .unwrap();
        let proc = &owner.procs[0];
        assert!(
            matches!(&proc.params[0].1, Ty::Entity(_)),
            "{:?}",
            proc.params
        );
        assert!(matches!(
            &proc.requires,
            Some(EExpr::Var(Ty::Builtin(BuiltinTy::Bool), _, _))
        ));
        assert!(matches!(
            &proc.nodes[0].args[0],
            EExpr::Var(Ty::Entity(_), _, _)
        ));
    }

    #[test]
    fn proc_reuse_bounds_resolve_after_expansion_and_reject_unknown_proc() {
        let source = r"module ProcBounds;
system Child { command touch() = {} }
proc work(child: Child) { step = child.touch(); }
program Root { let child = Child {}; use work(child); }
verify target [depth: 2] {
 assume { let root = Root {}; proc root.work[0..1]; }
 assert true;
}";
        let (result, errors) = elaborate_all(source);
        assert!(errors.is_empty(), "{errors:?}");
        assert_eq!(result.verifies[0].proc_bounds[0].proc, "work");
        let (_, errors) = elaborate_all(&source.replace("root.work", "root.missing"));
        assert!(
            errors
                .iter()
                .any(|e| e.to_string().contains("has no proc `missing`")),
            "{errors:?}"
        );
    }

    #[test]
    fn resolve_all_types_resolves_type_alias_bodies_from_snapshot() {
        let mut env = Env::new();
        env.types
            .insert("Leaf".to_owned(), Ty::Builtin(BuiltinTy::Int));
        env.types.insert(
            "Numbers".to_owned(),
            Ty::Set(Box::new(Ty::Named("Leaf".to_owned()))),
        );

        resolve_all_types(&mut env);

        let numbers = env.types.get("Numbers").expect("alias collected");
        let Ty::Set(inner) = numbers else {
            panic!("expected Set alias body, got {numbers:?}");
        };
        assert_builtin_int(inner, "set element");
    }

    #[test]
    fn cyclic_structural_aliases_have_a_stable_diagnostic() {
        let mut env = Env::new();
        for (name, target) in [("A", "B"), ("B", "A")] {
            env.types.insert(
                name.into(),
                Ty::Alias(name.into(), Box::new(Ty::Named(target.into()))),
            );
        }
        resolve_all_types(&mut env);
        assert_eq!(env.errors.len(), 1);
        assert!(env.errors[0]
            .message
            .contains("cyclic structural type definition involving `A`"));
        assert!(matches!(env.types["A"], Ty::Error));
        assert!(matches!(env.types["B"], Ty::Error));
    }

    #[test]
    fn module_field_resolution_preserves_generic_relation_columns_for_registration() {
        let program = abide_syntax::parse::parse_string(
            "module T; enum Option<T> = Some(T) | None;
             type Edges = Rel<Option<int>, int>;
             entity Graph { id: identity; edges: Edges; }",
        )
        .unwrap();
        let mut env = crate::elab::collect::collect(&program);
        env.build_working_namespace();
        let field = env.entities["Graph"]
            .fields
            .iter()
            .find(|f| f.name == "edges")
            .unwrap();
        let mut uses = Vec::new();
        collect_all_param_uses(&field.ty, &mut uses);
        assert!(
            matches!(uses.as_slice(), [(name, args)] if name == "Option" && matches!(args.as_slice(), [Ty::Builtin(BuiltinTy::Int)])),
            "generic column before registration: {uses:?}"
        );
    }

    #[test]
    fn nested_record_fields_resolve_through_declared_aliases() {
        let mut env = Env::new();
        let string = Ty::Builtin(BuiltinTy::String);
        let oid = Ty::Alias("Oid".into(), Box::new(string));
        env.types.insert("Oid".into(), oid.clone());
        env.types.insert(
            "Tree".into(),
            Ty::Record("Tree".into(), vec![("tip".into(), Ty::Named("Oid".into()))]),
        );
        env.types.insert(
            "Commit".into(),
            Ty::Record(
                "Commit".into(),
                vec![("snapshot".into(), Ty::Named("Tree".into()))],
            ),
        );
        resolve_all_types(&mut env);
        let Ty::Record(_, commit_fields) = &env.types["Commit"] else {
            panic!("expected Commit")
        };
        for tree in [&env.types["Tree"], &commit_fields[0].1] {
            let Ty::Record(_, fields) = tree else {
                panic!("expected Tree, got {tree:?}")
            };
            assert!(
                matches!(&fields[0].1, Ty::Alias(name, base)
                if name == "Oid" && matches!(**base, Ty::Builtin(BuiltinTy::String))),
                "{fields:?}"
            );
        }
    }

    #[test]
    fn resolve_type_refinement_predicates_binds_placeholder_to_base_type() {
        let mut env = Env::new();
        env.types.insert(
            "Positive".to_owned(),
            Ty::Refinement(
                Box::new(Ty::Builtin(BuiltinTy::Int)),
                Box::new(EExpr::BinOp(
                    Ty::Error,
                    BinOp::Gt,
                    Box::new(error_var("$")),
                    Box::new(EExpr::Lit(
                        Ty::Builtin(BuiltinTy::Int),
                        Literal::Int(0),
                        None,
                    )),
                    None,
                )),
            ),
        );

        resolve_type_refinement_predicates(&mut env);

        let Some(Ty::Refinement(_, pred)) = env.types.get("Positive") else {
            panic!(
                "expected Positive refinement, got {:?}",
                env.types.get("Positive")
            );
        };
        let EExpr::BinOp(_, BinOp::Gt, lhs, _, _) = pred.as_ref() else {
            panic!("expected greater-than predicate, got {pred:?}");
        };
        assert!(
            matches!(lhs.as_ref(), EExpr::Var(Ty::Builtin(BuiltinTy::Int), name, _) if name == "$"),
            "refinement placeholder should resolve to int var, got {lhs:?}"
        );
    }

    #[test]
    fn resolve_ty_walks_composite_types_and_preserves_generic_arity() {
        let types = HashMap::from([
            ("Leaf".to_owned(), Ty::Builtin(BuiltinTy::Int)),
            (
                "Option<int>".to_owned(),
                Ty::Enum(
                    "Option<int>".to_owned(),
                    vec!["Some".to_owned(), "None".to_owned()],
                ),
            ),
        ]);
        let entities = HashMap::from([("UserAlias".to_owned(), "User".to_owned())]);
        let generic_types = HashMap::from([(
            "Option".to_owned(),
            GenericTypeDef {
                name: "Option".to_owned(),
                type_params: vec!["T".to_owned()],
                variant_names: vec!["Some".to_owned(), "None".to_owned()],
                variant_fields: vec![(
                    "Some".to_owned(),
                    vec![("value".to_owned(), Ty::Named("T".to_owned()))],
                )],
                visibility: Visibility::Private,
                span: crate::span::Span { start: 0, end: 0 },
            },
        )]);
        let unresolved = Ty::Tuple(vec![
            Ty::Record(
                "Boxed".to_owned(),
                vec![("value".to_owned(), Ty::Named("Leaf".to_owned()))],
            ),
            Ty::Param("Option".to_owned(), vec![Ty::Named("Leaf".to_owned())]),
            Ty::Alias(
                "AliasBox".to_owned(),
                Box::new(Ty::Named("Leaf".to_owned())),
            ),
            Ty::Newtype("NewBox".to_owned(), Box::new(Ty::Named("Leaf".to_owned()))),
            Ty::Fn(
                Box::new(Ty::Named("Leaf".to_owned())),
                Box::new(Ty::Named("UserAlias".to_owned())),
            ),
            Ty::Set(Box::new(Ty::Named("Leaf".to_owned()))),
            Ty::Seq(Box::new(Ty::Named("Leaf".to_owned()))),
            Ty::Map(
                Box::new(Ty::Named("Leaf".to_owned())),
                Box::new(Ty::Named("UserAlias".to_owned())),
            ),
            Ty::Store("UserAlias".to_owned()),
            Ty::Relation(vec![
                Ty::Named("Leaf".to_owned()),
                Ty::Named("UserAlias".to_owned()),
            ]),
            Ty::Tuple(vec![Ty::Named("Leaf".to_owned())]),
            Ty::Refinement(
                Box::new(Ty::Named("Leaf".to_owned())),
                Box::new(error_var("$")),
            ),
        ]);

        let resolved = resolve_ty(&types, &entities, &generic_types, &unresolved);

        let Ty::Tuple(items) = resolved else {
            panic!("expected tuple result, got {resolved:?}");
        };
        let Ty::Record(_, fields) = &items[0] else {
            panic!(
                "record arm should be preserved and walked, got {:?}",
                items[0]
            );
        };
        assert_builtin_int(&fields[0].1, "record field");
        assert!(
            matches!(&items[1], Ty::Enum(name, variants) if name == "Option<int>" && variants == &vec!["Some".to_owned(), "None".to_owned()]),
            "generic application should resolve with exact arity, got {:?}",
            items[1]
        );
        let Ty::Alias(_, alias_inner) = &items[2] else {
            panic!(
                "alias arm should be preserved and walked, got {:?}",
                items[2]
            );
        };
        assert_builtin_int(alias_inner, "alias inner");
        let Ty::Newtype(_, newtype_inner) = &items[3] else {
            panic!(
                "newtype arm should be preserved and walked, got {:?}",
                items[3]
            );
        };
        assert_builtin_int(newtype_inner, "newtype inner");
        let Ty::Fn(arg, ret) = &items[4] else {
            panic!("fn arm should be preserved and walked, got {:?}", items[4]);
        };
        assert_builtin_int(arg, "function argument");
        assert!(matches!(ret.as_ref(), Ty::Entity(name) if name == "User"));
        let Ty::Set(set_inner) = &items[5] else {
            panic!("set arm should be preserved and walked, got {:?}", items[5]);
        };
        assert_builtin_int(set_inner, "set inner");
        let Ty::Seq(seq_inner) = &items[6] else {
            panic!("seq arm should be preserved and walked, got {:?}", items[6]);
        };
        assert_builtin_int(seq_inner, "seq inner");
        let Ty::Map(map_key, map_value) = &items[7] else {
            panic!("map arm should be preserved and walked, got {:?}", items[7]);
        };
        assert_builtin_int(map_key, "map key");
        assert!(matches!(map_value.as_ref(), Ty::Entity(name) if name == "User"));
        assert!(matches!(&items[8], Ty::Store(entity) if entity == "User"));
        let Ty::Relation(columns) = &items[9] else {
            panic!(
                "relation arm should be preserved and walked, got {:?}",
                items[9]
            );
        };
        assert_builtin_int(&columns[0], "relation first column");
        assert!(matches!(&columns[1], Ty::Entity(name) if name == "User"));
        let Ty::Tuple(nested) = &items[10] else {
            panic!(
                "tuple arm should be preserved and walked, got {:?}",
                items[10]
            );
        };
        assert_builtin_int(&nested[0], "nested tuple item");
        let Ty::Refinement(base, _) = &items[11] else {
            panic!(
                "refinement arm should be preserved and walked, got {:?}",
                items[11]
            );
        };
        assert_builtin_int(base, "refinement base");
    }

    #[test]
    fn resolve_params_lr_resolves_refinement_predicates_with_prior_params() {
        let env = Env::new();
        let ctx = Ctx::from_env(&env);
        let params = vec![
            ("limit".to_owned(), Ty::Builtin(BuiltinTy::Int)),
            (
                "x".to_owned(),
                Ty::Refinement(
                    Box::new(Ty::Builtin(BuiltinTy::Int)),
                    Box::new(EExpr::BinOp(
                        Ty::Error,
                        BinOp::Gt,
                        Box::new(error_var("limit")),
                        Box::new(error_var("$")),
                        None,
                    )),
                ),
            ),
        ];

        let (resolved_params, bound) = resolve_params_lr(&ctx, &params, HashMap::new());

        assert_builtin_int(bound.get("x").expect("x should enter bound"), "x bound");
        let Ty::Refinement(_, pred) = &resolved_params[1].1 else {
            panic!(
                "refined param should remain a refinement, got {:?}",
                resolved_params[1]
            );
        };
        let EExpr::BinOp(_, BinOp::Gt, lhs, rhs, _) = pred.as_ref() else {
            panic!("expected resolved refinement predicate, got {pred:?}");
        };
        assert!(
            matches!(lhs.as_ref(), EExpr::Var(Ty::Builtin(BuiltinTy::Int), name, _) if name == "limit"),
            "left-to-right param binding should resolve prior param, got {lhs:?}"
        );
        assert!(
            matches!(rhs.as_ref(), EExpr::Var(Ty::Builtin(BuiltinTy::Int), name, _) if name == "$"),
            "placeholder binding should resolve to the refinement base, got {rhs:?}"
        );
    }

    #[test]
    fn operation_qualifiers_never_switch_namespaces() {
        use crate::ast::{EventPath, PathSeparator};
        let mut path = EventPath::qualified(
            vec!["Worker".into(), "run".into()],
            crate::span::Span { start: 0, end: 1 },
        );
        assert_eq!(path_owner(&path, |_| false, |_| Some("Fast".into())), None);
        path.separators = vec![PathSeparator::Member];
        assert_eq!(path_owner(&path, |_| true, |_| None), None);
    }

    #[test]
    fn event_path_resolution_accepts_system_and_instance_qualified_paths() {
        let system_events = HashMap::from([(
            "S".to_owned(),
            HashMap::from([("tick".to_owned(), false), ("param_tick".to_owned(), true)]),
        )]);
        let scope = vec!["S".to_owned()];
        let let_bindings = HashMap::from([("s".to_owned(), "S".to_owned())]);
        let mut errors = Vec::new();
        let span = crate::span::Span { start: 1, end: 2 };

        let system_path =
            crate::ast::EventPath::qualified(vec!["S".to_owned(), "tick".to_owned()], span);
        let resolved = resolve_event_path(
            &system_path,
            &scope,
            &system_events,
            &let_bindings,
            &mut errors,
            span,
        )
        .expect("system-qualified event should resolve");
        assert_eq!(resolved.0, crate::elab::types::EventRef::new("S", "tick"));
        assert!(!resolved.1);

        let instance_path = crate::ast::EventPath {
            segments: vec!["s".into(), "param_tick".into()],
            separators: vec![crate::ast::PathSeparator::Member],
            span,
        };
        let resolved = resolve_event_path(
            &instance_path,
            &scope,
            &system_events,
            &let_bindings,
            &mut errors,
            span,
        )
        .expect("instance-qualified event should resolve through let binding");
        assert_eq!(
            resolved.0,
            crate::elab::types::EventRef::new("S", "param_tick")
        );
        assert!(resolved.1);
        assert!(errors.is_empty(), "unexpected errors: {errors:?}");
    }

    /// `let Worker = Fast {};` beside a `Worker` system: `Worker.run` is the
    /// instance's operation and `Worker::run` the type's, in the same scope.
    #[test]
    fn a_dotted_path_names_the_bound_instance_and_a_qualified_path_the_type() {
        let system_events = HashMap::from([
            (
                "Worker".to_owned(),
                HashMap::from([("run".to_owned(), false)]),
            ),
            (
                "Fast".to_owned(),
                HashMap::from([("run".to_owned(), false)]),
            ),
        ]);
        let scope = vec!["Fast".to_owned(), "Worker".to_owned()];
        let let_bindings = HashMap::from([
            ("Worker".to_owned(), "Fast".to_owned()),
            ("w".to_owned(), "Worker".to_owned()),
        ]);
        let span = crate::span::Span { start: 1, end: 2 };
        let mut errors = Vec::new();
        let path = |sep: crate::ast::PathSeparator| crate::ast::EventPath {
            segments: vec!["Worker".to_owned(), "run".to_owned()],
            separators: vec![sep],
            span,
        };
        let resolve = |path: &crate::ast::EventPath, errors: &mut Vec<ElabError>| {
            resolve_event_path(path, &scope, &system_events, &let_bindings, errors, span)
                .map(|(event, _)| event)
        };
        let member = resolve(&path(crate::ast::PathSeparator::Member), &mut errors);
        let qualified = resolve(&path(crate::ast::PathSeparator::Qualified), &mut errors);
        assert_eq!(
            member,
            Some(crate::elab::types::EventRef::new("Fast", "run"))
        );
        assert_eq!(
            qualified,
            Some(crate::elab::types::EventRef::new("Worker", "run"))
        );
        assert!(errors.is_empty(), "unexpected errors: {errors:?}");
    }

    #[test]
    fn event_path_resolution_handles_unqualified_unknown_single_and_ambiguous_events() {
        let system_events = HashMap::from([
            (
                "A".to_owned(),
                HashMap::from([("tick".to_owned(), false), ("shared".to_owned(), false)]),
            ),
            ("B".to_owned(), HashMap::from([("shared".to_owned(), true)])),
        ]);
        let scope = vec!["A".to_owned(), "B".to_owned()];
        let let_bindings = HashMap::new();
        let span = crate::span::Span { start: 3, end: 4 };
        let mut errors = Vec::new();

        let single = crate::ast::EventPath::qualified(vec!["tick".to_owned()], span);
        let resolved = resolve_event_path(
            &single,
            &scope,
            &system_events,
            &let_bindings,
            &mut errors,
            span,
        )
        .expect("single unqualified match should resolve");
        assert_eq!(resolved.0, crate::elab::types::EventRef::new("A", "tick"));
        assert!(!resolved.1);

        let unknown = crate::ast::EventPath::qualified(vec!["missing".to_owned()], span);
        assert!(
            resolve_event_path(
                &unknown,
                &scope,
                &system_events,
                &let_bindings,
                &mut errors,
                span,
            )
            .is_none(),
            "unknown unqualified event should fail"
        );

        let ambiguous = crate::ast::EventPath::qualified(vec!["shared".to_owned()], span);
        assert!(
            resolve_event_path(
                &ambiguous,
                &scope,
                &system_events,
                &let_bindings,
                &mut errors,
                span,
            )
            .is_none(),
            "ambiguous unqualified event should fail"
        );

        assert!(errors
            .iter()
            .any(|error| error.message.contains("not declared in any system")));
        assert!(errors
            .iter()
            .any(|error| error.message.contains("matches: A, B")));
    }

    #[test]
    fn bindings_without_removes_only_shadowed_names() {
        let bindings = HashMap::from([
            ("shadowed".to_owned(), "CanonicalShadowed".to_owned()),
            ("kept".to_owned(), "CanonicalKept".to_owned()),
        ]);

        let filtered = bindings_without(&bindings, &["shadowed"]);

        assert_eq!(filtered.len(), 1);
        assert_eq!(
            filtered.get("kept").map(String::as_str),
            Some("CanonicalKept")
        );
        assert!(!filtered.contains_key("shadowed"));
        assert_eq!(
            bindings.get("shadowed").map(String::as_str),
            Some("CanonicalShadowed"),
            "original bindings should not be mutated"
        );
    }

    #[test]
    fn use_all_unknown_module_reports_warning_when_modules_are_known() {
        let env = elaborate_src(
            r"module App;
use Missing::*;
enum Local = Here;",
        );

        assert!(
            env.errors.iter().any(|error| {
                error.severity == super::super::error::Severity::Warning
                    && error
                        .message
                        .contains("unknown module 'Missing' in use declaration")
            }),
            "expected unknown module warning, got {:?}",
            env.errors
        );
    }

    #[test]
    fn use_cycle_reachable_from_root_reports_warning() {
        use crate::elab;
        use crate::elab::env::Env;

        let mut env = Env::new();

        let tokens_a = lex::lex(
            r"module A;
use B::Thing;
enum Other = O;",
        )
        .unwrap();
        let mut parser_a = Parser::new(tokens_a);
        let prog_a = parser_a.parse_program().unwrap();
        collect::collect_into(&mut env, &prog_a);
        env.module_name = None;

        let tokens_b = lex::lex(
            r"module B;
use A::Other;
enum Thing = T;",
        )
        .unwrap();
        let mut parser_b = Parser::new(tokens_b);
        let prog_b = parser_b.parse_program().unwrap();
        collect::collect_into(&mut env, &prog_b);
        env.module_name = Some("A".to_owned());

        let (_result, errors) = elab::elaborate_env(env);

        assert!(
            errors.iter().any(|error| {
                error.severity == super::super::error::Severity::Warning
                    && error.message.contains("circular use dependency")
                    && error.message.contains("A")
                    && error.message.contains("B")
            }),
            "expected reachable cycle warning, got {:?}",
            errors
        );
    }

    #[test]
    fn dfs_use_cycle_reports_cycle_from_repeated_stack_node() {
        use std::collections::{BTreeMap, BTreeSet};

        let deps = BTreeMap::from([
            ("A".to_owned(), BTreeSet::from(["B".to_owned()])),
            ("B".to_owned(), BTreeSet::from(["A".to_owned()])),
        ]);

        let cycle = dfs_use_cycle(
            "A",
            &deps,
            &mut BTreeSet::new(),
            &mut BTreeSet::new(),
            &mut Vec::new(),
        )
        .expect("expected cycle");

        assert_eq!(cycle, vec!["A", "B", "A"]);
    }

    #[test]
    fn check_use_cycles_uses_first_cycle_edge_location() {
        use crate::ast::UseDecl;
        use crate::elab::env::{Env, UseDeclEntry};
        use crate::span::Span;

        let mut env = Env::new();
        env.known_modules.insert("A".to_owned());
        env.known_modules.insert("B".to_owned());
        env.use_decls = vec![
            UseDeclEntry {
                decl: UseDecl::Single {
                    module: "B".to_owned(),
                    name: "Thing".to_owned(),
                    span: Span { start: 10, end: 20 },
                },
                source_module: Some("A".to_owned()),
                source_file: Some("a.ab".to_owned()),
            },
            UseDeclEntry {
                decl: UseDecl::Single {
                    module: "A".to_owned(),
                    name: "Other".to_owned(),
                    span: Span { start: 30, end: 40 },
                },
                source_module: Some("B".to_owned()),
                source_file: Some("b.ab".to_owned()),
            },
        ];

        check_use_cycles(&mut env, Some("A"));

        let warning = env
            .errors
            .iter()
            .find(|error| error.message.contains("circular use dependency"))
            .expect("expected cycle warning");
        assert_eq!(warning.message, "circular use dependency: A → B → A");
        assert_eq!(warning.file.as_deref(), Some("a.ab"));
        assert_eq!(warning.span, Some(Span { start: 10, end: 20 }));
    }

    #[test]
    fn check_import_target_warns_for_unknown_module_only_when_modules_are_known() {
        use crate::elab::env::Env;
        use crate::span::Span;
        use std::collections::HashSet;

        let env = Env::new();
        let span = Span { start: 1, end: 5 };

        assert!(
            check_import_target(&env, &HashSet::new(), "Missing", "Thing", Some("App"), span)
                .is_none(),
            "single-file/no-module mode should ignore unresolved use targets"
        );

        let known_modules = HashSet::from(["App".to_owned()]);
        let warning =
            check_import_target(&env, &known_modules, "Missing", "Thing", Some("App"), span)
                .expect("known module graph should warn on unknown target module");

        assert_eq!(warning.severity, super::super::error::Severity::Warning);
        assert!(warning
            .message
            .contains("unknown module 'Missing' in use declaration"));
        assert_eq!(warning.span, Some(span));
    }

    #[test]
    fn check_import_target_reports_missing_export_in_known_module() {
        use crate::elab::env::Env;
        use crate::span::Span;
        use std::collections::HashSet;

        let env = Env::new();
        let span = Span { start: 8, end: 13 };
        let known_modules = HashSet::from(["Lib".to_owned()]);

        let error = check_import_target(&env, &known_modules, "Lib", "Thing", Some("App"), span)
            .expect("known module without target declaration should error");

        assert_eq!(error.severity, super::super::error::Severity::Error);
        assert_eq!(error.message, "module 'Lib' does not export 'Thing'");
        assert_eq!(error.span, Some(span));
    }

    #[test]
    fn same_module_use_is_not_reported_as_cycle() {
        let env = elaborate_src(
            r"module A;
use A::*;
enum Local = Here;",
        );

        assert!(
            env.errors
                .iter()
                .all(|error| !error.message.contains("circular use dependency")),
            "same-module imports should not create use-cycle diagnostics: {:?}",
            env.errors
        );
    }

    #[test]
    fn combined_store_capacity_counts_each_entity_separately() {
        let max = i64::try_from(usize::MAX / 2).unwrap();
        let source = format!(
            "entity Cell {{ x: int = 0; }}
            entity Other {{ x: int = 0; }}
            system Caller(a: Store<Cell>) {{}}
            verify huge {{ assume {{
                store a: Cell[0..{max}]; store b: Cell[0..{max}]; store c: Other[0..2];
                let s = Caller {{ a: a }};
            }} assert true; }}"
        );
        let (_, valid) = elaborate_all(&source);
        assert!(valid.is_empty(), "{valid:?}");
        let (_, overflow) = elaborate_all(&source.replace("c: Other", "c: Cell"));
        assert!(
            overflow
                .iter()
                .any(|error| error.message.contains("combined store capacity")
                    && error.message.contains("Cell")),
            "{overflow:?}"
        );
    }

    #[test]
    fn store_param_bounds_validate_bound_store_scopes() {
        let (_result, errors) = elaborate_all(
            r"entity Order { status: int = 0; }
system Shop(orders: Store<Order>[1..2]) {}
verify too_many_orders {
assume {
store orders: Order[3];
let shop = Shop { orders: orders };
}
assert true;
}",
        );

        assert!(
            errors.iter().any(|err| err.message.contains(
                "binds store `orders` with upper bound 3 to `Shop::orders`, which allows at most 2"
            )),
            "expected store parameter bound error, got: {errors:?}"
        );
    }

    #[test]
    fn store_param_min_bounds_reject_loose_store_scope() {
        let (_result, errors) = elaborate_all(
            r"entity Order { status: int = 0; }
system Shop(orders: Store<Order>[1..4]) {}
verify maybe_empty_orders {
assume {
store orders: Order[0..4];
let shop = Shop { orders: orders };
}
assert true;
}",
        );

        assert!(
            errors.iter().any(|err| err.message.contains(
                "binds store `orders` with lower bound 0 to `Shop::orders`, which requires at least 1 active entity slot"
            )),
            "expected store parameter lower-bound error, got: {errors:?}"
        );
    }

    #[test]
    fn store_param_exact_bounds_reject_loose_store_scope() {
        let (_result, errors) = elaborate_all(
            r"entity Order { status: int = 0; }
system Shop(orders: Store<Order>[2]) {}
verify maybe_two_orders {
assume {
store orders: Order[0..2];
let shop = Shop { orders: orders };
}
assert true;
}",
        );

        assert!(
            errors.iter().any(|err| err.message.contains(
                "binds store `orders` with lower bound 0 to `Shop::orders`, which requires at least 2 active entity slot"
            )),
            "expected exact store parameter lower-bound error, got: {errors:?}"
        );
    }

    #[test]
    fn store_param_exact_bounds_accept_matching_store_scope() {
        let (_result, errors) = elaborate_all(
            r"entity Order { status: int = 0; }
system Shop(orders: Store<Order>[2]) {}
verify exact_orders {
assume {
store orders: Order[2];
let shop = Shop { orders: orders };
}
assert true;
}",
        );

        assert!(errors.is_empty(), "expected no errors, got: {errors:?}");
    }

    #[test]
    fn program_store_params_must_satisfy_child_system_contracts() {
        let (_result, errors) = elaborate_all(
            r"entity Order { status: int = 0; }
system Shop(orders: Store<Order>[2]) {}
program Demo(orders: Store<Order>[0..2]) {
let shop = Shop { orders: orders };
}",
        );

        assert!(
            errors.iter().any(|err| err.message.contains(
                "program/system `Demo` binds store parameter `orders` with lower bound 0 to `Shop::orders`, which requires at least 2 active entity slot"
            )),
            "expected program store parameter lower-bound error, got: {errors:?}"
        );
    }

    #[test]
    fn program_store_params_accept_matching_child_system_contracts() {
        let (_result, errors) = elaborate_all(
            r"entity Order { status: int = 0; }
system Shop(orders: Store<Order>[2]) {}
program Demo(orders: Store<Order>[2]) {
let shop = Shop { orders: orders };
}",
        );

        assert!(errors.is_empty(), "expected no errors, got: {errors:?}");
    }

    #[test]
    fn cross_module_imports_are_allowed_without_visibility_gate() {
        // Module "Importer" imports private type from "Provider".
        // In multi-file: Provider defines Secret, Importer uses it.
        // In single-file simulation: we collect into env as Importer,
        // then manually insert a Provider declaration.
        let tokens = lex::lex(
            r"module Importer;
use Provider::Secret;",
        )
        .unwrap();
        let mut parser = Parser::new(tokens);
        let prog = parser.parse_program().unwrap();
        let mut env = collect::collect(&prog);

        // Simulate a declaration from module Provider (as if loaded from another file)
        let info = env.make_decl_info(
            crate::elab::env::DeclKind::Type,
            "Secret".to_string(),
            Some(Ty::Enum("Secret".to_string(), vec!["X".to_string()])),
            Visibility::Private,
            crate::span::Span { start: 0, end: 0 },
        );
        // Override the module to Provider (make_decl_info uses current module)
        let info = crate::elab::env::DeclInfo {
            module: Some("Provider".to_string()),
            ..info
        };
        env.decls.insert("Provider::Secret".to_string(), info);
        env.known_modules.insert("Provider".to_string());
        env.types.insert(
            "Secret".to_string(),
            Ty::Enum("Secret".to_string(), vec!["X".to_string()]),
        );

        resolve(&mut env);
        assert!(
            !env.errors
                .iter()
                .any(|e| e.message.contains("cannot import private")),
            "cross-module imports should not require explicit visibility, got: {:?}",
            env.errors
        );
    }

    #[test]
    fn import_no_error() {
        let env = elaborate_src(
            r"module TestMod;
enum Status = Active;
use TestMod::Status;",
        );
        assert!(
            !env.errors
                .iter()
                .any(|e| e.message.contains("cannot import private")),
            "imports should not produce privacy errors, got: {:?}",
            env.errors
        );
    }

    #[test]
    fn unknown_named_type_becomes_poison_type_after_resolution() {
        let env = elaborate_src("entity User { status: MissingType; }");
        assert!(
            env.errors
                .iter()
                .any(|e| e.message.contains("unknown type `MissingType`")),
            "expected unknown type diagnostic, got: {:?}",
            env.errors
        );
        let user = env.entities.get("User").expect("entity collected");
        assert!(
            matches!(user.fields[0].ty, Ty::Error),
            "unknown named types should be rewritten to poison, got: {:?}",
            user.fields[0].ty
        );
    }

    #[test]
    fn extern_outcomes_resolve_command_parameters_and_numeric_negation() {
        for ty in ["real", "float", "int"] {
            let env = elaborate_src(&format!("extern Quote {{ command quote(value: {ty}) -> {ty}; may quote {{ return value; return -value; }} }}"));
            assert!(env.errors.is_empty(), "{ty}: {:?}", env.errors);
            let gateway = env.externs.get("Quote").unwrap();
            let expected = gateway.commands[0].return_type.as_ref().unwrap();
            for value in &gateway.mays[0].returns {
                assert_eq!(value.ty().name(), expected.name(), "{ty}: {value:?}");
            }
        }
        let env = elaborate_src(
            "extern Quote { command quote(value: real) -> real; may quote { return true; } }",
        );
        let (_, errors) = crate::elab::check::check(&env);
        assert!(
            errors
                .iter()
                .any(|error| error.message.contains("returns `bool`")),
            "{errors:?}"
        );
    }

    #[test]
    fn extern_command_return_type_and_may_returns_are_resolved() {
        let env = elaborate_src(
            r"enum AuthorizationResult = Authorized | Denied;
extern InsuranceGateway {
command authorize(patient_id: identity) -> AuthorizationResult;
may authorize {
return @Authorized;
return @Denied;
}
}",
        );

        assert!(
            env.errors.is_empty(),
            "extern result fixture should resolve without errors: {:?}",
            env.errors
        );
        let gateway = env
            .externs
            .get("InsuranceGateway")
            .expect("extern collected");
        let command = gateway
            .commands
            .iter()
            .find(|command| command.name == "authorize")
            .expect("extern command collected");
        assert!(
            matches!(
                command.return_type,
                Some(Ty::Enum(ref name, _)) if name == "AuthorizationResult"
            ),
            "extern command result type should resolve to enum, got {:?}",
            command.return_type
        );
        let may = gateway.mays.first().expect("may block collected");
        assert!(may.returns.iter().all(|ret| matches!(
            ret,
            EExpr::Var(Ty::Enum(name, _), _, _) if name == "AuthorizationResult"
        )));
    }

    #[test]
    fn match_guard_constructor_atoms_do_not_bind_to_bare_constructor_patterns() {
        let (result, errors) = elaborate_all(
            r"enum Status = Open | Closed;
verify guarded_match_constructor_atom {
assert match @Open {
Open if @Open == @Open => true
Open => false
Closed => true
};
}",
        );

        assert!(
            errors.is_empty(),
            "guarded match should elaborate without errors, got: {errors:?}"
        );
        let verify = result.verifies.first().expect("verify block collected");
        let EExpr::Match(_, arms, _) = verify.asserts.first().expect("assert collected") else {
            panic!("expected match assertion, got {:?}", verify.asserts.first());
        };
        let Some(EExpr::BinOp(_, BinOp::Eq, lhs, rhs, _)) = arms[0].1.as_ref() else {
            panic!("expected equality guard, got {:?}", arms[0].1);
        };

        for side in [lhs.as_ref(), rhs.as_ref()] {
            assert!(
                matches!(side, EExpr::Var(Ty::Enum(name, _), ctor, _) if name == "Status" && ctor == "Open"),
                "guard constructor atom should resolve to Status::Open, got {side:?}"
            );
        }
    }

    #[test]
    fn large_int_literal_coercion_to_real_is_exact() {
        let (result, errors) = elaborate_all("entity Order { total: real = 9007199254740993; }");
        assert!(errors.is_empty(), "{errors:?}");
        let Some(EFieldDefault::Value(EExpr::Lit(_, Literal::Real(value), _))) =
            &result.entities[0].fields[0].default
        else {
            panic!("expected a real default");
        };
        assert_eq!(value.to_string(), "9007199254740993");
    }

    #[test]
    fn int_literal_field_default_is_coerced_to_real() {
        let (result, errors) = elaborate_all("entity Order { total: real = 0; }");
        assert!(
            errors.is_empty(),
            "real field defaults should accept int literals, got: {:?}",
            errors
        );

        let order = result
            .entities
            .iter()
            .find(|entity| entity.name == "Order")
            .expect("entity collected");
        let field = order
            .fields
            .iter()
            .find(|field| field.name == "total")
            .expect("total field present");
        match field.default.as_ref() {
            Some(EFieldDefault::Value(EExpr::Lit(
                Ty::Builtin(BuiltinTy::Real),
                Literal::Real(value),
                _,
            ))) => {
                assert_eq!(*value, abide_core::real::Real::ZERO);
            }
            other => panic!("expected real literal default after coercion, got {other:?}"),
        }
    }

    #[test]
    fn int_variable_field_default_still_errors_for_real() {
        let (_result, errors) = elaborate_all(
            r"enum Outcome = Ok { value: real };
system Bank {
command open_account(initial_balance: int) -> Outcome = {
return @Ok { value: initial_balance };
}
}",
        );
        assert!(
            errors
                .iter()
                .any(|e| e.message.contains("field `value` of type `int`")
                    && e.message.contains("expects `real`")),
            "int variables should not be coerced to real return payloads, got: {:?}",
            errors
        );
    }

    #[test]
    fn end_to_end_cross_module_import_materializes() {
        // Full pipeline: two modules, one imports a type from the other.
        // After elaborate_env, the imported type should be usable in the
        // working namespace (bare-name types map).
        use crate::elab;
        use crate::elab::env::Env;

        let mut env = Env::new();

        // File 1: module Provider declares enum Status = Active | Inactive
        env.module_name = None;
        let tokens1 = lex::lex(
            r"module Provider;
enum Status = Active | Inactive;",
        )
        .unwrap();
        let mut p1 = Parser::new(tokens1);
        let prog1 = p1.parse_program().unwrap();
        collect::collect_into(&mut env, &prog1);
        // First file → keep its module as root is wrong here; we want Consumer as root.
        // So save Provider's module and reset.
        let _provider_module = env.module_name.take();

        // File 2: module Consumer imports Status from Provider
        let tokens2 = lex::lex(
            r"module Consumer;
use Provider::Status;",
        )
        .unwrap();
        let mut p2 = Parser::new(tokens2);
        let prog2 = p2.parse_program().unwrap();
        collect::collect_into(&mut env, &prog2);
        // Consumer is the root module (the one whose namespace we're building)
        // env.module_name is now Some("Consumer")

        // Run elaborate_env which calls build_working_namespace + resolve
        let (result, errors) = elab::elaborate_env(env);

        // Should have no errors
        let import_errors: Vec<_> = errors
            .iter()
            .filter(|e| {
                e.message.contains("cannot import")
                    || e.message.contains("does not export")
                    || e.message.contains("unknown module")
            })
            .collect();
        assert!(
            import_errors.is_empty(),
            "cross-module import should succeed, got: {import_errors:?}"
        );

        // The imported type "Status" should appear in the result types
        let has_status = result.types.iter().any(|t| t.name == "Provider::Status");
        assert!(
            has_status,
            "imported type 'Status' should be in elaboration result types, got: {:?}",
            result.types.iter().map(|t| &t.name).collect::<Vec<_>>()
        );
    }

    #[test]
    fn end_to_end_use_all_imports_module_names() {
        use crate::elab;
        use crate::elab::env::Env;

        let mut env = Env::new();

        // File 1: module Lib with two ordinary declarations
        env.module_name = None;
        let tokens1 = lex::lex(
            r"module Lib;
enum Color = Red | Blue;
enum Secret = X | Y;",
        )
        .unwrap();
        let mut p1 = Parser::new(tokens1);
        let prog1 = p1.parse_program().unwrap();
        collect::collect_into(&mut env, &prog1);
        env.module_name = None; // Reset for next file

        // File 2: module App uses Lib::*
        let tokens2 = lex::lex(
            r"module App;
use Lib::*;",
        )
        .unwrap();
        let mut p2 = Parser::new(tokens2);
        let prog2 = p2.parse_program().unwrap();
        collect::collect_into(&mut env, &prog2);
        // App is root

        let (result, errors) = elab::elaborate_env(env);

        let import_errors: Vec<_> = errors
            .iter()
            .filter(|e| e.message.contains("cannot import") || e.message.contains("unknown"))
            .collect();
        assert!(
            import_errors.is_empty(),
            "use Lib::* should succeed: {import_errors:?}"
        );

        // Color should be imported
        let has_color = result.types.iter().any(|t| t.name == "Lib::Color");
        assert!(has_color, "Color should be imported via use Lib::*");

        // Secret should also be imported
        let has_secret = result.types.iter().any(|t| t.name == "Lib::Secret");
        assert!(has_secret, "Secret should be imported via use Lib::*");
    }

    #[test]
    fn constant_identity_is_distinct_from_local_binders() {
        for (prefix, expected) in [
            (
                r"module Application;
",
                "Application::limit",
            ),
            ("", "::limit"),
        ] {
            let env = elaborate_src(&format!(
                r"{prefix}const limit = 1;
fn read_limit(): int = limit;
fn local(limit: int): int = limit;"
            ));
            assert!(env.errors.is_empty(), "{:?}", env.errors);
            let EExpr::Var(_, name, _) = &env.fns["read_limit"].body else {
                panic!("expected constant reference")
            };
            assert_eq!(name, expected);
            assert!(env.consts.contains_key(expected));
            assert!(matches!(&env.fns["local"].body, EExpr::Var(_, name, _) if name == "limit"));
        }
    }

    #[test]
    fn imported_refinement_materializes_private_helper() {
        let mut env = Env::new();
        for source in [
            r"module Library;
fn hidden(): int = 1;
fn answer(x: int{$ >= hidden()}): int = x;",
            r"module Application;
use Library::answer;
fn hidden(): int = 2;",
        ] {
            env.module_name = None;
            let mut parser = Parser::new(lex::lex(source).unwrap());
            collect::collect_into(&mut env, &parser.parse_program().unwrap());
        }
        env.build_working_namespace();
        resolve(&mut env);
        assert!(env.errors.is_empty(), "{:?}", env.errors);
        assert!(
            env.fns.contains_key("Library::hidden"),
            "{:?}",
            env.fns.keys()
        );
    }

    #[test]
    fn imported_fsm_uses_its_fields_canonical_enum_identity() {
        let mut env = Env::new();
        for source in [
            r"module Library;
enum State = Open | Done;
entity Cell { status: State = @Open; fsm status { @Open -> @Done;
 @Done ->; } }
system Machine { status: State = @Open; fsm status { @Open -> @Done;
 @Done ->; } }",
            r"module Application;
use Library::*;",
        ] {
            env.module_name = None;
            let mut parser = Parser::new(lex::lex(source).unwrap());
            collect::collect_into(&mut env, &parser.parse_program().unwrap());
        }
        env.build_working_namespace();
        resolve(&mut env);
        assert!(env.errors.is_empty(), "{:?}", env.errors);
        assert_eq!(
            env.entities["Cell"].fsm_decls[0].enum_name,
            "Library::State"
        );
        assert_eq!(
            env.systems["Machine"].fsm_decls[0].enum_name,
            "Library::State"
        );
    }

    #[test]
    fn imported_command_result_binder_retains_local_name_and_sort() {
        let mut env = Env::new();
        for source in [
            r"module Library;
extern Gateway { command get() -> int; may get { return 1; } }
system Client { value: int = 0; command set() = { let outcome = Gateway::get(); value' = outcome; } }",
            r"module Application;
use Library::*;",
        ] {
            env.module_name = None;
            let mut parser = Parser::new(lex::lex(source).unwrap());
            collect::collect_into(&mut env, &parser.parse_program().unwrap());
        }
        env.build_working_namespace();
        resolve(&mut env);
        assert!(env.errors.is_empty(), "{:?}", env.errors);
        let mut names = Vec::new();
        validate::walk_env_exprs(&env, &mut |expr| {
            if let EExpr::Var(ty, name, _) = expr {
                if name.ends_with("outcome") {
                    names.push((name.clone(), ty.clone()));
                }
            }
        });
        assert!(
            matches!(names.as_slice(), [(name, Ty::Builtin(BuiltinTy::Int))] if name == "outcome"),
            "{names:?}"
        );
    }

    #[test]
    fn multi_target_property_resolves_each_import_and_its_fields() {
        let mut env = Env::new();
        for source in [
            "module Library; system Counter { value: int = 0; } system Gate { enabled: bool = true; }",
            "module User; use Library::Counter as C; use Library::Gate as G;
             prop holds for C, G = always (enabled implies value >= 0);",
        ] {
            env.module_name = None;
            let mut parser = Parser::new(lex::lex(source).unwrap());
            collect::collect_into(&mut env, &parser.parse_program().unwrap());
        }
        env.build_working_namespace();
        resolve(&mut env);
        assert!(env.errors.is_empty(), "{:?}", env.errors);
        let property = &env.props["holds"];
        assert_eq!(
            property.target.as_deref(),
            Some("Library::Counter,Library::Gate")
        );
        let mut names = Vec::new();
        validate::walk_expr(&property.body, &mut |expr| {
            if let EExpr::Var(ty, name, _) = expr {
                names.push((name.clone(), ty.clone()));
            }
        });
        assert!(names
            .iter()
            .any(|(name, ty)| name == "value" && matches!(ty, Ty::Builtin(BuiltinTy::Int))));
        assert!(names
            .iter()
            .any(|(name, ty)| name == "enabled" && matches!(ty, Ty::Builtin(BuiltinTy::Bool))));
    }

    #[test]
    fn imported_property_target_and_field_retain_lexical_scope() {
        let mut env = Env::new();
        for source in [
            r"module Library;
system Counter { value: int = 0; }
prop zero for Counter = always value == 0;",
            r"module Application;
use Library::Counter as Foreign;
use Library::zero;
system Counter { value: int = 9; }",
        ] {
            env.module_name = None;
            let mut parser = Parser::new(lex::lex(source).unwrap());
            collect::collect_into(&mut env, &parser.parse_program().unwrap());
        }
        env.build_working_namespace();
        resolve(&mut env);
        assert!(env.errors.is_empty(), "{:?}", env.errors);
        let property = &env.props["Library::zero"];
        assert_eq!(property.target.as_deref(), Some("Library::Counter"));
        let mut names = Vec::new();
        validate::walk_expr(&property.body, &mut |expr| {
            if let EExpr::Var(ty, name, _) = expr {
                names.push((name.clone(), ty.clone()));
            }
        });
        assert!(
            names
                .iter()
                .any(|(name, ty)| name == "value" && matches!(ty, Ty::Builtin(BuiltinTy::Int))),
            "{names:?}"
        );
    }

    #[test]
    fn imported_extern_keeps_its_defining_interface() {
        let mut env = Env::new();
        for source in [
            r"module Library;
interface Provider { command pick() -> int; }
extern Gateway implements Provider { command pick() -> int; may pick { return 1; return 2; } }",
            r"module Application;
use Library::Provider as ForeignProvider;
use Library::Gateway as Foreign;
interface Provider { command pick() -> bool; }",
        ] {
            env.module_name = None;
            let mut parser = Parser::new(lex::lex(source).unwrap());
            collect::collect_into(&mut env, &parser.parse_program().unwrap());
        }
        env.build_working_namespace();
        resolve(&mut env);
        assert!(env.errors.is_empty(), "{:?}", env.errors);
        assert_eq!(
            env.externs["Foreign"].implements.as_deref(),
            Some("Library::Provider")
        );
    }

    #[test]
    fn imported_entities_and_systems_have_distinct_nominal_identity() {
        let mut env = Env::new();
        for source in [
            r"module Library;
entity Token { value: int = 0; }
system Counter {}",
            r"module Application;
use Library::Token as Foreign;
use Library::Counter as ForeignCounter;
entity Token { value: int = 0; }
system Counter {}",
        ] {
            env.module_name = None;
            let mut parser = Parser::new(lex::lex(source).unwrap());
            collect::collect_into(&mut env, &parser.parse_program().unwrap());
        }
        env.build_working_namespace();
        resolve(&mut env);
        assert!(env.errors.is_empty(), "{:?}", env.errors);
        let entities: std::collections::HashSet<_> =
            env.entities.values().map(|e| &e.name).collect();
        let systems: std::collections::HashSet<_> = env.systems.values().map(|s| &s.name).collect();
        assert_eq!(entities.len(), 2, "{entities:?}");
        assert_eq!(systems.len(), 2, "{systems:?}");
    }

    #[test]
    fn generic_alias_signatures_share_the_declaring_identity() {
        let mut env = Env::new();
        for source in [
            r"module Library;
enum Token<T> = Value { payload: T };",
            r"module Application;
use Library::Token as First;
use Library::Token as Second;
fn first(x: First<int>): bool = true;
fn second(x: Second<int>): bool = true;",
        ] {
            env.module_name = None;
            let mut parser = Parser::new(lex::lex(source).unwrap());
            collect::collect_into(&mut env, &parser.parse_program().unwrap());
        }
        env.build_working_namespace();
        resolve(&mut env);
        assert!(env.errors.is_empty(), "{:?}", env.errors);
        assert_eq!(
            env.fns["first"].params[0].1.name(),
            env.fns["second"].params[0].1.name()
        );
    }

    #[test]
    fn imported_record_signature_has_distinct_nominal_identity() {
        let mut env = Env::new();
        for source in [
            r"module Library;
struct Token { value: int }",
            r"module Application;
use Library::Token as Foreign;
struct Token { value: int }
fn accept(value: Foreign): bool = true;",
        ] {
            env.module_name = None;
            let mut parser = Parser::new(lex::lex(source).unwrap());
            collect::collect_into(&mut env, &parser.parse_program().unwrap());
        }
        env.build_working_namespace();
        resolve(&mut env);
        assert!(env.errors.is_empty(), "{:?}", env.errors);
        assert_ne!(env.types["Foreign"].name(), env.types["Token"].name());
        assert_eq!(
            env.fns["accept"].params[0].1.name(),
            env.types["Foreign"].name()
        );
    }

    #[test]
    fn imported_predicate_and_action_materialize_defining_module_helpers() {
        let mut env = Env::new();
        for source in [
            r"module Library;
fn limit(x: int): int = 1;
pred allowed(value: int) = value <= limit(0);
entity Cell { value: int = 0; action set() = { value' = limit(0); } }",
            r"module Application;
use Library::allowed;
use Library::Cell;
fn limit(x: int): int = 2;",
        ] {
            env.module_name = None;
            let mut parser = Parser::new(lex::lex(source).unwrap());
            collect::collect_into(&mut env, &parser.parse_program().unwrap());
        }
        env.build_working_namespace();
        resolve(&mut env);
        assert!(env.errors.is_empty(), "{:?}", env.errors);
        let mut callees = Vec::new();
        let mut visit = |expr: &EExpr| {
            if let EExpr::Call(_, callee, _, _) = expr {
                if let EExpr::Var(_, name, _) = callee.as_ref() {
                    callees.push(name.clone());
                }
            }
        };
        for pred in env.preds.values() {
            validate::walk_expr(&pred.body, &mut visit);
        }
        for entity in env.entities.values() {
            for action in &entity.actions {
                for body in &action.body {
                    validate::walk_expr(body, &mut visit);
                }
            }
        }
        assert_eq!(callees, vec!["Library::limit", "Library::limit"]);
        assert!(env.fns.contains_key("Library::limit"));
    }

    #[test]
    fn imported_function_body_resolves_in_defining_module() {
        let mut env = Env::new();
        for source in [
            r"module Library;
fn hidden(): int = 1;
fn answer(): int = hidden();",
            r"module Application;
use Library::answer;
fn hidden(): int = 2;",
        ] {
            env.module_name = None;
            let mut parser = Parser::new(lex::lex(source).unwrap());
            collect::collect_into(&mut env, &parser.parse_program().unwrap());
        }
        env.build_working_namespace();
        resolve(&mut env);
        assert!(env.errors.is_empty(), "{:?}", env.errors);
        let answer = env
            .fns
            .values()
            .find(|f| f.name.ends_with("answer"))
            .unwrap();
        let EExpr::Call(_, callee, _, _) = &answer.body else {
            panic!("{:?}", answer.body)
        };
        let EExpr::Var(_, name, _) = callee.as_ref() else {
            panic!("{callee:?}")
        };
        assert_eq!(name, "Library::hidden");
        let helper = env
            .fns
            .get(name)
            .expect("defining-module helper must be materialized");
        assert!(
            matches!(helper.body, EExpr::Lit(_, Literal::Int(1), _)),
            "{:?}",
            helper.body
        );
        assert!(matches!(
            env.fns["hidden"].body,
            EExpr::Lit(_, Literal::Int(2), _)
        ));
    }

    #[test]
    fn end_to_end_cross_module_fn_import() {
        use crate::elab;
        use crate::elab::env::Env;

        let mut env = Env::new();

        // File 1: module MathLib with fn double
        env.module_name = None;
        let tokens1 = lex::lex(
            r"module MathLib;
fn double(x: int): int = x;",
        )
        .unwrap();
        let mut p1 = Parser::new(tokens1);
        let prog1 = p1.parse_program().unwrap();
        collect::collect_into(&mut env, &prog1);
        env.module_name = None;

        // File 2: module App imports double from MathLib
        let tokens2 = lex::lex(
            r"module App;
use MathLib::double;",
        )
        .unwrap();
        let mut p2 = Parser::new(tokens2);
        let prog2 = p2.parse_program().unwrap();
        collect::collect_into(&mut env, &prog2);

        let (result, errors) = elab::elaborate_env(env);

        let import_errors: Vec<_> = errors
            .iter()
            .filter(|e| {
                e.message.contains("does not export") || e.message.contains("cannot import")
            })
            .collect();
        assert!(
            import_errors.is_empty(),
            "fn import should succeed: {import_errors:?}"
        );

        let has_double = result.fns.iter().any(|f| f.name == "MathLib::double");
        assert!(has_double, "imported fn 'double' should be in result fns");
    }

    #[test]
    fn use_before_module_retroactively_patched() {
        // use before module declaration initially records source_module=None,
        // but collect_into retroactively patches it once the module decl is seen.
        let env = elaborate_src(
            r"use Foo::Bar;
module MyMod;",
        );
        assert_eq!(env.use_decls.len(), 1);
        let source = &env.use_decls[0].source_module;
        assert_eq!(
            source.as_deref(),
            Some("MyMod"),
            "use before module should be retroactively patched to MyMod"
        );
    }

    #[test]
    fn namespace_proc_arguments_keep_the_defining_helper() {
        let mut env = Env::new();
        for source in [
            "module Library; fn amount(): int = 1; system Counter { command put(n: int) = {} }
             proc publish(counter: Counter) { write = counter.put(amount()); }",
            "module App; use Library::{Counter,publish}; fn amount(): int = 2;
             program App { let counter = Counter {}; use publish(counter); }",
        ] {
            env.module_name = None;
            let program = Parser::new(lex::lex(source).unwrap())
                .parse_program()
                .unwrap();
            collect::collect_into(&mut env, &program);
        }
        env.build_working_namespace();
        resolve(&mut env);
        assert!(env.errors.is_empty(), "{:?}", env.errors);
        let argument = &env.systems["App"].procs[0].nodes[0].args[0];
        assert!(
            matches!(argument, EExpr::Call(_, head, _, _) if matches!(head.as_ref(), EExpr::Var(_, name, _) if name == "Library::amount")),
            "{argument:?}"
        );
    }

    #[test]
    fn namespace_proc_expansion_compares_canonical_systems() {
        let mut env = Env::new();
        for source in [
            "module Library; system Counter { command put() = {} }
             proc publish(counter: Counter) { write = counter.put(); }",
            "module App; use Library::publish; system Counter { command put() = {} }
             program Wrong { let counter = Counter {}; use publish(counter); }",
        ] {
            env.module_name = None;
            let program = Parser::new(lex::lex(source).unwrap())
                .parse_program()
                .unwrap();
            collect::collect_into(&mut env, &program);
        }
        env.build_working_namespace();
        resolve(&mut env);
        assert!(
            env.systems["Wrong"].procs.is_empty(),
            "expanded a different receiver"
        );
        assert!(
            env.errors
                .iter()
                .any(|error| error.message.contains("Library::Counter")),
            "{:?}",
            env.errors
        );
    }

    #[test]
    fn namespace_operation_owners_keep_their_scope() {
        let mut env = Env::new();
        for source in [
            "module Library; fn answer(): int = 1; extern Gate { command pick() -> int; may pick { return 1; } }
             system Runner { value: int = 0; command pick() { value' = 1; } }",
            "module App; use Library::* as L;
             system S { value: int = 0; command pick() = { let a = L::answer(); value' = a; } }
             verify done [depth: 6] { assume { let r = L::Runner {}; stutter; fair* L::Runner::pick; } assert returns L::Runner::pick; }"
        ] {
            env.module_name = None;
            let program = Parser::new(lex::lex(source).unwrap()).parse_program().unwrap();
            collect::collect_into(&mut env, &program);
        }
        env.build_working_namespace();
        resolve(&mut env);
        assert!(env.errors.is_empty(), "{:?}", env.errors);
        assert_eq!(env.verifies[0].returns[0].system, "Library::Runner");
        let ctx = Ctx::from_env(&env);
        let observed = resolve_expr(
            &ctx,
            &HashMap::new(),
            &EExpr::Saw(
                Ty::Builtin(BuiltinTy::Bool),
                crate::elab::types::ObservationOwner::External("L::Gate".into()),
                "pick".into(),
                vec![],
                None,
            ),
        );
        assert!(
            matches!(&observed, EExpr::Saw(_, crate::elab::types::ObservationOwner::External(name), ..) if name == "Library::Gate"),
            "{observed:?}"
        );
        assert!(matches!(
            &env.systems["S"].actions[0].body[0],
            EEventAction::Expr(EExpr::Let(..))
        ));
    }

    #[test]
    fn namespace_resolution_rejects_alias_capture_and_keeps_call_identity() {
        let load = |body: &str| {
            let mut env = crate::elab::env::Env::new();
            for source in ["module Library; fn answer(): int = 1;", body] {
                env.module_name = None;
                let program = Parser::new(lex::lex(source).unwrap())
                    .parse_program()
                    .unwrap();
                collect::collect_into(&mut env, &program);
            }
            crate::elab::elaborate_env(env)
        };
        let (_, errors) = load("module App; use Library::answer as pick; fn pick(): int = 2;");
        assert!(
            errors.iter().any(|e| e.message.contains("pick")),
            "{errors:?}"
        );
        let (result, errors) = load(
            "module App; use Library::* as L; fn answer(): int = 2; fn read(): int { L::answer() }",
        );
        assert!(errors.is_empty(), "{errors:?}");
        assert_eq!(result.aliases["L::answer"], "Library::answer");
        let read = result.fns.iter().find(|f| f.name == "read").unwrap();
        assert!(
            matches!(&read.body, crate::elab::types::EExpr::Call(_, head, _, _) if matches!(head.as_ref(), crate::elab::types::EExpr::Var(_, name, _) if name == "Library::answer")),
            "{read:?}"
        );
    }

    #[test]
    fn alias_import_preserves_canonical_name() {
        // use M::Order as O imports Order into the working namespace under key "O",
        // but the declaration's internal name remains "Order" (canonical).
        // This is correct: aliases affect lookup scope, not declaration identity.
        use crate::elab;
        use crate::elab::env::Env;

        let mut env = Env::new();

        // File 1: module Provider declares type Order
        env.module_name = None;
        let tokens1 = lex::lex(
            r"module Provider;
enum Order = Pending | Done;",
        )
        .unwrap();
        let mut p1 = Parser::new(tokens1);
        let prog1 = p1.parse_program().unwrap();
        collect::collect_into(&mut env, &prog1);
        env.module_name = None;

        // File 2: module Consumer imports Order as O
        let tokens2 = lex::lex(
            r"module Consumer;
use Provider::Order as O;",
        )
        .unwrap();
        let mut p2 = Parser::new(tokens2);
        let prog2 = p2.parse_program().unwrap();
        collect::collect_into(&mut env, &prog2);

        let (result, errors) = elab::elaborate_env(env);

        let import_errors: Vec<_> = errors
            .iter()
            .filter(|e| {
                e.message.contains("does not export") || e.message.contains("cannot import")
            })
            .collect();
        assert!(
            import_errors.is_empty(),
            "alias import should succeed: {import_errors:?}"
        );

        // The canonical name includes the declaring module, Provider::Order,
        // NOT "O" (the alias). Aliases affect lookup scope, not declaration identity.
        let type_names: Vec<&str> = result.types.iter().map(|t| t.name.as_str()).collect();
        assert!(
            type_names.contains(&"Provider::Order"),
            "aliased type should keep canonical name 'Provider::Order' in result: {type_names:?}"
        );
        assert!(
            !type_names.contains(&"O"),
            "alias 'O' should NOT appear as canonical name in result: {type_names:?}"
        );
    }

    #[test]
    fn alias_rewriting_in_expressions() {
        // Verify that aliased variable references are rewritten to canonical
        // names during resolve, so lowering can find the right definitions.
        use crate::elab;
        use crate::elab::env::Env;

        let mut env = Env::new();

        // File 1: module MathLib with fn double
        env.module_name = None;
        let tokens1 = lex::lex(
            r"module MathLib;
fn double(x: int): int = x;",
        )
        .unwrap();
        let mut p1 = Parser::new(tokens1);
        let prog1 = p1.parse_program().unwrap();
        collect::collect_into(&mut env, &prog1);
        env.module_name = None;

        // File 2: module App imports double as dbl, uses it in a const
        let tokens2 = lex::lex(
            r"module App;
use MathLib::double as dbl;
const val = dbl(5);",
        )
        .unwrap();
        let mut p2 = Parser::new(tokens2);
        let prog2 = p2.parse_program().unwrap();
        collect::collect_into(&mut env, &prog2);

        let (result, errors) = elab::elaborate_env(env);

        let import_errors: Vec<_> = errors
            .iter()
            .filter(|e| {
                e.message.contains("does not export") || e.message.contains("cannot import")
            })
            .collect();
        assert!(
            import_errors.is_empty(),
            "alias import should succeed: {import_errors:?}"
        );

        // The const's body should reference "MathLib::double" (canonical), not "dbl" (alias).
        let val_const = result.consts.iter().find(|c| c.name == "App::val");
        assert!(val_const.is_some(), "const val should exist in result");
        let body = &val_const.unwrap().body;
        // The body is Call(Var("MathLib::double"), [Int(5)])
        if let EExpr::Call(_, func, _, _) = body {
            if let EExpr::Var(_, name, _) = func.as_ref() {
                assert_eq!(
                    name, "MathLib::double",
                    "aliased call should retain its defining module, got '{name}'"
                );
            } else {
                panic!("expected Call(Var(...), ...), got Call({func:?}, ...)");
            }
        } else {
            panic!("expected Call expression for const val body, got {body:?}");
        }
    }

    #[test]
    fn alias_rewriting_skips_bound_variables() {
        // If a local let-binding uses the same name as an alias,
        // the local binding should NOT be rewritten to the canonical name.
        use crate::elab;
        use crate::elab::env::Env;

        let mut env = Env::new();

        // File 1: module Lib with fn foo
        env.module_name = None;
        let tokens1 = lex::lex(
            r"module Lib;
fn foo(x: int): int = x;",
        )
        .unwrap();
        let mut p1 = Parser::new(tokens1);
        let prog1 = p1.parse_program().unwrap();
        collect::collect_into(&mut env, &prog1);
        env.module_name = None;

        // File 2: module App imports foo as f, then uses let f = 42 in f
        // The inner `f` should resolve to the local binding, not be rewritten to `foo`.
        let tokens2 = lex::lex(
            r"module App;
use Lib::foo as f;
const val = let f = 42 in f;",
        )
        .unwrap();
        let mut p2 = Parser::new(tokens2);
        let prog2 = p2.parse_program().unwrap();
        collect::collect_into(&mut env, &prog2);

        let (result, _errors) = elab::elaborate_env(env);

        let val_const = result.consts.iter().find(|c| c.name == "App::val").unwrap();
        // The body is Let([(f, _, 42)], Var(f))
        // The inner Var should be "f" (bound), NOT "foo" (alias rewrite)
        if let EExpr::Let(_, body, _) = &val_const.body {
            if let EExpr::Var(_, name, _) = body.as_ref() {
                assert_eq!(
                    name, "f",
                    "let-bound 'f' should NOT be rewritten to alias canonical 'foo', got '{name}'"
                );
            } else {
                panic!("expected Var in let body, got {body:?}");
            }
        } else {
            panic!("expected Let expression, got {:?}", val_const.body);
        }
    }

    #[test]
    fn foreign_module_uses_do_not_leak() {
        // Module A imports X from Lib. Module B (root) should NOT see X
        // unless B also imports it.
        use crate::elab;
        use crate::elab::env::Env;

        let mut env = Env::new();

        // File 1: module Lib, enum Color
        env.module_name = None;
        let tokens1 = lex::lex(
            r"module Lib;
enum Color = Red | Blue;",
        )
        .unwrap();
        let mut p1 = Parser::new(tokens1);
        let prog1 = p1.parse_program().unwrap();
        collect::collect_into(&mut env, &prog1);
        env.module_name = None;

        // File 2: module Other imports Color from Lib
        let tokens2 = lex::lex(
            r"module Other;
use Lib::Color;",
        )
        .unwrap();
        let mut p2 = Parser::new(tokens2);
        let prog2 = p2.parse_program().unwrap();
        collect::collect_into(&mut env, &prog2);
        env.module_name = None;

        // File 3: module App (root) does NOT import Color
        let tokens3 = lex::lex(
            r"module App;
enum Shape = Circle | Square;",
        )
        .unwrap();
        let mut p3 = Parser::new(tokens3);
        let prog3 = p3.parse_program().unwrap();
        collect::collect_into(&mut env, &prog3);
        // App is root

        let (result, _errors) = elab::elaborate_env(env);

        // App should have Shape but NOT Color (Other's import should not leak)
        let type_names: Vec<&str> = result.types.iter().map(|t| t.name.as_str()).collect();
        assert!(type_names.contains(&"Shape"), "App should have Shape");
        assert!(
            !type_names.contains(&"Color"),
            "Other's import of Color should NOT leak into App's namespace: {type_names:?}"
        );
    }

    #[test]
    fn fn_param_not_alias_rewritten() {
        // fn double(x: int): int = x
        // If "x" is aliased to something, the param binding should prevent rewriting.
        use crate::elab;
        use crate::elab::env::Env;

        let mut env = Env::new();

        // File 1: module Lib with fn x (a function named "x")
        env.module_name = None;
        let tokens1 = lex::lex(
            r"module Lib;
fn x(n: int): int = n;",
        )
        .unwrap();
        let mut p1 = Parser::new(tokens1);
        let prog1 = p1.parse_program().unwrap();
        collect::collect_into(&mut env, &prog1);
        env.module_name = None;

        // File 2: module App imports x from Lib, defines fn double(x: int) = x
        // The param "x" shadows the imported alias — should NOT be rewritten.
        let tokens2 = lex::lex(
            r"module App;
use Lib::x;
fn double(x: int): int = x;",
        )
        .unwrap();
        let mut p2 = Parser::new(tokens2);
        let prog2 = p2.parse_program().unwrap();
        collect::collect_into(&mut env, &prog2);

        let (result, _errors) = elab::elaborate_env(env);

        let double_fn = result.fns.iter().find(|f| f.name == "double").unwrap();
        // Body should be Var("x") — the param, not rewritten to anything else
        if let EExpr::Var(_, name, _) = &double_fn.body {
            assert_eq!(
                name, "x",
                "fn param 'x' should not be alias-rewritten, got '{name}'"
            );
        } else {
            panic!("expected Var body, got {:?}", double_fn.body);
        }
    }

    #[test]
    fn pred_param_not_alias_rewritten() {
        use crate::elab;
        use crate::elab::env::Env;

        let mut env = Env::new();

        env.module_name = None;
        let tokens1 = lex::lex(
            r"module Lib;
fn o(n: int): int = n;",
        )
        .unwrap();
        let mut p1 = Parser::new(tokens1);
        let prog1 = p1.parse_program().unwrap();
        collect::collect_into(&mut env, &prog1);
        env.module_name = None;

        // App imports o from Lib, then defines pred check(o: Order) =...
        // "o" as pred param should not be rewritten.
        let tokens2 = lex::lex(
            r"module App;
use Lib::o;
enum Order = Pending;
pred check(o: Order) = o == Pending;",
        )
        .unwrap();
        let mut p2 = Parser::new(tokens2);
        let prog2 = p2.parse_program().unwrap();
        collect::collect_into(&mut env, &prog2);

        let (result, _errors) = elab::elaborate_env(env);

        let check_pred = result.preds.iter().find(|p| p.name == "check").unwrap();
        // Body is BinOp(OpEq, Var("o"), Var("Pending"))
        // Assert the left side is specifically Var with name "o"
        match &check_pred.body {
            EExpr::BinOp(_, _, lhs, _, _) => match lhs.as_ref() {
                EExpr::Var(_, name, _) => {
                    assert_eq!(
                        name, "o",
                        "pred param 'o' should not be alias-rewritten, got '{name}'"
                    );
                }
                other => panic!("expected Var on lhs of pred body binop, got {other:?}"),
            },
            other => panic!("expected BinOp for pred body, got {other:?}"),
        }
    }

    #[test]
    fn scene_given_constraint_quantifier_domain_resolved() {
        let env = elaborate_src(
            r"
module GivenQuery;
entity Item { value: int = 0; }
system Items(target: Store<Item>) { command idle() = {} }
scene selected {
  given { store items: Item[1];
    let sys = Items { target: items };
    assume all i: Item in items | i.value == 0;
  }
  when { sys.idle(); }
  then { assert true; }
}
",
        );
        assert!(env.errors.is_empty(), "{:?}", env.errors);
        let EExpr::Assume(_, constraint, _) = &env.scenes[0].given_constraints[0] else {
            panic!("expected given assumption");
        };
        match constraint.as_ref() {
            EExpr::Quant(_, _, _, domain_ty, _, _) => assert!(
                matches!(domain_ty, Ty::Entity(name) if name == "Item"),
                "scene initial quantifier must resolve its entity domain: {domain_ty:?}"
            ),
            other => panic!("expected quantified constraint, got {other:?}"),
        }
    }

    #[test]
    fn scene_given_var_not_alias_rewritten() {
        // Scene given variables should shadow imported aliases within
        // when/then sections.
        let env = elaborate_src(
            r"module TestMod;
enum Status = Active;
entity Order { id: identity; }
system S {
command noop() = { }
}
scene test_scene {
given {
store orders: Order[0..2];
let s = S { };
let o = one Order in orders;
}
then { assert o == o; }
}",
        );
        // "o" in the then-assert should remain "o" (given binder),
        // even if "o" were somehow aliased. The key test is that
        // scene resolution completes without error and given vars
        // are properly scoped.
        assert!(
            !env.errors.iter().any(|e| e.message.contains("alias")),
            "scene with given var should resolve cleanly: {:?}",
            env.errors
        );
    }

    #[test]
    fn axiom_quantifier_domain_resolved() {
        // axiom body containing `all b: Bed |...` should resolve
        // the domain Bed to Entity("Bed"), not leave it as Unresolved.
        let env = elaborate_src(
            r"module Test;
entity Bed { id: identity;
 ward: int; }
axiom bed_positive = all b: Bed | b.ward >= 0;",
        );
        // Check the axiom body's quantifier domain type
        assert_eq!(env.axioms.len(), 1);
        let axiom = &env.axioms[0];
        match &axiom.body {
            EExpr::Quant(_, _, _, domain_ty, _, _) => {
                assert!(
                    matches!(domain_ty, Ty::Entity(n) if n == "Bed"),
                    "axiom quantifier domain should be Entity(\"Bed\"), got {domain_ty:?}"
                );
            }
            other => panic!("expected Quant in axiom body, got {other:?}"),
        }
    }

    #[test]
    fn program_invariant_quantifier_domain_resolved() {
        let env = elaborate_src(
            r"module Test;
entity Order { status: int = 0; }
system Billing(orders: Store<Order>) {}
program Shop(orders: Store<Order>) {
let billing = Billing { orders: orders };
invariant orders_have_non_negative_status {
all o: Order | o.status >= 0
}
}",
        );

        let shop = env
            .systems
            .get("Shop")
            .expect("program collected as system");
        let invariant = shop.invariants.first().expect("expected program invariant");
        match &invariant.body {
            EExpr::Quant(_, _, _, domain_ty, _, _) => {
                assert!(
                    matches!(domain_ty, Ty::Entity(n) if n == "Order"),
                    "program invariant quantifier domain should be Entity(\"Order\"), got {domain_ty:?}"
                );
            }
            other => panic!("expected Quant in program invariant body, got {other:?}"),
        }
    }

    #[test]
    fn relation_join_qualified_builtin_infers_tuple_set_type() {
        let env = elaborate_src(r#"const joined = Rel::join(Set((1, true)), Set((true, "ok")));"#);

        let body = &env.consts.get("::joined").expect("joined const").body;
        let EExpr::QualCall(ty, namespace, name, _, _) = body else {
            panic!("expected relation builtin QualCall, got {body:?}");
        };
        assert_eq!(namespace, "Rel");
        assert_eq!(name, "join");
        assert!(matches!(
            relation_columns(ty),
            [
                Ty::Builtin(crate::elab::types::BuiltinTy::Int),
                Ty::Builtin(crate::elab::types::BuiltinTy::String),
            ]
        ));
    }

    #[test]
    fn relation_bare_join_is_not_a_builtin() {
        let (_result, errors) =
            elaborate_all(r#"const joined = join(Set((1, true)), Set((true, "ok")));"#);

        assert!(
            errors.iter().any(|error| error
                .message
                .contains("relation operation `join` must be called as `Rel::join`")),
            "bare relation function names should produce a qualified-call diagnostic: {errors:?}"
        );
    }

    #[test]
    fn relation_type_alias_resolves_to_first_class_relation() {
        let env = elaborate_src("type Edge = Rel<int, string>;");

        let edge = env.types.get("Edge").expect("Edge alias");
        let Ty::Alias(_, inner) = edge else {
            panic!("expected type alias, got {edge:?}");
        };
        let Ty::Relation(columns) = inner.as_ref() else {
            panic!("expected Relation columns, got {inner:?}");
        };
        assert!(matches!(
            columns.as_slice(),
            [
                Ty::Builtin(crate::elab::types::BuiltinTy::Int),
                Ty::Builtin(crate::elab::types::BuiltinTy::String),
            ]
        ));
    }

    #[test]
    fn relation_sources_resolve_left_to_right_without_duplicate_names() {
        let model = "const x = false; const pairs = Rel((x,y) | x: int in Set(1), y: int in Set(x) where true);";
        let env = elaborate_src(model);
        let EExpr::RelComp(_, _, bindings, _, _) = &env.consts["::pairs"].body else {
            panic!()
        };
        let EExpr::SetLit(_, elements, _) = bindings[1].source.as_deref().unwrap() else {
            panic!()
        };
        assert!(
            matches!(&elements[0], EExpr::Var(Ty::Builtin(crate::elab::types::BuiltinTy::Int), name, _) if name == "x"),
            "{elements:?}"
        );
        let duplicate = elaborate_src(&model.replace('y', "x"));
        assert!(duplicate
            .errors
            .iter()
            .any(|e| e.message.contains("duplicate relation binder")));
    }

    #[test]
    fn set_comprehension_infers_binder_type_from_set_source() {
        let env = elaborate_src("const doubled = { x * 2 | x in Set(1, 2, 3) where x > 0 };");

        let body = &env.consts.get("::doubled").expect("doubled const").body;
        let EExpr::SetComp(ty, projection, binder, domain, source, _, _) = body else {
            panic!("expected sourced set comprehension, got {body:?}");
        };
        assert_eq!(binder, &ESetCompBinder::Var("x".to_owned()));
        assert!(source.is_some());
        assert!(matches!(
            domain,
            Ty::Builtin(crate::elab::types::BuiltinTy::Int)
        ));
        assert!(matches!(
            projection.as_deref().map(EExpr::ty),
            Some(Ty::Builtin(crate::elab::types::BuiltinTy::Int))
        ));
        assert!(matches!(
            ty,
            Ty::Set(inner) if matches!(inner.as_ref(), Ty::Builtin(crate::elab::types::BuiltinTy::Int))
        ));
    }

    #[test]
    fn set_comprehension_infers_binder_type_from_seq_source() {
        let env = elaborate_src("const positive = { x | x in Seq(1.0, 2.0) where x > 0.0 };");

        let body = &env.consts.get("::positive").expect("positive const").body;
        let EExpr::SetComp(ty, projection, binder, domain, source, _, _) = body else {
            panic!("expected sourced set comprehension, got {body:?}");
        };
        assert_eq!(binder, &ESetCompBinder::Var("x".to_owned()));
        assert!(source.is_some());
        assert!(matches!(
            domain,
            Ty::Builtin(crate::elab::types::BuiltinTy::Real)
        ));
        assert!(matches!(
            projection.as_deref().map(EExpr::ty),
            Some(Ty::Builtin(crate::elab::types::BuiltinTy::Real))
        ));
        assert!(matches!(
            ty,
            Ty::Set(inner) if matches!(inner.as_ref(), Ty::Builtin(crate::elab::types::BuiltinTy::Real))
        ));
    }

    #[test]
    fn set_comprehension_infers_tuple_binder_components_from_map_source() {
        let env =
            elaborate_src(r#"const keys = { k | (k, _) in Map(1, "one", 2, "two") where k > 1 };"#);

        let body = &env.consts.get("::keys").expect("keys const").body;
        let EExpr::SetComp(ty, projection, binder, domain, source, filter, _) = body else {
            panic!("expected sourced set comprehension, got {body:?}");
        };
        assert!(matches!(
            binder,
            ESetCompBinder::Tuple(items)
                if matches!(items.as_slice(), [
                    ESetCompBinder::Var(k),
                    ESetCompBinder::Wild,
                ] if k == "k")
        ));
        assert!(source.is_some());
        assert!(matches!(
            domain,
            Ty::Tuple(columns)
                if matches!(columns.as_slice(), [
                    Ty::Builtin(crate::elab::types::BuiltinTy::Int),
                    Ty::Builtin(crate::elab::types::BuiltinTy::String)
                ])
        ));
        assert!(matches!(
            projection.as_deref().map(EExpr::ty),
            Some(Ty::Builtin(crate::elab::types::BuiltinTy::Int))
        ));
        assert!(matches!(
            filter.as_ref(),
            EExpr::BinOp(
                Ty::Builtin(crate::elab::types::BuiltinTy::Bool),
                BinOp::Gt,
                left,
                _,
                _
            ) if matches!(left.ty(), Ty::Builtin(crate::elab::types::BuiltinTy::Int))
        ));
        assert!(matches!(
            ty,
            Ty::Set(inner) if matches!(inner.as_ref(), Ty::Builtin(crate::elab::types::BuiltinTy::Int))
        ));
    }

    #[test]
    fn set_comprehension_over_real_domain_requires_finite_source() {
        let (_result, errors) =
            elaborate_all("const bad = { x | x: real where x >= 0.0 and x <= 1.0 };");

        assert!(
            errors.iter().any(|error| {
                error.message.contains("set comprehension")
                    && error.message.contains("real")
                    && error.message.contains("finite source")
                    && error
                        .help
                        .as_deref()
                        .is_some_and(|help| help.contains("Set(") && help.contains("real intervals"))
            }),
            "real set comprehensions should explain that real intervals are not enumerable: {errors:?}"
        );
    }

    #[test]
    fn set_comprehension_over_finite_real_source_is_allowed() {
        let env = elaborate_src("const good = { x | x in Set(0.0, 0.5, 1.0) where x >= 0.5 };");

        assert!(
            env.errors.is_empty(),
            "finite real source should not produce elaboration errors: {:?}",
            env.errors
        );
        let body = &env.consts.get("::good").expect("good const").body;
        let EExpr::SetComp(ty, _, _, domain, source, _, _) = body else {
            panic!("expected sourced set comprehension, got {body:?}");
        };
        assert!(source.is_some());
        assert!(matches!(
            domain,
            Ty::Builtin(crate::elab::types::BuiltinTy::Real)
        ));
        assert!(matches!(
            ty,
            Ty::Set(inner) if matches!(inner.as_ref(), Ty::Builtin(crate::elab::types::BuiltinTy::Real))
        ));
    }

    #[test]
    fn relation_tuple_type_alias_resolves_to_nary_relation() {
        let env = elaborate_src("type EdgeFact = Rel<(int, string, bool)>;");

        let edge = env.types.get("EdgeFact").expect("EdgeFact alias");
        let Ty::Alias(_, inner) = edge else {
            panic!("expected type alias, got {edge:?}");
        };
        let Ty::Relation(columns) = inner.as_ref() else {
            panic!("expected Relation columns, got {inner:?}");
        };
        assert_eq!(columns.len(), 3);
    }

    #[test]
    fn relation_literal_infers_first_class_relation_type() {
        let env = elaborate_src(r#"const edges = Rel((1, "ok"));"#);

        let body = &env.consts.get("::edges").expect("edges const").body;
        let Ty::Relation(columns) = body.ty() else {
            panic!("expected Relation literal type, got {body:?}");
        };
        assert!(matches!(
            columns.as_slice(),
            [
                Ty::Builtin(crate::elab::types::BuiltinTy::Int),
                Ty::Builtin(crate::elab::types::BuiltinTy::String),
            ]
        ));
    }

    #[test]
    fn relation_field_infers_store_backed_field_relation_type() {
        let env = elaborate_src(
            r"enum Status = Pending | Paid;
entity Order { status: Status = @Pending; }
verify status_relation {
assume { store orders: Order[0..2]; }
assert Rel::field(orders, Order::status) == Rel::field(orders, Order::status);
}",
        );

        assert!(
            env.errors.is_empty(),
            "expected no errors, got {:?}",
            env.errors
        );
        let assert = &env.verifies[0].asserts[0];
        let EExpr::BinOp(_, _, left, _, _) = assert else {
            panic!("expected equality assertion, got {assert:?}");
        };
        let EExpr::QualCall(ty, namespace, name, _, _) = left.as_ref() else {
            panic!("expected Rel::field call, got {left:?}");
        };
        assert_eq!(namespace, "Rel");
        assert_eq!(name, "field");
        let Ty::Relation(columns) = ty else {
            panic!("expected Relation result type, got {ty:?}");
        };
        assert!(
            matches!(columns.as_slice(), [Ty::Entity(entity), Ty::Enum(status, _)] if entity == "Order" && status == "Status")
        );
    }

    #[test]
    fn relation_field_rejects_store_entity_mismatch() {
        let (_result, errors) = elaborate_all(
            r"enum Status = Pending | Paid;
entity Order { status: Status = @Pending; }
entity Customer { status: Status = @Pending; }
verify status_relation {
assume { store customers: Customer[0..2]; }
assert Rel::field(customers, Order::status) == Rel::field(customers, Order::status);
}",
        );

        assert!(
            errors.iter().any(|error| error
                .message
                .contains("Rel::field store entity `Customer` does not match field owner `Order`")),
            "expected store/entity mismatch diagnostic, got {errors:?}"
        );
    }

    #[test]
    fn relation_pipe_supports_qualified_associated_call() {
        let env =
            elaborate_src(r#"const joined = Set((1, true)) |> Rel::join(Set((true, "ok")));"#);

        let body = &env.consts.get("::joined").expect("joined const").body;
        let EExpr::QualCall(ty, namespace, name, args, _) = body else {
            panic!("expected relation builtin QualCall, got {body:?}");
        };
        assert_eq!(namespace, "Rel");
        assert_eq!(name, "join");
        assert_eq!(args.len(), 2);
        assert!(matches!(
            relation_columns(ty),
            [
                Ty::Builtin(crate::elab::types::BuiltinTy::Int),
                Ty::Builtin(crate::elab::types::BuiltinTy::String),
            ]
        ));
    }

    #[test]
    fn relation_namespace_transpose_infers_swapped_tuple_set_type() {
        let env = elaborate_src(r#"const flipped = Rel::transpose(Set((1, "ok")));"#);

        let body = &env.consts.get("::flipped").expect("flipped const").body;
        let EExpr::QualCall(ty, namespace, name, _, _) = body else {
            panic!("expected relation builtin QualCall, got {body:?}");
        };
        assert_eq!(namespace, "Rel");
        assert_eq!(name, "transpose");
        assert!(matches!(
            relation_columns(ty),
            [
                Ty::Builtin(crate::elab::types::BuiltinTy::String),
                Ty::Builtin(crate::elab::types::BuiltinTy::Int),
            ]
        ));
    }

    #[test]
    fn relation_closure_reports_non_homogeneous_binary_relation() {
        let (_result, errors) = elaborate_all(r#"const bad = Rel::closure(Set((1, "ok")));"#);

        assert!(
            errors.iter().any(|error| error
                .message
                .contains("Rel::closure requires a homogeneous binary relation")),
            "expected closure relation diagnostic, got {errors:?}"
        );
    }

    #[test]
    fn relation_product_builds_tuple_relation_from_unary_relations() {
        let env = elaborate_src(r#"const pairs = Rel::product(Set(1), Set("ok"));"#);

        let body = &env.consts.get("::pairs").expect("pairs const").body;
        let EExpr::QualCall(ty, namespace, name, _, _) = body else {
            panic!("expected relation builtin QualCall, got {body:?}");
        };
        assert_eq!(namespace, "Rel");
        assert_eq!(name, "product");
        assert!(matches!(
            relation_columns(ty),
            [
                Ty::Builtin(crate::elab::types::BuiltinTy::Int),
                Ty::Builtin(crate::elab::types::BuiltinTy::String),
            ]
        ));
    }

    #[test]
    fn relation_project_keeps_selected_tuple_columns() {
        let env = elaborate_src(r#"const projected = Rel::project(Set((1, true, "ok")), 0, 2);"#);

        let body = &env.consts.get("::projected").expect("projected const").body;
        let EExpr::QualCall(ty, namespace, name, _, _) = body else {
            panic!("expected relation builtin QualCall, got {body:?}");
        };
        assert_eq!(namespace, "Rel");
        assert_eq!(name, "project");
        assert!(matches!(
            relation_columns(ty),
            [
                Ty::Builtin(crate::elab::types::BuiltinTy::Int),
                Ty::Builtin(crate::elab::types::BuiltinTy::String),
            ]
        ));
    }

    #[test]
    fn relation_project_requires_qualified_associated_call() {
        let (_result, errors) =
            elaborate_all(r#"const projected = project(Set((1, true, "ok")), 2);"#);

        assert!(
            errors.iter().any(|error| error
                .message
                .contains("relation operation `project` must be called as `Rel::project`")),
            "bare relation function names should produce a qualified-call diagnostic: {errors:?}"
        );
    }

    #[test]
    fn relation_cardinality_infers_int() {
        let env = elaborate_src(r"const relation_size = #Set((1, true));");

        let body = &env
            .consts
            .get("::relation_size")
            .expect("relation_size const")
            .body;
        assert!(matches!(
            body.ty(),
            Ty::Builtin(crate::elab::types::BuiltinTy::Int)
        ));
    }
}

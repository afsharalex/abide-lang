//! Pass 1: Collect all top-level declarations into the environment.
//!
//! Walks the parsed AST and registers every type, entity, system,
//! pred, prop, verify, scene, theorem, axiom, lemma, const, and fn declaration.

mod atomic_body;
mod atomic_locals;
mod entity;
mod expr;
mod system;

use entity::{collect_entity, collect_invoc_arg};
use expr::collect_expr;
use system::{
    collect_extern, collect_interface, collect_program, collect_reusable_proc, collect_system,
};

use crate::ast::{self, Visibility};

use super::env::{DeclKind, Env};
use super::error::{ElabError, ErrorKind};
use super::types::{
    BuiltinTy, EActivation, EAxiom, EConst, EContract, EExpr, EFn, ELemma, ELetBinding, EPred,
    EProcBoundDecl, EProp, EScene, ESceneGiven, ESceneWhen, EStoreDecl, ETheorem, EVerify,
    EnumVariantFields, Ty,
};

/// Collect all declarations from a parsed program into a new `Env`.
pub fn collect(program: &ast::Program) -> Env {
    let mut env = Env::new();
    collect_into(&mut env, program);
    env
}

/// Collect a standalone expression into its elaboration-level form.
///
/// This is a narrow helper for tools that need to synthesize verifier-facing
/// declarations from ad hoc expressions while still reusing the normal
/// resolve/check/lower pipeline over an existing `Env`.
#[must_use]
pub fn collect_query_expr(expr: &ast::Expr) -> EExpr {
    collect_expr(expr)
}

/// Collect declarations from a parsed program into an existing `Env`.
///
/// Used by the multi-file loader to merge declarations from multiple files
/// into a shared environment.
pub fn collect_into(env: &mut Env, program: &ast::Program) {
    // Track how many use_decls exist before this file's declarations
    let use_decls_before = env.use_decls.len();

    for decl in &program.decls {
        collect_top_decl(env, decl);
    }

    // Retroactively fix use-before-module: if this file's `use` declarations
    // were recorded with source_module=None (because `use` appeared before
    // `module` in the file), patch them now that module_name is set.
    if let Some(ref module) = env.module_name {
        for entry in &mut env.use_decls[use_decls_before..] {
            if entry.source_module.is_none() {
                entry.source_module = Some(module.clone());
            }
        }
    }
}

fn collect_top_decl(env: &mut Env, decl: &ast::TopDecl) {
    match decl {
        ast::TopDecl::Module(d) => {
            env.known_modules.insert(d.name.clone());
            match &env.module_name {
                Some(existing) if existing != &d.name => {
                    if env.module_inherited {
                        // The current module was inherited from a parent include.
                        // This file declares its own module — override the inherited one.
                        env.module_name = Some(d.name.clone());
                        env.module_inherited = false;
                    } else {
                        // Genuine conflict: two explicit module declarations in
                        // the same file or compilation scope.
                        env.errors.push(ElabError::with_span(
                            ErrorKind::DuplicateDecl,
                            format!(
                                "conflicting module declaration: '{}' (already declared as '{}')",
                                d.name, existing
                            ),
                            String::new(),
                            d.span,
                        ));
                    }
                }
                None => {
                    env.module_name = Some(d.name.clone());
                }
                _ => {} // Same name repeated — idempotent
            }
        }
        ast::TopDecl::Include(d) => {
            env.includes.push(d.path.clone());
        }
        ast::TopDecl::Use(ud) => {
            // Pair with current module so resolve knows which module is importing.
            // If module_name is None (use before module decl, or no module decl),
            // the use still gets recorded — resolve handles None source gracefully
            // by skipping same-module visibility shortcuts.
            let source_module = env.module_name.clone();
            let source_file = env.current_file.clone();
            env.use_decls.push(crate::elab::env::UseDeclEntry {
                decl: ud.clone(),
                source_module,
                source_file,
            });
        }
        ast::TopDecl::Const(d) => collect_const(env, d),
        ast::TopDecl::Fn(d) => collect_fn(env, d),
        ast::TopDecl::Type(d) => collect_type(env, d),
        ast::TopDecl::Record(d) => collect_record(env, d),
        ast::TopDecl::Entity(d) => collect_entity(env, d),
        ast::TopDecl::Interface(d) => collect_interface(env, d),
        ast::TopDecl::Extern(d) => collect_extern(env, d),
        ast::TopDecl::System(d) => collect_system(env, d),
        ast::TopDecl::Proc(d) => collect_reusable_proc(env, d),
        ast::TopDecl::Program(d) => collect_program(env, d),
        ast::TopDecl::Pred(d) => collect_pred(env, d),
        ast::TopDecl::Prop(d) => collect_prop(env, d),
        ast::TopDecl::Verify(d) => collect_verify(env, d),
        ast::TopDecl::Scene(d) => collect_scene(env, d),
        ast::TopDecl::Theorem(d) => collect_theorem(env, d),
        ast::TopDecl::Axiom(d) => collect_axiom(env, d),
        ast::TopDecl::Lemma(d) => collect_lemma(env, d),
        ast::TopDecl::Alias(d) => collect_alias(env, d),
        ast::TopDecl::Newtype(d) => collect_newtype(env, d),
        ast::TopDecl::Under(d) => collect_under(env, d),
        ast::TopDecl::Error(_) => {}
    }
}

// ── Type declarations ────────────────────────────────────────────────

fn collect_type(env: &mut Env, td: &ast::TypeDecl) {
    let name = &td.name;
    // TypeDecl always represents an enum (sum type with constructors).
    // Type aliases are handled separately via TopDecl::Alias → collect_alias.
    let variant_names: Vec<String> = td
        .variants
        .iter()
        .map(|v| match v {
            ast::TypeVariant::Simple { name, .. }
            | ast::TypeVariant::Tuple { name, .. }
            | ast::TypeVariant::Record { name, .. }
            | ast::TypeVariant::Param { name, .. } => name.clone(),
        })
        .collect();

    // Store constructor field info for record variants (used by IR lowering
    // to produce IRVariant::fields for Z3 ADT encoding).
    let field_info: EnumVariantFields = td
        .variants
        .iter()
        .map(|v| match v {
            ast::TypeVariant::Simple { name, .. } => (name.clone(), vec![]),
            ast::TypeVariant::Tuple { name, fields, .. } => {
                // Tuple variants store positional fields as "_0", "_1", etc.
                let fs: Vec<(String, Ty)> = fields
                    .iter()
                    .enumerate()
                    .map(|(i, f)| (format!("_{i}"), resolve_type_ref(f)))
                    .collect();
                (name.clone(), fs)
            }
            ast::TypeVariant::Record { name, fields, .. } => {
                let fs: Vec<(String, Ty)> = fields
                    .iter()
                    .map(|f| (f.name.clone(), resolve_type_ref(&f.ty)))
                    .collect();
                (name.clone(), fs)
            }
            ast::TypeVariant::Param { name, .. } => (name.clone(), vec![]),
        })
        .collect();

    // Generic enum: store definition for on-demand monomorphization, don't register
    // as a concrete type. Concrete instances are created by resolve_ty.
    if !td.type_params.is_empty() {
        let gdef = crate::elab::types::GenericTypeDef {
            name: name.clone(),
            type_params: td.type_params.clone(),
            variant_names: variant_names.clone(),
            variant_fields: field_info,
            visibility: td.visibility,
            span: td.span,
        };
        env.insert_generic_type(name, gdef);
        // Register in decls so import/visibility works, but not in env.types
        let ty = Ty::Param(
            name.clone(),
            td.type_params
                .iter()
                .map(|p| Ty::Named(p.clone()))
                .collect(),
        );
        let info = env.make_decl_info(
            DeclKind::Type,
            name.clone(),
            Some(ty),
            td.visibility,
            td.span,
        );
        env.add_decl(name, info);
        return;
    }

    if field_info.iter().any(|(_, fs)| !fs.is_empty()) {
        env.variant_fields.insert(
            Env::qualified_key(env.module_name.as_deref(), name),
            field_info,
        );
    }

    let ty = Ty::Enum(name.clone(), variant_names);
    let info = env.make_decl_info(
        DeclKind::Type,
        name.clone(),
        Some(ty.clone()),
        td.visibility,
        td.span,
    );
    env.add_decl(name, info);
    env.insert_type(name, ty);
}

fn collect_record(env: &mut Env, rd: &ast::RecordDecl) {
    let name = &rd.name;
    let fields: Vec<(String, Ty)> = rd
        .fields
        .iter()
        .map(|f| (f.name.clone(), resolve_type_ref(&f.ty)))
        .collect();
    let ty = Ty::Record(name.clone(), fields);
    let info = env.make_decl_info(
        DeclKind::Type,
        name.clone(),
        Some(ty.clone()),
        rd.visibility,
        rd.span,
    );
    env.add_decl(name, info);
    env.insert_type(name, ty);
}

fn collect_alias(env: &mut Env, ad: &ast::AliasDecl) {
    let name = &ad.name;
    let resolved = resolve_type_ref(&ad.target);
    let ty = Ty::Alias(name.clone(), Box::new(resolved));
    let info = env.make_decl_info(
        DeclKind::Type,
        name.clone(),
        Some(ty.clone()),
        ad.visibility,
        ad.span,
    );
    env.add_decl(name, info);
    env.insert_type(name, ty);
}

fn collect_newtype(env: &mut Env, nd: &ast::NewtypeDecl) {
    let name = &nd.name;
    let inner = resolve_type_ref(&nd.inner);
    let ty = Ty::Newtype(name.clone(), Box::new(inner.clone()));
    let info = env.make_decl_info(
        DeclKind::Type,
        name.clone(),
        Some(ty.clone()),
        nd.visibility,
        nd.span,
    );
    env.add_decl(name, info);
    env.insert_type(name, ty);

    // Register a synthetic constructor function so `UserId("alice")`
    // resolves as a function call during the resolve pass.
    let constructor = EFn {
        is_atomic_computation: false,
        is_newtype_constructor: true,
        module: env.module_name.clone(),
        name: name.clone(),
        params: vec![("_0".to_owned(), inner.clone())],
        ret_ty: Ty::Newtype(name.clone(), Box::new(inner)),
        body: EExpr::Var(Ty::Error, "_0".to_owned(), None),
        contracts: vec![],
        span: Some(nd.span),
        file: None,
    };
    env.insert_fn(name, constructor);
}

/// Convert a parse-level `TypeRef` to a semantic `Ty`.
/// Resolves builtins and preserves other names for semantic resolution.
pub fn resolve_type_ref(tr: &ast::TypeRef) -> Ty {
    match &tr.kind {
        ast::TypeRefKind::BitVector(width) => Ty::Builtin(BuiltinTy::BitVector(*width)),
        ast::TypeRefKind::Simple(n) => match resolve_builtin(n) {
            Some(b) => Ty::Builtin(b),
            None => Ty::Named(n.clone()),
        },
        ast::TypeRefKind::Param(n, args) => {
            let resolved_args: Vec<Ty> = args.iter().map(resolve_type_ref).collect();
            match (n.as_str(), resolved_args.as_slice()) {
                ("Set", [a]) => Ty::Set(Box::new(a.clone())),
                ("Seq", [a]) => Ty::Seq(Box::new(a.clone())),
                ("Map", [k, v]) => Ty::Map(Box::new(k.clone()), Box::new(v.clone())),
                ("Store", [Ty::Named(entity) | Ty::Entity(entity)]) => Ty::Store(entity.clone()),
                ("Rel", [Ty::Tuple(columns)]) => Ty::Relation(columns.clone()),
                ("Rel", columns) if !columns.is_empty() => Ty::Relation(columns.to_vec()),
                _ => Ty::Param(n.clone(), resolved_args),
            }
        }
        ast::TypeRefKind::Tuple(ts) => Ty::Tuple(ts.iter().map(resolve_type_ref).collect()),
        ast::TypeRefKind::Fn(a, b) => {
            Ty::Fn(Box::new(resolve_type_ref(a)), Box::new(resolve_type_ref(b)))
        }
        ast::TypeRefKind::Paren(inner) => resolve_type_ref(inner),
        ast::TypeRefKind::Refine(base, pred) | ast::TypeRefKind::RefineParam(base, pred) => {
            let base_ty = resolve_type_ref(base);
            let pred_expr = collect_expr(pred);
            Ty::Refinement(Box::new(base_ty), Box::new(pred_expr))
        }
        ast::TypeRefKind::NamedRefine(param_name, base, pred) => {
            // Named refinement: `b: bool{b == true}`.
            // Rewrite param references to `$` so the resolve pass can
            // bind `$` uniformly. Also bind the original name.
            let base_ty = resolve_type_ref(base);
            let mut pred_expr = collect_expr(pred);
            rename_var_in_expr(&mut pred_expr, param_name, "$");
            Ty::Refinement(Box::new(base_ty), Box::new(pred_expr))
        }
    }
}

/// Rename all occurrences of variable `from` to `to` in an expression.
/// Used by named refinements: `b: bool{b == true}` → `$: bool{$ == true}`.
fn rename_var_in_expr(e: &mut EExpr, from: &str, to: &str) {
    match e {
        EExpr::Var(_, name, _) if name == from => {
            to.clone_into(name);
        }
        EExpr::Lit(_, _, _)
        | EExpr::Var(_, _, _)
        | EExpr::Qual(_, _, _, _)
        | EExpr::Sorry(_)
        | EExpr::Todo(_) => {}
        EExpr::Field(_, inner, _, _)
        | EExpr::Prime(_, inner, _)
        | EExpr::UnOp(_, _, inner, _)
        | EExpr::Always(_, inner, _)
        | EExpr::Eventually(_, inner, _)
        | EExpr::Historically(_, inner, _)
        | EExpr::Once(_, inner, _)
        | EExpr::Previously(_, inner, _)
        | EExpr::Assert(_, inner, _, _)
        | EExpr::Assume(_, inner, _)
        | EExpr::NamedPair(_, _, inner, _)
        | EExpr::Card(_, inner, _) => {
            rename_var_in_expr(inner, from, to);
        }
        EExpr::BinOp(_, _, left, right, _)
        | EExpr::Until(_, left, right, _)
        | EExpr::Since(_, left, right, _)
        | EExpr::Assign(_, left, right, _)
        | EExpr::Seq(_, left, right, _)
        | EExpr::SameStep(_, left, right, _)
        | EExpr::In(_, left, right, _)
        | EExpr::Pipe(_, left, right, _)
        | EExpr::Index(_, left, right, _) => {
            rename_var_in_expr(left, from, to);
            rename_var_in_expr(right, from, to);
        }
        EExpr::Call(_, f, args, _) => {
            rename_var_in_expr(f, from, to);
            for arg in args {
                rename_var_in_expr(arg, from, to);
            }
        }
        EExpr::CallR(_, f, args, refs, _) => {
            rename_var_in_expr(f, from, to);
            for arg in args {
                rename_var_in_expr(arg, from, to);
            }
            for reference in refs {
                rename_var_in_expr(reference, from, to);
            }
        }
        EExpr::QualCall(_, _, _, args, _) => {
            for arg in args {
                rename_var_in_expr(arg, from, to);
            }
        }
        EExpr::Quant(_, _, var, _, body, _) => {
            if var != from {
                rename_var_in_expr(body, from, to);
            }
        }
        EExpr::Let(bindings, body, _) => {
            let mut shadowed = false;
            for (name, _, value) in bindings {
                if !shadowed {
                    rename_var_in_expr(value, from, to);
                }
                if name == from {
                    shadowed = true;
                }
            }
            if !shadowed {
                rename_var_in_expr(body, from, to);
            }
        }
        EExpr::Lam(params, _, body, _) => {
            if params.iter().all(|(name, _)| name != from) {
                rename_var_in_expr(body, from, to);
            }
        }
        EExpr::Unresolved(name, _) => {
            if name == from {
                to.clone_into(name);
            }
        }
        EExpr::TupleLit(_, elements, _)
        | EExpr::SetLit(_, elements, _)
        | EExpr::SeqLit(_, elements, _)
        | EExpr::Block(elements, _) => {
            for element in elements {
                rename_var_in_expr(element, from, to);
            }
        }
        EExpr::Match(scrutinee, arms, _) => {
            rename_var_in_expr(scrutinee, from, to);
            for (pattern, guard, body) in arms {
                if !pattern_binds_var(pattern, from) {
                    if let Some(guard) = guard {
                        rename_var_in_expr(guard, from, to);
                    }
                    rename_var_in_expr(body, from, to);
                }
            }
        }
        EExpr::Choose(_, var, _, filter, _) => {
            if var != from {
                if let Some(filter) = filter {
                    rename_var_in_expr(filter, from, to);
                }
            }
        }
        EExpr::MapUpdate(_, map, key, value, _) => {
            rename_var_in_expr(map, from, to);
            rename_var_in_expr(key, from, to);
            rename_var_in_expr(value, from, to);
        }
        EExpr::SetComp(_, projection, binder, _, source, filter, _) => {
            if let Some(source) = source {
                rename_var_in_expr(source, from, to);
            }
            if !binder.binds(from) {
                if let Some(projection) = projection {
                    rename_var_in_expr(projection, from, to);
                }
                rename_var_in_expr(filter, from, to);
            }
        }
        EExpr::RelComp(_, projection, bindings, filter, _) => {
            let mut shadowed = false;
            for binding in bindings {
                if !shadowed {
                    if let Some(source) = &mut binding.source {
                        rename_var_in_expr(source, from, to);
                    }
                }
                if binding.var == from {
                    shadowed = true;
                }
            }
            if !shadowed {
                rename_var_in_expr(projection, from, to);
                rename_var_in_expr(filter, from, to);
            }
        }
        EExpr::MapLit(_, entries, _) => {
            for (key, value) in entries {
                rename_var_in_expr(key, from, to);
                rename_var_in_expr(value, from, to);
            }
        }
        EExpr::VarDecl(name, _, init, rest, _) => {
            rename_var_in_expr(init, from, to);
            if name != from {
                rename_var_in_expr(rest, from, to);
            }
        }
        EExpr::While(cond, contracts, body, _) => {
            rename_var_in_expr(cond, from, to);
            for contract in contracts {
                rename_var_in_contract(contract, from, to);
            }
            rename_var_in_expr(body, from, to);
        }
        EExpr::IfElse(cond, then_body, else_body, _) => {
            rename_var_in_expr(cond, from, to);
            rename_var_in_expr(then_body, from, to);
            if let Some(else_body) = else_body {
                rename_var_in_expr(else_body, from, to);
            }
        }
        EExpr::Aggregate(_, _, var, _, body, in_filter, _) => {
            if var != from {
                rename_var_in_expr(body, from, to);
                if let Some(in_filter) = in_filter {
                    rename_var_in_expr(in_filter, from, to);
                }
            }
        }
        EExpr::Saw(_, _, _, args, _) => {
            for arg in args.iter_mut().flatten() {
                rename_var_in_expr(arg, from, to);
            }
        }
        EExpr::CtorRecord(_, _, _, fields, _) | EExpr::StructCtor(_, _, fields, _) => {
            for (_, value) in fields {
                rename_var_in_expr(value, from, to);
            }
        }
    }
}

fn rename_var_in_contract(contract: &mut EContract, from: &str, to: &str) {
    match contract {
        EContract::Requires(expr) | EContract::Ensures(expr) | EContract::Invariant(expr) => {
            rename_var_in_expr(expr, from, to);
        }
        EContract::Decreases { measures, .. } => {
            for measure in measures {
                rename_var_in_expr(measure, from, to);
            }
        }
    }
}

fn pattern_binds_var(pattern: &super::types::EPattern, name: &str) -> bool {
    match pattern {
        super::types::EPattern::Var(var) => var == name,
        super::types::EPattern::Ctor(_, fields) => fields
            .iter()
            .any(|(_, pattern)| pattern_binds_var(pattern, name)),
        super::types::EPattern::Wild => false,
        super::types::EPattern::Or(left, right) => {
            pattern_binds_var(left, name) || pattern_binds_var(right, name)
        }
    }
}

fn resolve_builtin(name: &str) -> Option<BuiltinTy> {
    match name {
        "int" => Some(BuiltinTy::Int),
        "bool" => Some(BuiltinTy::Bool),
        "string" => Some(BuiltinTy::String),
        "identity" => Some(BuiltinTy::Identity),
        "real" => Some(BuiltinTy::Real),
        "float" => Some(BuiltinTy::Float),
        _ => None,
    }
}

fn resolve_param_ty(p: &ast::Param) -> Ty {
    resolve_type_ref(&p.ty)
}

// ── Predicates, properties, verify, scene, theorem, axiom, lemma ─────

fn collect_pred(env: &mut Env, pd: &ast::PredDecl) {
    let name = &pd.name;
    let params: Vec<(String, Ty)> = pd
        .params
        .iter()
        .map(|p| (p.name.clone(), resolve_param_ty(p)))
        .collect();
    let ep = EPred {
        name: name.clone(),
        params,
        body: collect_expr(&pd.body),
        span: Some(pd.span),
        file: env.current_file.clone(),
    };
    let info = env.make_decl_info(DeclKind::Pred, name.clone(), None, pd.visibility, pd.span);
    env.add_decl(name, info);
    env.insert_pred(name, ep);
}

fn collect_prop(env: &mut Env, pd: &ast::PropDecl) {
    let name = &pd.name;
    let target = if pd.systems.is_empty() {
        None
    } else {
        Some(pd.systems.join(","))
    };
    let ep = EProp {
        name: name.clone(),
        target,
        body: collect_expr(&pd.body),
        span: Some(pd.span),
        file: env.current_file.clone(),
    };
    let info = env.make_decl_info(DeclKind::Prop, name.clone(), None, pd.visibility, pd.span);
    env.add_decl(name, info);
    env.insert_prop(name, ep);
}

fn collect_verify(env: &mut Env, vd: &ast::VerifyDecl) {
    let name = &vd.name;
    // extract stores and let bindings from assume block.
    let mut stores = Vec::new();
    let proc_bounds = Vec::new();
    let mut let_bindings = Vec::new();
    let mut activations = Vec::new();
    let mut initial_constraints = Vec::new();
    if let Some(ref ab) = vd.assume_block {
        for item in &ab.items {
            match item {
                ast::AssumeItem::Store(sd) => stores.push(EStoreDecl {
                    name: sd.name.clone(),
                    entity_type: sd.entity_type.clone(),
                    lo: sd.lo,
                    hi: sd.hi,
                }),
                ast::AssumeItem::Let(ld) => {
                    if let_bindings
                        .iter()
                        .any(|binding: &ELetBinding| binding.name == ld.name)
                    {
                        env.errors.push(ElabError::with_span(
                            ErrorKind::DuplicateDecl,
                            format!("duplicate system instance binding `{}`", ld.name),
                            name.clone(),
                            ld.span,
                        ));
                    } else {
                        let_bindings.push(ELetBinding {
                            name: ld.name.clone(),
                            system_type: ld.system_type.clone(),
                            store_bindings: ld.fields.clone(),
                        });
                    }
                }
                ast::AssumeItem::Activate(ad) => activations.push(EActivation {
                    instances: ad.instances.clone(),
                    store_name: ad.store_name.clone(),
                }),
                ast::AssumeItem::Constraint { expr, .. } => {
                    initial_constraints.push(collect_expr(expr));
                }
                _ => {} // Fair/StrongFair/Stutter/NoStutter handled by resolve pass
            }
        }
    }
    let asserts: Vec<EExpr> = vd.asserts.iter().map(collect_expr).collect();
    let ev = EVerify {
        name: name.clone(),
        depth: vd.depth,
        stores,
        proc_bounds,
        let_bindings,
        activations,
        initial_constraints,
        assume_block: vd.assume_block.clone(),
        // collect installs the construct default. The resolve
        // pass walks `assume_block` and populates the rest after all
        // systems are visible (see `resolve_assumption_sets`).
        assumption_set: crate::elab::types::AssumptionSet::default_for_verify(),
        asserts,
        return_claims: vd.returns.clone(),
        returns: Vec::new(),
        span: Some(vd.span),
        file: env.current_file.clone(),
    };
    env.insert_verify(ev);
}

pub(super) fn resolve_proc_bound(
    env: &mut Env,
    pd: &ast::ProcBoundDecl,
    let_bindings: &[ELetBinding],
) -> Option<EProcBoundDecl> {
    fn lookup_system<'a>(env: &'a Env, name: &str) -> Option<&'a crate::elab::types::ESystem> {
        env.systems.get(name).or_else(|| {
            let mut matches = env
                .systems
                .iter()
                .filter(|(key, _)| key.rsplit("::").next().is_some_and(|bare| bare == name))
                .map(|(_, system)| system)
                .collect::<Vec<_>>();
            match matches.len() {
                1 => matches.pop(),
                _ => None,
            }
        })
    }

    let (proc_name, owner_segments) = pd.path.segments.split_last()?;
    let system_type = match owner_segments {
        [] => {
            let mut matches = let_bindings
                .iter()
                .filter(|lb| {
                    env.systems
                        .get(lb.system_type.as_str())
                        .is_some_and(|sys| sys.procs.iter().any(|proc| proc.name == *proc_name))
                })
                .map(|lb| lb.system_type.clone())
                .collect::<Vec<_>>();
            matches.sort();
            matches.dedup();
            match matches.as_slice() {
                [system_type] => system_type.clone(),
                [] => {
                    env.errors.push(ElabError::with_span(
                        ErrorKind::UndefinedRef,
                        format!("unknown proc bound target `{}`", pd.path.segments.join(".")),
                        "bind the owning system with `let` first or qualify the proc with `System::proc`"
                            .to_owned(),
                        pd.span,
                    ));
                    return None;
                }
                _ => {
                    env.errors.push(ElabError::with_span(
                        ErrorKind::InvalidScope,
                        format!("ambiguous bare proc bound `{}`", pd.path.segments.join(".")),
                        "qualify the proc bound with `instance.proc` or `System::proc`".to_owned(),
                        pd.span,
                    ));
                    return None;
                }
            }
        }
        [owner] => {
            if let Some(lb) = let_bindings.iter().find(|lb| lb.name == *owner) {
                lb.system_type.clone()
            } else {
                owner.clone()
            }
        }
        _ => {
            env.errors.push(ElabError::with_span(
                ErrorKind::InvalidScope,
                format!("invalid proc bound target `{}`", pd.path.segments.join(".")),
                "use `proc instance.proc[lo..hi]` or `proc System::proc[lo..hi]`".to_owned(),
                pd.span,
            ));
            return None;
        }
    };

    let Some(system) = lookup_system(env, system_type.as_str()) else {
        env.errors.push(ElabError::with_span(
            ErrorKind::UndefinedRef,
            format!("unknown system `{system_type}` in proc bound"),
            String::new(),
            pd.span,
        ));
        return None;
    };
    if !system.procs.iter().any(|proc| proc.name == *proc_name) {
        env.errors.push(ElabError::with_span(
            ErrorKind::UndefinedRef,
            format!("system `{system_type}` has no proc `{proc_name}`"),
            String::new(),
            pd.span,
        ));
        return None;
    }

    Some(EProcBoundDecl {
        system_type,
        proc: proc_name.clone(),
        lo: pd.lo,
        hi: pd.hi,
    })
}

fn collect_scene(env: &mut Env, sd: &ast::SceneDecl) {
    let name = &sd.name;
    let mut stores = Vec::new();
    let mut let_bindings = Vec::new();
    let mut givens = Vec::new();
    let mut whens = Vec::new();
    let mut thens = Vec::new();
    let mut given_constraints = Vec::new();
    let mut activations = Vec::new();

    // Track event var name counts for deduplication (e.g. two calls to
    // auth.login_failed become auth_login_failed and auth_login_failed_2).
    let mut var_name_counts: std::collections::HashMap<String, usize> =
        std::collections::HashMap::new();

    for item in &sd.items {
        match item {
            ast::SceneItem::WhenAssume { expr, .. } => {
                whens.push(ESceneWhen::Assume(collect_expr(expr)));
            }
            ast::SceneItem::ThenAssert { expr, .. } => {
                thens.push(collect_expr(expr));
            }
            ast::SceneItem::GivenBlock { items, .. } => {
                for gi in items {
                    match gi {
                        ast::GivenItem::EntityBinding {
                            name,
                            entity_type,
                            store_name,
                            condition,
                            ..
                        } => givens.push(ESceneGiven {
                            var: name.clone(),
                            entity_type: entity_type.clone(),
                            store_name: store_name.clone(),
                            condition: condition.as_ref().map(collect_expr),
                        }),
                        ast::GivenItem::Store(sd) => stores.push(EStoreDecl {
                            name: sd.name.clone(),
                            entity_type: sd.entity_type.clone(),
                            lo: sd.lo,
                            hi: sd.hi,
                        }),
                        ast::GivenItem::Let(ld) => let_bindings.push(ELetBinding {
                            name: ld.name.clone(),
                            system_type: ld.system_type.clone(),
                            store_bindings: ld.fields.clone(),
                        }),
                        ast::GivenItem::Activate(ad) => {
                            activations.push(EActivation {
                                instances: ad.instances.clone(),
                                store_name: ad.store_name.clone(),
                            });
                        }
                        ast::GivenItem::Constraint { expr, .. } => {
                            // Constraint expressions in given blocks are initial-state
                            // assumptions, not end-state assertions (then).
                            given_constraints.push(collect_expr(expr));
                        }
                        ast::GivenItem::Error(_) => {}
                    }
                }
            }
            ast::SceneItem::WhenBlock { items, .. } => {
                for wi in items {
                    match wi {
                        ast::WhenItem::InstanceCall {
                            instance,
                            command,
                            args,
                            card,
                            ..
                        } => {
                            // instance-qualified calls.
                            // Resolve instance name to system type through let bindings.
                            let system_type = let_bindings
                                .iter()
                                .find(|lb| lb.name == *instance)
                                .map_or_else(|| instance.clone(), |lb| lb.system_type.clone());
                            let eargs: Vec<EExpr> = args.iter().map(collect_invoc_arg).collect();

                            // Deduplicate event var names: first occurrence gets
                            // "inst_cmd", subsequent get "inst_cmd_2", "inst_cmd_3", etc.
                            let base_var = format!("{instance}_{command}");
                            let count = var_name_counts.entry(base_var.clone()).or_insert(0);
                            *count += 1;
                            let var = if *count == 1 {
                                base_var
                            } else {
                                format!("{base_var}_{count}")
                            };

                            whens.push(ESceneWhen::Action {
                                instance: instance.clone(),
                                store_bindings: let_bindings
                                    .iter()
                                    .find(|lb| lb.name == *instance)
                                    .map_or_else(Vec::new, |lb| lb.store_bindings.clone()),
                                var,
                                system: system_type,
                                event: command.clone(),
                                args: eargs,
                                card: card.clone().or_else(|| Some("one".to_owned())),
                            });
                        }
                        ast::WhenItem::LetCall {
                            name,
                            instance,
                            command,
                            args,
                            card,
                            ..
                        } => {
                            let system_type = let_bindings
                                .iter()
                                .find(|lb| lb.name == *instance)
                                .map_or_else(|| instance.clone(), |lb| lb.system_type.clone());
                            let eargs: Vec<EExpr> = args.iter().map(collect_invoc_arg).collect();

                            whens.push(ESceneWhen::Action {
                                instance: instance.clone(),
                                store_bindings: let_bindings
                                    .iter()
                                    .find(|lb| lb.name == *instance)
                                    .map_or_else(Vec::new, |lb| lb.store_bindings.clone()),
                                var: name.clone(),
                                system: system_type,
                                event: command.clone(),
                                args: eargs,
                                card: card.clone().or_else(|| Some("one".to_owned())),
                            });
                        }
                        ast::WhenItem::Assume { expr, .. } => {
                            whens.push(ESceneWhen::Assume(collect_expr(expr)));
                        }
                        ast::WhenItem::Error(_) => {}
                    }
                }
            }
            ast::SceneItem::ThenBlock { items, .. } => {
                for ti in items {
                    thens.push(collect_expr(&ti.expr));
                }
            }
            ast::SceneItem::Error(_) => {}
        }
    }

    let es = EScene {
        name: name.clone(),
        stores,
        let_bindings,
        givens,
        whens,
        thens,
        given_constraints,
        activations,
        span: Some(sd.span),
        file: env.current_file.clone(),
    };
    let key = format!("scene:{name}");
    let info = env.make_decl_info(
        DeclKind::Scene,
        key.clone(),
        None,
        Visibility::Public,
        sd.span,
    );
    env.add_decl(&key, info);
    env.scenes.push(es);
}

fn collect_theorem(env: &mut Env, td: &ast::TheoremDecl) {
    collect_theorem_with_under(env, td, None);
}

/// collect a theorem, optionally inside an
/// enclosing `under` block. The `enclosing_under_idx` references a
/// canonical `EUnderBlock` already pushed onto `env.under_blocks`.
/// The resolve pass uses that block's `resolved_set` as the floor.
fn collect_theorem_with_under(
    env: &mut Env,
    td: &ast::TheoremDecl,
    enclosing_under_idx: Option<usize>,
) {
    if let Some(ab) = td.assume_block.as_ref() {
        for item in &ab.items {
            if let ast::AssumeItem::Proc(pd) = item {
                env.errors.push(ElabError::with_span(
                    ErrorKind::InvalidScope,
                    "proc bounds are only allowed in verify blocks".to_owned(),
                    "move this `proc ...[lo..hi]` item to a `verify` block".to_owned(),
                    pd.span,
                ));
            }
        }
    }
    let name = &td.name;
    let et = ETheorem {
        name: name.clone(),
        targets: td.systems.clone(),
        assume_block: td.assume_block.clone(),
        enclosing_under_idx,
        // theorems default to stutter on. Resolve pass populates
        // the rest of the set from `assume_block` and `enclosing_under_idx`.
        assumption_set: crate::elab::types::AssumptionSet::default_for_theorem_or_lemma(),
        invariants: td.invariants.iter().map(collect_expr).collect(),
        shows: td.shows.iter().map(collect_expr).collect(),
        by_file: td.by_file.clone(),
        by_lemmas: td.by_lemmas.clone(),
        span: Some(td.span),
        file: env.current_file.clone(),
    };
    let info = env.make_decl_info(
        DeclKind::Theorem,
        name.clone(),
        None,
        Visibility::Public,
        td.span,
    );
    env.add_decl(name, info);
    env.theorems.push(et);
}

fn collect_axiom(env: &mut Env, ad: &ast::AxiomDecl) {
    let name = &ad.name;
    let ea = EAxiom {
        name: name.clone(),
        body: collect_expr(&ad.body),
        by_file: ad.by_file.clone(),
        span: Some(ad.span),
        file: env.current_file.clone(),
    };
    let info = env.make_decl_info(
        DeclKind::Axiom,
        name.clone(),
        None,
        Visibility::Public,
        ad.span,
    );
    env.add_decl(name, info);
    env.axioms.push(ea);
}

fn collect_lemma(env: &mut Env, ld: &ast::LemmaDecl) {
    collect_lemma_with_under(env, ld, None);
}

/// collect a lemma, optionally inside an
/// enclosing `under` block. See `collect_theorem_with_under`.
fn collect_lemma_with_under(
    env: &mut Env,
    ld: &ast::LemmaDecl,
    enclosing_under_idx: Option<usize>,
) {
    if let Some(ab) = ld.assume_block.as_ref() {
        for item in &ab.items {
            if let ast::AssumeItem::Proc(pd) = item {
                env.errors.push(ElabError::with_span(
                    ErrorKind::InvalidScope,
                    "proc bounds are only allowed in verify blocks".to_owned(),
                    "move this `proc ...[lo..hi]` item to a `verify` block".to_owned(),
                    pd.span,
                ));
            }
        }
    }
    let name = &ld.name;
    let el = ELemma {
        name: name.clone(),
        assume_block: ld.assume_block.clone(),
        enclosing_under_idx,
        // lemmas default to stutter on. Resolve pass populates
        // the rest of the set from `assume_block` and `enclosing_under_idx`.
        assumption_set: crate::elab::types::AssumptionSet::default_for_theorem_or_lemma(),
        body: ld.body.iter().map(collect_expr).collect(),
        span: Some(ld.span),
        file: env.current_file.clone(),
    };
    let info = env.make_decl_info(
        DeclKind::Lemma,
        name.clone(),
        None,
        Visibility::Public,
        ld.span,
    );
    env.add_decl(name, info);
    env.lemmas.push(el);
}

/// collect an `under { }` block. The block is
/// represented as a single canonical `EUnderBlock` on `env.under_blocks`,
/// and each member theorem/lemma is registered with that block's index.
/// The resolve pass resolves the under's items exactly once with the
/// shared scope, then every member shares the same canonical
/// `resolved_set` — siblings cannot diverge on what `fair tick` means
/// the way they would if the raw items were re-resolved per member.
///
/// Shared scope: the union of all member theorems' target systems.
/// When the under contains only lemmas, the scope is empty and the
/// resolve pass falls back to the full system list (the same scope a
/// standalone lemma would use).
fn collect_under(env: &mut Env, ub: &ast::UnderBlock) {
    // Compute the shared resolution scope: union of theorem targets
    // (deduped, preserving first-seen order so diagnostics list
    // systems in user-visible order).
    let mut scope: Vec<String> = Vec::new();
    for td in &ub.theorems {
        for sys in &td.systems {
            if !scope.contains(sys) {
                scope.push(sys.clone());
            }
        }
    }

    let under_idx = env.under_blocks.len();
    env.under_blocks.push(crate::elab::types::EUnderBlock {
        items: ub.items.clone(),
        scope,
        span: ub.span,
        // review fix: capture module/file provenance at
        // collect time so `build_working_namespace` can filter
        // foreign-module under blocks the same way it filters
        // theorems/lemmas, and so multi-module loads do not leak
        // foreign environments into a local resolution.
        module: env.module_name.clone(),
        file: env.current_file.clone(),
        // Resolve pass populates this. The construct default
        // (stutter on for theorems/lemmas) is applied at resolve time.
        resolved_set: crate::elab::types::AssumptionSet::default_for_theorem_or_lemma(),
    });

    for td in &ub.theorems {
        collect_theorem_with_under(env, td, Some(under_idx));
    }
    for ld in &ub.lemmas {
        collect_lemma_with_under(env, ld, Some(under_idx));
    }
}

fn collect_const(env: &mut Env, cd: &ast::ConstDecl) {
    let name = &cd.name;
    let ec = EConst {
        module: env.module_name.clone(),
        name: name.clone(),
        body: collect_expr(&cd.value),
        span: Some(cd.span),
    };
    let info = env.make_decl_info(DeclKind::Const, name.clone(), None, cd.visibility, cd.span);
    env.add_decl(name, info);
    env.insert_const(name, ec);
}

fn collect_fn(env: &mut Env, fd: &ast::FnDecl) {
    let name = &fd.name;
    let params: Vec<(String, Ty)> = fd
        .params
        .iter()
        .map(|p| (p.name.clone(), resolve_type_ref(&p.ty)))
        .collect();
    let ret = resolve_type_ref(&fd.ret_type);
    let contracts = fd.contracts.iter().map(collect_contract).collect();
    let ef = EFn {
        is_atomic_computation: false,
        is_newtype_constructor: false,
        module: env.module_name.clone(),
        name: name.clone(),
        params,
        ret_ty: ret,
        contracts,
        body: collect_expr(&fd.body),
        span: Some(fd.span),
        file: env.current_file.clone(),
    };
    let info = env.make_decl_info(DeclKind::Fn, name.clone(), None, fd.visibility, fd.span);
    env.add_decl(name, info);
    env.insert_fn(name, ef);
}

fn collect_contract(c: &ast::Contract) -> EContract {
    match c {
        ast::Contract::Requires { expr, .. } => EContract::Requires(collect_expr(expr)),
        ast::Contract::Ensures { expr, .. } => EContract::Ensures(collect_expr(expr)),
        ast::Contract::Decreases { measures, star, .. } => EContract::Decreases {
            measures: measures.iter().map(collect_expr).collect(),
            star: *star,
        },
        ast::Contract::Invariant { expr, .. } => EContract::Invariant(collect_expr(expr)),
    }
}

// ── Tests ───────────────────────────────────────────────────────────

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::AggKind;
    use crate::ast::Visibility;
    use crate::elab::types::{
        BinOp, EEventAction, EFieldDefault, EPattern, ERelCompBinding, Literal,
    };
    use crate::lex;
    use crate::parse::Parser;

    fn collect_src(src: &str) -> Env {
        let tokens = lex::lex(src).expect("lex error");
        let mut parser = Parser::new(tokens);
        let prog = parser.parse_program().expect("parse error");
        collect(&prog)
    }

    #[test]
    fn operational_refinement_predicates_capture_lexical_names() {
        let env = collect_src("system S { limit: int = 0; command run() -> int = { var limit = 3; let n: int { $ > limit } = 4; return n; } }");
        assert!(env.errors.is_empty(), "{:?}", env.errors);
        let body = &env.systems["S"].actions[0].body;
        let EEventAction::Expr(EExpr::VarDecl(name, ..)) = &body[0] else {
            panic!("missing local")
        };
        let EEventAction::Expr(EExpr::Let(bindings, ..)) = &body[1] else {
            panic!("missing let")
        };
        let Some(Ty::Refinement(_, pred)) = &bindings[0].1 else {
            panic!("missing refinement")
        };
        let EExpr::BinOp(_, _, _, rhs, _) = pred.as_ref() else {
            panic!("missing predicate")
        };
        assert!(
            matches!(rhs.as_ref(), EExpr::Var(_, capture, _) if capture == name),
            "{pred:?}"
        );
    }

    #[test]
    fn operational_initializer_cannot_mutate_captured_state() {
        let env = collect_src("system S { x: int = 0; command run() -> int = { let n: int = if true { x = 9; 3 } else { 3 }; return n; } }");
        assert!(!env.errors.is_empty(), "hidden shared mutation accepted");
    }

    #[test]
    fn operational_fsm_without_return_keeps_private_groups() {
        let env = collect_src("enum Phase = A | B | C; system S { phase: Phase = @A; fsm phase { @A -> @B; @B -> @C; @C ->; } command run() when phase == @A = { var n = 2; phase' = @B; n = n + 1; phase' = @C; } }");
        assert!(env.errors.is_empty(), "{:?}", env.errors);
    }

    #[test]
    fn operational_fsm_uses_private_group_sources() {
        let env = collect_src("enum Phase = A | B | C; system S { phase: Phase = @A; fsm phase { @A -> @B; @B -> @C; @C ->; } command run() -> int when phase == @A = { var n = 2; phase' = @B; n = n + 1; phase' = @C; return n; } }");
        assert!(env.errors.is_empty(), "{:?}", env.errors);
    }

    #[test]
    fn operational_immutable_binding_cannot_be_assigned() {
        let env = collect_src(
            "system S { command run() -> int = { let saved: int = 3; saved = 4; return saved; } }",
        );
        assert!(
            env.errors.iter().any(|e| e.message.contains("immutable")),
            "{:?}",
            env.errors
        );
    }

    #[test]
    fn operational_local_binders_have_lexical_identity() {
        let env = collect_src("entity Cell { x: int = 0; } system S(cells: Store<Cell>) { command run() -> int = { var n = 2; choose c: Cell where true { var n = 3; } return n; } }");
        assert!(env.errors.is_empty(), "{:?}", env.errors);
        let action = &env.systems["S"].actions[0];
        let EEventAction::Expr(EExpr::VarDecl(outer, ..)) = &action.body[0] else {
            panic!("missing outer local")
        };
        let EEventAction::Choose(_, _, _, body) = &action.body[1] else {
            panic!("missing choose")
        };
        let EEventAction::Expr(EExpr::VarDecl(inner, ..)) = &body[0] else {
            panic!("missing nested local")
        };
        assert_ne!(
            outer, inner,
            "lexically distinct locals must not share execution storage"
        );
        assert!(matches!(&action.return_expr, Some(EExpr::Var(_, name, _)) if name == outer));
    }

    #[test]
    fn atomic_operational_locals_remain_in_order_with_returns() {
        let env = collect_src("system Counter { x: int = 1; command next() -> int = { var n = x + 1; x' = n; n = n + x; return n; } }");
        assert!(env.errors.is_empty(), "{:?}", env.errors);
        let action = &env.systems["Counter"].actions[0];
        assert!(matches!(
            &action.body[0],
            EEventAction::Expr(EExpr::VarDecl(..))
        ));
        let EEventAction::Expr(EExpr::VarDecl(local, ..)) = &action.body[0] else {
            unreachable!()
        };
        assert!(matches!(&action.return_expr, Some(EExpr::Var(_, name, _)) if name == local));
    }

    #[test]
    fn direct_atomic_branch_keeps_both_effects_through_collection() {
        let env = collect_src("entity Cell { value: int = 0; action run(flag: bool) = { if flag { value' = 3; } else { value' = 6; } } }");
        assert!(env.errors.is_empty(), "{:?}", env.errors);
        let entity = &env.entities["Cell"];
        assert_eq!(entity.actions[0].body.len(), 1);
        assert!(matches!(
            &entity.actions[0].body[0],
            EExpr::Assign(_, _, _, _)
        ));
        assert!(
            !env.fns.is_empty(),
            "direct computation must retain its checked executable body"
        );
    }

    #[test]
    fn direct_atomic_value_shared_mutation_is_rejected() {
        let env = collect_src("entity Cell { value: int = 0; marker: int = 41; action run(flag: bool) = { if flag { value' = if true { marker = 0; 3 } else { 3 }; } else { value' = 6; } } }");
        assert!(
            !env.errors.is_empty(),
            "shared mutation in a value expression was accepted"
        );
    }

    #[test]
    fn atomic_git_branch_rejects_direct_and_hidden_writes_to_let() {
        for statement in [
            "saved = 4; x' = saved;",
            "x' = if true { saved = 4; saved } else { 0 };",
        ] {
            let env = collect_src(&format!("system S {{ x: int = 0; command run() = {{ let saved = 3; if saved == 3 {{ {statement} }} }} }}"));
            assert!(
                env.errors.iter().any(|e| e.message.contains("immutable")),
                "{statement}: {:?}",
                env.errors
            );
        }
    }

    #[test]
    fn atomic_git_branch_keeps_an_immutable_continuation() {
        let env = collect_src("system Repo { tip: int = 0; command publish(v: int) = { let candidate = v; if candidate > 0 { tip' = candidate; } } }");
        assert!(env.errors.is_empty(), "{:?}", env.errors);
        let f = env.fns.values().find(|f| f.is_atomic_computation).unwrap();
        let mut scoped = false;
        crate::elab::resolve::validate::walk_expr(&f.body, &mut |expr| {
            if let EExpr::VarDecl(name, _, init, body, _) = expr {
                scoped |= name == "candidate"
                    && matches!(init.as_ref(), EExpr::Var(_, n, _) if n == "v")
                    && matches!(body.as_ref(), EExpr::IfElse(..) | EExpr::Block(..));
            }
        });
        assert!(scoped, "{:?}", f.body);
    }

    #[test]
    fn direct_atomic_system_computation_retains_checked_bodies() {
        let env = collect_src("system Pair { x: int = 1; command flip() = { if x == 1 { x' = 3; } else { x' = 9; } } }");
        assert!(env.errors.is_empty(), "{:?}", env.errors);
        assert!(matches!(
            &env.systems["Pair"].actions[0].body[0],
            EEventAction::Expr(EExpr::Assign(..))
        ));
        assert!(env.fns.values().any(|f| f.is_atomic_computation));
    }

    #[test]
    fn direct_atomic_bare_relation_is_rejected() {
        let env = collect_src("entity Cell { x: int = 0; action run() = { false; x' = 1; } }");
        assert!(
            !env.errors.is_empty(),
            "relational statement was silently discarded"
        );
    }

    #[test]
    fn direct_atomic_generated_names_do_not_collide() {
        let env = collect_src("entity A_B { x: int = 0; action c() = { if true { x' = 1; } } } entity A { x: int = 0; action B_c() = { if true { x' = 2; } } }");
        assert!(env.errors.is_empty(), "{:?}", env.errors);
        assert_eq!(
            env.fns.len(),
            2,
            "distinct source actions must have distinct computations"
        );
    }

    fn int_ty() -> Ty {
        Ty::Builtin(BuiltinTy::Int)
    }

    fn bool_ty() -> Ty {
        Ty::Builtin(BuiltinTy::Bool)
    }

    fn var(name: &str) -> EExpr {
        EExpr::Var(int_ty(), name.to_owned(), None)
    }

    fn bool_var(name: &str) -> EExpr {
        EExpr::Var(bool_ty(), name.to_owned(), None)
    }

    fn lit_int(value: i64) -> EExpr {
        EExpr::Lit(int_ty(), super::super::types::Literal::Int(value), None)
    }

    #[test]
    fn collect_entity_single_value_in_default_becomes_value_default() {
        let env = collect_src(
            r"
entity Counter {
  x: int in { 1 };
}
",
        );

        let entity = env.entities.get("Counter").expect("Counter entity");
        let field = entity
            .fields
            .iter()
            .find(|field| field.name == "x")
            .expect("x field");
        match field.default.as_ref().expect("x default") {
            EFieldDefault::Value(EExpr::Lit(Ty::Builtin(BuiltinTy::Int), Literal::Int(1), _)) => {}
            other => panic!("single-value `in` default should collect as Value(1), got {other:?}"),
        }
    }

    #[test]
    fn collect_entity_rejects_field_action_name_conflicts() {
        let env = collect_src(
            r"
entity Counter {
  x: int = 0;
  action x() = {
    x' = 1;
  }
}
",
        );

        assert!(
            env.errors.iter().any(|error| {
                error.kind == ErrorKind::DuplicateDecl
                    && error
                        .message
                        .contains("duplicate name `x` in entity `Counter`")
            }),
            "field/action name conflict should be reported, got {:?}",
            env.errors
        );
    }

    #[test]
    fn collect_entity_action_preserves_requires_and_ensures_contracts() {
        let env = collect_src(
            r"
entity Counter {
  x: int = 0;
  action set(v: int)
    when v > 0
    ensures x >= 0 = {
    x' = v;
  }
}
",
        );

        let entity = env.entities.get("Counter").expect("Counter entity");
        let action = entity
            .actions
            .iter()
            .find(|action| action.name == "set")
            .expect("set action");
        assert_eq!(
            action.guards.len(),
            1,
            "requires contract must be collected"
        );
        assert_eq!(
            action.ensures.len(),
            1,
            "ensures contract must be collected"
        );
        assert!(
            matches!(action.guards[0], EExpr::BinOp(_, BinOp::Gt, _, _, _)),
            "requires should preserve the comparison expression, got {:?}",
            action.guards[0]
        );
        assert!(
            matches!(action.ensures[0], EExpr::BinOp(_, BinOp::Ge, _, _, _)),
            "ensures should preserve the comparison expression, got {:?}",
            action.ensures[0]
        );
    }

    #[test]
    fn collect_system_command_body_requires_and_fsm_prime_assignments_are_checked() {
        let env = collect_src(
            r"
enum State = Open | Closed;

system Door {
  state: State = @Open;

  fsm state {
    @Open -> @Closed;
    @Closed ->;
  }

  command reopen()
    when state == @Closed = {
    state' = @Open;
  }
}
",
        );

        let system = env.systems.get("Door").expect("Door system");
        let action = system
            .actions
            .iter()
            .find(|action| action.name == "reopen")
            .expect("command body should be collected as an action");
        assert_eq!(
            action.guards.len(),
            1,
            "command body requires contract must be collected"
        );
        assert!(
            matches!(
                action.body.as_slice(),
                [EEventAction::Expr(EExpr::Assign(_, _, _, _))]
            ),
            "command body should keep the primed assignment for fsm checking, got {:?}",
            action.body
        );
        assert!(
            env.errors.iter().any(|error| {
                error.message.contains("Door::reopen")
                    && error.message.contains("`@Closed` -> `@Open`")
                    && error
                        .message
                        .contains("valid targets from `@Closed`: (none")
            }),
            "invalid system fsm transition should report the collected source and target, got {:?}",
            env.errors
        );
    }

    #[test]
    fn collect_extern_preserves_implements_clause() {
        let env = collect_src(
            r"
interface PaymentProcessor {
  command authorize(amount: int) -> string;
}

extern StripeGateway implements PaymentProcessor {
  command authorize(amount: int) -> string;
}
",
        );

        let ext = env
            .externs
            .get("StripeGateway")
            .expect("extern should be collected");
        assert_eq!(ext.implements.as_deref(), Some("PaymentProcessor"));
    }

    fn expr_contains_var(expr: &EExpr, target: &str) -> bool {
        match expr {
            EExpr::Lit(_, _, _) | EExpr::Qual(_, _, _, _) | EExpr::Sorry(_) | EExpr::Todo(_) => {
                false
            }
            EExpr::Var(_, name, _) | EExpr::Unresolved(name, _) => name == target,
            EExpr::Field(_, inner, _, _)
            | EExpr::Prime(_, inner, _)
            | EExpr::UnOp(_, _, inner, _)
            | EExpr::Always(_, inner, _)
            | EExpr::Eventually(_, inner, _)
            | EExpr::Historically(_, inner, _)
            | EExpr::Once(_, inner, _)
            | EExpr::Previously(_, inner, _)
            | EExpr::Assert(_, inner, _, _)
            | EExpr::Assume(_, inner, _)
            | EExpr::NamedPair(_, _, inner, _)
            | EExpr::Card(_, inner, _) => expr_contains_var(inner, target),
            EExpr::BinOp(_, _, left, right, _)
            | EExpr::Until(_, left, right, _)
            | EExpr::Since(_, left, right, _)
            | EExpr::Assign(_, left, right, _)
            | EExpr::Seq(_, left, right, _)
            | EExpr::SameStep(_, left, right, _)
            | EExpr::In(_, left, right, _)
            | EExpr::Pipe(_, left, right, _)
            | EExpr::Index(_, left, right, _) => {
                expr_contains_var(left, target) || expr_contains_var(right, target)
            }
            EExpr::Call(_, func, args, _) => {
                expr_contains_var(func, target)
                    || args.iter().any(|arg| expr_contains_var(arg, target))
            }
            EExpr::CallR(_, func, args, refs, _) => {
                expr_contains_var(func, target)
                    || args.iter().any(|arg| expr_contains_var(arg, target))
                    || refs
                        .iter()
                        .any(|reference| expr_contains_var(reference, target))
            }
            EExpr::QualCall(_, _, _, args, _) => {
                args.iter().any(|arg| expr_contains_var(arg, target))
            }
            EExpr::Quant(_, _, _, _, body, _) => expr_contains_var(body, target),
            EExpr::Let(bindings, body, _) => {
                bindings
                    .iter()
                    .any(|(_, _, value)| expr_contains_var(value, target))
                    || expr_contains_var(body, target)
            }
            EExpr::Lam(_, _, body, _) => expr_contains_var(body, target),
            EExpr::TupleLit(_, elements, _)
            | EExpr::SetLit(_, elements, _)
            | EExpr::SeqLit(_, elements, _)
            | EExpr::Block(elements, _) => elements
                .iter()
                .any(|element| expr_contains_var(element, target)),
            EExpr::Match(scrutinee, arms, _) => {
                expr_contains_var(scrutinee, target)
                    || arms.iter().any(|(_, guard, body)| {
                        guard
                            .as_ref()
                            .is_some_and(|guard| expr_contains_var(guard, target))
                            || expr_contains_var(body, target)
                    })
            }
            EExpr::Choose(_, _, _, filter, _) => filter
                .as_ref()
                .is_some_and(|filter| expr_contains_var(filter, target)),
            EExpr::MapUpdate(_, map, key, value, _) => {
                expr_contains_var(map, target)
                    || expr_contains_var(key, target)
                    || expr_contains_var(value, target)
            }
            EExpr::SetComp(_, source, _, _, filter, projection, _) => {
                source
                    .as_ref()
                    .is_some_and(|source| expr_contains_var(source, target))
                    || filter
                        .as_ref()
                        .is_some_and(|filter| expr_contains_var(filter, target))
                    || expr_contains_var(projection, target)
            }
            EExpr::RelComp(_, projection, bindings, filter, _) => {
                expr_contains_var(projection, target)
                    || bindings.iter().any(|binding| {
                        binding
                            .source
                            .as_ref()
                            .is_some_and(|source| expr_contains_var(source, target))
                    })
                    || expr_contains_var(filter, target)
            }
            EExpr::MapLit(_, entries, _) => entries.iter().any(|(key, value)| {
                expr_contains_var(key, target) || expr_contains_var(value, target)
            }),
            EExpr::VarDecl(_, _, init, rest, _) => {
                expr_contains_var(init, target) || expr_contains_var(rest, target)
            }
            EExpr::While(cond, contracts, body, _) => {
                expr_contains_var(cond, target)
                    || contracts
                        .iter()
                        .any(|contract| contract_contains_var(contract, target))
                    || expr_contains_var(body, target)
            }
            EExpr::IfElse(cond, then_body, else_body, _) => {
                expr_contains_var(cond, target)
                    || expr_contains_var(then_body, target)
                    || else_body
                        .as_ref()
                        .is_some_and(|else_body| expr_contains_var(else_body, target))
            }
            EExpr::Aggregate(_, _, _, _, body, in_filter, _) => {
                expr_contains_var(body, target)
                    || in_filter
                        .as_ref()
                        .is_some_and(|in_filter| expr_contains_var(in_filter, target))
            }
            EExpr::Saw(_, _, _, args, _) => args.iter().any(|arg| {
                arg.as_ref()
                    .is_some_and(|arg| expr_contains_var(arg, target))
            }),
            EExpr::CtorRecord(_, _, _, fields, _) | EExpr::StructCtor(_, _, fields, _) => fields
                .iter()
                .any(|(_, value)| expr_contains_var(value, target)),
        }
    }

    fn contract_contains_var(contract: &EContract, target: &str) -> bool {
        match contract {
            EContract::Requires(expr) | EContract::Ensures(expr) | EContract::Invariant(expr) => {
                expr_contains_var(expr, target)
            }
            EContract::Decreases { measures, .. } => measures
                .iter()
                .any(|measure| expr_contains_var(measure, target)),
        }
    }

    #[test]
    fn rename_var_in_expr_covers_all_current_expr_variants() {
        let cases = vec![
            (
                "Lit",
                EExpr::Lit(int_ty(), super::super::types::Literal::Int(1), None),
                false,
            ),
            ("Var", var("x"), true),
            (
                "Field",
                EExpr::Field(int_ty(), Box::new(var("x")), "value".to_owned(), None),
                true,
            ),
            (
                "Prime",
                EExpr::Prime(int_ty(), Box::new(var("x")), None),
                true,
            ),
            (
                "BinOp",
                EExpr::BinOp(
                    bool_ty(),
                    super::super::types::BinOp::Gt,
                    Box::new(var("x")),
                    Box::new(lit_int(0)),
                    None,
                ),
                true,
            ),
            (
                "UnOp",
                EExpr::UnOp(
                    bool_ty(),
                    super::super::types::UnOp::Not,
                    Box::new(bool_var("x")),
                    None,
                ),
                true,
            ),
            (
                "Call",
                EExpr::Call(int_ty(), Box::new(var("f")), vec![var("x")], None),
                true,
            ),
            (
                "CallR",
                EExpr::CallR(
                    int_ty(),
                    Box::new(var("f")),
                    vec![var("x")],
                    vec![var("x")],
                    None,
                ),
                true,
            ),
            (
                "Qual",
                EExpr::Qual(int_ty(), "M".to_owned(), "x".to_owned(), None),
                false,
            ),
            (
                "Quant",
                EExpr::Quant(
                    bool_ty(),
                    super::super::types::Quantifier::All,
                    "y".to_owned(),
                    int_ty(),
                    Box::new(bool_var("x")),
                    None,
                ),
                true,
            ),
            (
                "Always",
                EExpr::Always(bool_ty(), Box::new(bool_var("x")), None),
                true,
            ),
            (
                "Eventually",
                EExpr::Eventually(bool_ty(), Box::new(bool_var("x")), None),
                true,
            ),
            (
                "Until",
                EExpr::Until(
                    bool_ty(),
                    Box::new(bool_var("x")),
                    Box::new(bool_var("x")),
                    None,
                ),
                true,
            ),
            (
                "Historically",
                EExpr::Historically(bool_ty(), Box::new(bool_var("x")), None),
                true,
            ),
            (
                "Once",
                EExpr::Once(bool_ty(), Box::new(bool_var("x")), None),
                true,
            ),
            (
                "Previously",
                EExpr::Previously(bool_ty(), Box::new(bool_var("x")), None),
                true,
            ),
            (
                "Since",
                EExpr::Since(
                    bool_ty(),
                    Box::new(bool_var("x")),
                    Box::new(bool_var("x")),
                    None,
                ),
                true,
            ),
            (
                "Assert",
                EExpr::Assert(bool_ty(), Box::new(bool_var("x")), None, None),
                true,
            ),
            (
                "Assume",
                EExpr::Assume(bool_ty(), Box::new(bool_var("x")), None),
                true,
            ),
            (
                "Assign",
                EExpr::Assign(int_ty(), Box::new(var("x")), Box::new(lit_int(1)), None),
                true,
            ),
            (
                "NamedPair",
                EExpr::NamedPair(int_ty(), "item".to_owned(), Box::new(var("x")), None),
                true,
            ),
            (
                "Seq",
                EExpr::Seq(
                    bool_ty(),
                    Box::new(bool_var("x")),
                    Box::new(bool_var("x")),
                    None,
                ),
                true,
            ),
            (
                "SameStep",
                EExpr::SameStep(
                    bool_ty(),
                    Box::new(bool_var("x")),
                    Box::new(bool_var("x")),
                    None,
                ),
                true,
            ),
            (
                "Let",
                EExpr::Let(
                    vec![("y".to_owned(), Some(int_ty()), var("x"))],
                    Box::new(var("x")),
                    None,
                ),
                true,
            ),
            (
                "Lam",
                EExpr::Lam(
                    vec![("y".to_owned(), int_ty())],
                    Some(int_ty()),
                    Box::new(var("x")),
                    None,
                ),
                true,
            ),
            ("Unresolved", EExpr::Unresolved("x".to_owned(), None), true),
            (
                "TupleLit",
                EExpr::TupleLit(int_ty(), vec![var("x")], None),
                true,
            ),
            (
                "In",
                EExpr::In(bool_ty(), Box::new(var("x")), Box::new(var("set")), None),
                true,
            ),
            (
                "Card",
                EExpr::Card(int_ty(), Box::new(var("x")), None),
                true,
            ),
            (
                "Pipe",
                EExpr::Pipe(int_ty(), Box::new(var("x")), Box::new(var("f")), None),
                true,
            ),
            (
                "Match",
                EExpr::Match(
                    Box::new(var("x")),
                    vec![(EPattern::Wild, Some(bool_var("x")), var("x"))],
                    None,
                ),
                true,
            ),
            (
                "Choose",
                EExpr::Choose(
                    int_ty(),
                    "y".to_owned(),
                    int_ty(),
                    Some(Box::new(bool_var("x"))),
                    None,
                ),
                true,
            ),
            (
                "MapUpdate",
                EExpr::MapUpdate(
                    int_ty(),
                    Box::new(var("x")),
                    Box::new(var("x")),
                    Box::new(var("x")),
                    None,
                ),
                true,
            ),
            (
                "Index",
                EExpr::Index(int_ty(), Box::new(var("x")), Box::new(var("x")), None),
                true,
            ),
            (
                "SetComp",
                EExpr::SetComp(
                    int_ty(),
                    Some(Box::new(var("x"))),
                    crate::elab::types::ESetCompBinder::Var("y".to_owned()),
                    int_ty(),
                    Some(Box::new(bool_var("x"))),
                    Box::new(var("x")),
                    None,
                ),
                true,
            ),
            (
                "RelComp",
                EExpr::RelComp(
                    int_ty(),
                    Box::new(var("x")),
                    vec![ERelCompBinding {
                        var: "y".to_owned(),
                        domain: int_ty(),
                        source: Some(Box::new(var("x"))),
                    }],
                    Box::new(bool_var("x")),
                    None,
                ),
                true,
            ),
            (
                "SetLit",
                EExpr::SetLit(int_ty(), vec![var("x")], None),
                true,
            ),
            (
                "SeqLit",
                EExpr::SeqLit(int_ty(), vec![var("x")], None),
                true,
            ),
            (
                "MapLit",
                EExpr::MapLit(int_ty(), vec![(var("x"), var("x"))], None),
                true,
            ),
            (
                "QualCall",
                EExpr::QualCall(
                    int_ty(),
                    "Set".to_owned(),
                    "size".to_owned(),
                    vec![var("x")],
                    None,
                ),
                true,
            ),
            ("Sorry", EExpr::Sorry(None), false),
            ("Todo", EExpr::Todo(None), false),
            ("Block", EExpr::Block(vec![var("x")], None), true),
            (
                "VarDecl",
                EExpr::VarDecl(
                    "y".to_owned(),
                    Some(int_ty()),
                    Box::new(var("x")),
                    Box::new(var("x")),
                    None,
                ),
                true,
            ),
            (
                "While",
                EExpr::While(
                    Box::new(bool_var("x")),
                    vec![
                        EContract::Requires(bool_var("x")),
                        EContract::Ensures(bool_var("x")),
                        EContract::Invariant(bool_var("x")),
                        EContract::Decreases {
                            measures: vec![var("x")],
                            star: false,
                        },
                    ],
                    Box::new(var("x")),
                    None,
                ),
                true,
            ),
            (
                "IfElse",
                EExpr::IfElse(
                    Box::new(bool_var("x")),
                    Box::new(var("x")),
                    Some(Box::new(var("x"))),
                    None,
                ),
                true,
            ),
            (
                "Aggregate",
                EExpr::Aggregate(
                    int_ty(),
                    AggKind::Sum,
                    "y".to_owned(),
                    int_ty(),
                    Box::new(var("x")),
                    Some(Box::new(var("x"))),
                    None,
                ),
                true,
            ),
            (
                "Saw",
                EExpr::Saw(
                    bool_ty(),
                    crate::elab::types::ObservationOwner::External("S".to_owned()),
                    "event".to_owned(),
                    vec![Some(Box::new(var("x"))), None],
                    None,
                ),
                true,
            ),
            (
                "CtorRecord",
                EExpr::CtorRecord(
                    int_ty(),
                    Some("Option".to_owned()),
                    "Some".to_owned(),
                    vec![("value".to_owned(), var("x"))],
                    None,
                ),
                true,
            ),
            (
                "StructCtor",
                EExpr::StructCtor(
                    int_ty(),
                    "Point".to_owned(),
                    vec![("x".to_owned(), var("x"))],
                    None,
                ),
                true,
            ),
        ];

        for (label, mut expr, should_rename) in cases {
            rename_var_in_expr(&mut expr, "x", "$");
            assert!(
                !expr_contains_var(&expr, "x"),
                "{label} retained the original variable after rename: {expr:?}"
            );
            assert_eq!(
                expr_contains_var(&expr, "$"),
                should_rename,
                "{label} did not report the expected renamed placeholder state: {expr:?}"
            );
        }
    }

    #[test]
    fn rename_var_in_expr_respects_binding_shadowing() {
        let mut expr = EExpr::Block(
            vec![
                EExpr::Quant(
                    bool_ty(),
                    super::super::types::Quantifier::All,
                    "x".to_owned(),
                    int_ty(),
                    Box::new(bool_var("x")),
                    None,
                ),
                EExpr::Let(
                    vec![("x".to_owned(), Some(int_ty()), var("x"))],
                    Box::new(var("x")),
                    None,
                ),
                EExpr::Lam(
                    vec![("x".to_owned(), int_ty())],
                    Some(int_ty()),
                    Box::new(var("x")),
                    None,
                ),
                EExpr::Match(
                    Box::new(var("x")),
                    vec![(EPattern::Var("x".to_owned()), Some(bool_var("x")), var("x"))],
                    None,
                ),
                EExpr::Choose(
                    int_ty(),
                    "x".to_owned(),
                    int_ty(),
                    Some(Box::new(bool_var("x"))),
                    None,
                ),
                EExpr::SetComp(
                    int_ty(),
                    Some(Box::new(var("x"))),
                    crate::elab::types::ESetCompBinder::Var("x".to_owned()),
                    int_ty(),
                    Some(Box::new(bool_var("x"))),
                    Box::new(var("x")),
                    None,
                ),
                EExpr::RelComp(
                    int_ty(),
                    Box::new(var("x")),
                    vec![ERelCompBinding {
                        var: "x".to_owned(),
                        domain: int_ty(),
                        source: Some(Box::new(var("x"))),
                    }],
                    Box::new(bool_var("x")),
                    None,
                ),
                EExpr::VarDecl(
                    "x".to_owned(),
                    Some(int_ty()),
                    Box::new(var("x")),
                    Box::new(var("x")),
                    None,
                ),
                EExpr::Aggregate(
                    int_ty(),
                    AggKind::Sum,
                    "x".to_owned(),
                    int_ty(),
                    Box::new(var("x")),
                    Some(Box::new(var("x"))),
                    None,
                ),
            ],
            None,
        );

        rename_var_in_expr(&mut expr, "x", "$");

        assert!(
            expr_contains_var(&expr, "$"),
            "free occurrences in scrutinees, initializers, and sources should still be renamed"
        );
        assert!(
            expr_contains_var(&expr, "x"),
            "binder-scoped occurrences should remain untouched"
        );
    }

    #[test]
    fn module_name_tracked() {
        let env = collect_src("module Commerce;");
        assert_eq!(env.module_name.as_deref(), Some("Commerce"));
    }

    #[test]
    fn duplicate_module_errors_and_keeps_first() {
        let env = collect_src(
            r"module Commerce;
module Billing;",
        );
        // First module name wins — not overwritten on conflict
        assert_eq!(env.module_name.as_deref(), Some("Commerce"));
        assert!(
            env.errors
                .iter()
                .any(|e| format!("{e:?}").contains("conflicting module")),
            "expected conflicting module error, got: {:?}",
            env.errors
        );
    }

    #[test]
    fn same_module_twice_no_error() {
        let env = collect_src(
            r"module Commerce;
module Commerce;",
        );
        assert_eq!(env.module_name.as_deref(), Some("Commerce"));
        assert!(
            env.errors.is_empty(),
            "duplicate same-name module should not error"
        );
    }

    #[test]
    fn include_paths_tracked() {
        let env = collect_src(r#"include "billing.ab";"#);
        assert_eq!(env.includes, vec!["billing.ab"]);
    }

    #[test]
    fn include_preserves_order() {
        let env = collect_src(
            r#"include "first.ab";
include "second.ab";"#,
        );
        assert_eq!(env.includes, vec!["first.ab", "second.ab"]);
    }

    #[test]
    fn use_decls_tracked() {
        let env = collect_src(
            r"use Commerce::Order;
use Billing::*;
use Fulfillment::Ship as S;",
        );
        assert_eq!(env.use_decls.len(), 3);
    }

    #[test]
    fn use_decls_preserve_order() {
        let env = collect_src(
            r"use A::X;
use B::Y;
use C::Z;",
        );
        assert_eq!(env.use_decls.len(), 3);
        // First should be A::X
        if let ast::UseDecl::Single { module, name, .. } = &env.use_decls[0].decl {
            assert_eq!(module, "A");
            assert_eq!(name, "X");
        } else {
            panic!("expected Single");
        }
        // Third should be C::Z
        if let ast::UseDecl::Single { module, name, .. } = &env.use_decls[2].decl {
            assert_eq!(module, "C");
            assert_eq!(name, "Z");
        } else {
            panic!("expected Single");
        }
    }

    #[test]
    fn type_visibility_private_by_default() {
        let env = collect_src("enum Status = Active | Inactive;");
        let info = env.decls.get("Status").expect("Status decl");
        assert_eq!(info.visibility, Visibility::Private);
    }

    #[test]
    fn type_visibility_without_modifier() {
        let env = collect_src("enum Status = Active | Inactive;");
        let info = env.decls.get("Status").expect("Status decl");
        assert_eq!(info.visibility, Visibility::Private);
    }

    #[test]
    fn entity_visibility_private_by_default() {
        let env = collect_src("entity Order { id: identity; }");
        let info = env.decls.get("Order").expect("Order decl");
        assert_eq!(info.visibility, Visibility::Private);
    }

    #[test]
    fn intrinsic_identity_is_distinct_from_reference_fields() {
        let env = collect_src("entity User { identity key; user_id: identity; }");
        let entity = &env.entities["User"];
        assert!(entity.fields[0].is_identity);
        assert!(!entity.fields[1].is_identity);
    }

    /// derived fields declared on an entity are
    /// collected into `EEntity::derived_fields` with their bodies
    /// elaborated and types inferred from the body expression.
    #[test]
    fn entity_derived_field_collected() {
        let env = collect_src(
            r"entity Order { id: identity;
derived total = 0; }",
        );
        let ee = env.entities.get("Order").expect("Order entity");
        assert_eq!(ee.derived_fields.len(), 1, "expected one derived field");
        assert_eq!(ee.derived_fields[0].name, "total");
    }

    /// derived fields declared on a system are
    /// collected into `ESystem::derived_fields`.
    #[test]
    fn system_derived_field_collected() {
        let env = collect_src("system Shop(orders: Store<Order>) { derived total = 0; }");
        let es = env.systems.get("Shop").expect("Shop system");
        assert_eq!(es.derived_fields.len(), 1);
        assert_eq!(es.derived_fields[0].name, "total");
    }

    /// a self-referential derived field is rejected
    /// with `CyclicDefinition`. The cycle path is included in the message
    /// (`derived_cycle` helper from messages.rs).
    #[test]
    fn entity_derived_field_self_reference_rejected() {
        let env = collect_src("entity X { derived a = a; }");
        assert!(
            env.errors
                .iter()
                .any(|e| e.kind == ErrorKind::CyclicDefinition
                    && e.message.contains("derived field cycle")
                    && e.message.contains("a -> a")),
            "expected CyclicDefinition for `a -> a`, got: {:?}",
            env.errors
        );
    }

    /// a two-derived cycle (`a -> b -> a`) is rejected.
    #[test]
    fn entity_derived_field_two_cycle_rejected() {
        let env = collect_src(
            r"entity X { derived a = b;
derived b = a; }",
        );
        assert!(
            env.errors
                .iter()
                .any(|e| e.kind == ErrorKind::CyclicDefinition
                    && e.message.contains("derived field cycle")),
            "expected CyclicDefinition for two-derived cycle, got: {:?}",
            env.errors
        );
    }

    /// a non-cyclic chain (`a -> b -> c`) is accepted.
    #[test]
    fn entity_derived_field_chain_no_cycle() {
        let env = collect_src(
            r"entity X { derived a = b;
derived b = c;
derived c = 1; }",
        );
        assert!(
            !env.errors
                .iter()
                .any(|e| e.kind == ErrorKind::CyclicDefinition),
            "non-cyclic chain should not produce CyclicDefinition, got: {:?}",
            env.errors
        );
    }

    /// a quantifier-bound variable that
    /// shadows the derived field's own name must NOT be reported as a
    /// self-cycle. The inner `a` here is the quantifier binder, not a
    /// reference to the outer derived field `a`.
    #[test]
    fn entity_derived_field_quant_binder_does_not_self_cycle() {
        let env = collect_src(
            r"entity X { id: int;
derived a = all a: int | a > 0; }",
        );
        assert!(
            !env.errors
                .iter()
                .any(|e| e.kind == ErrorKind::CyclicDefinition),
            "quantifier binder shadowing derived name must not produce \
             CyclicDefinition, got: {:?}",
            env.errors
        );
    }

    /// a `let`-bound variable that shadows
    /// the derived field's own name must NOT be reported as a
    /// self-cycle.
    #[test]
    fn entity_derived_field_let_binder_does_not_self_cycle() {
        let env = collect_src(
            r"entity X { id: int;
derived a = let a = 0 in a; }",
        );
        assert!(
            !env.errors
                .iter()
                .any(|e| e.kind == ErrorKind::CyclicDefinition),
            "let binder shadowing derived name must not produce \
             CyclicDefinition, got: {:?}",
            env.errors
        );
    }

    /// two derived fields on the same
    /// entity with the same name must produce a `DuplicateDecl`
    /// diagnostic, not silently collapse.
    #[test]
    fn entity_derived_field_duplicate_name_rejected() {
        let env = collect_src(
            r"entity X { derived a = 0;
derived a = 1; }",
        );
        assert!(
            env.errors.iter().any(|e| e.kind == ErrorKind::DuplicateDecl
                && e.message.contains("derived")
                && e.message.contains('a')),
            "expected DuplicateDecl for two derived fields named `a`, got: {:?}",
            env.errors
        );
    }

    /// a derived field that shares a name
    /// with a regular entity field must be rejected. says names
    /// are unique across fields, derived fields, and actions.
    #[test]
    fn entity_derived_field_collides_with_regular_field() {
        let env = collect_src(
            r"entity X { id: int;
derived id = 0; }",
        );
        assert!(
            env.errors.iter().any(|e| e.kind == ErrorKind::DuplicateDecl
                && e.message.contains("derived")
                && e.message.contains("id")),
            "expected DuplicateDecl for derived `id` colliding with field `id`, \
             got: {:?}",
            env.errors
        );
    }

    /// same uniqueness rule applies to
    /// system-level derived fields.
    #[test]
    fn system_derived_field_duplicate_name_rejected() {
        let env = collect_src(
            r"system Shop(orders: Store<Order>) { derived a = 0;
derived a = 1; }",
        );
        assert!(
            env.errors.iter().any(|e| e.kind == ErrorKind::DuplicateDecl
                && e.message.contains("derived")
                && e.message.contains('a')),
            "expected DuplicateDecl for two system derived fields named `a`, \
             got: {:?}",
            env.errors
        );
    }

    /// an entity invariant is collected into
    /// `EEntity::invariants` with its name and elaborated body.
    #[test]
    fn entity_invariant_collected() {
        let env = collect_src(
            r"entity Account { balance: int = 0;
invariant non_negative { balance >= 0 } }",
        );
        let ee = env.entities.get("Account").expect("Account entity");
        assert_eq!(ee.invariants.len(), 1);
        assert_eq!(ee.invariants[0].name, "non_negative");
    }

    /// a system invariant is collected into
    /// `ESystem::invariants`.
    #[test]
    fn system_invariant_collected() {
        let env = collect_src(
            "system Banking(accounts: Store<Account>) { invariant solvent { all a: Account | a.balance >= 0 } }",
        );
        let es = env.systems.get("Banking").expect("Banking system");
        assert_eq!(es.invariants.len(), 1);
        assert_eq!(es.invariants[0].name, "solvent");
    }

    /// multiple invariants on the same entity
    /// are collected separately.
    #[test]
    fn entity_multiple_invariants_collected() {
        let env = collect_src(
            r"entity Account { balance: int = 0;
is_frozen: bool = false;
invariant non_negative { balance >= 0 }
invariant frozen_zero { is_frozen implies balance == 0 } }",
        );
        let ee = env.entities.get("Account").expect("Account entity");
        assert_eq!(ee.invariants.len(), 2);
    }

    /// two invariants with the same name on
    /// the same entity must be rejected as a duplicate declaration.
    #[test]
    fn entity_duplicate_invariant_name_rejected() {
        let env = collect_src(
            r"entity X { balance: int = 0;
invariant a { balance >= 0 }
invariant a { balance >= 1 } }",
        );
        assert!(
            env.errors.iter().any(|e| e.kind == ErrorKind::DuplicateDecl
                && e.message.contains("invariant")
                && e.message.contains('a')),
            "expected DuplicateDecl for two invariants named `a`, got: {:?}",
            env.errors
        );
    }

    /// an invariant whose name collides with a
    /// regular field, derived field, or action must be rejected.
    #[test]
    fn entity_invariant_name_collides_with_field() {
        let env = collect_src(
            r"entity X { balance: int = 0;
invariant balance { balance >= 0 } }",
        );
        assert!(
            env.errors.iter().any(|e| e.kind == ErrorKind::DuplicateDecl
                && e.message.contains("invariant")
                && e.message.contains("balance")),
            "expected DuplicateDecl for invariant `balance` colliding with \
             field `balance`, got: {:?}",
            env.errors
        );
    }

    /// same uniqueness rule applies to system
    /// invariants.
    #[test]
    fn system_duplicate_invariant_name_rejected() {
        let env = collect_src(
            r"system S(accounts: Store<Account>) {invariant a { all x: Account | x.balance >= 0 }
invariant a { all x: Account | x.balance >= 1 } }",
        );
        assert!(
            env.errors.iter().any(|e| e.kind == ErrorKind::DuplicateDecl
                && e.message.contains("invariant")
                && e.message.contains('a')),
            "expected DuplicateDecl for two system invariants named `a`, \
             got: {:?}",
            env.errors
        );
    }

    #[test]
    fn entity_visibility_without_modifier() {
        let env = collect_src("entity Order { id: identity; }");
        let info = env.decls.get("Order").expect("Order decl");
        assert_eq!(info.visibility, Visibility::Private);
    }

    #[test]
    fn system_always_public() {
        let env = collect_src("system S { }");
        let info = env.decls.get("S").expect("S decl");
        assert_eq!(info.visibility, Visibility::Public);
    }

    #[test]
    fn fn_visibility_without_modifier() {
        let env = collect_src("fn total(x: int): int = x;");
        let info = env.decls.get("total").expect("total");
        assert_eq!(info.visibility, Visibility::Private);
    }

    #[test]
    fn const_visibility() {
        let env = collect_src(
            r"const A = 1;
const B = 2;",
        );
        assert_eq!(env.decls.get("A").unwrap().visibility, Visibility::Private);
        assert_eq!(env.decls.get("B").unwrap().visibility, Visibility::Private);
    }

    #[test]
    fn decl_module_tagged() {
        let env = collect_src(
            r"module Commerce;
enum Status = Active | Inactive;",
        );
        let info = env
            .lookup_decl_qualified("Commerce", "Status")
            .expect("Commerce::Status decl");
        assert_eq!(info.module.as_deref(), Some("Commerce"));
    }

    #[test]
    fn decl_module_none_without_module_decl() {
        let env = collect_src("enum Status = Active | Inactive;");
        let info = env.lookup_decl("Status").expect("Status decl");
        assert_eq!(info.module, None);
    }

    #[test]
    fn multi_file_collect_into() {
        let mut env = Env::new();
        let prog1 = {
            let tokens = lex::lex(
                r"module Commerce;
enum Status = Active;",
            )
            .unwrap();
            let mut p = Parser::new(tokens);
            p.parse_program().unwrap()
        };
        let prog2 = {
            let tokens = lex::lex(
                r"module Commerce;
enum Payment = Pending | Done;",
            )
            .unwrap();
            let mut p = Parser::new(tokens);
            p.parse_program().unwrap()
        };
        collect_into(&mut env, &prog1);
        collect_into(&mut env, &prog2);
        assert_eq!(env.module_name.as_deref(), Some("Commerce"));
        // Types are stored with qualified keys during collection
        assert!(env.types.contains_key("Commerce::Status"));
        assert!(env.types.contains_key("Commerce::Payment"));
        // After building working namespace, bare names are available
        env.build_working_namespace();
        assert!(env.types.contains_key("Status"));
        assert!(env.types.contains_key("Payment"));
        assert!(env.errors.is_empty());
    }

    #[test]
    fn visibility_error_on_private_import() {
        // Simulate: module A defines private type, module B imports it.
        // In a single file, we test the resolve pass catches it.
        let env = collect_src(
            r"module TestMod;
enum Secret = X | Y;
use TestMod::Secret;",
        );
        // Collector doesn't enforce visibility — that's resolve's job.
        // But we can verify the declaration is tagged private.
        let info = env
            .lookup_decl_qualified("TestMod", "Secret")
            .expect("TestMod::Secret decl");
        assert_eq!(info.visibility, Visibility::Private);
        assert_eq!(info.module.as_deref(), Some("TestMod"));
    }

    // ──: Alias elaboration tests ─────────────────────────

    #[test]
    fn alias_to_builtin() {
        let env = collect_src("type Money = real;");
        let ty = env.types.get("Money").expect("Money type");
        assert!(
            matches!(ty, Ty::Alias(n, inner) if n == "Money" && matches!(inner.as_ref(), Ty::Builtin(BuiltinTy::Real))),
            "expected Alias(Money, Builtin(real)), got {ty:?}"
        );
    }

    #[test]
    fn alias_to_tuple() {
        let env = collect_src("type Coord = (int, int);");
        let ty = env.types.get("Coord").expect("Coord type");
        assert!(
            matches!(ty, Ty::Alias(n, inner) if n == "Coord" && matches!(inner.as_ref(), Ty::Tuple(_))),
            "expected Alias(Coord, Tuple(...)), got {ty:?}"
        );
        if let Ty::Alias(_, inner) = ty {
            if let Ty::Tuple(ts) = inner.as_ref() {
                assert_eq!(ts.len(), 2);
            }
        }
    }

    #[test]
    fn alias_to_collection() {
        let env = collect_src("type Users = Set<identity>;");
        let ty = env.types.get("Users").expect("Users type");
        assert!(
            matches!(ty, Ty::Alias(n, inner) if n == "Users" && matches!(inner.as_ref(), Ty::Set(_))),
            "expected Alias(Users, Set(...)), got {ty:?}"
        );
    }

    #[test]
    fn alias_to_map() {
        let env = collect_src("type Ledger = Map<identity, real>;");
        let ty = env.types.get("Ledger").expect("Ledger type");
        assert!(
            matches!(ty, Ty::Alias(n, inner) if n == "Ledger" && matches!(inner.as_ref(), Ty::Map(_, _))),
            "expected Alias(Ledger, Map(...)), got {ty:?}"
        );
    }

    #[test]
    fn alias_to_function_type() {
        let env = collect_src("type Handler = int -> bool;");
        let ty = env.types.get("Handler").expect("Handler type");
        assert!(
            matches!(ty, Ty::Alias(n, inner) if n == "Handler" && matches!(inner.as_ref(), Ty::Fn(_, _))),
            "expected Alias(Handler, Fn(...)), got {ty:?}"
        );
    }

    #[test]
    fn enum_single_variant() {
        // `enum Status = Pending` → single-variant enum
        let env = collect_src("enum Status = Pending;");
        let ty = env.types.get("Status").expect("Status type");
        assert!(
            matches!(ty, Ty::Enum(n, ctors) if n == "Status" && ctors == &["Pending"]),
            "expected Enum(Status, [Pending]), got {ty:?}"
        );
    }

    #[test]
    fn enum_via_enum_keyword() {
        let env = collect_src("enum Color = Red | Green | Blue;");
        let ty = env.types.get("Color").expect("Color type");
        assert!(
            matches!(ty, Ty::Enum(n, ctors) if n == "Color" && ctors.len() == 3),
            "expected Enum(Color, [Red, Green, Blue]), got {ty:?}"
        );
    }

    #[test]
    fn struct_via_struct_keyword() {
        let env = collect_src("struct Point { x: int, y: int }");
        let ty = env.types.get("Point").expect("Point type");
        assert!(
            matches!(ty, Ty::Record(n, fields) if n == "Point" && fields.len() == 2),
            "expected Record(Point, [x, y]), got {ty:?}"
        );
    }
}

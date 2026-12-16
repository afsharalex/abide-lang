//! Preserve declaration identity and lexical scope across module imports.
use super::{resolve_all_types, resolve_expr, resolve_fn, resolve_use_declarations, Ctx, Env};
use crate::elab::env::DeclKind;
use crate::elab::types::{EConst, EExpr, EFn, EPred, EProc, EProp, Ty};
use std::collections::{BTreeSet, HashMap};

fn canonical_name(module: Option<&str>, name: &str, root: Option<&str>) -> String {
    match module {
        Some(module) if Some(module) != root => format!("{module}::{name}"),
        _ => name.to_owned(),
    }
}

pub(super) fn canonicalize_declarations(env: &mut Env, root: Option<&str>) {
    // Keep local lookup keys for declaration checks, but expose canonical
    // identities to expressions and IR lowering.
    for (local, name) in env
        .entities
        .iter()
        .map(|(key, e)| (key, &e.name))
        .chain(env.systems.iter().map(|(key, s)| (key, &s.name)))
        .chain(env.externs.iter().map(|(key, e)| (key, &e.name)))
        .chain(env.interfaces.iter().map(|(key, i)| (key, &i.name)))
    {
        if local != name {
            env.aliases.insert(local.clone(), name.clone());
        }
    }
    for (local, mut function) in std::mem::take(&mut env.fns) {
        let name = canonical_name(function.module.as_deref(), &function.name, root);
        if local != name {
            env.aliases.insert(local, name.clone());
        }
        function.name.clone_from(&name);
        env.fns.insert(name, function);
    }
    for (local, mut constant) in std::mem::take(&mut env.consts) {
        // Constants must be distinct from local variables even in the root
        // module: their bodies can be expanded inside a caller's scope.
        // The leading :: represents the unnamed module and cannot be a binder.
        let name = format!(
            "{}::{}",
            // abide-audit: allow-silent-fallback -- the empty prefix denotes the unnamed module; it is not a replacement value
            constant.module.as_deref().unwrap_or_default(),
            constant.name
        );
        if local != name {
            env.aliases.insert(local, name.clone());
        }
        constant.name.clone_from(&name);
        env.consts.insert(name, constant);
    }
    macro_rules! canonicalize {
        ($map:ident, $kind:ident) => {
            for (local, mut declaration) in std::mem::take(&mut env.$map) {
                let module = env.defining_module(DeclKind::$kind, &local);
                let name = canonical_name(module, &declaration.name, root);
                if let Some(origin) = env.origins.remove(&(DeclKind::$kind, local.clone())) {
                    env.origins.insert((DeclKind::$kind, name.clone()), origin);
                }
                if local != name {
                    env.aliases.insert(local, name.clone());
                }
                declaration.name.clone_from(&name);
                env.$map.insert(name, declaration);
            }
        };
    }
    canonicalize!(preds, Pred);
    canonicalize!(props, Prop);
}

fn scope_for_module(env: &mut Env, module: &str) -> Env {
    let mut scope = env.lexical_namespace(module);
    resolve_use_declarations(&mut scope);
    canonicalize_declarations(&mut scope, env.module_name.as_deref());
    resolve_all_types(&mut scope);
    env.errors.append(&mut scope.errors);
    scope
}

fn context_for_module(env: &mut Env, module: &str) -> Ctx {
    let scope = scope_for_module(env, module);
    let mut ctx = Ctx::from_env(&scope);
    ctx.unresolved_scope = Some(module.to_owned());
    ctx
}

/// Expansion substitutes actual receivers, so resolve formal owners and
/// free names before copying any nodes into the caller's scope.
pub(super) fn reusable_procs(env: &mut Env) -> HashMap<String, EProc> {
    let mut definitions = env.procs.clone();
    let mut foreign = BTreeSet::new();
    for (local, proc) in &mut definitions {
        if let Some(module) = env.defining_module(DeclKind::Proc, local) {
            if Some(module) != env.module_name.as_deref() {
                foreign.insert(module.to_owned());
                continue;
            }
        }
        for (_, ty) in &mut proc.params {
            if let Ty::Named(name) = ty {
                if let Some(system) = env.lookup_system(name) {
                    name.clone_from(&system.name);
                }
            }
        }
    }
    for module in foreign {
        let scope = scope_for_module(env, &module);
        let mut ctx = Ctx::from_env(&scope);
        ctx.unresolved_scope = Some(module.clone());
        for (local, proc) in &mut definitions {
            if env.defining_module(DeclKind::Proc, local) != Some(module.as_str()) {
                continue;
            }
            let (mut params, bound) = super::resolve_params_lr(&ctx, &proc.params, HashMap::new());
            for (_, ty) in &mut params {
                if let Ty::Named(name) = ty {
                    if let Some(system) = scope.lookup_system(name) {
                        name.clone_from(&system.name);
                    } else if !name.contains("::") {
                        *name = format!("{module}::{name}");
                    }
                }
            }
            proc.params = params;
            if let Some(requires) = &mut proc.requires {
                *requires = resolve_expr(&ctx, &bound, requires);
            }
            for node in &mut proc.nodes {
                for arg in &mut node.args {
                    *arg = resolve_expr(&ctx, &bound, arg);
                }
            }
            for child in &mut proc.proc_uses {
                let key = (DeclKind::Proc, child.proc_name.clone());
                child.proc_name = scope
                    .origins
                    .get(&key)
                    .cloned()
                    .unwrap_or_else(|| format!("{module}::{}", child.proc_name));
            }
            ctx.report_missing_calls(&mut env.errors, None);
        }
    }
    // A child referenced under its defining name must also be available
    // under that identity if the caller imported it with a different name.
    for local in env.procs.keys() {
        if let Some(origin) = env.origins.get(&(DeclKind::Proc, local.clone())) {
            if origin != local {
                if let Some(definition) = definitions.get(local).cloned() {
                    definitions.insert(origin.clone(), definition);
                }
            }
        }
    }
    definitions
}

pub(super) fn declaration_contexts(env: &mut Env) -> HashMap<String, Ctx> {
    let modules: BTreeSet<_> = env
        .origins
        .values()
        // abide-audit: allow-silent-fallback -- unqualified declarations use the root context; only foreign modules need separate contexts
        .filter_map(|key| key.rsplit_once("::").map(|(module, _)| module.to_owned()))
        .filter(|module| Some(module.as_str()) != env.module_name.as_deref())
        .collect();
    modules
        .into_iter()
        .map(|module| {
            let ctx = context_for_module(env, &module);
            (module, ctx)
        })
        .collect()
}

enum Declaration {
    Function(EFn),
    Constant(EConst),
    Predicate(EPred, Option<String>),
    Property(EProp, Option<String>),
}

impl Declaration {
    fn module(&self) -> Option<&str> {
        match self {
            Self::Function(f) => f.module.as_deref(),
            Self::Constant(c) => c.module.as_deref(),
            Self::Predicate(_, module) | Self::Property(_, module) => module.as_deref(),
        }
    }

    fn resolve(&mut self, ctx: &Ctx) -> BTreeSet<String> {
        let mut dependencies = BTreeSet::new();
        let mut visit = |expr: &EExpr| {
            if let EExpr::Var(_, name, _) = expr {
                if name.contains("::") {
                    dependencies.insert(name.clone());
                }
            }
        };
        match self {
            Self::Function(f) => {
                resolve_fn(f, ctx);
                super::validate::walk_expr(&f.body, &mut visit);
                for (_, ty) in &f.params {
                    walk_refinements(ty, &mut visit);
                }
                walk_refinements(&f.ret_ty, &mut visit);
                for contract in &f.contracts {
                    super::validate::walk_contract(contract, &mut visit);
                }
            }
            Self::Constant(c) => {
                c.body = resolve_expr(ctx, &HashMap::new(), &c.body);
                super::validate::walk_expr(&c.body, &mut visit);
            }
            Self::Predicate(p, _) => {
                let (params, bound) = super::resolve_params_lr(ctx, &p.params, HashMap::new());
                p.params = params;
                p.body = resolve_expr(ctx, &bound, &p.body);
                super::validate::walk_expr(&p.body, &mut visit);
                for (_, ty) in &p.params {
                    walk_refinements(ty, &mut visit);
                }
            }
            Self::Property(p, _) => {
                if let Some(target) = &mut p.target {
                    // The serialized target list contains identifiers, each
                    // with its own lexical module or import alias.
                    *target = target
                        .split(',')
                        .map(|name| ctx.canonical_name(name))
                        .collect::<Vec<_>>()
                        .join(",");
                }
                let bound = super::state_bindings_for_targets(
                    ctx,
                    p.target.iter().flat_map(|names| names.split(',')),
                );
                p.body = resolve_expr(ctx, &bound, &p.body);
                super::validate::walk_expr(&p.body, &mut visit);
            }
        }
        dependencies
    }
}

fn materialize(env: &mut Env, name: &str) {
    if let Some(mut f) = env.qualified_function(name).cloned() {
        f.name = name.to_owned();
        env.fns.entry(name.to_owned()).or_insert(f);
    } else if let Some(mut c) = env.qualified_constant(name).cloned() {
        c.name = name.to_owned();
        env.consts.entry(name.to_owned()).or_insert(c);
    } else if let Some(mut p) = env.qualified_predicate(name).cloned() {
        p.name = name.to_owned();
        env.preds.entry(name.to_owned()).or_insert(p);
        env.origins
            .insert((DeclKind::Pred, name.to_owned()), name.to_owned());
    } else if let Some(mut p) = env.qualified_property(name).cloned() {
        p.name = name.to_owned();
        env.props.entry(name.to_owned()).or_insert(p);
        env.origins
            .insert((DeclKind::Prop, name.to_owned()), name.to_owned());
    }
}

pub(super) fn resolve_functions(env: &mut Env, root_ctx: &Ctx) {
    let mut pending: BTreeSet<String> = env
        .fns
        .keys()
        .chain(env.consts.keys())
        .chain(env.preds.keys())
        .chain(env.props.keys())
        .cloned()
        .collect();
    // Entity/system bodies have already been resolved in their defining scopes.
    // Pull in the private helpers referenced there, as for function dependencies.
    super::validate::walk_env_exprs(env, &mut |expr| {
        if let EExpr::Var(_, name, _) = expr {
            if name.contains("::") {
                pending.insert(name.clone());
            }
        }
    });
    let mut complete = BTreeSet::new();
    let mut contexts = HashMap::new();
    while let Some(name) = pending.pop_first() {
        if !complete.insert(name.clone()) {
            continue;
        }
        materialize(env, &name);
        let mut declaration = if let Some(f) = env.fns.remove(&name) {
            Declaration::Function(f)
        } else if let Some(c) = env.consts.remove(&name) {
            Declaration::Constant(c)
        } else if let Some(p) = env.preds.remove(&name) {
            Declaration::Predicate(
                p,
                env.defining_module(DeclKind::Pred, &name)
                    .map(str::to_owned),
            )
        } else if let Some(p) = env.props.remove(&name) {
            Declaration::Property(
                p,
                env.defining_module(DeclKind::Prop, &name)
                    .map(str::to_owned),
            )
        } else {
            continue;
        };
        let ctx = match declaration.module() {
            Some(module) if Some(module) != env.module_name.as_deref() => contexts
                .entry(module.to_owned())
                .or_insert_with(|| context_for_module(env, module)),
            _ => root_ctx,
        };
        pending.extend(declaration.resolve(ctx));
        let file = match &declaration {
            Declaration::Function(f) => f.file.as_deref(),
            Declaration::Constant(_) => env.decls.get(&name).and_then(|d| d.file.as_deref()),
            Declaration::Predicate(p, _) => p.file.as_deref(),
            Declaration::Property(p, _) => p.file.as_deref(),
        };
        ctx.report_missing_calls(&mut env.errors, file);
        match declaration {
            Declaration::Function(f) => {
                env.fns.insert(name, f);
            }
            Declaration::Constant(c) => {
                env.consts.insert(name, c);
            }
            Declaration::Predicate(p, _) => {
                env.preds.insert(name, p);
            }
            Declaration::Property(p, _) => {
                env.props.insert(name, p);
            }
        }
    }
}

fn walk_refinements(ty: &Ty, visit: &mut impl FnMut(&EExpr)) {
    match ty {
        Ty::Refinement(base, predicate) => {
            walk_refinements(base, visit);
            super::validate::walk_expr(predicate, visit);
        }
        Ty::Alias(_, inner) | Ty::Newtype(_, inner) | Ty::Set(inner) | Ty::Seq(inner) => {
            walk_refinements(inner, visit)
        }
        Ty::Fn(left, right) | Ty::Map(left, right) => {
            walk_refinements(left, visit);
            walk_refinements(right, visit);
        }
        Ty::Param(_, items) | Ty::Relation(items) | Ty::Tuple(items) => {
            for item in items {
                walk_refinements(item, visit);
            }
        }
        Ty::Record(_, fields) => {
            for (_, field) in fields {
                walk_refinements(field, visit);
            }
        }
        Ty::Enum(..) | Ty::Builtin(_) | Ty::Entity(_) | Ty::Named(_) | Ty::Error | Ty::Store(_) => {
        }
    }
}

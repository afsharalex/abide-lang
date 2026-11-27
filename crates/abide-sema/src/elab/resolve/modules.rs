//! Preserve lexical function/constant identity across module imports.
use super::{resolve_all_types, resolve_expr, resolve_fn, resolve_use_declarations, Ctx, Env};
use crate::elab::types::{EConst, EExpr, EFn, Ty};
use std::collections::{BTreeSet, HashMap};

fn canonical_name(module: Option<&str>, name: &str, root: Option<&str>) -> String {
    match module {
        Some(module) if Some(module) != root => format!("{module}::{name}"),
        _ => name.to_owned(),
    }
}

pub(super) fn canonicalize_declarations(env: &mut Env, root: Option<&str>) {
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
}

fn context_for_module(env: &mut Env, module: &str) -> Ctx {
    let mut scope = env.lexical_namespace(module);
    resolve_use_declarations(&mut scope);
    canonicalize_declarations(&mut scope, env.module_name.as_deref());
    resolve_all_types(&mut scope);
    env.errors.extend(scope.errors.iter().cloned());
    let mut ctx = Ctx::from_env(&scope);
    ctx.unresolved_scope = Some(module.to_owned());
    ctx
}

enum Declaration {
    Function(EFn),
    Constant(EConst),
}

impl Declaration {
    fn module(&self) -> Option<&str> {
        match self {
            Self::Function(f) => f.module.as_deref(),
            Self::Constant(c) => c.module.as_deref(),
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
        }
        dependencies
    }
}

pub(super) fn resolve_functions(env: &mut Env, root_ctx: &Ctx) {
    let mut pending: BTreeSet<String> = env.fns.keys().chain(env.consts.keys()).cloned().collect();
    let mut complete = BTreeSet::new();
    let mut contexts = HashMap::new();
    while let Some(name) = pending.pop_first() {
        if !complete.insert(name.clone()) {
            continue;
        }
        let mut declaration = if let Some(function) = env.fns.remove(&name) {
            Declaration::Function(function)
        } else if let Some(constant) = env.consts.remove(&name) {
            Declaration::Constant(constant)
        } else {
            continue;
        };
        let ctx = match declaration.module() {
            Some(module) if Some(module) != env.module_name.as_deref() => contexts
                .entry(module.to_owned())
                .or_insert_with(|| context_for_module(env, module)),
            _ => root_ctx,
        };
        let dependencies = declaration.resolve(ctx);
        match declaration {
            Declaration::Function(function) => {
                env.fns.insert(name, function);
            }
            Declaration::Constant(constant) => {
                env.consts.insert(name, constant);
            }
        }
        for dependency in dependencies {
            if complete.contains(&dependency)
                || env.fns.contains_key(&dependency)
                || env.consts.contains_key(&dependency)
            {
                continue;
            }
            if let Some(mut function) = env.qualified_function(&dependency).cloned() {
                function.name.clone_from(&dependency);
                env.fns.insert(dependency.clone(), function);
                pending.insert(dependency);
            } else if let Some(mut constant) = env.qualified_constant(&dependency).cloned() {
                constant.name.clone_from(&dependency);
                env.consts.insert(dependency.clone(), constant);
                pending.insert(dependency);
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

//! Ground definitional unfolding of proved, terminating recursive functions.
//!
//! Each function has one stable symbol, so equal arguments have equal results.
//! A call exposes one equation from its actual body. Nested self calls retain
//! the symbol without further unfolding. These are definitional consequences,
//! guarded by the function's domain, not user-supplied axioms or fuel bounds.

use std::cell::Cell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use super::{defenv, encode, fn_verify, smt};
use crate::ir::types::{IRExpr, IRFunction, IRProgram};

#[derive(Debug)]
pub(super) struct VerifiedRecursiveFunction {
    function: IRFunction,
    declaration: smt::FuncDecl,
    unfolding: Cell<bool>,
}

pub(super) fn is_recursive(function: &IRFunction) -> bool {
    defenv::free_vars(&function.body).contains(&function.name)
}

pub(super) fn register(function: &IRFunction, defs: &defenv::DefEnv) {
    let entry = defs
        .get(&function.name)
        .expect("verified definition exists");
    let sorts: Vec<_> = entry
        .params
        .iter()
        .map(|(_, ty)| smt::ir_type_to_sort(ty))
        .collect();
    let domain: Vec<_> = sorts.iter().collect();
    let range = smt::ir_type_to_sort(&fn_verify::extract_return_type(&function.ty));
    static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let id = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let declaration = smt::func_decl(&format!("__proved_rec_{id}"), &domain, &range);
    defs.recursive_functions.borrow_mut().insert(
        function.name.clone(),
        Rc::new(VerifiedRecursiveFunction {
            function: function.clone(),
            declaration,
            unfolding: Cell::new(false),
        }),
    );
}

struct UnfoldGuard<'a>(&'a Cell<bool>);
impl Drop for UnfoldGuard<'_> {
    fn drop(&mut self) {
        self.0.set(false);
    }
}

pub(super) fn encode_call(
    expr: &IRExpr,
    scope: encode::PureEncodingScope<'_>,
) -> Result<Option<smt::SmtValue>, String> {
    let encode::PureEncodingScope {
        env,
        vctx,
        defs,
        precheck,
    } = scope;
    let Some((name, args)) = defenv::decompose_app_chain_public(expr) else {
        return Ok(None);
    };
    let Some(verified) = defs.recursive_functions.borrow().get(&name).cloned() else {
        if defs
            .get(&name)
            .is_some_and(|entry| defenv::free_vars(&entry.body).contains(&name))
        {
            return Err(format!(
                "recursive function '{name}' has no proved termination and contract available"
            ));
        }
        return Ok(None);
    };
    let entry = defs
        .get(&name)
        .ok_or_else(|| format!("missing definition '{name}'"))?;
    if args.len() != entry.params.len() {
        return Err(format!(
            "recursive function '{name}' requires full application"
        ));
    }
    let values = args
        .iter()
        .map(|arg| encode::encode_pure_expr_inner(arg, env, vctx, defs, precheck))
        .collect::<Result<Vec<_>, _>>()?;
    let dynamics: Vec<_> = values.iter().map(smt::SmtValue::to_dynamic).collect();
    let refs: Vec<_> = dynamics.iter().collect();
    let result = smt::dynamic_to_typed_value(
        smt::func_decl_apply(&verified.declaration, &refs),
        &fn_verify::extract_return_type(&verified.function.ty),
    );
    if verified.unfolding.replace(true) {
        return Ok(Some(result));
    }
    let _guard = UnfoldGuard(&verified.unfolding);
    let mut call_env: HashMap<_, _> = entry
        .params
        .iter()
        .zip(values)
        .map(|((name, _), value)| (name.clone(), value))
        .collect();
    let requirements = entry
        .requires
        .iter()
        .map(|req| encode::encode_pure_expr(req, &call_env, vctx, defs)?.to_bool())
        .collect::<Result<Vec<_>, String>>()?;
    let requirement_refs: Vec<_> = requirements.iter().collect();
    let domain = smt::bool_and(&requirement_refs);
    let body = encode::encode_pure_expr(&entry.body, &call_env, vctx, defs)?;
    let equation = smt::smt_eq(&result, &body)?;
    fn_verify::push_lambda_axiom(smt::bool_implies(&domain, &equation));
    // Registration requires proof of termination and the contract. Its
    // postconditions are therefore available at every call in its domain,
    // including when one unfolding cannot expose enough of a recursive body.
    call_env.insert("result".to_owned(), result.clone());
    for postcondition in &verified.function.ensures {
        let postcondition =
            encode::encode_pure_expr(postcondition, &call_env, vctx, defs)?.to_bool()?;
        fn_verify::push_lambda_axiom(smt::bool_implies(&domain, &postcondition));
    }
    Ok(Some(result))
}

fn function_dependencies(f: &IRFunction) -> HashSet<String> {
    let mut dependencies = defenv::free_vars(&f.body);
    for expr in f.requires.iter().chain(&f.ensures) {
        dependencies.extend(defenv::free_vars(expr));
    }
    if let Some(dec) = &f.decreases {
        for expr in &dec.measures {
            dependencies.extend(defenv::free_vars(expr));
        }
    }
    dependencies.remove(&f.name);
    dependencies
}

/// Selected functions need the same proved prerequisites as whole-file runs.
/// Keep unrelated functions out of targeted execution and obligation planning.
pub(super) fn required_function_names(
    ir: &IRProgram,
    config: &super::VerifyConfig,
) -> HashSet<String> {
    let functions: HashMap<_, _> = ir.functions.iter().map(|f| (f.name.as_str(), f)).collect();
    let mut pending: Vec<_> = ir
        .functions
        .iter()
        .filter(|f| super::should_run_target(config, super::VerifyTargetKind::Fn, &f.name))
        .map(|f| f.name.clone())
        .collect();
    let mut required = HashSet::new();
    while let Some(name) = pending.pop() {
        if let Some(f) = functions.get(name.as_str()) {
            if required.insert(name) {
                pending.extend(function_dependencies(f));
            }
        }
    }
    required
}

/// Dependencies are checked before callers, independently of source/hash order.
pub(super) fn ordered_functions<'a>(
    ir: &'a IRProgram,
    required: &HashSet<String>,
) -> Result<Vec<&'a IRFunction>, String> {
    let functions: HashMap<_, _> = ir.functions.iter().map(|f| (f.name.as_str(), f)).collect();
    let mut active = HashSet::new();
    let mut visited = HashSet::new();
    let mut ordered = Vec::new();
    fn visit<'a>(
        f: &'a IRFunction,
        functions: &HashMap<&str, &'a IRFunction>,
        active: &mut HashSet<String>,
        visited: &mut HashSet<String>,
        ordered: &mut Vec<&'a IRFunction>,
    ) -> Result<(), String> {
        if visited.contains(&f.name) {
            return Ok(());
        }
        if !active.insert(f.name.clone()) {
            return Err(format!(
                "mutually recursive proof dependency involving '{}' is unsupported",
                f.name
            ));
        }
        let mut names: Vec<_> = function_dependencies(f).into_iter().collect();
        names.sort();
        for name in names {
            if let Some(dep) = functions.get(name.as_str()) {
                visit(dep, functions, active, visited, ordered)?;
            }
        }
        active.remove(&f.name);
        visited.insert(f.name.clone());
        ordered.push(f);
        Ok(())
    }
    for f in &ir.functions {
        if required.contains(&f.name) {
            visit(f, &functions, &mut active, &mut visited, &mut ordered)?;
        }
    }
    Ok(ordered)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::verify::{context::VerifyContext, tests::lower_source_file};

    #[test]
    fn registered_recursive_call_exposes_domain_guarded_postcondition() {
        let ir = lower_source_file("post.ab", "fn f(n: int): int requires n >= 0 ensures result >= 0 decreases n { if n == 0 { 0 } else { f(n - 1) } }\nfn caller(n: int): int { f(n) }");
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let f = ir.functions.iter().find(|f| f.name == "f").unwrap();
        register(f, &defs);
        for in_domain in [true, false] {
            fn_verify::clear_lambda_axioms();
            let n = smt::int_var("n");
            let env = HashMap::from([("n".to_owned(), n.clone())]);
            let result =
                encode::encode_pure_expr(&defs.get("caller").unwrap().body, &env, &vctx, &defs)
                    .unwrap();
            let solver = smt::AbideSolver::new();
            fn_verify::assert_lambda_axioms_on(&solver);
            let domain = smt::int_ge(n.as_int().unwrap(), &smt::int_lit(0));
            solver.assert(if in_domain {
                domain
            } else {
                smt::bool_not(&domain)
            });
            solver.assert(smt::int_lt(result.as_int().unwrap(), &smt::int_lit(0)));
            assert_eq!(
                solver.check(),
                if in_domain {
                    smt::SatResult::Unsat
                } else {
                    smt::SatResult::Sat
                }
            );
        }
    }
}

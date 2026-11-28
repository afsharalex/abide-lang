//! Ground definitional unfolding of proved, terminating recursive functions.
//!
//! Each function has one stable symbol, so equal arguments have equal results.
//! A call exposes one equation from its actual body. Nested self calls retain
//! the symbol without further unfolding. These are definitional consequences,
//! guarded by the function's domain, not user-supplied axioms or fuel bounds.

use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use super::{defenv, encode, fn_verify, smt};
use crate::ir::types::{IRExpr, IRFunction, IRProgram};

#[derive(Debug)]
pub(super) struct VerifiedRecursiveFunction {
    function: IRFunction,
    declaration: smt::FuncDecl,
    unfolding: Cell<bool>,
    diagnostic_budget: Cell<Option<usize>>,
    diagnostic_cutoffs: RefCell<Vec<smt::Bool>>,
}

#[derive(Clone)]
pub(super) struct PendingUnfold {
    verified: Rc<VerifiedRecursiveFunction>,
    values: Vec<smt::SmtValue>,
    reached: smt::Bool,
}

thread_local! {
    static PENDING_UNFOLDS: RefCell<Vec<PendingUnfold>> = const { RefCell::new(Vec::new()) };
    static REFINED_CALLS: RefCell<HashSet<String>> = RefCell::new(HashSet::new());
}

pub(super) fn clear_pending_unfolds() {
    PENDING_UNFOLDS.with(|pending| pending.borrow_mut().clear());
    REFINED_CALLS.with(|calls| calls.borrow_mut().clear());
}

pub(super) struct DiagnosticCallScope(usize);
impl Drop for DiagnosticCallScope {
    fn drop(&mut self) {
        PENDING_UNFOLDS.with(|pending| pending.borrow_mut().truncate(self.0));
    }
}

/// Calls in loop-preservation/termination VCs belong to their local arbitrary
/// iteration states, not to the final contract countermodel.
pub(super) fn isolate_countermodel_calls() -> DiagnosticCallScope {
    DiagnosticCallScope(PENDING_UNFOLDS.with(|pending| pending.borrow().len()))
}

/// Ground diagnostic instances in the current candidate, before its solver
/// scope is popped. Keep only source-call arguments, never arbitrary results.
pub(super) fn ground_countermodel_calls(
    model: &smt::Model,
    defs: &defenv::DefEnv,
) -> Result<Vec<PendingUnfold>, String> {
    let pending = PENDING_UNFOLDS.with(|pending| pending.borrow().clone());
    let mut grounded = Vec::new();
    for call in pending {
        if model.eval(&call.reached, true).and_then(|v| v.as_bool()) != Some(true) {
            continue;
        }
        let entry = defs
            .get(&call.verified.function.name)
            .ok_or("missing recursive definition")?;
        let values = call
            .values
            .iter()
            .zip(&entry.params)
            .map(|(value, (_, ty))| {
                let value = model
                    .eval(&value.to_dynamic(), true)
                    .ok_or("could not ground recursive countermodel arguments")?;
                Ok(smt::dynamic_to_typed_value(value, ty))
            })
            .collect::<Result<Vec<_>, String>>()?;
        let key = format!(
            "{}:{:?}",
            call.verified.function.name,
            values
                .iter()
                .map(|v| v.to_dynamic().to_string())
                .collect::<Vec<_>>()
        );
        if REFINED_CALLS.with(|calls| calls.borrow_mut().insert(key)) {
            grounded.push(PendingUnfold {
                verified: call.verified,
                values,
                reached: smt::bool_const(true),
            });
        }
    }
    Ok(grounded)
}

/// Add exact defining equations at candidate arguments. Exhausting this
/// diagnostic budget is never proof evidence or a bound on the input domain.
pub(super) fn refine_countermodel(
    calls: Vec<PendingUnfold>,
    vctx: &super::context::VerifyContext,
    defs: &defenv::DefEnv,
    budget: &mut usize,
) -> Result<bool, String> {
    let mut changed = false;
    for call in calls.into_iter().take(*budget) {
        *budget -= 1;
        unfold_definition(&call.verified, call.values, vctx, defs)?;
        changed = true;
    }
    Ok(changed)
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
            diagnostic_budget: Cell::new(None),
            diagnostic_cutoffs: RefCell::new(Vec::new()),
        }),
    );
}

/// A private bounded body evaluator, never a published recursive contract.
/// Its caller must prove that no truncation is reachable before accepting a
/// counterexample, and check definedness without the disputed self-contract.
pub(super) fn diagnostic_copy(
    function: &IRFunction,
    defs: &defenv::DefEnv,
) -> (defenv::DefEnv, Rc<VerifiedRecursiveFunction>) {
    let local = defs.clone();
    let mut definition = function.clone();
    definition.ensures.clear();
    register(&definition, &local);
    let recursive = local.recursive_functions.borrow()[&function.name].clone();
    recursive.diagnostic_budget.set(Some(16));
    (local, recursive)
}

pub(super) fn diagnostic_cutoffs(definition: &VerifiedRecursiveFunction) -> Vec<smt::Bool> {
    definition.diagnostic_cutoffs.borrow().clone()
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
    if let Some(remaining) = verified.diagnostic_budget.get() {
        if remaining == 0 {
            verified
                .diagnostic_cutoffs
                .borrow_mut()
                .push(super::property::current_harness_div_guard());
        } else {
            verified.diagnostic_budget.set(Some(remaining - 1));
            unfold_definition(&verified, values, vctx, defs)?;
        }
        return Ok(Some(result));
    }
    if verified.unfolding.get() {
        PENDING_UNFOLDS.with(|pending| {
            pending.borrow_mut().push(PendingUnfold {
                verified: Rc::clone(&verified),
                values,
                reached: super::property::current_harness_div_guard(),
            })
        });
        return Ok(Some(result));
    }
    unfold_definition(&verified, values, vctx, defs)?;
    Ok(Some(result))
}

fn unfold_definition(
    verified: &Rc<VerifiedRecursiveFunction>,
    values: Vec<smt::SmtValue>,
    vctx: &super::context::VerifyContext,
    defs: &defenv::DefEnv,
) -> Result<(), String> {
    verified.unfolding.set(true);
    let _guard = UnfoldGuard(&verified.unfolding);
    let entry = defs
        .get(&verified.function.name)
        .ok_or("missing recursive definition")?;
    let dynamics: Vec<_> = values.iter().map(smt::SmtValue::to_dynamic).collect();
    let refs: Vec<_> = dynamics.iter().collect();
    let result = smt::dynamic_to_typed_value(
        smt::func_decl_apply(&verified.declaration, &refs),
        &fn_verify::extract_return_type(&verified.function.ty),
    );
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
    let body = if verified.diagnostic_budget.get().is_some() {
        let assumptions = [domain.clone(), super::property::current_harness_div_guard()];
        let context = encode::PrecheckCtx {
            fn_requires: &[],
            extra_assumptions: &assumptions,
            self_fn: None,
            self_measures: None,
        };
        encode::encode_pure_expr_checked(&entry.body, &call_env, vctx, defs, &context)?
    } else {
        encode::encode_pure_expr(&entry.body, &call_env, vctx, defs)?
    };
    let equation = smt::smt_eq(&result, &body)?;
    fn_verify::push_lambda_axiom(smt::bool_implies(&domain, &equation));
    // Only proved terminating definitions are registered here.
    call_env.insert("result".to_owned(), result);
    for postcondition in &verified.function.ensures {
        let postcondition =
            encode::encode_pure_expr(postcondition, &call_env, vctx, defs)?.to_bool()?;
        fn_verify::push_lambda_axiom(smt::bool_implies(&domain, &postcondition));
    }
    Ok(())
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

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
    encoding_postconditions: Cell<bool>,
    diagnostic: Option<Rc<DiagnosticBudget>>,
}

#[derive(Clone)]
pub(super) struct PendingUnfold {
    verified: Rc<VerifiedRecursiveFunction>,
    values: Vec<smt::SmtValue>,
    reached: smt::Bool,
}

thread_local! {
    static STRUCTURAL_ROOTS: RefCell<Option<Vec<smt::Dynamic>>> = const { RefCell::new(None) };
    static PROOF_UNFOLDING: Cell<bool> = const { Cell::new(false) };
    static PENDING_UNFOLDS: RefCell<Vec<PendingUnfold>> = const { RefCell::new(Vec::new()) };
    static REFINED_CALLS: RefCell<HashSet<String>> = RefCell::new(HashSet::new());
}

pub(super) struct StructuralScope(Option<Vec<smt::Dynamic>>);

pub(super) fn structural_scope(roots: Vec<smt::Dynamic>) -> StructuralScope {
    StructuralScope(STRUCTURAL_ROOTS.with(|state| state.replace(Some(roots))))
}
impl Drop for StructuralScope {
    fn drop(&mut self) {
        STRUCTURAL_ROOTS.with(|state| state.replace(self.0.take()));
    }
}

pub(super) fn has_pending_unfolds() -> bool {
    PENDING_UNFOLDS.with(|pending| !pending.borrow().is_empty())
}

pub(super) fn isolated_pending_unfolds() -> PendingUnfoldScope {
    PendingUnfoldScope(PENDING_UNFOLDS.with(RefCell::take))
}

pub(super) fn clear_pending_unfolds() {
    PENDING_UNFOLDS.with(|pending| pending.borrow_mut().clear());
    REFINED_CALLS.with(|calls| calls.borrow_mut().clear());
}

pub(super) fn clear_native_thread_state() {
    let _ = PENDING_UNFOLDS.try_with(|pending| pending.borrow_mut().clear());
}

pub(super) struct ProofUnfoldingScope(bool);
impl Drop for ProofUnfoldingScope {
    fn drop(&mut self) {
        PROOF_UNFOLDING.with(|mode| mode.set(self.0));
    }
}
pub(super) fn proof_unfolding_scope() -> ProofUnfoldingScope {
    ProofUnfoldingScope(PROOF_UNFOLDING.with(|mode| mode.replace(true)))
}

pub(super) struct PendingUnfoldScope(Vec<PendingUnfold>);
impl Drop for PendingUnfoldScope {
    fn drop(&mut self) {
        PENDING_UNFOLDS.with(|pending| *pending.borrow_mut() = std::mem::take(&mut self.0));
    }
}

pub(super) fn preserve_pending_unfolds() -> PendingUnfoldScope {
    PendingUnfoldScope(PENDING_UNFOLDS.with(|pending| pending.borrow().clone()))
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

/// Add defining equations at the original symbolic arguments, never at
/// model-selected inputs. Each equation is valid over the entire source domain.
/// A finite expansion budget limits effort, not the function's input domain;
/// remaining calls keep their uninterpreted symbols and proved contracts.
pub(super) fn unfold_pending_symbolic_calls(
    vctx: &super::context::VerifyContext,
    defs: &defenv::DefEnv,
    budget: &mut usize,
) -> Result<bool, String> {
    let calls = PENDING_UNFOLDS.with(|pending| {
        let mut pending = pending.borrow_mut();
        let count = pending.len().min(*budget);
        pending.drain(..count).collect::<Vec<_>>()
    });
    let changed = !calls.is_empty();
    for call in calls {
        *budget -= 1;
        unfold_definition(&call.verified, call.values, vctx, defs)?;
    }
    Ok(changed)
}

pub(super) fn is_recursive(function: &IRFunction) -> bool {
    defenv::free_vars(&function.body).contains(&function.name)
}

/// Try one structural-induction candidate for a sequence fold whose first
/// argument has the result type. Copy the exact algorithm and ranking measure,
/// rename only its self calls, and prove both result equations. This is a
/// checked auxiliary function, not an assumed algebraic law or finite test.
pub(super) fn infer_fold_idempotence(
    function: &IRFunction,
    vctx: &super::context::VerifyContext,
    defs: &defenv::DefEnv,
) -> Option<IRExpr> {
    use crate::ir::types::IRType;
    let entry = defs.get(&function.name)?;
    let result_ty = fn_verify::extract_return_type(&function.ty);
    let (_, first_ty) = entry.params.first()?;
    if first_ty != &result_ty || entry.params.iter().any(|(name, _)| name == "result") {
        return None;
    }
    let decreases = function.decreases.as_ref()?;
    let [IRExpr::Card { expr, .. }] = decreases.measures.as_slice() else {
        return None;
    };
    let IRExpr::Var { name: sequence, .. } = expr.as_ref() else {
        return None;
    };
    if decreases.star
        || !entry
            .params
            .iter()
            .skip(1)
            .any(|(name, ty)| name == sequence && matches!(ty, IRType::Seq { .. }))
    {
        return None;
    }
    let args: Vec<_> = entry
        .params
        .iter()
        .map(|(name, ty)| IRExpr::Var {
            name: name.clone(),
            ty: ty.clone(),
            span: None,
        })
        .collect();
    let original = apply_function(function, &args)?;
    let mut twice_args = args.clone();
    twice_args[0] = original.clone();
    let twice = apply_function(function, &twice_args)?;
    let result = IRExpr::Var {
        name: "result".to_owned(),
        ty: result_ty,
        span: None,
    };
    let equality = |left, right| IRExpr::BinOp {
        op: "OpEq".to_owned(),
        left: Box::new(left),
        right: Box::new(right),
        ty: IRType::Bool,
        span: None,
    };
    let mut helper = function.clone();
    helper.name = format!("{}__checked_idempotence", function.name);
    while defs.get(&helper.name).is_some() {
        helper.name.push('_');
    }
    helper.body = defenv::substitute_var(
        function.body.clone(),
        &function.name,
        &IRExpr::Var {
            name: helper.name.clone(),
            ty: helper.ty.clone(),
            span: None,
        },
    );
    helper.ensures = vec![
        equality(result.clone(), original),
        equality(result.clone(), twice),
    ];
    let mut isolated = defs.clone();
    isolated.insert_generated_function(&helper);
    if !fn_verify::verify_inferred_contract(&helper, vctx, &isolated) {
        return None;
    }
    // Totality plus both proved equations establishes f(f(x, s), s)=f(x, s).
    // Publish only its instantiation at this function's result; no helper
    // symbol, induction hypothesis or failed proof state is exported.
    let mut again_args = args;
    again_args[0] = result.clone();
    Some(equality(apply_function(function, &again_args)?, result))
}

fn apply_function(function: &IRFunction, args: &[IRExpr]) -> Option<IRExpr> {
    let mut ty = function.ty.clone();
    let mut call = IRExpr::Var {
        name: function.name.clone(),
        ty: ty.clone(),
        span: None,
    };
    for arg in args {
        let crate::ir::types::IRType::Fn { result, .. } = ty else {
            return None;
        };
        ty = *result;
        call = IRExpr::App {
            func: Box::new(call),
            arg: Some(Box::new(arg.clone())),
            ty: ty.clone(),
            span: None,
        };
    }
    Some(call)
}

pub(super) fn register(function: &IRFunction, defs: &defenv::DefEnv) -> Result<(), String> {
    register_with_diagnostic(function, defs, None)
}

#[derive(Debug)]
pub(super) struct DiagnosticBudget {
    pending: RefCell<Vec<DiagnosticCall>>,
    remaining: Cell<usize>,
    cutoffs: RefCell<Vec<smt::Bool>>,
}

#[derive(Debug)]
struct DiagnosticCall {
    name: String,
    values: Vec<smt::SmtValue>,
    reached: smt::Bool,
}

fn register_with_diagnostic(
    function: &IRFunction,
    defs: &defenv::DefEnv,
    diagnostic: Option<Rc<DiagnosticBudget>>,
) -> Result<(), String> {
    if let Some(error) = super::solver::pending_error() {
        return Err(error.to_string());
    }
    let entry = defs
        .get(&function.name)
        .ok_or_else(|| "verified definition does not exist".to_owned())?;
    let sorts: Vec<_> = entry
        .params
        .iter()
        .map(|(_, ty)| smt::ir_type_to_sort(ty))
        .collect::<Result<Vec<_>, _>>()?;
    let domain: Vec<_> = sorts.iter().collect();
    let range = smt::ir_type_to_sort(&fn_verify::extract_return_type(&function.ty))?;
    static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let id = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let declaration = smt::func_decl(&format!("__proved_rec_{id}"), &domain, &range);
    defs.recursive_functions.borrow_mut().insert(
        function.name.clone(),
        Rc::new(VerifiedRecursiveFunction {
            function: function.clone(),
            declaration,
            unfolding: Cell::new(false),
            encoding_postconditions: Cell::new(false),
            diagnostic,
        }),
    );
    Ok(())
}

/// A private bounded body evaluator, never a published recursive contract.
/// Its caller must prove that no truncation is reachable before accepting a
/// counterexample, and check definedness without the disputed self-contract.
pub(super) fn diagnostic_copy(
    function: &IRFunction,
    defs: &defenv::DefEnv,
) -> Result<(defenv::DefEnv, Rc<DiagnosticBudget>), String> {
    let local = defs.clone();
    let budget = Rc::new(DiagnosticBudget {
        pending: RefCell::new(Vec::new()),
        remaining: Cell::new(16),
        cutoffs: RefCell::new(Vec::new()),
    });
    let install_body = |f: &IRFunction| {
        let mut body = f.clone();
        body.ensures.clear();
        register_with_diagnostic(&body, &local, Some(budget.clone()))
    };
    if let Some((group, _)) = defs.mutual_members.get(&function.name) {
        for (member_group, member) in defs.mutual_members.values() {
            if group == member_group {
                install_body(member)?;
            }
        }
    } else {
        install_body(function)?;
    }
    Ok((local, budget))
}

/// Evaluate the fixed-input diagnostic calls without recursing on the native
/// stack. Carry each call's path guard into its strict argument/body checks.
pub(super) fn finish_diagnostic_calls(
    budget: &DiagnosticBudget,
    vctx: &super::context::VerifyContext,
    defs: &defenv::DefEnv,
) -> Result<(), String> {
    loop {
        let next = budget.pending.borrow_mut().pop();
        let Some(call) = next else {
            return Ok(());
        };
        let member = defs
            .recursive_functions
            .borrow()
            .get(&call.name)
            .cloned()
            .ok_or("missing diagnostic function")?;
        super::call_domains::with_guard(call.reached, || {
            unfold_definition(&member, call.values, vctx, defs)
        })?;
    }
}

pub(super) fn diagnostic_cutoffs(budget: &DiagnosticBudget) -> Vec<smt::Bool> {
    budget.cutoffs.borrow().clone()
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
    let Some((name, args)) = defs.proof_application(expr) else {
        return Ok(None);
    };
    let Some(verified) = defs.recursive_functions.borrow().get(&name).cloned() else {
        if defs.mutual_members.contains_key(&name)
            || defs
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
    // For a known constructor, use the checked domain definition directly.
    // No recursive function symbol is needed for a concrete leaf. Keep the
    // normal recursion guard for any calls in the selected branch.
    if name.starts_with("$domain_")
        && entry.requires.is_empty()
        && !verified.unfolding.get()
        && verified.diagnostic.is_none()
        && values.len() == 1
    {
        let literal = values[0].to_dynamic().reduce_literal()?;
        if literal.is_constructor() {
            let (param, ty) = &entry.params[0];
            let local = HashMap::from([(param.clone(), smt::dynamic_to_typed_value(literal, ty))]);
            verified.unfolding.set(true);
            let _guard = UnfoldGuard(&verified.unfolding);
            return encode::encode_pure_expr(&entry.body, &local, vctx, defs).map(Some);
        }
    }
    let dynamics: Vec<_> = values.iter().map(smt::SmtValue::to_dynamic).collect();
    let refs: Vec<_> = dynamics.iter().collect();
    let result = smt::dynamic_to_typed_value(
        smt::func_decl_apply(&verified.declaration, &refs),
        &fn_verify::extract_return_type(&verified.function.ty),
    );
    if let Some(budget) = &verified.diagnostic {
        let remaining = budget.remaining.get();
        if remaining == 0 {
            budget
                .cutoffs
                .borrow_mut()
                .push(super::property::current_harness_div_guard());
        } else {
            budget.remaining.set(remaining - 1);
            budget.pending.borrow_mut().push(DiagnosticCall {
                name,
                values,
                reached: super::property::current_harness_div_guard(),
            });
        }
        return Ok(Some(result));
    }
    // During a proof-only structural induction attempt the induction
    // hypotheses already specify the needed results on children. Keep calls
    // on unknown data symbolic, and expose one defining equation at the root
    // and on literal instruction sequences.
    let expand = STRUCTURAL_ROOTS.with(|state| {
        state.borrow().as_ref().map(|roots| {
            values.iter().any(|v| {
                matches!(v, smt::SmtValue::Dynamic(_) | smt::SmtValue::Int(_))
                    && roots.iter().any(|root| root.same_term(&v.to_dynamic()))
            }) || values.first().is_some_and(|v| {
                let smt::SmtValue::SeqView { view, .. } = v else {
                    return false;
                };
                match view.as_ref() {
                    smt::SequenceView::Literal(_) => true,
                    // Expose a single equation for f(xs ++ ys), matching
                    // the induction hypothesis for f(tail(xs) ++ ys).
                    smt::SequenceView::Concat(smt::SmtValue::Dynamic(left), _) => {
                        roots.iter().any(|root| root.same_term(left))
                    }
                    _ => false,
                }
            })
        })
    });
    if let Some(expand) = expand {
        let determined = verified.function.ensures.iter().any(|e| {
            matches!(e,
            IRExpr::Var {name, ty: crate::ir::types::IRType::Bool, ..} if name == "result")
        });
        if expand && verified.unfolding.get() && values.first().is_some_and(|v|
            matches!(v, smt::SmtValue::SeqView { view, .. } if matches!(view.as_ref(), smt::SequenceView::Literal(xs) if xs.is_empty()))) {
            PENDING_UNFOLDS.with(|pending| pending.borrow_mut().push(PendingUnfold {
                verified: Rc::clone(&verified), values: values.clone(), reached: super::property::current_harness_div_guard(),
            }));
        }
        if !expand && !determined && !verified.unfolding.get() {
            // For f(g(x), acc), g may have a literal base case and
            // symbolic recursive branches. Instantiate f on just those
            // literals. Never assume a particular branch was taken.
            if let Some(first) = values.first() {
                let mut pending = vec![first];
                for _ in 0..16 {
                    let Some(value) = pending.pop() else { break };
                    let smt::SmtValue::SeqView { view, .. } = value else {
                        continue;
                    };
                    match view.as_ref() {
                        smt::SequenceView::Choice(_, yes, no) => pending.extend([yes, no]),
                        smt::SequenceView::Literal(_) => {
                            let mut args = values.clone();
                            args[0] = value.clone();
                            unfold_definition(&verified, args, vctx, defs)?;
                        }
                        _ => {}
                    }
                }
            }
        }
        if !expand || determined || verified.unfolding.get() {
            assert_verified_postconditions(&verified, &values, vctx, defs)?;
            return Ok(Some(result));
        }
    }
    if verified.unfolding.get() {
        if PROOF_UNFOLDING.with(Cell::get) {
            assert_verified_postconditions(&verified, &values, vctx, defs)?;
        }
        PENDING_UNFOLDS.with(|pending| {
            pending.borrow_mut().push(PendingUnfold {
                verified: Rc::clone(&verified),
                values,
                reached: super::property::current_harness_div_guard(),
            })
        });
        return Ok(Some(result));
    }
    let (domain, body) = unfold_definition(&verified, values, vctx, defs)?;
    // Preserve sequence branches for a surrounding fold. Keep the
    // uninterpreted result outside the proved function domain.
    if expand.is_some() && matches!(body, smt::SmtValue::SeqView { .. }) {
        return Ok(Some(smt::smt_ite(&domain, &body, &result)));
    }
    Ok(Some(result))
}

/// A checked recursive equation or summary is available on the domain used
/// by the function proof. In the structural pass also guard any representation
/// constraints (for example integer-encoded enum payloads) on symbolic inputs.
fn call_domain(
    entry: &defenv::DefEntry,
    values: &[smt::SmtValue],
    env: &HashMap<String, smt::SmtValue>,
    vctx: &super::context::VerifyContext,
    defs: &defenv::DefEnv,
) -> Result<smt::Bool, String> {
    let mut requirements = entry
        .requires
        .iter()
        .map(|req| encode::encode_pure_expr(req, env, vctx, defs)?.to_bool())
        .collect::<Result<Vec<_>, String>>()?;
    if STRUCTURAL_ROOTS.with(|state| state.borrow().is_some()) {
        for ((_, ty), value) in entry.params.iter().zip(values) {
            super::harness::append_value_enum_domains(vctx, ty, value, &mut requirements)?;
        }
    }
    Ok(smt::bool_and(&requirements.iter().collect::<Vec<_>>()))
}

/// A quantified membership rule mentions the child under a bound index.
/// When the user selects a particular child, expose its checked defining
/// equation at that index. This does not assert membership or definedness.
pub(super) fn unfold_selected_domain(
    ty: &crate::ir::types::IRType,
    value: &smt::SmtValue,
    vctx: &super::context::VerifyContext,
    defs: &defenv::DefEnv,
) -> Result<(), String> {
    let crate::ir::types::IRType::Enum { name, .. } = ty else {
        return Ok(());
    };
    let Some(verified) = defs
        .recursive_functions
        .borrow()
        .get(&format!("$domain_{name}"))
        .cloned()
    else {
        return Ok(());
    };
    if verified.unfolding.get() || verified.diagnostic.is_some() {
        return Ok(());
    }
    if value.to_dynamic().reduce_literal()?.is_constructor() {
        // encode_call inlines this case without introducing an abstract call.
        return Ok(());
    }
    unfold_definition(&verified, vec![value.clone()], vctx, defs).map(|_| ())
}

fn unfold_definition(
    verified: &Rc<VerifiedRecursiveFunction>,
    values: Vec<smt::SmtValue>,
    vctx: &super::context::VerifyContext,
    defs: &defenv::DefEnv,
) -> Result<(smt::Bool, smt::SmtValue), String> {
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
        .zip(values.iter().cloned())
        .map(|((name, _), value)| (name.clone(), value))
        .collect();
    let domain = call_domain(entry, &values, &call_env, vctx, defs)?;
    let domain = if verified.diagnostic.is_some() {
        smt::bool_and(&[&domain, &super::property::current_harness_div_guard()])
    } else {
        domain
    };
    let body = if verified.diagnostic.is_some() {
        let assumptions = [domain.clone()];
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
    // Reuse the already encoded domain and result in the normal call path.
    if !verified.encoding_postconditions.get() {
        verified.encoding_postconditions.set(true);
        let _post_guard = UnfoldGuard(&verified.encoding_postconditions);
        call_env.insert("result".to_owned(), result);
        for postcondition in &verified.function.ensures {
            let postcondition =
                encode::encode_pure_expr(postcondition, &call_env, vctx, defs)?.to_bool()?;
            fn_verify::push_lambda_axiom(smt::bool_implies(&domain, &postcondition));
        }
    }
    Ok((domain, body))
}

/// A proved contract remains valid even when body unfolding is suspended.
/// Do not recursively re-encode the same contract from inside its own clauses.
fn assert_verified_postconditions(
    verified: &Rc<VerifiedRecursiveFunction>,
    values: &[smt::SmtValue],
    vctx: &super::context::VerifyContext,
    defs: &defenv::DefEnv,
) -> Result<(), String> {
    if verified.encoding_postconditions.get() || verified.function.ensures.is_empty() {
        return Ok(());
    }
    verified.encoding_postconditions.set(true);
    let _guard = UnfoldGuard(&verified.encoding_postconditions);
    let entry = defs
        .get(&verified.function.name)
        .ok_or("missing recursive definition")?;
    let mut env: HashMap<_, _> = entry
        .params
        .iter()
        .zip(values)
        .map(|((name, _), value)| (name.clone(), value.clone()))
        .collect();
    let domain = call_domain(entry, values, &env, vctx, defs)?;
    let dynamics: Vec<_> = values.iter().map(smt::SmtValue::to_dynamic).collect();
    let refs: Vec<_> = dynamics.iter().collect();
    let result = smt::dynamic_to_typed_value(
        smt::func_decl_apply(&verified.declaration, &refs),
        &fn_verify::extract_return_type(&verified.function.ty),
    );
    env.insert("result".to_owned(), result);
    for postcondition in &verified.function.ensures {
        let postcondition = encode::encode_pure_expr(postcondition, &env, vctx, defs)?.to_bool()?;
        fn_verify::push_lambda_axiom(smt::bool_implies(&domain, &postcondition));
    }
    Ok(())
}

pub(super) fn function_dependencies(f: &IRFunction) -> HashSet<String> {
    let mut dependencies = HashSet::new();
    for expr in f.requires.iter().chain(&f.ensures) {
        dependencies.extend(defenv::free_vars(expr));
    }
    if let Some(dec) = &f.decreases {
        for expr in &dec.measures {
            dependencies.extend(defenv::free_vars(expr));
        }
    }
    // Contracts are stored outside the lambda binders of the IR body.
    let mut body = &f.body;
    while let IRExpr::Lam {
        param, body: inner, ..
    } = body
    {
        dependencies.remove(param);
        body = inner;
    }
    dependencies.remove("result");
    dependencies.extend(defenv::free_vars(&f.body));
    dependencies.remove(&f.name);
    dependencies
}

/// Selected functions need the same proved prerequisites as whole-file runs.
/// Keep unrelated functions out of targeted execution and obligation planning.
#[must_use]
pub fn required_function_names(ir: &IRProgram, config: &super::VerifyConfig) -> HashSet<String> {
    let mut required = reachable_function_names(ir, config);
    if config.no_fn_verify {
        // Generated projections are the operation body. Their safety and
        // termination obligations are mandatory even without user fn proofs.
        for f in &ir.functions {
            if !f.is_atomic_computation {
                required.remove(&f.name);
            }
        }
    }
    required
}

pub(super) fn reachable_function_names(
    ir: &IRProgram,
    config: &super::VerifyConfig,
) -> HashSet<String> {
    let functions: HashMap<_, _> = ir.functions.iter().map(|f| (f.name.as_str(), f)).collect();
    use super::VerifyTargetKind;
    let selected = super::obligation::selected_target_kind(ir, config);
    let mut pending: Vec<String> = match selected {
        Some(VerifyTargetKind::Fn) => ir
            .functions
            .iter()
            .filter(|f| super::should_run_target(config, VerifyTargetKind::Fn, &f.name))
            .map(|f| f.name.clone())
            .collect(),
        Some(VerifyTargetKind::Verify) => ir
            .verifies
            .iter()
            .filter(|v| super::should_run_target(config, VerifyTargetKind::Verify, &v.name))
            .flat_map(|v| super::preflight::verify_roots(ir, v))
            .collect(),
        Some(VerifyTargetKind::Lemma) => ir
            .lemmas
            .iter()
            .filter(|l| super::should_run_target(config, VerifyTargetKind::Lemma, &l.name))
            .flat_map(|l| &l.body)
            .chain(ir.axioms.iter().map(|a| &a.body))
            .flat_map(defenv::free_vars)
            .collect(),
        Some(VerifyTargetKind::Scene) => ir
            .scenes
            .iter()
            .filter(|s| super::should_run_target(config, VerifyTargetKind::Scene, &s.name))
            .flat_map(|s| super::preflight::scene_roots(ir, s))
            .collect(),
        Some(VerifyTargetKind::Theorem) => ir
            .theorems
            .iter()
            .filter(|t| super::should_run_target(config, VerifyTargetKind::Theorem, &t.name))
            .flat_map(|t| super::preflight::theorem_roots(ir, t))
            .collect(),
        Some(VerifyTargetKind::Prop) => ir
            .functions
            .iter()
            .filter(|f| super::should_run_target(config, VerifyTargetKind::Prop, &f.name))
            .flat_map(|f| {
                f.prop_target.iter().flat_map(|s| {
                    super::preflight::theorem_roots(ir, &super::synthetic_prop_theorem(f, s))
                })
            })
            .collect(),
        None => ir.functions.iter().map(|f| f.name.clone()).collect(),
    };
    // Only fn and verify selectors narrow the existing function preflight.
    // Elsewhere keep its roots, without making every computed constant an
    // independent root just because it now has a proof definition.
    if matches!(
        selected,
        Some(
            VerifyTargetKind::Lemma
                | VerifyTargetKind::Scene
                | VerifyTargetKind::Theorem
                | VerifyTargetKind::Prop
        )
    ) {
        let constants: HashSet<_> = ir.computed_constant_names().collect();
        pending.extend(
            ir.functions
                .iter()
                .filter(|f| !constants.contains(f.name.as_str()))
                .map(|f| f.name.clone()),
        );
    }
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

/// Compute proof groups from bodies and contracts. An edge in a contract
/// orders its prerequisites, but cannot provide an unchecked induction hypothesis.
pub(super) fn groups(ir: &IRProgram) -> Vec<Vec<String>> {
    let graph = ir
        .functions
        .iter()
        .map(|f| (f.name.clone(), function_dependencies(f)))
        .collect();
    abide_core::dependencies::dependency_groups(&graph)
}

pub(super) fn mutual_members(ir: &IRProgram) -> HashMap<String, (usize, IRFunction)> {
    let functions: HashMap<_, _> = ir.functions.iter().map(|f| (f.name.as_str(), f)).collect();
    let mut members = HashMap::new();
    for (index, group) in groups(ir).into_iter().enumerate() {
        if group.len() > 1 {
            for name in group {
                let function = functions[name.as_str()].clone();
                members.insert(name, (index, function));
            }
        }
    }
    members
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::verify::{context::VerifyContext, tests::lower_source_file};

    #[test]
    fn counterexample_admission_uses_the_ground_recursive_entry_predicate() {
        let ir = lower_source_file(
            "entry.ab",
            r"
enum L = Nil | Cons { n: int, t: L };
fn ok(xs: L): bool decreases xs {
  match xs { Nil => true Cons { n: n, t: t } => n >= 0 and ok(t) }
}
fn impossible(xs: L): bool
  requires ok(xs)
  requires match xs { Nil => false Cons { n: _, t: t } => match t { Nil => false Cons { n: n, t: _ } => n < 0 } }
  ensures result
{ false }",
        );
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let predicate = ir.functions.iter().find(|f| f.name == "ok").unwrap();
        assert!(fn_verify::verify_single_fn_contract(predicate, &vctx, &defs).is_ok());
        register(predicate, &defs).unwrap();
        let target = ir
            .functions
            .iter()
            .find(|f| f.name == "impossible")
            .unwrap();
        assert!(
            fn_verify::verify_single_fn_contract(target, &vctx, &defs).is_ok(),
            "a negative descendant cannot satisfy the recursive entry predicate"
        );
    }

    #[test]
    fn generated_fold_induction_is_checked_before_reuse() {
        for family in [
            super::super::SolverFamily::Z3,
            super::super::SolverFamily::Cvc5,
        ] {
            super::super::set_active_solver_family(family).unwrap();
            {
                for (update, valid) in [("xs[0]", true), ("v + xs[0]", false)] {
                    let source = format!("fn fold(v: int, xs: Seq<int>): int decreases #xs {{ if #xs == 0 {{ v }} else {{ fold({update}, Seq::tail(xs)) }} }}");
                    let ir = lower_source_file("fold.ab", &source);
                    let vctx = VerifyContext::from_ir(&ir);
                    let defs = defenv::DefEnv::from_ir(&ir);
                    let function = &ir.functions[0];
                    assert!(fn_verify::verify_single_fn_contract(function, &vctx, &defs).is_ok());
                    register(function, &defs).expect("valid recursive test registration");
                    assert_eq!(
                        infer_fold_idempotence(function, &vctx, &defs).is_some(),
                        valid,
                        "{family:?}: {update}"
                    );
                }
            }
            super::super::set_active_solver_family(super::super::SolverFamily::Z3).unwrap();
        }
    }

    #[test]
    fn recursive_dependency_order_is_independent_of_loader_order() {
        let mut ir = lower_source_file("order.ab", "fn zebra(): int ensures result == 0 { 0 }\nfn alpha(): int ensures result == 1 { 1 }\nfn caller(): int ensures result == 1 { alpha() }");
        let first = groups(&ir);
        ir.functions.reverse();
        let second = groups(&ir);
        assert_eq!(first, second);
    }

    #[test]
    fn symbolic_unfolding_proves_calls_without_restricting_inputs() {
        let ir = lower_source_file("composition.ab", "fn countup(n: int): int requires n >= 0 ensures result >= 0 decreases n { if n == 0 { 0 } else { countup(n - 1) + 1 } }\nfn caller(x: int): int { x + countup(2) }");
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        register(
            ir.functions.iter().find(|f| f.name == "countup").unwrap(),
            &defs,
        )
        .expect("valid recursive test registration");
        clear_pending_unfolds();
        fn_verify::clear_lambda_axioms();
        let x = smt::int_var("arbitrary_input");
        let env = HashMap::from([("x".to_owned(), x.clone())]);
        let result =
            encode::encode_pure_expr(&defs.get("caller").unwrap().body, &env, &vctx, &defs)
                .unwrap();
        let solver = smt::AbideSolver::new();
        solver.set_timeout(1000);
        fn_verify::assert_lambda_axioms_on(&solver);
        solver.assert(smt::bool_not(&smt::int_eq(
            result.as_int().unwrap(),
            &smt::int_add(&[x.as_int().unwrap(), &smt::int_lit(2)]),
        )));
        assert_eq!(solver.check(), smt::SatResult::Sat);
        let mut budget = 16;
        while unfold_pending_symbolic_calls(&vctx, &defs, &mut budget).unwrap() {
            fn_verify::assert_lambda_axioms_on(&solver);
        }
        assert_eq!(solver.check(), smt::SatResult::Unsat);
        clear_pending_unfolds();
        fn_verify::clear_lambda_axioms();
    }

    #[test]
    fn nested_verified_recursive_calls_keep_proved_contracts_and_domains() {
        let _mode = proof_unfolding_scope();
        let ir = lower_source_file("nested.ab", "fn f(n: int): int requires n >= 0 ensures result >= 0 decreases n { if n == 0 { 0 } else { f(n - 1) } }\nfn caller(n: int): int { f(n) }");
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        register(ir.functions.iter().find(|f| f.name == "f").unwrap(), &defs)
            .expect("valid recursive test registration");
        let verified = defs.recursive_functions.borrow()["f"].clone();
        for in_domain in [true, false] {
            fn_verify::clear_lambda_axioms();
            clear_pending_unfolds();
            let n = smt::int_var("n");
            verified.unfolding.set(true);
            let result = encode::encode_pure_expr(
                &defs.get("caller").unwrap().body,
                &HashMap::from([("n".to_owned(), n.clone())]),
                &vctx,
                &defs,
            )
            .unwrap();
            verified.unfolding.set(false);
            let solver = smt::AbideSolver::new();
            solver.set_timeout(1000);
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
        clear_pending_unfolds();
        fn_verify::clear_lambda_axioms();
    }

    #[test]
    fn registered_recursive_call_exposes_domain_guarded_postcondition() {
        let ir = lower_source_file("post.ab", "fn f(n: int): int requires n >= 0 ensures result >= 0 decreases n { if n == 0 { 0 } else { f(n - 1) } }\nfn caller(n: int): int { f(n) }");
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let f = ir.functions.iter().find(|f| f.name == "f").unwrap();
        register(f, &defs).expect("valid recursive test registration");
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

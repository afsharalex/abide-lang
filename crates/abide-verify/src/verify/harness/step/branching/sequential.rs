//! Operational composition for mixed selected updates. Intermediate states are
//! private SMT variables, not extra trace steps or a change to bounded scopes.
use super::*;
use crate::ir::types::{IRActionMatchArm, IRActionMatchScrutinee, IRAtomicUpdateReceiver};
use std::cell::RefCell;

type Bindings = HashMap<String, (String, usize)>;

fn receiver(action: &IRAction) -> Option<&str> {
    match action.atomic_update_receiver() {
        Some(IRAtomicUpdateReceiver::Entity(name)) => Some(name),
        _ => None,
    }
}

fn flat_update(action: &IRAction) -> bool {
    matches!(
        action.atomic_update_receiver(),
        Some(IRAtomicUpdateReceiver::System)
    )
}

/// Include callers: a callee's fully framed relation must be composed with its
/// caller's updates, not conjoined against the same pair of global states.
pub(in crate::verify::harness) fn required(
    body: &[IRAction],
    systems: &[IRSystem],
    entities: &[IREntity],
) -> bool {
    // Only a selection block has a compact encoder for chained calls on its bound receiver.
    // Rich computation needs the full slot environment; allocating a complete
    // private pool for every primitive apply can overwhelm otherwise small BMCs.
    // Prefix obligations always use the independent staged path, on either route.
    fn compact(expr: &IRExpr) -> bool {
        match expr {
            IRExpr::Lit { .. } | IRExpr::Var { .. } | IRExpr::Ctor { .. } => true,
            IRExpr::Field { expr, .. } => matches!(expr.as_ref(), IRExpr::Var { .. }),
            IRExpr::BinOp { left, right, .. } => compact(left) && compact(right),
            IRExpr::UnOp { operand, .. } => compact(operand),
            IRExpr::MapUpdate {
                map, key, value, ..
            } => compact(map) && compact(key) && compact(value),
            IRExpr::Index { map, key, .. } => compact(map) && compact(key),
            _ => false,
        }
    }
    fn scan(
        body: &[IRAction],
        compact_receiver: Option<(&str, &str)>,
        systems: &[IRSystem],
        entities: &[IREntity],
        seen: &mut HashSet<(String, String)>,
    ) -> bool {
        if body
            .iter()
            .filter(|op| matches!(op, IRAction::Apply { .. }))
            .count()
            > 1
            && body.iter().any(|op| match op {
                IRAction::Apply {
                    target,
                    transition,
                    args,
                    ..
                } => {
                    let Some((name, entity)) = compact_receiver else {
                        return true;
                    };
                    target != name
                        || args.iter().any(|arg| !compact(arg))
                        || entities
                            .iter()
                            .filter(|e| e.name == entity)
                            .flat_map(|e| &e.transitions)
                            .filter(|action| action.name == *transition)
                            .any(|action| {
                                // The compact chain has no per-call completion
                                // obligations. Use the staged receiver snapshots.
                                action.postcondition.is_some()
                                    || !compact(&action.guard)
                                    || action.updates.iter().any(|update| !compact(&update.value))
                            })
                }
                _ => false,
            })
        {
            return true;
        }
        // abide-audit: allow-silent-fallback -- routing projects assignment receivers; every action is encoded by the selected engine
        for name in body.iter().filter_map(receiver) {
            if body.iter().any(|op| match op {
                IRAction::ExprStmt { .. } => receiver(op).is_some_and(|other| other != name),
                _ => true,
            }) {
                return true;
            }
        }
        body.iter().any(|op| match op {
            IRAction::UpdateGroup { .. } => true,
            IRAction::ExprStmt {
                expr: IRExpr::VarDecl { .. } | IRExpr::Let { .. },
            } => true,
            IRAction::ExprStmt {
                expr: IRExpr::BinOp { op, .. },
            } if op == "OpAssign" => true,
            // Root framing reads top-level writes only; nested-block system
            // writes need the staged relation (abide-qhln).
            IRAction::Choose {
                var, entity, ops, ..
            }
            | IRAction::ForAll { var, entity, ops } => {
                // A bound slot can be read by an inner operation without being
                // written. Keep both bindings in scope and frame the actual
                // receiver, including when both selections name the same type.
                let writes_selected = ops.iter().any(|op| {
                    matches!(op, IRAction::Apply { target, .. } if target == var)
                        || receiver(op) == Some(var.as_str())
                });
                // Preserve result-bearing call routing. Mixed updates below
                // still require staging; a bare nested call/outcome match
                // retains its existing capability check.
                (!ops.is_empty() && !writes_selected && !contains_macro_actions(ops))
                    || ops.iter().any(|op| match op {
                        IRAction::Choose { .. } | IRAction::ForAll { .. } => true,
                        IRAction::Apply { target, .. } => target != var,
                        _ => false,
                    })
                    || writes_system_fields(ops)
                    || scan(ops, Some((var, entity)), systems, entities, seen)
            }
            IRAction::CrossCall {
                system, command, ..
            }
            | IRAction::LetCrossCall {
                system, command, ..
            } => call(system, command, systems, entities, seen),
            IRAction::Match { scrutinee, arms } => {
                let called = match scrutinee {
                    IRActionMatchScrutinee::CrossCall {
                        system, command, ..
                    } => call(system, command, systems, entities, seen),
                    IRActionMatchScrutinee::Var { .. } => false,
                };
                called
                    || arms.iter().any(|arm| {
                        writes_system_fields(&arm.body)
                            || scan(&arm.body, None, systems, entities, seen)
                    })
            }
            _ => false,
        })
    }
    /// A callee's system-field write is an effect of the calling root. The
    /// compact encoder frames system fields from the root body alone, so such
    /// a call needs the staged relation (abide-qhln).
    fn writes_system_fields(body: &[IRAction]) -> bool {
        body.iter().any(|op| match op {
            IRAction::Choose { ops, .. }
            | IRAction::ForAll { ops, .. }
            | IRAction::UpdateGroup { ops } => writes_system_fields(ops),
            IRAction::Match { arms, .. } => arms.iter().any(|a| writes_system_fields(&a.body)),
            _ => flat_update(op),
        })
    }
    fn call(
        system: &str,
        command: &str,
        systems: &[IRSystem],
        entities: &[IREntity],
        seen: &mut HashSet<(String, String)>,
    ) -> bool {
        seen.insert((system.to_owned(), command.to_owned()))
            && systems
                .iter()
                .filter(|s| s.name == system)
                .flat_map(|s| &s.actions)
                .filter(|a| a.name == command)
                .any(|a| {
                    // The compact caller also frames entity slots written
                    // directly through a callee's parameter (abide-2uf7).
                    a.body.iter().any(|op| receiver(op).is_some())
                        || writes_system_fields(&a.body)
                        || scan(&a.body, None, systems, entities, seen)
                })
    }
    scan(body, None, systems, entities, &mut HashSet::new())
}

#[derive(Clone)]
struct State {
    pool: SlotPool,
    branch: MacroBranch,
}

fn each_values(pool: &mut SlotPool, mut f: impl FnMut(&mut Vec<SmtValue>)) {
    for values in pool
        .field_vars
        .values_mut()
        .chain(pool.active_vars.values_mut())
        .chain(pool.system_field_vars.values_mut())
    {
        f(values);
    }
}

fn freshen(values: &mut [SmtValue], step: usize, symbols: Option<&RefCell<Vec<smt::Dynamic>>>) {
    let symbol = smt::dynamic_fresh(
        "operation_state",
        &smt::dynamic_sort(&values[step].to_dynamic()),
    );
    if let Some(symbols) = symbols {
        symbols.borrow_mut().push(symbol.clone());
    }
    values[step + 1] = walkers::dynamic_to_smt_value(symbol);
}

fn fresh_post(
    pool: &SlotPool,
    step: usize,
    symbols: Option<&RefCell<Vec<smt::Dynamic>>>,
) -> SlotPool {
    let mut next = pool.clone();
    each_values(&mut next, |values| freshen(values, step, symbols));
    next
}

// An entity action can only change its receiver. Reuse the existing SMT
// terms for all other slots and system fields, exactly as their frame
// equalities require. Leave the receiver's full transition to the encoder.
fn receiver_post(
    pool: &SlotPool,
    (entity, slot): &(String, usize),
    step: usize,
    symbols: Option<&RefCell<Vec<smt::Dynamic>>>,
) -> SlotPool {
    // Named compound intermediates give the native array/datatype engine a
    // shared term across prefix obligations. Scalar-only pools need no alias.
    if crate::verify::active_solver_family() == crate::verify::SolverFamily::Cvc5
        && pool
            .field_vars
            .values()
            .chain(pool.system_field_vars.values())
            .any(|values| {
                !matches!(
                    &values[step],
                    SmtValue::Int(_) | SmtValue::Real(_) | SmtValue::Bool(_) | SmtValue::Float(_)
                )
            })
    {
        return fresh_post(pool, step, symbols);
    }
    let mut next = pool.clone();
    each_values(&mut next, |values| values[step + 1] = values[step].clone());
    for ((owner, index, _), values) in &mut next.field_vars {
        if owner == entity && index == slot {
            freshen(values, step, symbols);
        }
    }
    if let Some(values) = next.active_vars.get_mut(&(entity.clone(), *slot)) {
        freshen(values, step, symbols);
    }
    next
}

fn advance(pool: &mut SlotPool, step: usize) {
    each_values(pool, |values| values[step] = values[step + 1].clone());
}

fn connect(
    from: &SlotPool,
    to: &SlotPool,
    from_step: usize,
    to_step: usize,
) -> Result<Bool, String> {
    let mut parts = Vec::new();
    for (key, values) in &from.field_vars {
        parts.push(smt::smt_eq(
            &values[from_step],
            &to.field_vars[key][to_step],
        )?);
    }
    for (key, values) in &from.active_vars {
        parts.push(smt::smt_eq(
            &values[from_step],
            &to.active_vars[key][to_step],
        )?);
    }
    for (key, values) in &from.system_field_vars {
        parts.push(smt::smt_eq(
            &values[from_step],
            &to.system_field_vars[key][to_step],
        )?);
    }
    Ok(and_all(parts))
}

struct Execution<'a> {
    ctx: StepEncodingCtx<'a>,
    symbols: Option<&'a RefCell<Vec<smt::Dynamic>>>,
    scope: StepScopeMetadata,
    params: HashMap<String, SmtValue>,
}

pub(super) fn encode(
    ctx: &StepEncodingCtx<'_>,
    event: &IRSystemAction,
    params: HashMap<String, SmtValue>,
) -> Result<Vec<MacroBranch>, String> {
    event.body_kind.require_atomic_body()?;
    encode_with_symbols(ctx, event, params, None)
}

/// Collect obligations on private execution prefixes without requiring the
/// complete operation to be enabled. Neither its final relation nor its
/// successor is asserted. Earlier guards/effects remain in each path condition.
pub(in crate::verify::harness) fn prefix_obligations(
    ctx: &StepEncodingCtx<'_>,
    event: &IRSystemAction,
    params: HashMap<String, SmtValue>,
) -> Result<Vec<crate::verify::call_domains::Obligation>, String> {
    let saved_calls = crate::verify::call_domains::take();
    let saved_divisors = crate::verify::property::take_prop_div_obligations();
    let symbols = RefCell::new(Vec::new());
    let mut pool = ctx.pool.clone();
    each_values(&mut pool, |values| {
        *values = vec![values[ctx.step].clone(), values[ctx.step].clone()];
    });
    pool.bound = 1;
    let pool = fresh_post(&pool, 0, Some(&symbols));
    let query = StepEncodingCtx {
        pool: &pool,
        step: 0,
        ..*ctx
    };
    let encoded = encode_with_symbols(&query, event, params, Some(&symbols));
    let mut calls = crate::verify::call_domains::take();
    let divisors = crate::verify::property::take_prop_div_obligations();
    crate::verify::call_domains::restore(saved_calls);
    for (guard, divisor) in saved_divisors {
        crate::verify::property::record_prop_div_obligation(guard, divisor);
    }
    encoded?;
    for (guard, divisor) in divisors {
        let zero = crate::verify::property::divisor_zero_condition(&divisor)
            .ok_or("unsupported atomic prefix divisor sort")?;
        calls.push((
            smt::bool_implies(&guard, &smt::bool_not(&zero)),
            crate::verify::call_domains::Source::Named(
                crate::verify::call_domains::DIVISION_DOMAIN.to_owned(),
            ),
        ));
    }
    Ok(calls)
}

fn encode_with_symbols(
    ctx: &StepEncodingCtx<'_>,
    event: &IRSystemAction,
    params: HashMap<String, SmtValue>,
    symbols: Option<&RefCell<Vec<smt::Dynamic>>>,
) -> Result<Vec<MacroBranch>, String> {
    let states = execute_event(ctx, event, params, symbols, true)?;
    let mut branches: Vec<_> = states.into_iter().map(|s| s.branch).collect();
    if ctx.depth == 0 && symbols.is_none() {
        complete_macro_extern_calls(ctx.all_systems, ctx.step, &mut branches)?;
    }
    Ok(branches)
}

// A nested call can pass its actual successor terms directly to its caller.
// Only public transition endpoints and two-state contracts need a separate
// successor pool tied to these terms by frame equalities.
fn execute_event(
    ctx: &StepEncodingCtx<'_>,
    event: &IRSystemAction,
    params: HashMap<String, SmtValue>,
    symbols: Option<&RefCell<Vec<smt::Dynamic>>>,
    connect_output: bool,
) -> Result<Vec<State>, String> {
    event.body_kind.require_atomic_body()?;
    validate_legacy_step_context(ctx)?;
    if let Some(reason) =
        crate::verify::find_unsupported_in_actions_inner(&event.body, Some(&ctx.vctx.defs))
    {
        return Err(format!("unsupported atomic body: {reason}"));
    }
    let execution = Execution {
        ctx: *ctx,
        symbols,
        scope: step_scope_metadata(ctx.all_systems, event),
        params,
    };
    record_event_call_obligations(ctx, event, &execution.params, &execution.scope)?;
    let initial = State {
        pool: ctx.pool.clone(),
        branch: MacroBranch {
            formula: event_fire_precondition_formula(
                ctx.pool,
                ctx.vctx,
                event,
                ctx.step,
                &execution.params,
                &execution.scope,
            )?,
            touched: HashSet::new(),
            locals: HashMap::new(),
            return_value: None,
            extern_calls: Vec::new(),
        },
    };
    let mut result = Vec::new();
    for mut state in execution.body(&event.body, vec![initial], &Bindings::new())? {
        // Calls and matches use this slot transiently. Only this declaration
        // can supply its return; a final bare call does not forward a value.
        state.branch.return_value = None;
        if let Some(ret) = &event.return_expr {
            let value_ctx = execution.slot_ctx(&state.pool, &state.branch, &Bindings::new());
            crate::verify::property::push_harness_div_guard(state.branch.formula.clone());
            let value = try_encode_macro_value_expr(&value_ctx, ret, ctx.step);
            crate::verify::property::pop_harness_div_guard();
            let (value, constraints) = value?;
            state.branch.formula = and_all([vec![state.branch.formula], constraints].concat());
            state.branch.return_value = Some(value);
        }
        if connect_output {
            state.branch.formula = and_all(vec![
                state.branch.formula,
                connect(&state.pool, ctx.pool, ctx.step, ctx.step + 1)?,
            ]);
        }
        // Two-state postcondition of this invocation: admission is `ctx.step`
        // of its (possibly private) pool, completion is `ctx.step + 1`.
        if let Some(postcondition) = &event.postcondition {
            let mut post_params = execution.params.clone();
            if let Some(value) = &state.branch.return_value {
                post_params.insert("result".to_owned(), value.clone());
            }
            let completion = state.branch.formula.clone();
            let holds = crate::verify::call_domains::with_guard(completion.clone(), || {
                encode_event_predicate(
                    ctx.pool,
                    ctx.vctx,
                    postcondition,
                    ctx.step,
                    &post_params,
                    &execution.scope,
                )
            })?;
            crate::verify::call_domains::record_postcondition(
                &completion,
                &holds,
                &format!("{}::{}", execution.scope.owning_system_name, event.name),
            );
        }
        // Every slot, active flag and system field has an exact frame at every
        // operation. Outer legacy framing must not override these effects.
        state.branch.touched = ctx.pool.active_vars.keys().cloned().collect();
        result.push(state);
    }
    Ok(result)
}

/// Enabledness is existence of a complete legal operation, independent of the
/// trace's actual successor. Quantify every private state, including branches
/// and callees, and retain only the requested pre-state and supplied parameters.
pub(super) fn enabled(
    ctx: &StepEncodingCtx<'_>,
    event: &IRSystemAction,
    params: HashMap<String, SmtValue>,
) -> Result<Bool, String> {
    let symbols = RefCell::new(Vec::new());
    let mut pool = ctx.pool.clone();
    each_values(&mut pool, |values| {
        *values = vec![values[ctx.step].clone(), values[ctx.step].clone()]
    });
    pool.bound = 1;
    let pool = fresh_post(&pool, 0, Some(&symbols));
    let query = StepEncodingCtx {
        pool: &pool,
        step: 0,
        depth: ctx.depth,
        ..*ctx
    };
    // Arithmetic in an enabledness query is hypothetical. Keep its definedness
    // conditions inside the existential relation rather than leaking private
    // state variables into the executed-trace obligation collector.
    let saved_calls = crate::verify::call_domains::take();
    let saved = crate::verify::property::take_prop_div_obligations();
    let encoded = encode_with_symbols(&query, event, params, Some(&symbols));
    let calls = crate::verify::call_domains::take();
    crate::verify::call_domains::restore(saved_calls);
    let obligations = crate::verify::property::take_prop_div_obligations();
    for (guard, divisor) in saved {
        crate::verify::property::record_prop_div_obligation(guard, divisor);
    }
    let formulas = encoded?
        .into_iter()
        .map(|branch| branch.formula)
        .collect::<Vec<_>>();
    let mut parts = vec![smt::bool_or(&formulas.iter().collect::<Vec<_>>())];
    parts.extend(calls.into_iter().map(|(condition, _)| condition));
    for (guard, divisor) in obligations {
        let zero = crate::verify::property::divisor_zero_condition(&divisor)
            .ok_or("unsupported enabledness divisor sort")?;
        parts.push(smt::bool_implies(&guard, &smt::bool_not(&zero)));
    }
    let symbols = symbols.borrow();
    Ok(smt::exists(
        &symbols.iter().collect::<Vec<_>>(),
        &and_all(parts),
    ))
}

impl Execution<'_> {
    fn slot_ctx<'a>(
        &'a self,
        pool: &'a SlotPool,
        branch: &MacroBranch,
        bindings: &Bindings,
    ) -> SlotEncodeCtx<'a> {
        let mut params = merged_branch_params(&self.params, &branch.locals);
        for (name, (entity, slot)) in bindings {
            // Binding identity is stable; qualified fields are current values.
            params.retain(|key, _| !key.starts_with(&format!("{name}.")));
            params.insert(
                name.clone(),
                smt::int_val(i64::try_from(*slot).expect("bounded slot")),
            );
            for ((ent, index, field), values) in &pool.field_vars {
                if ent == entity && index == slot {
                    params.insert(format!("{name}.{field}"), values[self.ctx.step].clone());
                }
            }
        }
        SlotEncodeCtx {
            pool,
            vctx: self.ctx.vctx,
            entity: "",
            slot: 0,
            params,
            bindings: bindings.clone(),
            system_name: &self.scope.owning_system_name,
            entity_param_types: &self.scope.entity_param_types,
            store_param_types: &self.scope.store_param_types,
        }
    }

    fn body(
        &self,
        mut ops: &[IRAction],
        mut states: Vec<State>,
        bindings: &Bindings,
    ) -> Result<Vec<State>, String> {
        while !ops.is_empty() {
            let count = match receiver(&ops[0]) {
                Some(name)
                    if bindings.contains_key(name)
                        || self.scope.entity_param_types.contains_key(name) =>
                {
                    ops.iter()
                        .take_while(|op| receiver(op) == Some(name))
                        .count()
                }
                _ if flat_update(&ops[0]) => ops.iter().take_while(|op| flat_update(op)).count(),
                _ => 1,
            };
            let mut next = Vec::new();
            for state in states {
                crate::verify::property::push_harness_div_guard(state.branch.formula.clone());
                let encoded = self.operation(&ops[..count], state, bindings);
                crate::verify::property::pop_harness_div_guard();
                next.extend(encoded?);
            }
            states = next;
            ops = &ops[count..];
        }
        Ok(states)
    }

    fn local_refinement(
        &self,
        state: &State,
        bindings: &Bindings,
        name: &str,
        mut ty: &crate::ir::types::IRType,
        value: &SmtValue,
    ) -> Result<(), String> {
        let mut ctx = self.slot_ctx(&state.pool, &state.branch, bindings);
        ctx.params.insert("$".into(), value.clone());
        ctx.params.insert(name.into(), value.clone());
        while let crate::ir::types::IRType::Refinement { base, predicate } = ty {
            let condition = try_encode_slot_expr(&ctx, predicate, self.ctx.step)?.to_bool()?;
            crate::verify::call_domains::record(condition, "local refinement".into());
            ty = base;
        }
        Ok(())
    }

    fn operation(
        &self,
        ops: &[IRAction],
        state: State,
        bindings: &Bindings,
    ) -> Result<Vec<State>, String> {
        match &ops[0] {
            IRAction::UpdateGroup { ops } => {
                if !IRAction::valid_update_group(ops) {
                    return Err("invalid atomic update group".into());
                }
                self.leaf(ops, state, bindings)
            }
            IRAction::ExprStmt {
                expr:
                    IRExpr::Let {
                        bindings: values,
                        body,
                        ..
                    },
            } => {
                if !matches!(body.as_ref(), IRExpr::Tuple { elements, .. } if elements.is_empty()) {
                    return Err("operational let must not discard an expression body".into());
                }
                let mut state = state;
                for binding in values {
                    let slot_ctx = self.slot_ctx(&state.pool, &state.branch, bindings);
                    let value = try_encode_slot_expr(&slot_ctx, &binding.expr, self.ctx.step)?;
                    self.local_refinement(&state, bindings, &binding.name, &binding.ty, &value)?;
                    state.branch.locals.insert(binding.name.clone(), value);
                }
                Ok(vec![state])
            }
            IRAction::ExprStmt {
                expr: IRExpr::VarDecl { name, ty, init, .. },
            } => {
                let slot_ctx = self.slot_ctx(&state.pool, &state.branch, bindings);
                let value = try_encode_slot_expr(&slot_ctx, init, self.ctx.step)?;
                self.local_refinement(&state, bindings, name, ty, &value)?;
                let mut state = state;
                state.branch.locals.insert(name.clone(), value);
                Ok(vec![state])
            }
            IRAction::ExprStmt {
                expr: IRExpr::BinOp {
                    op, left, right, ..
                },
            } if op == "OpAssign" => {
                let IRExpr::Var { name, ty, .. } = left.as_ref() else {
                    return Err("atomic local assignment needs a local variable".into());
                };
                if !state.branch.locals.contains_key(name) {
                    return Err("unprimed assignment is not an atomic local".into());
                }
                let slot_ctx = self.slot_ctx(&state.pool, &state.branch, bindings);
                let value = try_encode_slot_expr(&slot_ctx, right, self.ctx.step)?;
                self.local_refinement(&state, bindings, name, ty, &value)?;
                let mut state = state;
                state.branch.locals.insert(name.clone(), value);
                Ok(vec![state])
            }
            IRAction::Choose {
                var,
                entity,
                filter,
                ops,
            } => {
                let mut result = Vec::new();
                for slot in 0..state.pool.slots_for(entity) {
                    let mut nested = bindings.clone();
                    nested.insert(var.clone(), (entity.clone(), slot));
                    let slot_ctx = self.slot_ctx(&state.pool, &state.branch, &nested);
                    let active = state
                        .pool
                        .active_at(entity, slot, self.ctx.step)
                        .ok_or("missing chosen active flag")?
                        .to_bool()?;
                    crate::verify::property::push_harness_div_guard(active.clone());
                    let filter = try_encode_slot_expr(&slot_ctx, filter, self.ctx.step);
                    crate::verify::property::pop_harness_div_guard();
                    let mut chosen = state.clone();
                    chosen.branch.formula =
                        and_all(vec![chosen.branch.formula, active, filter?.to_bool()?]);
                    result.extend(self.body(ops, vec![chosen], &nested)?);
                }
                Ok(result)
            }
            IRAction::ForAll { var, entity, ops } => {
                self.iterate(var, entity, ops, state, bindings)
            }
            IRAction::CrossCall {
                system,
                command,
                args,
            } => self.call(system, command, args, state, bindings),
            IRAction::LetCrossCall {
                name,
                system,
                command,
                args,
            } => {
                let mut result = self.call(system, command, args, state, bindings)?;
                for state in &mut result {
                    let value = state.branch.return_value.take().ok_or_else(|| {
                        format!(
                            "mixed call binding requires `{system}::{command}` to return a value"
                        )
                    })?;
                    state.branch.locals.insert(name.clone(), value);
                }
                Ok(result)
            }
            IRAction::Match { scrutinee, arms } => {
                self.match_arms(scrutinee, arms, state, bindings)
            }
            _ => self.leaf(ops, state, bindings),
        }
    }

    fn iterate(
        &self,
        var: &str,
        entity: &str,
        ops: &[IRAction],
        state: State,
        bindings: &Bindings,
    ) -> Result<Vec<State>, String> {
        // Membership is captured on entry, as in explicit execution. Newly
        // allocated members during this iteration are not visited retroactively.
        let active = (0..state.pool.slots_for(entity))
            .map(|slot| {
                state
                    .pool
                    .active_at(entity, slot, self.ctx.step)
                    .ok_or("missing iteration active flag")?
                    .to_bool()
            })
            .collect::<Result<Vec<_>, _>>()?;
        let mut states = vec![state];
        for (slot, active) in active.into_iter().enumerate() {
            let mut nested = bindings.clone();
            nested.insert(var.to_owned(), (entity.to_owned(), slot));
            let mut next = Vec::new();
            for state in states {
                let mut idle = state.clone();
                idle.branch.formula = and_all(vec![idle.branch.formula, smt::bool_not(&active)]);
                let mut taken = state.clone();
                taken.branch.formula = and_all(vec![taken.branch.formula, active.clone()]);
                let mut alternatives = vec![idle];
                alternatives.extend(self.body(ops, vec![taken], &nested)?);
                // Join pure state effects after each iteration, avoiding an
                // exponential expansion of active/inactive membership cases.
                if alternatives
                    .iter()
                    .all(|s| s.branch.locals.is_empty() && s.branch.extern_calls.is_empty())
                {
                    let mut joined = state;
                    joined.pool = fresh_post(&joined.pool, self.ctx.step, self.symbols);
                    advance(&mut joined.pool, self.ctx.step);
                    let formulas = alternatives
                        .into_iter()
                        .map(|s| {
                            Ok(and_all(vec![
                                s.branch.formula,
                                connect(&s.pool, &joined.pool, self.ctx.step, self.ctx.step)?,
                            ]))
                        })
                        .collect::<Result<Vec<_>, String>>()?;
                    joined.branch.formula = smt::bool_or(&formulas.iter().collect::<Vec<_>>());
                    next.push(joined);
                } else {
                    next.extend(alternatives);
                }
            }
            states = next;
        }
        Ok(states)
    }

    fn call(
        &self,
        system: &str,
        command: &str,
        args: &[IRExpr],
        state: State,
        bindings: &Bindings,
    ) -> Result<Vec<State>, String> {
        let target = self
            .ctx
            .all_systems
            .iter()
            .find(|s| s.name == system)
            .ok_or_else(|| format!("unknown mixed call system {system}"))?;
        let arg_ctx = self.slot_ctx(&state.pool, &state.branch, bindings);
        let mut result = Vec::new();
        let mut found = false;
        for event in target
            .actions
            .iter()
            .filter(|e| e.name == command && e.params.len() == args.len())
        {
            found = true;
            let values = args
                .iter()
                .map(|arg| try_encode_slot_expr(&arg_ctx, arg, self.ctx.step))
                .collect::<Result<Vec<_>, _>>()?;
            let params = event
                .params
                .iter()
                .zip(&values)
                .map(|(p, v)| (p.name.clone(), v.clone()))
                .collect();
            let endpoint = event
                .postcondition
                .as_ref()
                .map(|_| fresh_post(&state.pool, self.ctx.step, self.symbols));
            let ctx = StepEncodingCtx {
                pool: endpoint.as_ref().unwrap_or(&state.pool),
                depth: self.ctx.depth + 1,
                ..self.ctx
            };
            for call in execute_event(&ctx, event, params, self.symbols, endpoint.is_some())? {
                let mut next = state.clone();
                next.pool = call.pool;
                next.branch.formula = and_all(vec![next.branch.formula, call.branch.formula]);
                next.branch.return_value = call.branch.return_value;
                next.branch.extern_calls.extend(call.branch.extern_calls);
                if is_extern_boundary_system(target) {
                    next.branch.extern_calls.push(extern_call_from_params(
                        system,
                        command,
                        &event.params,
                        values.clone(),
                    ));
                }
                result.push(next);
            }
        }
        if !found {
            return Err(format!("unknown mixed command {system}::{command}"));
        }
        Ok(result)
    }

    fn match_arms(
        &self,
        scrutinee: &IRActionMatchScrutinee,
        arms: &[IRActionMatchArm],
        state: State,
        bindings: &Bindings,
    ) -> Result<Vec<State>, String> {
        let states = match scrutinee {
            IRActionMatchScrutinee::CrossCall {
                system,
                command,
                args,
            } => self.call(system, command, args, state, bindings)?,
            IRActionMatchScrutinee::Var { name } => {
                let mut state = state;
                state.branch.return_value = Some(
                    state
                        .branch
                        .locals
                        .get(name)
                        .ok_or_else(|| format!("unknown mixed match local {name}"))?
                        .clone(),
                );
                vec![state]
            }
        };
        let mut result = Vec::new();
        for state in states {
            let value = state
                .branch
                .return_value
                .as_ref()
                .ok_or("mixed match requires returned value")?;
            for arm in arms {
                let mut next = state.clone();
                encode::bind_pattern_vars(
                    &arm.pattern,
                    value,
                    &mut next.branch.locals,
                    self.ctx.vctx,
                )?;
                let mut condition = encode::encode_pattern_cond(
                    value,
                    &arm.pattern,
                    &HashMap::new(),
                    self.ctx.vctx,
                )?;
                if let Some(guard) = &arm.guard {
                    crate::verify::property::push_harness_div_guard(condition.clone());
                    let checked = try_encode_slot_expr(
                        &self.slot_ctx(&next.pool, &next.branch, bindings),
                        guard,
                        self.ctx.step,
                    );
                    crate::verify::property::pop_harness_div_guard();
                    condition = and_all(vec![condition, checked?.to_bool()?]);
                }
                next.branch.formula = and_all(vec![next.branch.formula, condition]);
                let mut outcomes = self.body(&arm.body, vec![next], bindings)?;
                for outcome in &mut outcomes {
                    encode::restore_pattern_bindings(
                        &state.branch.locals,
                        &arm.pattern,
                        &mut outcome.branch.locals,
                    );
                }
                result.extend(outcomes);
            }
        }
        Ok(result)
    }

    fn leaf(
        &self,
        ops: &[IRAction],
        state: State,
        bindings: &Bindings,
    ) -> Result<Vec<State>, String> {
        if let Some(name) = receiver(&ops[0]).filter(|name| !bindings.contains_key(*name)) {
            if let Some(entity) = self.scope.entity_param_types.get(name) {
                let params = merged_branch_params(&self.params, &state.branch.locals);
                let identity = params.get(name).ok_or("missing typed receiver argument")?;
                let mut result = Vec::new();
                for slot in 0..state.pool.slots_for(entity) {
                    let mut selected = state.clone();
                    selected.branch.formula = and_all(vec![
                        selected.branch.formula,
                        smt::smt_eq(
                            identity,
                            &smt::int_val(i64::try_from(slot).expect("bounded slot")),
                        )?,
                    ]);
                    let mut nested = bindings.clone();
                    nested.insert(name.to_owned(), (entity.clone(), slot));
                    result.extend(self.leaf(ops, selected, &nested)?);
                }
                return Ok(result);
            }
        }
        let selected = match &ops[0] {
            IRAction::Apply { target, .. } => bindings.get(target),
            op => receiver(op).and_then(|name| bindings.get(name)),
        };
        let pool = if let Some(slot) = selected {
            receiver_post(&state.pool, slot, self.ctx.step, self.symbols)
        } else {
            fresh_post(&state.pool, self.ctx.step, self.symbols)
        };
        let slot_ctx = self.slot_ctx(&pool, &state.branch, bindings);
        let mut types = self.scope.entity_param_types.clone();
        types.extend(
            bindings
                .iter()
                .map(|(name, (entity, _))| (name.clone(), entity.clone())),
        );
        let action_ctx = MacroActionCtx {
            step: StepEncodingCtx {
                pool: &pool,
                ..self.ctx
            },
            step_params: &slot_ctx.params,
            owning_system_name: &self.scope.owning_system_name,
            entity_param_types: &types,
            store_param_types: &self.scope.store_param_types,
            var_to_entity: &types,
        };
        let initial = MacroBranch {
            formula: state.branch.formula.clone(),
            touched: HashSet::new(),
            locals: state.branch.locals.clone(),
            return_value: None,
            extern_calls: state.branch.extern_calls.clone(),
        };
        let branches =
            if let Some(name) = receiver(&ops[0]).filter(|name| bindings.contains_key(*name)) {
                let (entity, slot) = &bindings[name];
                let entity_ir = self
                    .ctx
                    .entities
                    .iter()
                    .find(|e| e.name == *entity)
                    .ok_or("unknown direct update entity")?;
                let selected = SlotEncodeCtx {
                    entity,
                    slot: *slot,
                    ..slot_ctx
                };
                let formula = encode_bound_updates(&selected, entity_ir, name, ops, self.ctx.step)?
                    .ok_or("missing direct update group")?;
                vec![MacroBranch {
                    formula: and_all(vec![initial.formula, formula]),
                    touched: HashSet::from([(entity.clone(), *slot)]),
                    ..initial
                }]
            } else {
                // A flat primed update group shares this pool's pre-state.
                // Applying its relations does not advance the private state
                // until the whole group has been encoded and framed.
                let mut branches = vec![initial];
                for op in ops {
                    branches = try_apply_macro_action(&action_ctx, op, branches)?;
                }
                branches
            };
        let mut result = Vec::new();
        for mut branch in branches {
            let mut parts = vec![branch.formula];
            parts.extend(frame_untouched_slots(
                &pool,
                self.ctx.entities,
                &branch.touched,
                self.ctx.step,
            ));
            for system in self.ctx.all_systems {
                let touched = if system.name == self.scope.owning_system_name {
                    extract_primed_system_fields(
                        ops,
                        &system.fields.iter().map(|f| f.name.clone()).collect(),
                    )
                } else {
                    HashSet::new()
                };
                parts.extend(frame_updated_system_fields(
                    &pool,
                    system,
                    &touched,
                    self.ctx.step,
                )?);
                parts.extend(system_field_fsm_conjuncts(
                    &pool,
                    self.ctx.vctx,
                    system,
                    &touched,
                    self.ctx.step,
                ));
            }
            branch.formula = and_all(parts);
            let mut next = State {
                pool: pool.clone(),
                branch,
            };
            advance(&mut next.pool, self.ctx.step);
            result.push(next);
        }
        Ok(result)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn repeated_action_postconditions_require_private_receiver_states() {
        let ir = crate::verify::tests::lower_source_file(
            "calls.ab",
            "entity Cell {
                value: int = 0;
                action add() ensures value' == value + 1 = { value' = value + 1; }
                action noop() = {}
            }
            entity Other { value: int = 0; action add() = { value' = value + 1; } }
            system Caller(cells: Store<Cell>, others: Store<Other>) {
                command add_once() = { choose c: Cell where true { c.add(); } }
                command plain() = { choose c: Other where true { c.add(); c.add(); } }
                command add_first() = { choose c: Cell where true { c.add(); c.noop(); } }
                command add_last() = { choose c: Cell where true { c.noop(); c.add(); } }
            }",
        );
        let needs_stages = |name| {
            let step = ir.systems[0]
                .actions
                .iter()
                .find(|a| a.name == name)
                .unwrap();
            required(&step.body, &ir.systems, &ir.entities)
        };
        assert!(!needs_stages("add_once"));
        assert!(!needs_stages("plain"));
        assert!(needs_stages("add_first"));
        assert!(needs_stages("add_last"));
    }

    #[test]
    fn receiver_frame_reuses_the_unaffected_slots_of_a_compound_store() {
        let ir = crate::verify::tests::lower_source_file(
            "frame.ab",
            "struct Data { n: int } entity Cell { data: Data; }",
        );
        let pool = create_slot_pool_with_systems(
            &ir.entities,
            &HashMap::from([("Cell".into(), 2)]),
            1,
            &ir.systems,
        )
        .unwrap();
        let symbols = RefCell::new(Vec::new());
        let next = receiver_post(&pool, &("Cell".into(), 0), 0, Some(&symbols));
        let held = |slot, step| {
            next.field_at("Cell", slot, "data", step)
                .unwrap()
                .to_dynamic()
                .to_string()
        };
        assert_eq!(
            held(1, 0),
            held(1, 1),
            "an untouched record acquired a private name"
        );
        assert_ne!(held(0, 0), held(0, 1), "the writable receiver was frozen");
    }
}

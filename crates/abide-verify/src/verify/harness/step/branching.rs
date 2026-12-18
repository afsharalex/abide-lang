mod sequential;
use super::nested::{try_encode_nested_op, NestedOpCtx};
use super::*;
use crate::verify::context::command_fire_symbol;
pub(in crate::verify::harness) use sequential::required as requires_sequential_updates;

#[cfg(test)]
mod extern_parameter_tests {
    use super::*;
    use crate::verify::smt::{AbideSolver, SatResult};

    #[test]
    fn workflow_direct_parameter_writes_participate_in_the_caller_frame() {
        let ir = crate::verify::tests::lower_source_file(
            "workflow.ab",
            include_str!("../../../../../abide/tests/fixtures/workflow-direct-write.ab"),
        );
        let shop = ir.systems.iter().find(|s| s.name == "Shop").unwrap();
        assert_eq!(shop.actions.len(), 3);
        for event in &shop.actions[1..] {
            assert!(
                sequential::required(&event.body, &ir.systems, &ir.entities),
                "{event:?}"
            );
        }
    }

    #[test]
    fn mixed_command_return_belongs_to_its_own_declaration() {
        let ir = crate::verify::tests::lower_source_file("returns.ab", "system Oracle { command value() -> int = { return 3; } } system Forward { command value() -> int = { Oracle::value(); } }");
        let vctx = VerifyContext::from_ir(&ir);
        let pool = create_slot_pool_with_systems(&ir.entities, &HashMap::new(), 1, &ir.systems)
            .expect("valid test encoding");
        let ctx = StepEncodingCtx {
            pool: &pool,
            vctx: &vctx,
            entities: &ir.entities,
            all_systems: &ir.systems,
            step: 0,
            depth: 1,
        };
        let system = ir.systems.iter().find(|s| s.name == "Forward").unwrap();
        let branches = sequential::encode(&ctx, &system.actions[0], HashMap::new()).unwrap();
        assert_eq!(branches.len(), 1);
        assert!(
            branches[0].return_value.is_none(),
            "bare calls do not supply the enclosing command's return"
        );
    }

    /// abide-qhln: a callee's plain system-field write is an effect of the
    /// calling root, never a frame that makes the root silently disappear.
    #[test]
    fn nested_system_writes_belong_to_the_calling_root_transition() {
        let ir = crate::verify::tests::lower_source_file(
            "nested_writes.ab",
            "system Wallet { balance: int = 100; frozen: int = 7; command decline() = { balance' = balance - 1; } } \
             system Client { command attempt(k: int) = { Wallet::decline(); } }",
        );
        let vctx = VerifyContext::from_ir(&ir);
        let pool = create_slot_pool_with_systems(&ir.entities, &HashMap::new(), 1, &ir.systems)
            .expect("valid test encoding")
            .with_scheduled_systems(&["Client".to_owned()]);
        let assumptions = crate::ir::types::IRAssumptionSet::default_for_verify();
        let relation = crate::verify::harness::try_transition_constraints(
            &pool,
            &vctx,
            &ir.entities,
            &ir.systems,
            0,
            &assumptions,
        )
        .expect("transition relation");
        let field = |name: &str, step| pool.system_field_at("Wallet", name, step).unwrap().clone();
        let solver = AbideSolver::new();
        solver.assert(&relation);
        solver.assert(&smt::smt_eq(&field("balance", 0), &smt::int_val(100)).unwrap());
        solver.push();
        solver.assert(&smt::smt_eq(&field("balance", 1), &smt::int_val(99)).unwrap());
        assert_eq!(
            solver.check(),
            SatResult::Sat,
            "the nested write must be reachable"
        );
        solver.pop();
        // Untouched callee fields keep their frame (no havoc).
        solver.assert(&smt::smt_eq(&field("frozen", 0), &smt::int_val(7)).unwrap());
        solver.assert(&smt::bool_not(
            &smt::smt_eq(&field("frozen", 1), &smt::int_val(7)).unwrap(),
        ));
        assert_eq!(
            solver.check(),
            SatResult::Unsat,
            "untouched fields stay framed"
        );
    }

    #[test]
    fn mixed_enabledness_checks_all_stages_at_the_requested_state() {
        let base = include_str!("../../../../tests/fixtures/adversarial/mixed_entity_updates.ab");
        let source = base[..base.find("program Root").unwrap()]
            .replace("i.advance();", "for j: Item { j.advance(); }");
        for blocked in [true, false] {
            let source = if blocked {
                source.replace("when x == 2 and y == 1", "when x == 1")
            } else {
                source.clone()
            };
            let ir = crate::verify::tests::lower_source_file("enabled.ab", &source);
            let vctx = VerifyContext::from_ir(&ir);
            let pool = create_slot_pool_with_systems(
                &ir.entities,
                &HashMap::from([("Item".to_owned(), 1)]),
                1,
                &ir.systems,
            )
            .expect("valid test encoding");
            for step in [0, 1] {
                let solver = AbideSolver::new();
                solver.assert(pool.active_at("Item", 0, step).unwrap().to_bool().unwrap());
                for (field, value) in [("x", 1), ("y", 2), ("fixed", 7)] {
                    solver.assert(
                        smt::smt_eq(
                            pool.field_at("Item", 0, field, step).unwrap(),
                            &smt::int_val(value),
                        )
                        .unwrap(),
                    );
                }
                let enabled = try_encode_step_enabled(
                    &pool,
                    &vctx,
                    &ir.entities,
                    &ir.systems,
                    &ir.systems[0].actions[0],
                    step,
                )
                .unwrap();
                solver.assert(if blocked {
                    enabled
                } else {
                    smt::bool_not(&enabled)
                });
                assert_eq!(
                    solver.check(),
                    SatResult::Unsat,
                    "blocked={blocked}, state={step}"
                );
            }
        }
    }

    #[test]
    fn mixed_commands_keep_their_declaring_system_scope() {
        let ir = crate::verify::tests::lower_source_file("owners.ab", "system First { x: int = 0; command finish() = { x' = 1; } } system Second { y: int = 0; command finish() = { y' = 2; } }");
        for system in &ir.systems {
            assert_eq!(
                step_scope_metadata(&ir.systems, &system.actions[0]).owning_system_name,
                system.name
            );
        }
    }

    #[test]
    fn inactive_foreign_iteration_cannot_invent_update() {
        let source = r"module EmptyIteration;
entity Outer { id: identity; }
entity Item { id: identity; done: bool = false; action finish() = { done' = true; } }
system Child(outer: Store<Outer>, items: Store<Item>) {
 command finish() = { for o: Outer { choose i: Item where true { i.finish(); } } }
}";
        let ir = crate::verify::tests::lower_source_file("empty.ab", source);
        let vctx = VerifyContext::from_ir(&ir);
        let pool = create_slot_pool_with_systems(
            &ir.entities,
            &HashMap::from([("Outer".to_owned(), 2), ("Item".to_owned(), 1)]),
            1,
            &ir.systems,
        )
        .expect("valid test encoding");
        let solver = AbideSolver::new();
        for slot in 0..2 {
            solver.assert(smt::bool_not(
                &pool.active_at("Outer", slot, 0).unwrap().to_bool().unwrap(),
            ));
        }
        solver.assert(pool.active_at("Item", 0, 0).unwrap().to_bool().unwrap());
        solver.assert(smt::bool_not(
            &pool
                .field_at("Item", 0, "done", 0)
                .unwrap()
                .to_bool()
                .unwrap(),
        ));
        let event = &ir.systems[0].actions[0];
        solver.assert(try_encode_step(&pool, &vctx, &ir.entities, &ir.systems, event, 0).unwrap());
        solver.assert(
            pool.field_at("Item", 0, "done", 1)
                .unwrap()
                .to_bool()
                .unwrap(),
        );
        assert_eq!(solver.check(), SatResult::Unsat);
    }

    #[test]
    fn direct_updates_participate_in_foreign_write_analysis() {
        let ir = crate::verify::tests::lower_source_file(
            "writes.ab",
            r"module Writes;
entity Outer { id: identity; }
entity Item { id: identity; done: bool = false; }
system Child(outer: Store<Outer>, items: Store<Item>) {
 command finish() = { for o: Outer { choose i: Item where true { i.done' = true; } } }
}",
        );
        let mut modified = HashSet::new();
        collect_modified_entities(
            &ir.systems[0].actions[0].body,
            &ir.entities,
            &mut Vec::new(),
            &mut modified,
        );
        assert!(modified.contains("Item"), "{modified:?}");
        assert!(
            !modified.contains("Outer"),
            "read-only iteration owner is not modified"
        );
    }

    #[test]
    fn legacy_apply_receiver_prefers_the_declared_parameter_type() {
        let ir = crate::verify::tests::lower_source_file(
            "receiver.ab",
            r"
module T;
entity Item { value: int = 0; }
entity Marker { done: bool = false; action mark() = { done' = true; } }
system Items(target: Store<Item>) {
 command add(Item: Marker) = { Item.mark(); create Item in target {} }
}
",
        );
        let event = &ir.systems[0].actions[0];
        let pool = create_slot_pool_with_systems(
            &ir.entities,
            &HashMap::from([("Item".to_owned(), 1), ("Marker".to_owned(), 1)]),
            1,
            &ir.systems,
        )
        .expect("valid test encoding");
        let vctx = VerifyContext::from_ir(&ir);
        let scope = step_scope_metadata(&ir.systems, event);
        let state = LegacyStepState::new(event, None, 0, &scope, &vctx).unwrap();
        let ctx = LegacyActionCtx {
            step: StepEncodingCtx {
                pool: &pool,
                vctx: &vctx,
                entities: &ir.entities,
                all_systems: &ir.systems,
                step: 0,
                depth: 0,
            },
            scope: &scope,
        };
        assert_eq!(
            resolve_legacy_apply_entity(&ctx, &state, "Item", "mark")
                .unwrap()
                .name,
            "Marker"
        );
    }

    #[test]
    fn macro_apply_receiver_prefers_the_declared_parameter_type() {
        let ir = crate::verify::tests::lower_source_file(
            "macro_receiver.ab",
            r"
module T;
entity Item { done: bool = false; action mark() = { done' = true; } }
entity Marker { done: bool = false; action mark() = { done' = true; } }
system Items(items: Store<Item>, markers: Store<Marker>) {
 command mark(Item: Marker) = { Item.mark(); }
}
",
        );
        let event = &ir.systems[0].actions[0];
        let pool = create_slot_pool_with_systems(
            &ir.entities,
            &HashMap::from([("Item".to_owned(), 1), ("Marker".to_owned(), 1)]),
            1,
            &ir.systems,
        )
        .expect("valid test encoding");
        let vctx = VerifyContext::from_ir(&ir);
        let scope = step_scope_metadata(&ir.systems, event);
        let params = HashMap::from([("Item".to_owned(), smt::int_val(0))]);
        let ctx = MacroActionCtx {
            step: StepEncodingCtx {
                pool: &pool,
                vctx: &vctx,
                entities: &ir.entities,
                all_systems: &ir.systems,
                step: 0,
                depth: 0,
            },
            step_params: &params,
            owning_system_name: &scope.owning_system_name,
            entity_param_types: &scope.entity_param_types,
            store_param_types: &scope.store_param_types,
            var_to_entity: &scope.entity_param_types,
        };
        assert_eq!(
            resolve_macro_apply_entity(&ctx, "Item", "mark")
                .unwrap()
                .name,
            "Marker"
        );
    }

    #[test]
    fn macro_apply_frames_unselected_active_and_inactive_slots() {
        let ir = crate::verify::tests::lower_source_file(
            "macro_frame.ab",
            r"
module T;
entity Marker { done: bool = false; action mark() = { done' = true; } }
system Items(markers: Store<Marker>) {
 command allow() -> bool = { return true; }
 command mark(m: Marker) = { let allowed = Items::allow(); m.mark(); }
}
",
        );
        let pool = create_slot_pool_with_systems(
            &ir.entities,
            &HashMap::from([("Marker".to_owned(), 3)]),
            1,
            &ir.systems,
        )
        .expect("valid test encoding");
        let vctx = VerifyContext::from_ir(&ir);
        let (formula, touched) = try_encode_step_inner(
            &pool,
            &vctx,
            &ir.entities,
            &ir.systems,
            &ir.systems[0].actions[1],
            0,
            StepEncodingOptions::with_override(
                0,
                HashMap::from([("m".to_owned(), smt::int_val(0))]),
            ),
        )
        .unwrap();
        let formula = apply_global_frame(&pool, &ir.entities, &touched, 0, formula);
        for (after_active, after_done, expected) in [
            ([true, true, false], [true, true, false], SatResult::Unsat),
            ([true, true, false], [true, false, false], SatResult::Sat),
            ([true, true, false], [true, false, true], SatResult::Unsat),
            ([true, true, true], [true, false, false], SatResult::Unsat),
            ([true, false, false], [true, false, false], SatResult::Unsat),
        ] {
            let solver = AbideSolver::new();
            solver.assert(&formula);
            for slot in 0..3 {
                for (step, active, done) in [
                    (0, slot < 2, false),
                    (1, after_active[slot], after_done[slot]),
                ] {
                    for (value, expected) in [
                        (pool.active_at("Marker", slot, step).unwrap(), active),
                        (pool.field_at("Marker", slot, "done", step).unwrap(), done),
                    ] {
                        solver.assert(smt::smt_eq(value, &smt::bool_val(expected)).unwrap());
                    }
                }
            }
            assert_eq!(
                solver.check(),
                expected,
                "active {after_active:?}, done {after_done:?}"
            );
        }
    }

    #[test]
    fn apply_receiver_resolution_preserves_type_lookup_and_unique_legacy_fallback() {
        let ir = crate::verify::tests::lower_source_file(
            "receiver_fallback.ab",
            r"
module T;
entity Item { action shared() = {} action only_item() = {} }
entity Marker { action shared() = {} }
",
        );
        let empty = HashMap::new();
        assert_eq!(
            resolve_apply_entity(&ir.entities, &empty, "Marker", "shared")
                .unwrap()
                .name,
            "Marker"
        );
        assert_eq!(
            resolve_apply_entity(&ir.entities, &empty, "legacy", "only_item")
                .unwrap()
                .name,
            "Item"
        );
        assert!(resolve_apply_entity(&ir.entities, &empty, "legacy", "shared").is_none());
        assert!(resolve_apply_entity(&ir.entities, &empty, "legacy", "absent").is_none());
        let bound = HashMap::from([("Item".to_owned(), "Marker".to_owned())]);
        // Finding a same-named action elsewhere must not override an existing binding.
        assert_eq!(
            resolve_apply_entity(&ir.entities, &bound, "Item", "only_item")
                .unwrap()
                .name,
            "Marker"
        );
    }

    #[test]
    fn float_legacy_choose_binding_is_constrained_to_selected_value() {
        let eq = smt_value_eq(&smt::float_lit(1.0), &smt::float_lit(2.0))
            .expect("float binding equality");
        let solver = AbideSolver::new();
        solver.assert(eq);
        assert_eq!(solver.check(), SatResult::Unsat);
    }

    #[test]
    fn float_fresh_and_legacy_bindings_use_binary64_sort() {
        let values = [
            fresh_smt_value("fresh_float", &IRType::Float).expect("valid test encoding"),
            legacy_fresh_field_value("legacy_float", &IRType::Float).expect("valid test encoding"),
        ];
        assert_eq!(
            values
                .iter()
                .filter(|value| matches!(value, SmtValue::Float(_)))
                .count(),
            2,
            "{values:?}"
        );
    }

    #[test]
    fn float_extern_parameters_use_binary64_sort() {
        let param = IRTransParam {
            name: "amount".to_owned(),
            ty: IRType::Float,
        };
        let value = crate::verify::context::extern_parameter_symbol("Gateway", "send", &param, 0);
        assert!(matches!(value, SmtValue::Float(_)), "{value:?}");
    }

    #[test]
    fn extern_fire_names_keep_system_and_command_boundaries() {
        let solver = AbideSolver::new();
        solver.assert(command_fire_symbol("Gateway_mail", "send", 0));
        solver.assert(smt::bool_not(&command_fire_symbol(
            "Gateway",
            "mail_send",
            0,
        )));
        assert_eq!(
            solver.check(),
            SatResult::Sat,
            "one extern can fire while the other stays silent"
        );
    }

    #[test]
    fn distinct_extern_calls_do_not_alias_parameter_symbols() {
        for (left_system, left_command, right_system, right_command) in [
            ("Gateway", "first", "Gateway", "second"),
            ("First", "send", "Second", "send"),
            ("A_B", "C", "A", "B_C"),
        ] {
            let params = [IRTransParam {
                name: "code".to_owned(),
                ty: IRType::Int,
            }];
            let calls = [
                extern_call_from_params(left_system, left_command, &params, vec![smt::int_val(1)]),
                extern_call_from_params(
                    right_system,
                    right_command,
                    &params,
                    vec![smt::int_val(2)],
                ),
            ];
            let solver = AbideSolver::new();
            for constraint in extern_fire_completion_constraints(&[], 0, &calls).unwrap() {
                solver.assert(constraint);
            }
            assert_eq!(
                solver.check(),
                SatResult::Sat,
                "{left_system}::{left_command} and {right_system}::{right_command} must coexist"
            );
        }
    }

    #[test]
    fn extern_argument_does_not_alias_caller_parameter() {
        let params = [IRTransParam {
            name: "code".to_owned(),
            ty: IRType::Int,
        }];
        let call = extern_call_from_params("Gateway", "send", &params, vec![smt::int_val(2)]);
        let solver = AbideSolver::new();
        solver.assert(smt::smt_eq(&smt::int_var("param_code_0"), &smt::int_val(1)).unwrap());
        for constraint in extern_call_positive_constraints(&call, 0).unwrap() {
            solver.assert(constraint);
        }
        assert_eq!(
            solver.check(),
            SatResult::Sat,
            "caller and extern parameters are distinct bindings"
        );
    }
}

#[derive(Clone)]
pub(super) struct MacroBranch {
    formula: Bool,
    touched: HashSet<(String, usize)>,
    locals: HashMap<String, SmtValue>,
    return_value: Option<SmtValue>,
    extern_calls: Vec<ExternCall>,
}

#[derive(Clone, Debug)]
pub(in crate::verify::harness::step) struct ExternCall {
    pub(in crate::verify::harness::step) system: String,
    pub(in crate::verify::harness::step) command: String,
    pub(in crate::verify::harness::step) args: Vec<(IRTransParam, SmtValue)>,
}

#[derive(Clone, Copy)]
pub(super) struct StepEncodingCtx<'a> {
    pool: &'a SlotPool,
    vctx: &'a VerifyContext,
    entities: &'a [IREntity],
    all_systems: &'a [IRSystem],
    step: usize,
    depth: usize,
}

pub(crate) struct StepEncodingOptions {
    pub(crate) depth: usize,
    pub(crate) override_params: Option<HashMap<String, SmtValue>>,
}

impl StepEncodingOptions {
    pub(crate) fn root() -> Self {
        Self {
            depth: 0,
            override_params: None,
        }
    }

    pub(crate) fn with_override(depth: usize, override_params: HashMap<String, SmtValue>) -> Self {
        Self {
            depth,
            override_params: Some(override_params),
        }
    }
}

pub(super) fn contains_macro_actions(actions: &[IRAction]) -> bool {
    actions.iter().any(|action| match action {
        IRAction::LetCrossCall { .. } | IRAction::Match { .. } => true,
        IRAction::Choose { ops, .. }
        | IRAction::ForAll { ops, .. }
        | IRAction::UpdateGroup { ops } => contains_macro_actions(ops),
        _ => false,
    })
}

pub(crate) fn try_encode_step_inner(
    pool: &SlotPool,
    vctx: &VerifyContext,
    entities: &[IREntity],
    all_systems: &[IRSystem],
    event: &IRSystemAction,
    step: usize,
    options: StepEncodingOptions,
) -> Result<(Bool, HashSet<(String, usize)>), String> {
    event.body_kind.require_atomic_body()?;
    let ctx = StepEncodingCtx {
        pool,
        vctx,
        entities,
        all_systems,
        step,
        depth: options.depth,
    };
    try_encode_step_inner_branching(&ctx, event, options.override_params)
}

pub(in crate::verify::harness) fn try_encode_mixed_enabled(
    pool: &SlotPool,
    vctx: &VerifyContext,
    entities: &[IREntity],
    all_systems: &[IRSystem],
    event: &IRSystemAction,
    step: usize,
    options: StepEncodingOptions,
) -> Result<Bool, String> {
    let ctx = StepEncodingCtx {
        pool,
        vctx,
        entities,
        all_systems,
        step,
        depth: options.depth,
    };
    let params = options
        .override_params
        .map_or_else(|| build_step_params(&event.params, step, ctx.vctx), Ok)?;
    sequential::enabled(&ctx, event, params)
}

pub(crate) fn try_encode_step_inner_legacy(
    ctx: &StepEncodingCtx<'_>,
    event: &IRSystemAction,
    override_params: Option<HashMap<String, SmtValue>>,
) -> Result<(Bool, HashSet<(String, usize)>), String> {
    event.body_kind.require_atomic_body()?;
    validate_legacy_step_context(ctx)?;
    let scope = step_scope_metadata(ctx.all_systems, event);
    let mut state = LegacyStepState::new(event, override_params, ctx.step, &scope, ctx.vctx)?;
    state.conjuncts.push(event_fire_precondition_formula(
        ctx.pool,
        ctx.vctx,
        event,
        ctx.step,
        &state.step_params,
        &scope,
    )?);
    let guard = encode_legacy_event_guard(ctx, event, &scope, &state.step_params)?;
    let action_ctx = LegacyActionCtx {
        step: *ctx,
        scope: &scope,
    };
    // The command body only runs when the command fires (its guard holds), so
    // guard div/mod obligations recorded inside it (e.g. `x' = a / b`) by the
    // command guard — a divisor kept non-zero by a `requires` is not flagged.
    let guarded = guard.is_some();
    if let Some(guard) = guard {
        crate::verify::property::push_harness_div_guard(guard);
    }
    let result = (|| {
        for action in &event.body {
            encode_legacy_action(&action_ctx, &mut state, action)?;
        }
        Ok::<(), String>(())
    })();
    if guarded {
        crate::verify::property::pop_harness_div_guard();
    }
    result?;
    if ctx.depth == 0 {
        state.conjuncts.extend(extern_fire_completion_constraints(
            ctx.all_systems,
            ctx.step,
            &state.extern_calls,
        )?);
    }
    Ok((legacy_formula(state.conjuncts), state.touched))
}

struct LegacyStepState {
    conjuncts: Vec<Bool>,
    touched: HashSet<(String, usize)>,
    chain_id: usize,
    step_params: HashMap<String, SmtValue>,
    var_to_entity: HashMap<String, String>,
    choose_var_params: HashMap<String, SmtValue>,
    extern_calls: Vec<ExternCall>,
}

impl LegacyStepState {
    fn new(
        event: &IRSystemAction,
        override_params: Option<HashMap<String, SmtValue>>,
        step: usize,
        scope: &StepScopeMetadata,
        vctx: &VerifyContext,
    ) -> Result<Self, String> {
        let step_params =
            override_params.map_or_else(|| build_step_params(&event.params, step, vctx), Ok)?;
        Ok(Self {
            conjuncts: Vec::new(),
            touched: HashSet::new(),
            chain_id: 0,
            step_params,
            var_to_entity: scope.entity_param_types.clone(),
            choose_var_params: HashMap::new(),
            extern_calls: Vec::new(),
        })
    }

    fn merged_params(&self) -> HashMap<String, SmtValue> {
        let mut params = self.step_params.clone();
        params.extend(self.choose_var_params.clone());
        params
    }

    fn mark_entity_slots(&mut self, entity: &str, n_slots: usize) {
        for slot in 0..n_slots {
            self.touched.insert((entity.to_owned(), slot));
        }
    }
}

struct LegacyActionCtx<'a> {
    step: StepEncodingCtx<'a>,
    scope: &'a StepScopeMetadata,
}

type LegacyNestedEncoding = (Vec<Bool>, HashSet<(String, usize)>, Vec<ExternCall>);

#[derive(Clone, Copy, PartialEq, Eq)]
enum LegacyBoundKind {
    Choose,
    ForAll,
}

#[derive(Clone, Copy)]
struct LegacyBoundSlot<'a> {
    kind: LegacyBoundKind,
    var: &'a str,
    entity_name: &'a str,
    entity: &'a IREntity,
    slot: usize,
    ops: &'a [IRAction],
}

#[derive(Clone, Copy)]
struct LegacyBoundApply<'a> {
    transition: &'a str,
    args: &'a [IRExpr],
    refs: &'a [String],
}

fn validate_legacy_step_context(ctx: &StepEncodingCtx<'_>) -> Result<(), String> {
    for entity in ctx.entities {
        for action in &entity.transitions {
            action.body_kind.require_atomic_body()?;
        }
    }
    for system in ctx.all_systems {
        for action in &system.actions {
            action.body_kind.require_atomic_body()?;
        }
        for command in &system.commands {
            command.body_kind.require_atomic_body()?;
        }
    }
    if ctx.depth > 10 {
        return Err(format!(
            "CrossCall recursion depth exceeded (depth {}) — possible cyclic cross-system calls",
            ctx.depth
        ));
    }
    if ctx.step >= ctx.pool.bound {
        return Err(format!(
            "step {} out of bounds for bound {}",
            ctx.step, ctx.pool.bound
        ));
    }
    Ok(())
}

fn encode_legacy_event_guard(
    ctx: &StepEncodingCtx<'_>,
    event: &IRSystemAction,
    scope: &StepScopeMetadata,
    step_params: &HashMap<String, SmtValue>,
) -> Result<Option<Bool>, String> {
    if matches!(
        &event.guard,
        IRExpr::Lit {
            value: LitVal::Bool { value: true },
            ..
        }
    ) {
        return Ok(None);
    }
    let guard = if scope.owning_system_name.is_empty() {
        try_encode_guard_expr(
            ctx.pool,
            ctx.vctx,
            &event.guard,
            step_params,
            &scope.store_param_types,
            ctx.step,
        )
    } else {
        try_encode_guard_expr_for_system(
            ctx.pool,
            ctx.vctx,
            &event.guard,
            ctx.step,
            SystemGuardScope {
                step_params,
                system_name: &scope.owning_system_name,
                entity_param_types: &scope.entity_param_types,
                store_param_types: &scope.store_param_types,
            },
        )
    }?;
    Ok(Some(guard))
}

fn encode_legacy_action(
    ctx: &LegacyActionCtx<'_>,
    state: &mut LegacyStepState,
    action: &IRAction,
) -> Result<(), String> {
    match action {
        IRAction::UpdateGroup { .. } => {
            Err("explicit update groups require the staged encoder".into())
        }
        IRAction::Choose {
            var,
            entity,
            filter,
            ops,
        } => encode_legacy_choose(ctx, state, var, entity, filter, ops),
        IRAction::Apply {
            target,
            transition,
            args,
            refs,
        } => encode_legacy_apply(ctx, state, target, transition, args, refs),
        IRAction::Create { entity, fields, .. } => encode_legacy_create(ctx, state, entity, fields),
        IRAction::ForAll { var, entity, ops } => encode_legacy_forall(ctx, state, var, entity, ops),
        IRAction::CrossCall {
            system,
            command,
            args,
        } => encode_legacy_cross_call(ctx, state, system, command, args),
        IRAction::ExprStmt { expr } => encode_legacy_expr_stmt(ctx, state, expr),
        IRAction::LetCrossCall { .. } | IRAction::Match { .. } => {
            Err("internal: macro-step actions reached legacy step encoder".to_owned())
        }
    }
}

fn encode_legacy_choose(
    ctx: &LegacyActionCtx<'_>,
    state: &mut LegacyStepState,
    var: &str,
    entity_name: &str,
    filter: &IRExpr,
    ops: &[IRAction],
) -> Result<(), String> {
    state
        .var_to_entity
        .insert(var.to_owned(), entity_name.to_owned());
    let n_slots = ctx.step.pool.slots_for(entity_name);
    let entity = ctx.step.entities.iter().find(|e| e.name == *entity_name);
    let params = state.merged_params();
    let mut slot_options = Vec::new();
    let mut nested_touched = HashSet::new();
    for slot in 0..n_slots {
        if let Some(entity) = entity {
            slot_options.push(encode_legacy_choose_slot(
                ctx,
                state,
                LegacyBoundSlot {
                    kind: LegacyBoundKind::Choose,
                    var,
                    entity_name,
                    entity,
                    slot,
                    ops,
                },
                filter,
                &params,
                &mut nested_touched,
            )?);
        }
    }
    // A mandatory choice is existential even when its pool is empty.
    // A read-only body still needs a candidate, but writes no slots.
    state.conjuncts.push(bool_or_all(slot_options));
    if !ops.is_empty() {
        state.mark_entity_slots(entity_name, n_slots);
    }
    state.touched.extend(nested_touched);
    if let Some(entity) = entity {
        register_legacy_choose_params(state, var, entity, ctx.step.step)?;
    }
    Ok(())
}

/// Only scene events carry the receiver wiring needed to resolve the
/// selection variable as a store member. Keep unqualified choice global.
fn bind_scene_candidate(ctx: &mut SlotEncodeCtx<'_>, var: &str) {
    if ctx.pool.scene_stores.is_some() {
        let prefix = format!("{var}.");
        ctx.params
            .retain(|key, _| key != var && !key.starts_with(&prefix));
        ctx.bindings
            .insert(var.to_owned(), (ctx.entity.to_owned(), ctx.slot));
    }
}

fn encode_legacy_choose_slot(
    ctx: &LegacyActionCtx<'_>,
    state: &mut LegacyStepState,
    bound: LegacyBoundSlot<'_>,
    filter: &IRExpr,
    params: &HashMap<String, SmtValue>,
    nested_touched: &mut HashSet<(String, usize)>,
) -> Result<Bool, String> {
    let mut slot_ctx = legacy_slot_ctx(
        ctx,
        bound.entity_name,
        bound.slot,
        params.clone(),
        &ctx.scope.owning_system_name,
    );
    bind_scene_candidate(&mut slot_ctx, bound.var);
    let mut parts = Vec::new();
    let active_opt = match ctx
        .step
        .pool
        .active_at(bound.entity_name, bound.slot, ctx.step.step)
    {
        Some(SmtValue::Bool(active)) => Some(active.clone()),
        _ => None,
    };
    if let Some(active) = &active_opt {
        parts.push(active.clone());
    }
    let filter_bool = try_encode_slot_expr(&slot_ctx, filter, ctx.step.step)?.to_bool()?;
    parts.push(filter_bool.clone());
    // A div/mod in this slot's body is only evaluated when the slot is active
    // and passes the filter, so guard its well-definedness obligation by both;
    // a divisor in a non-selected `choose` slot is not falsely flagged.
    let div_guard = match &active_opt {
        Some(active) => smt::bool_and(&[active, &filter_bool]),
        None => filter_bool,
    };
    crate::verify::property::push_harness_div_guard(div_guard);
    let ops_result = encode_legacy_bound_ops(
        ctx,
        state,
        bound,
        &slot_ctx,
        params,
        &mut parts,
        nested_touched,
    );
    crate::verify::property::pop_harness_div_guard();
    ops_result?;
    constrain_legacy_choose_slot_params(ctx, bound, &mut parts)?;
    if !bound.ops.is_empty() {
        parts.extend(frame_entity_slots_except(
            ctx.step.pool,
            bound.entity,
            bound.slot,
            ctx.step.step,
        ));
    }
    Ok(and_all(parts))
}

fn register_legacy_choose_params(
    state: &mut LegacyStepState,
    var: &str,
    entity: &IREntity,
    step: usize,
) -> Result<(), String> {
    for field in &entity.fields {
        let shared_name = format!("choose_{var}_{}_t{step}", field.name);
        let shared_var = legacy_fresh_field_value(&shared_name, &field.ty)?;
        state
            .choose_var_params
            .insert(format!("{var}.{}", field.name), shared_var);
    }
    Ok(())
}

fn constrain_legacy_choose_slot_params(
    ctx: &LegacyActionCtx<'_>,
    bound: LegacyBoundSlot<'_>,
    parts: &mut Vec<Bool>,
) -> Result<(), String> {
    for field in &bound.entity.fields {
        let shared_name = format!("choose_{}_{}_t{}", bound.var, field.name, ctx.step.step);
        let shared_var = legacy_fresh_field_value(&shared_name, &field.ty)?;
        if let Some(slot_val) =
            ctx.step
                .pool
                .field_at(bound.entity_name, bound.slot, &field.name, ctx.step.step)
        {
            if let Some(eq) = smt_value_eq(&shared_var, slot_val) {
                parts.push(eq);
            }
        }
    }
    Ok(())
}

fn encode_legacy_forall(
    ctx: &LegacyActionCtx<'_>,
    state: &mut LegacyStepState,
    var: &str,
    entity_name: &str,
    ops: &[IRAction],
) -> Result<(), String> {
    if ops.is_empty() {
        return Ok(());
    }
    let n_slots = ctx.step.pool.slots_for(entity_name);
    let Some(entity) = ctx.step.entities.iter().find(|e| e.name == *entity_name) else {
        return Ok(());
    };
    let params = state.merged_params();
    // Entities this body may write (field update, create, or activation),
    // resolving Apply targets through the bound variables in scope. Used to
    // decide which foreign-entity slots a forall's *inactive* iteration may
    // safely frame: framing an entity the body writes would over-constrain
    // the transition (and is unsound — it could mask real behaviours).
    let mut modified: HashSet<String> = HashSet::new();
    let mut scope = vec![(var.to_owned(), entity_name.to_owned())];
    collect_modified_entities(ops, ctx.step.entities, &mut scope, &mut modified);
    let mut nested_touched = HashSet::new();
    for slot in 0..n_slots {
        let slot_formula = encode_legacy_forall_slot(
            ctx,
            state,
            LegacyBoundSlot {
                kind: LegacyBoundKind::ForAll,
                var,
                entity_name,
                entity,
                slot,
                ops,
            },
            &params,
            &modified,
            &mut nested_touched,
        )?;
        state.conjuncts.push(slot_formula);
        state.touched.insert((entity_name.to_owned(), slot));
    }
    // Per-iteration frames must not suppress a foreign write made by another
    // active iteration. Conversely, with no active iterations there is no
    // write at all: frame those foreign slots once for the whole loop.
    let foreign: HashSet<_> = nested_touched
        .iter()
        .filter(|(name, _)| name != entity_name)
        .cloned()
        .collect();
    if !foreign.is_empty() {
        let mut active = Vec::new();
        for slot in 0..n_slots {
            active.push(
                ctx.step
                    .pool
                    .active_at(entity_name, slot, ctx.step.step)
                    .ok_or_else(|| format!("missing active slot {entity_name}[{slot}]"))?
                    .to_bool()?,
            );
        }
        let no_iteration = smt::bool_not(&bool_or_all(active));
        let frames =
            frame_specific_slots(ctx.step.pool, ctx.step.entities, &foreign, ctx.step.step);
        state
            .conjuncts
            .push(smt::bool_implies(&no_iteration, &and_all(frames)));
    }
    state.touched.extend(nested_touched);
    Ok(())
}

/// Collect the set of entity names a `forall`/`choose` body may modify —
/// write a field, `create`, or activate a slot. `Apply` targets are resolved
/// through the bound variables in `scope` (innermost first), then by entity
/// name, then by unique transition owner. Unresolvable targets and any
/// cross-system call conservatively mark every candidate entity as modified,
/// so the set is a sound over-approximation: callers that frame only
/// *unmodified* entities never drop a real write.
fn collect_modified_entities(
    ops: &[IRAction],
    entities: &[IREntity],
    scope: &mut Vec<(String, String)>,
    out: &mut HashSet<String>,
) {
    for op in ops {
        match op {
            IRAction::UpdateGroup { ops } => collect_modified_entities(ops, entities, scope, out),
            IRAction::Create { entity, .. } => {
                out.insert(entity.clone());
            }
            IRAction::Apply {
                target, transition, ..
            } => {
                let resolved = scope
                    .iter()
                    .rev()
                    .find(|(v, _)| v == target)
                    .map(|(_, e)| e.clone())
                    .or_else(|| {
                        entities
                            .iter()
                            .find(|e| e.name == *target)
                            .map(|e| e.name.clone())
                    });
                if let Some(name) = resolved {
                    out.insert(name);
                } else {
                    // Unresolved target — conservatively mark every entity
                    // that owns this transition as potentially modified.
                    for entity in entities
                        .iter()
                        .filter(|e| e.transitions.iter().any(|t| t.name == *transition))
                    {
                        out.insert(entity.name.clone());
                    }
                }
            }
            IRAction::Choose {
                var, entity, ops, ..
            }
            | IRAction::ForAll {
                var, entity, ops, ..
            } => {
                scope.push((var.clone(), entity.clone()));
                collect_modified_entities(ops, entities, scope, out);
                scope.pop();
            }
            IRAction::Match { arms, .. } => {
                for arm in arms {
                    collect_modified_entities(&arm.body, entities, scope, out);
                }
            }
            IRAction::CrossCall { .. } | IRAction::LetCrossCall { .. } => {
                // A cross-system command may mutate any entity; over-approximate.
                for entity in entities {
                    out.insert(entity.name.clone());
                }
            }
            IRAction::ExprStmt { expr } => {
                if let IRExpr::BinOp { op, left, .. } = expr {
                    if op == "OpEq" {
                        if let IRExpr::Prime { expr: target, .. } = left.as_ref() {
                            if let IRExpr::Field { expr: receiver, .. } = target.as_ref() {
                                if let IRExpr::Var { name, ty, .. } = receiver.as_ref() {
                                    let resolved = scope
                                        .iter()
                                        .rev()
                                        .find(|(var, _)| var == name)
                                        .map(|(_, entity)| entity.clone())
                                        .or_else(|| {
                                            if let IRType::Entity { name } = ty {
                                                Some(name.clone())
                                            } else {
                                                None
                                            }
                                        });
                                    if let Some(entity) = resolved {
                                        out.insert(entity);
                                    } else {
                                        // Unknown receiver: conservatively retain every possible write.
                                        out.extend(
                                            entities.iter().map(|entity| entity.name.clone()),
                                        );
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

fn encode_legacy_forall_slot(
    ctx: &LegacyActionCtx<'_>,
    state: &mut LegacyStepState,
    bound: LegacyBoundSlot<'_>,
    params: &HashMap<String, SmtValue>,
    modified: &HashSet<String>,
    nested_touched: &mut HashSet<(String, usize)>,
) -> Result<Bool, String> {
    let slot_ctx = legacy_slot_ctx(ctx, bound.entity_name, bound.slot, params.clone(), "");
    let mut op_parts = Vec::new();
    // Track the slots THIS iteration's body would constrain so they can be
    // framed in the inactive branch. A `forall` ranges over every slot and
    // "fires" even when no slot is active, so unlike `choose` it cannot rely
    // on an empty disjunction to forbid an empty step. Cross-entity bodies
    // (e.g. `forall c { choose m { c.sync_from_marker(m) } }`) mark the other
    // entity's slots as touched, which suppresses the global frame for them;
    // when this counter slot is inactive its body emits no constraint, so we
    // must re-frame those touched slots here or they would be left free.
    let mut slot_touched: HashSet<(String, usize)> = HashSet::new();
    // A `forall` body's constraints (and any div/mod inside them) are only
    // asserted for active slots — the inactive branch just frames the slot. So
    // guard div obligations recorded here by this slot's active flag, or a
    // divisor in an inactive iteration could be falsely flagged.
    let div_guard = match ctx
        .step
        .pool
        .active_at(bound.entity_name, bound.slot, ctx.step.step)
    {
        Some(SmtValue::Bool(active)) => Some(active.clone()),
        _ => None,
    };
    if let Some(active) = &div_guard {
        crate::verify::property::push_harness_div_guard(active.clone());
    }
    let ops_result = encode_legacy_bound_ops(
        ctx,
        state,
        bound,
        &slot_ctx,
        params,
        &mut op_parts,
        &mut slot_touched,
    );
    if div_guard.is_some() {
        crate::verify::property::pop_harness_div_guard();
    }
    ops_result?;
    // Only re-frame *foreign* slots the body reads but never writes. The bound
    // entity's own slots are already covered by every iteration's active/
    // inactive split and the global frame; framing an entity the body writes
    // would over-constrain the transition.
    let frame_targets: HashSet<(String, usize)> = slot_touched
        .iter()
        .filter(|(ent, _)| *ent != bound.entity_name && !modified.contains(ent))
        .cloned()
        .collect();
    let Some(SmtValue::Bool(active)) =
        ctx.step
            .pool
            .active_at(bound.entity_name, bound.slot, ctx.step.step)
    else {
        nested_touched.extend(slot_touched);
        return Ok(smt::bool_const(true));
    };
    let active_branch = if op_parts.is_empty() {
        active.clone()
    } else {
        let mut parts = vec![active.clone()];
        parts.extend(op_parts);
        and_all(parts)
    };
    let mut inactive_parts = vec![legacy_inactive_slot_frame(ctx, bound, active)?];
    inactive_parts.extend(frame_specific_slots(
        ctx.step.pool,
        ctx.step.entities,
        &frame_targets,
        ctx.step.step,
    ));
    let inactive_branch = and_all(inactive_parts);
    nested_touched.extend(slot_touched);
    Ok(smt::bool_or(&[&active_branch, &inactive_branch]))
}

fn encode_legacy_bound_ops(
    ctx: &LegacyActionCtx<'_>,
    state: &mut LegacyStepState,
    bound: LegacyBoundSlot<'_>,
    slot_ctx: &SlotEncodeCtx<'_>,
    base_params: &HashMap<String, SmtValue>,
    parts: &mut Vec<Bool>,
    nested_touched: &mut HashSet<(String, usize)>,
) -> Result<(), String> {
    if let Some(formula) =
        encode_bound_updates(slot_ctx, bound.entity, bound.var, bound.ops, ctx.step.step)?
    {
        parts.push(formula);
        return Ok(());
    }
    let applies = legacy_bound_applies(bound.var, bound.ops);
    if applies.len() <= 1 {
        encode_legacy_single_bound_ops(
            ctx,
            state,
            bound,
            slot_ctx,
            base_params,
            parts,
            nested_touched,
        )
    } else {
        encode_legacy_multi_bound_ops(ctx, state, bound, slot_ctx, &applies, parts, nested_touched)
    }
}

fn encode_legacy_single_bound_ops(
    ctx: &LegacyActionCtx<'_>,
    state: &mut LegacyStepState,
    bound: LegacyBoundSlot<'_>,
    slot_ctx: &SlotEncodeCtx<'_>,
    base_params: &HashMap<String, SmtValue>,
    parts: &mut Vec<Bool>,
    nested_touched: &mut HashSet<(String, usize)>,
) -> Result<(), String> {
    for op in bound.ops {
        if let IRAction::Apply {
            target,
            transition,
            args,
            refs,
        } = op
        {
            if bound.kind == LegacyBoundKind::Choose || target == bound.var {
                encode_legacy_direct_bound_apply(
                    ctx, bound, slot_ctx, transition, args, refs, parts,
                )?;
                continue;
            }
        }
        let (nested_f, nested_t, nested_extern_calls) =
            legacy_nested_op(ctx, bound, base_params, op)?;
        parts.extend(nested_f);
        nested_touched.extend(nested_t);
        state.extern_calls.extend(nested_extern_calls);
    }
    Ok(())
}

fn encode_legacy_direct_bound_apply(
    ctx: &LegacyActionCtx<'_>,
    bound: LegacyBoundSlot<'_>,
    slot_ctx: &SlotEncodeCtx<'_>,
    transition: &str,
    args: &[IRExpr],
    refs: &[String],
    parts: &mut Vec<Bool>,
) -> Result<(), String> {
    if let Some(trans) = bound
        .entity
        .transitions
        .iter()
        .find(|candidate| candidate.name == transition)
    {
        let action_params = try_build_apply_params(slot_ctx, trans, args, refs, ctx.step.step)?;
        parts.push(try_encode_action(
            ctx.step.pool,
            ctx.step.vctx,
            bound.entity,
            trans,
            bound.slot,
            ctx.step.step,
            &action_params,
        )?);
    }
    Ok(())
}

fn encode_legacy_multi_bound_ops(
    ctx: &LegacyActionCtx<'_>,
    state: &mut LegacyStepState,
    bound: LegacyBoundSlot<'_>,
    slot_ctx: &SlotEncodeCtx<'_>,
    applies: &[LegacyBoundApply<'_>],
    parts: &mut Vec<Bool>,
    nested_touched: &mut HashSet<(String, usize)>,
) -> Result<(), String> {
    let chain = legacy_chain_state(ctx, state, bound, applies.len())?;
    for (index, apply) in applies.iter().enumerate() {
        encode_legacy_chain_apply(ctx, bound, slot_ctx, &chain, index, *apply, parts)?;
    }
    assert_legacy_chain_active(ctx, bound, parts);
    encode_legacy_multi_non_apply_ops(ctx, state, bound, &slot_ctx.params, parts, nested_touched)?;
    state.chain_id += 1;
    Ok(())
}

struct LegacyChainState {
    read_step: HashMap<String, SmtValue>,
    write_step: HashMap<String, SmtValue>,
    intermediates: Vec<HashMap<String, SmtValue>>,
}

fn legacy_chain_state(
    ctx: &LegacyActionCtx<'_>,
    state: &LegacyStepState,
    bound: LegacyBoundSlot<'_>,
    n_applies: usize,
) -> Result<LegacyChainState, String> {
    Ok(LegacyChainState {
        read_step: legacy_field_values(
            ctx.step.pool,
            bound.entity_name,
            bound.entity,
            bound.slot,
            ctx.step.step,
        ),
        write_step: legacy_field_values(
            ctx.step.pool,
            bound.entity_name,
            bound.entity,
            bound.slot,
            ctx.step.step + 1,
        ),
        intermediates: (0..n_applies - 1)
            .map(|index| legacy_intermediate_values(ctx, state, bound, index))
            .collect::<Result<Vec<_>, String>>()?,
    })
}

fn encode_legacy_chain_apply(
    ctx: &LegacyActionCtx<'_>,
    bound: LegacyBoundSlot<'_>,
    slot_ctx: &SlotEncodeCtx<'_>,
    chain: &LegacyChainState,
    index: usize,
    apply: LegacyBoundApply<'_>,
    parts: &mut Vec<Bool>,
) -> Result<(), String> {
    let Some(trans) = bound
        .entity
        .transitions
        .iter()
        .find(|candidate| candidate.name == apply.transition)
    else {
        return Ok(());
    };
    let read_from = if index == 0 {
        &chain.read_step
    } else {
        &chain.intermediates[index - 1]
    };
    let write_to = if index == chain.intermediates.len() {
        &chain.write_step
    } else {
        &chain.intermediates[index]
    };
    let action_params =
        legacy_chain_apply_params(ctx, bound, slot_ctx, trans, index, apply, read_from)?;
    parts.push(try_encode_action_with_vars(
        bound.entity,
        trans,
        bound.slot,
        read_from,
        write_to,
        ctx.step.vctx,
        &action_params,
    )?);
    Ok(())
}

fn legacy_chain_apply_params(
    ctx: &LegacyActionCtx<'_>,
    bound: LegacyBoundSlot<'_>,
    slot_ctx: &SlotEncodeCtx<'_>,
    trans: &IRTransition,
    index: usize,
    apply: LegacyBoundApply<'_>,
    read_from: &HashMap<String, SmtValue>,
) -> Result<HashMap<String, SmtValue>, String> {
    if index == 0 {
        return try_build_apply_params(slot_ctx, trans, apply.args, apply.refs, ctx.step.step);
    }
    let mut params = HashMap::new();
    for (param_index, param) in trans.params.iter().enumerate() {
        if let Some(arg_expr) = apply.args.get(param_index) {
            let val = try_eval_expr_with_vars(
                arg_expr,
                bound.entity,
                read_from,
                ctx.step.vctx,
                &slot_ctx.params,
            )?;
            params.insert(param.name.clone(), val);
        }
    }
    // Wire refs (and any cross-entity qualified field bindings such as `m.y`)
    // exactly as the first apply does, so a later chained apply reading a
    // foreign ref field resolves it identically.
    wire_apply_refs(
        &mut params,
        slot_ctx,
        &trans.refs,
        apply.refs,
        ctx.step.step,
    );
    // Fallback: a ref naming one of the bound entity's own chained intermediate
    // fields resolves from the prior apply's write.
    for (ref_index, target_ref) in trans.refs.iter().enumerate() {
        if let Some(ref_name) = apply.refs.get(ref_index) {
            if !params.contains_key(&target_ref.name) {
                if let Some(val) = read_from.get(ref_name) {
                    params.insert(target_ref.name.clone(), val.clone());
                }
            }
        }
    }
    Ok(params)
}

fn encode_legacy_multi_non_apply_ops(
    ctx: &LegacyActionCtx<'_>,
    state: &mut LegacyStepState,
    bound: LegacyBoundSlot<'_>,
    base_params: &HashMap<String, SmtValue>,
    parts: &mut Vec<Bool>,
    nested_touched: &mut HashSet<(String, usize)>,
) -> Result<(), String> {
    for op in bound.ops {
        match op {
            IRAction::Apply { target, .. } if target == bound.var => {}
            IRAction::Apply { target, .. } if bound.kind == LegacyBoundKind::Choose => {
                return Err(format!(
                    "Apply target {target} does not match Choose var {} \
                     — cross-target Apply in Choose is not supported",
                    bound.var
                ));
            }
            _ => {
                let (nested_f, nested_t, nested_extern_calls) =
                    legacy_nested_op(ctx, bound, base_params, op)?;
                parts.extend(nested_f);
                nested_touched.extend(nested_t);
                state.extern_calls.extend(nested_extern_calls);
            }
        }
    }
    Ok(())
}

fn assert_legacy_chain_active(
    ctx: &LegacyActionCtx<'_>,
    bound: LegacyBoundSlot<'_>,
    parts: &mut Vec<Bool>,
) {
    if let (Some(SmtValue::Bool(curr)), Some(SmtValue::Bool(next))) = (
        ctx.step
            .pool
            .active_at(bound.entity_name, bound.slot, ctx.step.step),
        ctx.step
            .pool
            .active_at(bound.entity_name, bound.slot, ctx.step.step + 1),
    ) {
        parts.push(curr.clone());
        parts.push(next.clone());
    }
}

fn legacy_bound_applies<'a>(bound_var: &str, ops: &'a [IRAction]) -> Vec<LegacyBoundApply<'a>> {
    ops.iter()
        // abide-audit: allow-silent-fallback -- iterator intentionally projects supported variants and drops nonmatching shapes
        .filter_map(|op| match op {
            IRAction::Apply {
                target,
                transition,
                args,
                refs,
            } if target == bound_var => Some(LegacyBoundApply {
                transition,
                args,
                refs,
            }),
            _ => None,
        })
        .collect()
}

fn legacy_nested_op(
    ctx: &LegacyActionCtx<'_>,
    bound: LegacyBoundSlot<'_>,
    base_params: &HashMap<String, SmtValue>,
    op: &IRAction,
) -> Result<LegacyNestedEncoding, String> {
    try_encode_nested_op(
        NestedOpCtx {
            pool: ctx.step.pool,
            vctx: ctx.step.vctx,
            entities: ctx.step.entities,
            all_systems: ctx.step.all_systems,
            bound_var: bound.var,
            bound_ent_name: bound.entity_name,
            bound_entity_ir: bound.entity,
            bound_slot: bound.slot,
            step: ctx.step.step,
            base_params,
            depth: ctx.step.depth,
            outer_bindings: &[],
        },
        op,
    )
}

fn encode_legacy_apply(
    ctx: &LegacyActionCtx<'_>,
    state: &mut LegacyStepState,
    target: &str,
    transition: &str,
    args: &[IRExpr],
    refs: &[String],
) -> Result<(), String> {
    let entity = resolve_legacy_apply_entity(ctx, state, target, transition)?;
    let trans = entity
        .transitions
        .iter()
        .find(|candidate| candidate.name == transition)
        .ok_or_else(|| legacy_apply_transition_error(entity, transition))?;
    let n_slots = ctx.step.pool.slots_for(&entity.name);
    let target_param_eq = event_param_is_entity(target, &ctx.scope.entity_param_types)
        .then(|| state.step_params.get(target))
        .flatten();
    let mut slot_options = Vec::new();
    for slot in 0..n_slots {
        slot_options.push(encode_legacy_apply_slot(
            ctx,
            state,
            entity,
            trans,
            LegacyBoundApply {
                transition,
                args,
                refs,
            },
            target_param_eq,
            slot,
        )?);
    }
    if !slot_options.is_empty() {
        state.conjuncts.push(bool_or_all(slot_options));
    }
    state.mark_entity_slots(&entity.name, n_slots);
    Ok(())
}

// Both step encoders resolve explicit receiver bindings before type names.
// Keep the unique-transition fallback for older, untyped Apply targets.
fn resolve_apply_entity<'a>(
    entities: &'a [IREntity],
    var_to_entity: &HashMap<String, String>,
    target: &str,
    transition: &str,
) -> Option<&'a IREntity> {
    let entity_name = match var_to_entity.get(target) {
        Some(name) => name.as_str(),
        None => target,
    };
    entities
        .iter()
        .find(|entity| entity.name == entity_name)
        .or_else(|| {
            let mut candidates = entities.iter().filter(|entity| {
                entity
                    .transitions
                    .iter()
                    .any(|candidate| candidate.name == transition)
            });
            let candidate = candidates.next()?;
            if candidates.next().is_none() {
                Some(candidate)
            } else {
                None
            }
        })
}

fn resolve_legacy_apply_entity<'a>(
    ctx: &'a LegacyActionCtx<'_>,
    state: &LegacyStepState,
    target: &str,
    transition: &str,
) -> Result<&'a IREntity, String> {
    resolve_apply_entity(ctx.step.entities, &state.var_to_entity, target, transition).ok_or_else(
        || {
            format!(
                "Apply target resolution failed: target={target:?}, transition={transition:?} \
                 — could not resolve entity (var_to_entity keys: {:?}, entity names: {:?})",
                state.var_to_entity.keys().collect::<Vec<_>>(),
                ctx.step
                    .entities
                    .iter()
                    .map(|e| &e.name)
                    .collect::<Vec<_>>()
            )
        },
    )
}

fn encode_legacy_apply_slot(
    ctx: &LegacyActionCtx<'_>,
    state: &LegacyStepState,
    entity: &IREntity,
    transition: &IRTransition,
    apply: LegacyBoundApply<'_>,
    target_param_eq: Option<&SmtValue>,
    slot: usize,
) -> Result<Bool, String> {
    let params = state.merged_params();
    let apply_ctx = legacy_slot_ctx(ctx, &entity.name, slot, params, "");
    let action_params = try_build_apply_params(
        &apply_ctx,
        transition,
        apply.args,
        apply.refs,
        ctx.step.step,
    )?;
    let mut parts = vec![try_encode_action(
        ctx.step.pool,
        ctx.step.vctx,
        entity,
        transition,
        slot,
        ctx.step.step,
        &action_params,
    )?];
    if let Some(param_val) = target_param_eq {
        parts.push(smt::smt_eq(
            param_val,
            // abide-audit: allow-silent-fallback -- bounded count or slot conversion intentionally collapses invalid capacity to zero
            &smt::int_val(i64::try_from(slot).unwrap_or(0)),
        )?);
    }
    parts.extend(frame_entity_slots_except(
        ctx.step.pool,
        entity,
        slot,
        ctx.step.step,
    ));
    Ok(and_all(parts))
}

fn legacy_apply_transition_error(entity: &IREntity, transition: &str) -> String {
    format!(
        "Apply transition not found: entity={}, transition={transition:?} \
         — available transitions: {:?}",
        entity.name,
        entity
            .transitions
            .iter()
            .map(|t| &t.name)
            .collect::<Vec<_>>()
    )
}

fn encode_legacy_create(
    ctx: &LegacyActionCtx<'_>,
    state: &mut LegacyStepState,
    entity_name: &str,
    fields: &[crate::ir::types::IRCreateField],
) -> Result<(), String> {
    let entity_ir = ctx.step.entities.iter().find(|e| e.name == *entity_name);
    let create_fields: Vec<(String, IRExpr)> = fields
        .iter()
        .map(|field| (field.name.clone(), field.value.clone()))
        .collect();
    state.conjuncts.push(try_encode_create(
        ctx.step.pool,
        ctx.step.vctx,
        entity_name,
        entity_ir,
        &create_fields,
        ctx.step.step,
        &state.step_params,
    )?);
    state.mark_entity_slots(entity_name, ctx.step.pool.slots_for(entity_name));
    Ok(())
}

pub(in crate::verify::harness::step) fn is_extern_boundary_system(system: &IRSystem) -> bool {
    system
        .preds
        .iter()
        .any(|pred| pred.name == "__abide_extern__marker")
}

fn extern_command_keys(systems: &[IRSystem]) -> Vec<(String, String)> {
    systems
        .iter()
        .filter(|system| is_extern_boundary_system(system))
        .flat_map(|system| {
            system
                .commands
                .iter()
                .map(|command| (system.name.clone(), command.name.clone()))
        })
        .collect()
}

pub(in crate::verify::harness::step) fn extern_call_positive_constraints(
    call: &ExternCall,
    step: usize,
) -> Result<Vec<Bool>, String> {
    let mut constraints = vec![command_fire_symbol(&call.system, &call.command, step)];
    for (param, arg) in &call.args {
        constraints.push(smt::smt_eq(
            &crate::verify::context::extern_parameter_symbol(
                &call.system,
                &call.command,
                param,
                step,
            ),
            arg,
        )?);
    }
    Ok(constraints)
}

fn extern_fire_completion_constraints(
    systems: &[IRSystem],
    step: usize,
    calls: &[ExternCall],
) -> Result<Vec<Bool>, String> {
    let fired = calls
        .iter()
        .map(|call| (call.system.clone(), call.command.clone()))
        .collect::<HashSet<_>>();
    let mut constraints = Vec::new();
    for call in calls {
        constraints.extend(extern_call_positive_constraints(call, step)?);
    }
    for (system, command) in extern_command_keys(systems) {
        if !fired.contains(&(system.clone(), command.clone())) {
            constraints.push(smt::bool_not(&command_fire_symbol(&system, &command, step)));
        }
    }
    Ok(constraints)
}

fn complete_macro_extern_calls(
    systems: &[IRSystem],
    step: usize,
    branches: &mut [MacroBranch],
) -> Result<(), String> {
    for branch in branches {
        let constraints = extern_fire_completion_constraints(systems, step, &branch.extern_calls)?;
        if constraints.is_empty() {
            continue;
        }
        let mut parts = vec![branch.formula.clone()];
        parts.extend(constraints);
        branch.formula = and_all(parts);
    }
    Ok(())
}

pub(in crate::verify::harness::step) fn extern_call_from_params(
    system: &str,
    command: &str,
    params: &[IRTransParam],
    args: Vec<SmtValue>,
) -> ExternCall {
    ExternCall {
        system: system.to_owned(),
        command: command.to_owned(),
        args: params.iter().cloned().zip(args).collect(),
    }
}

fn encode_legacy_cross_call(
    ctx: &LegacyActionCtx<'_>,
    state: &mut LegacyStepState,
    target_system: &str,
    command_name: &str,
    cross_args: &[IRExpr],
) -> Result<(), String> {
    let Some(target_sys) = ctx
        .step
        .all_systems
        .iter()
        .find(|s| s.name == *target_system)
    else {
        return Err(format!(
            "CrossCall target system not found: {target_system}"
        ));
    };
    let mut branch_results = Vec::new();
    for target_step in target_sys
        .actions
        .iter()
        .filter(|s| s.name == *command_name)
    {
        let mut encoded = encode_legacy_cross_branch(ctx, state, target_step, cross_args)?;
        if is_extern_boundary_system(target_sys) {
            if target_step.params.len() != cross_args.len() {
                continue;
            }
            let arg_ctx = legacy_slot_ctx(ctx, "", 0, state.merged_params(), "");
            let mut arg_values = Vec::new();
            for arg_expr in cross_args {
                arg_values.push(try_encode_slot_expr(&arg_ctx, arg_expr, ctx.step.step)?);
            }
            let call = extern_call_from_params(
                target_system,
                command_name,
                &target_step.params,
                arg_values,
            );
            let mut parts = vec![encoded.0];
            parts.extend(extern_call_positive_constraints(&call, ctx.step.step)?);
            encoded.0 = and_all(parts);
            state.extern_calls.push(call);
        }
        branch_results.push(encoded);
    }
    if branch_results.is_empty() {
        return Err(format!(
            "CrossCall target command not found: {target_system}::{command_name}"
        ));
    }
    let all_touched: HashSet<(String, usize)> = branch_results
        .iter()
        .flat_map(|(_, touched)| touched.iter().cloned())
        .collect();
    state.conjuncts.push(framed_branch_disjunction(
        ctx.step.pool,
        ctx.step.entities,
        ctx.step.step,
        branch_results,
        &all_touched,
    ));
    state.touched.extend(all_touched);
    Ok(())
}

fn encode_legacy_cross_branch(
    ctx: &LegacyActionCtx<'_>,
    state: &LegacyStepState,
    target_step: &IRSystemAction,
    cross_args: &[IRExpr],
) -> Result<(Bool, HashSet<(String, usize)>), String> {
    if target_step.params.len() != cross_args.len() {
        return Ok((smt::bool_const(false), HashSet::new()));
    }
    let arg_ctx = legacy_slot_ctx(ctx, "", 0, state.merged_params(), "");
    let mut cross_params = HashMap::new();
    for (target_param, arg_expr) in target_step.params.iter().zip(cross_args.iter()) {
        let val = try_encode_slot_expr(&arg_ctx, arg_expr, ctx.step.step)?;
        cross_params.insert(target_param.name.clone(), val);
    }
    try_encode_step_inner(
        ctx.step.pool,
        ctx.step.vctx,
        ctx.step.entities,
        ctx.step.all_systems,
        target_step,
        ctx.step.step,
        StepEncodingOptions::with_override(ctx.step.depth + 1, cross_params),
    )
}

fn encode_legacy_expr_stmt(
    ctx: &LegacyActionCtx<'_>,
    state: &mut LegacyStepState,
    expr: &IRExpr,
) -> Result<(), String> {
    let expr_ctx = legacy_slot_ctx(
        ctx,
        "",
        0,
        state.merged_params(),
        &ctx.scope.owning_system_name,
    );
    state
        .conjuncts
        .push(try_encode_action_expr_stmt(&expr_ctx, expr, ctx.step.step)?);
    Ok(())
}

fn legacy_slot_ctx<'a>(
    ctx: &'a LegacyActionCtx<'a>,
    entity: &'a str,
    slot: usize,
    params: HashMap<String, SmtValue>,
    system_name: &'a str,
) -> SlotEncodeCtx<'a> {
    SlotEncodeCtx {
        pool: ctx.step.pool,
        vctx: ctx.step.vctx,
        entity,
        slot,
        params,
        bindings: HashMap::new(),
        system_name,
        entity_param_types: &ctx.scope.entity_param_types,
        store_param_types: &ctx.scope.store_param_types,
    }
}

fn legacy_inactive_slot_frame(
    ctx: &LegacyActionCtx<'_>,
    bound: LegacyBoundSlot<'_>,
    active: &Bool,
) -> Result<Bool, String> {
    let mut frame_parts = vec![smt::bool_not(active)];
    if let Some(SmtValue::Bool(next)) =
        ctx.step
            .pool
            .active_at(bound.entity_name, bound.slot, ctx.step.step + 1)
    {
        frame_parts.push(smt::bool_eq(next, active));
    }
    for field in &bound.entity.fields {
        if let (Some(curr), Some(next)) = (
            ctx.step
                .pool
                .field_at(bound.entity_name, bound.slot, &field.name, ctx.step.step),
            ctx.step.pool.field_at(
                bound.entity_name,
                bound.slot,
                &field.name,
                ctx.step.step + 1,
            ),
        ) {
            frame_parts.push(smt::smt_eq(curr, next)?);
        }
    }
    Ok(and_all(frame_parts))
}

fn legacy_field_values(
    pool: &SlotPool,
    entity_name: &str,
    entity: &IREntity,
    slot: usize,
    step: usize,
) -> HashMap<String, SmtValue> {
    entity
        .fields
        .iter()
        // abide-audit: allow-silent-fallback -- iterator intentionally projects supported variants and drops nonmatching shapes
        .filter_map(|field| {
            pool.field_at(entity_name, slot, &field.name, step)
                .map(|value| (field.name.clone(), value.clone()))
        })
        .collect()
}

fn legacy_intermediate_values(
    ctx: &LegacyActionCtx<'_>,
    state: &LegacyStepState,
    bound: LegacyBoundSlot<'_>,
    index: usize,
) -> Result<HashMap<String, SmtValue>, String> {
    bound
        .entity
        .fields
        .iter()
        .map(|field| {
            let name = legacy_intermediate_name(ctx, state, bound, field, index);
            Ok((
                field.name.clone(),
                legacy_fresh_field_value(&name, &field.ty)?,
            ))
        })
        .collect()
}

fn legacy_intermediate_name(
    ctx: &LegacyActionCtx<'_>,
    state: &LegacyStepState,
    bound: LegacyBoundSlot<'_>,
    field: &crate::ir::types::IRField,
    index: usize,
) -> String {
    let label = if bound.kind == LegacyBoundKind::ForAll {
        format!("forall_ch{}", state.chain_id)
    } else {
        format!("ch{}", state.chain_id)
    };
    format!(
        "{}_s{}_{}_t{}_{}_inter{index}",
        bound.entity_name, bound.slot, field.name, ctx.step.step, label
    )
}

fn legacy_fresh_field_value(name: &str, ty: &IRType) -> Result<SmtValue, String> {
    Ok({
        match ty {
            IRType::Bool => smt::bool_var(name),
            IRType::Real => smt::real_var(name),
            IRType::Float => smt::float_var(name),
            IRType::Map { .. } | IRType::Set { .. } => {
                smt::array_var(name, ty).expect("internal: array sort expected for Map/Set field")
            }
            IRType::Seq { element } => {
                SmtValue::Dynamic(smt::dynamic_const(name, &smt::seq_sort(element.as_ref())?))
            }
            _ => smt::int_var(name),
        }
    })
}

fn smt_value_eq(left: &SmtValue, right: &SmtValue) -> Option<Bool> {
    match (left, right) {
        (SmtValue::Int(l), SmtValue::Int(r)) => Some(smt::int_eq(l, r)),
        (SmtValue::Bool(l), SmtValue::Bool(r)) => Some(smt::bool_eq(l, r)),
        (SmtValue::Real(l), SmtValue::Real(r)) => Some(smt::real_eq(l, r)),
        (SmtValue::Float(_), SmtValue::Float(_)) => {
            Some(smt::dynamic_eq(&left.to_dynamic(), &right.to_dynamic()))
        }
        _ => None,
    }
}

fn framed_branch_disjunction(
    pool: &SlotPool,
    entities: &[IREntity],
    step: usize,
    branch_results: Vec<(Bool, HashSet<(String, usize)>)>,
    all_touched: &HashSet<(String, usize)>,
) -> Bool {
    let disjuncts = branch_results
        .into_iter()
        .map(|(formula, branch_touched)| {
            let untouched: HashSet<(String, usize)> =
                all_touched.difference(&branch_touched).cloned().collect();
            if untouched.is_empty() {
                formula
            } else {
                let mut parts = vec![formula];
                parts.extend(frame_specific_slots(pool, entities, &untouched, step));
                and_all(parts)
            }
        })
        .collect();
    bool_or_all(disjuncts)
}

fn legacy_formula(conjuncts: Vec<Bool>) -> Bool {
    if conjuncts.is_empty() {
        smt::bool_const(true)
    } else {
        and_all(conjuncts)
    }
}

pub(super) fn bool_or_all(disjuncts: Vec<Bool>) -> Bool {
    if disjuncts.is_empty() {
        smt::bool_const(false)
    } else {
        let refs: Vec<&Bool> = disjuncts.iter().collect();
        smt::bool_or(&refs)
    }
}

pub(super) fn try_encode_step_inner_branching(
    ctx: &StepEncodingCtx<'_>,
    event: &IRSystemAction,
    override_params: Option<HashMap<String, SmtValue>>,
) -> Result<(Bool, HashSet<(String, usize)>), String> {
    event.body_kind.require_atomic_body()?;
    let branches = try_encode_step_branches_dispatch(ctx, event, override_params)?;
    let all_touched: HashSet<(String, usize)> = branches
        .iter()
        .flat_map(|b| b.touched.iter().cloned())
        .collect();
    let disjuncts: Vec<Bool> = branches
        .into_iter()
        .map(|branch| {
            let untouched_by_branch: HashSet<(String, usize)> =
                all_touched.difference(&branch.touched).cloned().collect();
            if untouched_by_branch.is_empty() {
                branch.formula
            } else {
                let frame =
                    frame_specific_slots(ctx.pool, ctx.entities, &untouched_by_branch, ctx.step);
                let mut parts = vec![branch.formula];
                parts.extend(frame);
                let refs: Vec<&Bool> = parts.iter().collect();
                smt::bool_and(&refs)
            }
        })
        .collect();
    let refs: Vec<&Bool> = disjuncts.iter().collect();
    Ok((
        if refs.is_empty() {
            smt::bool_const(false)
        } else {
            smt::bool_or(&refs)
        },
        all_touched,
    ))
}

pub(super) fn try_encode_step_branches_dispatch(
    ctx: &StepEncodingCtx<'_>,
    event: &IRSystemAction,
    override_params: Option<HashMap<String, SmtValue>>,
) -> Result<Vec<MacroBranch>, String> {
    event.body_kind.require_atomic_body()?;
    validate_legacy_step_context(ctx)?;
    if ctx.depth == 0 {
        super::extern_calls::validate_extern_calls(
            &event.body,
            ctx.all_systems,
            &ctx.vctx.extern_systems,
            |entity| ctx.pool.slots_for(entity),
        )?;
    }
    let step = ctx.step;
    let step_params =
        override_params.map_or_else(|| build_step_params(&event.params, step, ctx.vctx), Ok)?;
    let scope = step_scope_metadata(ctx.all_systems, event);

    if sequential::required(&event.body, ctx.all_systems, ctx.entities) {
        return sequential::encode(ctx, event, step_params);
    }

    if !contains_macro_actions(&event.body) {
        return encode_non_macro_step_branch(ctx, event, step_params, &scope);
    }

    let mut branches = vec![MacroBranch {
        formula: event_fire_precondition_formula(
            ctx.pool,
            ctx.vctx,
            event,
            ctx.step,
            &step_params,
            &scope,
        )?,
        touched: HashSet::new(),
        locals: HashMap::new(),
        return_value: None,
        extern_calls: Vec::new(),
    }];
    let var_to_entity = scope.entity_param_types.clone();

    for action in &event.body {
        let action_ctx = MacroActionCtx {
            step: *ctx,
            step_params: &step_params,
            owning_system_name: &scope.owning_system_name,
            entity_param_types: &scope.entity_param_types,
            store_param_types: &scope.store_param_types,
            var_to_entity: &var_to_entity,
        };
        branches = try_apply_macro_action(&action_ctx, action, branches)?;
    }

    attach_macro_return_values(
        ctx,
        &scope,
        event.return_expr.as_ref(),
        &step_params,
        &mut branches,
    )?;
    if ctx.depth == 0 {
        complete_macro_extern_calls(ctx.all_systems, ctx.step, &mut branches)?;
    }

    Ok(branches)
}

pub(in crate::verify::harness) struct StepScopeMetadata {
    pub(in crate::verify::harness) owning_system_name: String,
    pub(in crate::verify::harness) entity_param_types: HashMap<String, String>,
    pub(in crate::verify::harness) store_param_types: HashMap<String, String>,
}

fn encode_non_macro_step_branch(
    ctx: &StepEncodingCtx<'_>,
    event: &IRSystemAction,
    step_params: HashMap<String, SmtValue>,
    scope: &StepScopeMetadata,
) -> Result<Vec<MacroBranch>, String> {
    let (formula, touched) = try_encode_step_inner_legacy(ctx, event, Some(step_params.clone()))?;
    let mut branch = MacroBranch {
        formula,
        touched,
        locals: HashMap::new(),
        return_value: None,
        extern_calls: Vec::new(),
    };
    if let Some(ret) = &event.return_expr {
        attach_macro_return_value(ctx, scope, ret, step_params, &mut branch)?;
    }
    Ok(vec![branch])
}

fn event_input_domain(
    pool: &SlotPool,
    vctx: &VerifyContext,
    event: &IRSystemAction,
    step: usize,
    step_params: &HashMap<String, SmtValue>,
) -> Result<Vec<Bool>, String> {
    let mut parts = step_param_domain_constraints(&event.params, step_params, vctx)?;
    // Entity arguments denote live slots even when the body never
    // dereferences them. Match the explicit interpreter's input domain.
    for param in &event.params {
        let IRType::Entity { name } = &param.ty else {
            continue;
        };
        let value = step_params
            .get(&param.name)
            .ok_or_else(|| format!("missing entity argument {}", param.name))?;
        let mut members = Vec::new();
        for slot in 0..pool.slots_for(name) {
            let active = pool
                .active_at(name, slot, step)
                .ok_or_else(|| format!("missing activity for {name} slot {slot}"))?
                .as_bool()?;
            let index = i64::try_from(slot).map_err(|_| "entity slot index out of range")?;
            let selected = smt::smt_eq(value, &smt::int_val(index))?;
            members.push(smt::bool_and(&[active, &selected]));
        }
        parts.push(if members.is_empty() {
            smt::bool_const(false)
        } else {
            smt::bool_or(&members.iter().collect::<Vec<_>>())
        });
    }
    Ok(parts)
}

pub(in crate::verify::harness) fn event_fire_precondition_formula(
    pool: &SlotPool,
    vctx: &VerifyContext,
    event: &IRSystemAction,
    step: usize,
    step_params: &HashMap<String, SmtValue>,
    scope: &StepScopeMetadata,
) -> Result<Bool, String> {
    let mut parts = event_input_domain(pool, vctx, event, step, step_params)?;
    if matches!(
        &event.guard,
        IRExpr::Lit {
            value: LitVal::Bool { value: true },
            ..
        }
    ) {
        if parts.is_empty() {
            return Ok(smt::bool_const(true));
        }
        let refs: Vec<&Bool> = parts.iter().collect();
        return Ok(smt::bool_and(&refs));
    }
    parts.push(encode_event_predicate(
        pool,
        vctx,
        &event.guard,
        step,
        step_params,
        scope,
    )?);
    let refs: Vec<&Bool> = parts.iter().collect();
    Ok(smt::bool_and(&refs))
}

/// Encode a header predicate (guard, domain or requirement) of an event in
/// the same scope as its guard.
fn encode_event_predicate(
    pool: &SlotPool,
    vctx: &VerifyContext,
    expr: &IRExpr,
    step: usize,
    step_params: &HashMap<String, SmtValue>,
    scope: &StepScopeMetadata,
) -> Result<Bool, String> {
    if scope.owning_system_name.is_empty() {
        try_encode_guard_expr(
            pool,
            vctx,
            expr,
            step_params,
            &scope.store_param_types,
            step,
        )
    } else {
        try_encode_guard_expr_for_system(
            pool,
            vctx,
            expr,
            step,
            SystemGuardScope {
                step_params,
                system_name: &scope.owning_system_name,
                entity_param_types: &scope.entity_param_types,
                store_param_types: &scope.store_param_types,
            },
        )
    }
}

/// Record `event`'s caller contract at the current reached prefix (before its
/// guard is consulted). `nested` invocations must also establish its domains.
pub(in crate::verify::harness) fn record_event_call_obligations(
    ctx: &StepEncodingCtx<'_>,
    event: &IRSystemAction,
    step_params: &HashMap<String, SmtValue>,
    scope: &StepScopeMetadata,
) -> Result<(), String> {
    crate::verify::call_domains::record_operation_contract(
        &format!("{}::{}", scope.owning_system_name, event.name),
        ctx.depth > 0,
        &event.param_domains,
        &event.preconditions,
        event_input_domain(ctx.pool, ctx.vctx, event, ctx.step, step_params)?,
        |expr| encode_event_predicate(ctx.pool, ctx.vctx, expr, ctx.step, step_params, scope),
    )
}

fn attach_macro_return_values(
    ctx: &StepEncodingCtx<'_>,
    scope: &StepScopeMetadata,
    ret: Option<&IRExpr>,
    step_params: &HashMap<String, SmtValue>,
    branches: &mut [MacroBranch],
) -> Result<(), String> {
    let Some(ret) = ret else {
        return Ok(());
    };
    for branch in branches {
        let params = merged_branch_params(step_params, &branch.locals);
        attach_macro_return_value(ctx, scope, ret, params, branch)?;
    }
    Ok(())
}

fn attach_macro_return_value(
    ctx: &StepEncodingCtx<'_>,
    scope: &StepScopeMetadata,
    ret: &IRExpr,
    params: HashMap<String, SmtValue>,
    branch: &mut MacroBranch,
) -> Result<(), String> {
    let value_ctx = macro_value_slot_ctx(ctx, scope, params);
    let (value, constraints) = try_encode_macro_value_expr(&value_ctx, ret, ctx.step)?;
    if !constraints.is_empty() {
        let mut parts = vec![branch.formula.clone()];
        parts.extend(constraints);
        let refs: Vec<&Bool> = parts.iter().collect();
        branch.formula = smt::bool_and(&refs);
    }
    branch.return_value = Some(value);
    Ok(())
}

fn macro_value_slot_ctx<'a>(
    ctx: &'a StepEncodingCtx<'a>,
    scope: &'a StepScopeMetadata,
    params: HashMap<String, SmtValue>,
) -> SlotEncodeCtx<'a> {
    SlotEncodeCtx {
        pool: ctx.pool,
        vctx: ctx.vctx,
        entity: "",
        slot: 0,
        params,
        bindings: HashMap::new(),
        system_name: &scope.owning_system_name,
        entity_param_types: &scope.entity_param_types,
        store_param_types: &scope.store_param_types,
    }
}

pub(in crate::verify::harness) fn step_scope_metadata(
    all_systems: &[IRSystem],
    event: &IRSystemAction,
) -> StepScopeMetadata {
    // A shared command name does not identify its declaring system. Prefer
    // declaration identity; the name fallback serves synthetic test actions.
    let owning_system = all_systems
        .iter()
        .find(|s| s.actions.iter().any(|st| std::ptr::eq(st, event)))
        .or_else(|| {
            all_systems
                .iter()
                .find(|s| s.actions.iter().any(|st| st.name == event.name))
        });
    // abide-audit: allow-silent-fallback -- empty collection/string is the documented neutral value for this path
    let owning_system_name = owning_system.map(|s| s.name.clone()).unwrap_or_default();
    let entity_param_types: HashMap<String, String> = event
        .params
        .iter()
        // abide-audit: allow-silent-fallback -- iterator intentionally projects supported variants and drops nonmatching shapes
        .filter_map(|p| match &p.ty {
            IRType::Entity { name } => Some((p.name.clone(), name.clone())),
            _ => None,
        })
        .collect();
    let store_param_types: HashMap<String, String> = owning_system
        .map(|s| {
            s.store_params
                .iter()
                .map(|p| (p.name.clone(), p.entity_type.clone()))
                .collect()
        })
        // abide-audit: allow-silent-fallback -- empty collection/string is the documented neutral value for this path
        .unwrap_or_default();
    StepScopeMetadata {
        owning_system_name,
        entity_param_types,
        store_param_types,
    }
}

pub(super) fn merged_branch_params(
    step_params: &HashMap<String, SmtValue>,
    locals: &HashMap<String, SmtValue>,
) -> HashMap<String, SmtValue> {
    let mut params = step_params.clone();
    params.extend(locals.clone());
    params
}

pub(super) fn fresh_smt_value(prefix: &str, ty: &IRType) -> Result<SmtValue, String> {
    Ok({
        match ty {
            IRType::Bool => smt::bool_var(prefix),
            IRType::Real => smt::real_var(prefix),
            IRType::Float => smt::float_var(prefix),
            IRType::Int | IRType::Identity => smt::int_var(prefix),
            _ => walkers::dynamic_to_smt_value(smt::dynamic_fresh(
                prefix,
                &smt::ir_type_to_sort(ty)?,
            )),
        }
    })
}

pub(crate) fn try_encode_macro_value_expr(
    ctx: &SlotEncodeCtx<'_>,
    expr: &IRExpr,
    step: usize,
) -> Result<(SmtValue, Vec<Bool>), String> {
    match expr {
        IRExpr::Choose {
            var, predicate, ty, ..
        } => {
            let fresh = fresh_smt_value(&format!("choose_{var}_t{step}"), ty)?;
            let mut constraints = Vec::new();
            if let Some(pred) = predicate {
                let mut pred_params = ctx.params.clone();
                pred_params.insert(var.clone(), fresh.clone());
                pred_params.insert("$".to_owned(), fresh.clone());
                let pred_ctx = SlotEncodeCtx {
                    pool: ctx.pool,
                    vctx: ctx.vctx,
                    entity: ctx.entity,
                    slot: ctx.slot,
                    params: pred_params,
                    bindings: ctx.bindings.clone(),
                    system_name: ctx.system_name,
                    entity_param_types: ctx.entity_param_types,
                    store_param_types: ctx.store_param_types,
                };
                constraints.push(try_encode_slot_expr(&pred_ctx, pred, step)?.to_bool()?);
            }
            Ok((fresh, constraints))
        }
        IRExpr::Ctor {
            enum_name,
            ctor,
            args,
            ..
        } if !args.is_empty() => {
            let Some(dt) = ctx.vctx.adt_sorts.get(enum_name) else {
                return Ok((try_encode_slot_expr(ctx, expr, step)?, Vec::new()));
            };
            let Some(variant) = dt
                .variants
                .iter()
                .find(|variant| smt::func_decl_name(&variant.constructor) == ctor.as_str())
            else {
                return Ok((try_encode_slot_expr(ctx, expr, step)?, Vec::new()));
            };
            let declared_names: Vec<String> =
                variant.accessors.iter().map(smt::func_decl_name).collect();
            let args_map: HashMap<&str, &IRExpr> = args
                .iter()
                .map(|(name, expr)| (name.as_str(), expr))
                .collect();
            for (field_name, _) in args {
                if !declared_names.iter().any(|name| name == field_name) {
                    return Err(format!(
                        "unknown field '{field_name}' in constructor '{ctor}' of '{enum_name}'"
                    ));
                }
            }

            let mut constraints = Vec::new();
            let mut z3_args: Vec<smt::Dynamic> = Vec::new();
            for name in &declared_names {
                let Some(field_expr) = args_map.get(name.as_str()) else {
                    return Err(format!(
                        "constructor '{ctor}' of '{enum_name}' is missing field '{name}'"
                    ));
                };
                let (value, mut field_constraints) =
                    try_encode_macro_value_expr(ctx, field_expr, step)?;
                constraints.append(&mut field_constraints);
                z3_args.push(value.to_dynamic());
            }
            let refs: Vec<&smt::Dynamic> = z3_args.iter().collect();
            let result = smt::func_decl_apply(&variant.constructor, &refs);
            Ok((walkers::dynamic_to_smt_value(result), constraints))
        }
        IRExpr::App { .. } => {
            let Some((enum_name, ctor, args)) = decompose_macro_ctor_app(expr) else {
                return Ok((try_encode_slot_expr(ctx, expr, step)?, Vec::new()));
            };
            let Some(dt) = ctx.vctx.adt_sorts.get(enum_name) else {
                return Ok((try_encode_slot_expr(ctx, expr, step)?, Vec::new()));
            };
            let Some(variant) = dt
                .variants
                .iter()
                .find(|variant| smt::func_decl_name(&variant.constructor) == ctor)
            else {
                return Err(format!("unknown constructor '{ctor}' of '{enum_name}'"));
            };
            if variant.accessors.len() != args.len() {
                return Err(format!(
                    "constructor '{ctor}' of '{enum_name}' expects {} argument(s), got {}",
                    variant.accessors.len(),
                    args.len()
                ));
            }

            let mut constraints = Vec::new();
            let mut z3_args: Vec<smt::Dynamic> = Vec::new();
            for arg in args {
                let (value, mut arg_constraints) = try_encode_macro_value_expr(ctx, arg, step)?;
                constraints.append(&mut arg_constraints);
                z3_args.push(value.to_dynamic());
            }
            let refs: Vec<&smt::Dynamic> = z3_args.iter().collect();
            let result = smt::func_decl_apply(&variant.constructor, &refs);
            Ok((walkers::dynamic_to_smt_value(result), constraints))
        }
        IRExpr::Let { bindings, body, .. } => {
            let mut params = ctx.params.clone();
            let mut constraints = Vec::new();
            for binding in bindings {
                let bind_ctx = SlotEncodeCtx {
                    pool: ctx.pool,
                    vctx: ctx.vctx,
                    entity: ctx.entity,
                    slot: ctx.slot,
                    params: params.clone(),
                    bindings: ctx.bindings.clone(),
                    system_name: ctx.system_name,
                    entity_param_types: ctx.entity_param_types,
                    store_param_types: ctx.store_param_types,
                };
                let (value, cs) = try_encode_macro_value_expr(&bind_ctx, &binding.expr, step)?;
                constraints.extend(cs);
                params.insert(binding.name.clone(), value);
            }
            let body_ctx = SlotEncodeCtx {
                pool: ctx.pool,
                vctx: ctx.vctx,
                entity: ctx.entity,
                slot: ctx.slot,
                params,
                bindings: ctx.bindings.clone(),
                system_name: ctx.system_name,
                entity_param_types: ctx.entity_param_types,
                store_param_types: ctx.store_param_types,
            };
            let (value, mut body_constraints) = try_encode_macro_value_expr(&body_ctx, body, step)?;
            constraints.append(&mut body_constraints);
            Ok((value, constraints))
        }
        IRExpr::IfElse {
            cond,
            then_body,
            else_body,
            ..
        } => {
            let cond_bool = try_encode_slot_expr(ctx, cond, step)?.to_bool()?;
            let (then_val, then_constraints) =
                crate::verify::call_domains::with_guard(cond_bool.clone(), || {
                    try_encode_macro_value_expr(ctx, then_body, step)
                })?;
            let else_expr = else_body
                .as_ref()
                .ok_or_else(|| "macro-step return if/else requires an else branch".to_owned())?;
            let (else_val, else_constraints) =
                crate::verify::call_domains::with_guard(smt::bool_not(&cond_bool), || {
                    try_encode_macro_value_expr(ctx, else_expr, step)
                })?;
            let result = smt::smt_ite(&cond_bool, &then_val, &else_val);
            let mut constraints = Vec::new();
            for c in then_constraints {
                constraints.push(smt::bool_implies(&cond_bool, &c));
            }
            let not_cond = smt::bool_not(&cond_bool);
            for c in else_constraints {
                constraints.push(smt::bool_implies(&not_cond, &c));
            }
            Ok((result, constraints))
        }
        IRExpr::Match {
            scrutinee, arms, ..
        } => {
            let (scrut, mut constraints) = try_encode_macro_value_expr(ctx, scrutinee, step)?;
            let mut arm_conds = Vec::new();
            let mut encoded = Vec::new();
            let mut remaining = smt::bool_const(true);
            for arm in arms {
                let mut arm_env = ctx.params.clone();
                encode::bind_pattern_vars(&arm.pattern, &scrut, &mut arm_env, ctx.vctx)?;
                let arm_ctx = SlotEncodeCtx {
                    pool: ctx.pool,
                    vctx: ctx.vctx,
                    entity: ctx.entity,
                    slot: ctx.slot,
                    params: arm_env,
                    bindings: ctx.bindings.clone(),
                    system_name: ctx.system_name,
                    entity_param_types: ctx.entity_param_types,
                    store_param_types: ctx.store_param_types,
                };
                let mut arm_cond =
                    encode::encode_pattern_cond(&scrut, &arm.pattern, &HashMap::new(), ctx.vctx)?;
                if let Some(guard) = &arm.guard {
                    let reachable = smt::bool_and(&[&remaining, &arm_cond]);
                    let guard_bool = crate::verify::call_domains::with_guard(reachable, || {
                        try_encode_slot_expr(&arm_ctx, guard, step)
                    })?
                    .to_bool()?;
                    arm_cond = smt::bool_and(&[&arm_cond, &guard_bool]);
                }
                arm_cond = smt::bool_and(&[&remaining, &arm_cond]);
                remaining = smt::bool_and(&[&remaining, &smt::bool_not(&arm_cond)]);
                arm_conds.push(arm_cond.clone());
                let (arm_val, arm_constraints) =
                    crate::verify::call_domains::with_guard(arm_cond.clone(), || {
                        try_encode_macro_value_expr(&arm_ctx, &arm.body, step)
                    })?;
                encoded.push((arm_cond.clone(), arm_val));
                for c in arm_constraints {
                    constraints.push(smt::bool_implies(&arm_cond, &c));
                }
            }
            if arm_conds.is_empty() {
                return Err("macro-step return match has no arms".to_owned());
            }
            let cond_refs: Vec<&Bool> = arm_conds.iter().collect();
            constraints.push(smt::bool_or(&cond_refs));
            let mut result: Option<SmtValue> = None;
            for (condition, value) in encoded.into_iter().rev() {
                result = Some(match result {
                    Some(other) => smt::smt_ite(&condition, &value, &other),
                    None => value,
                });
            }
            Ok((result.expect("non-empty arms"), constraints))
        }
        _ => Ok((try_encode_slot_expr(ctx, expr, step)?, Vec::new())),
    }
}

fn decompose_macro_ctor_app(expr: &IRExpr) -> Option<(&str, &str, Vec<&IRExpr>)> {
    let (head, args) = expr.application_parts();
    let IRExpr::Ctor {
        enum_name,
        ctor,
        args: named_args,
        ..
    } = head
    else {
        return None;
    };
    if !named_args.is_empty() {
        return None;
    }
    Some((enum_name, ctor, args))
}

pub(super) struct MacroActionCtx<'a> {
    step: StepEncodingCtx<'a>,
    step_params: &'a HashMap<String, SmtValue>,
    owning_system_name: &'a str,
    entity_param_types: &'a HashMap<String, String>,
    store_param_types: &'a HashMap<String, String>,
    var_to_entity: &'a HashMap<String, String>,
}

pub(super) fn try_apply_macro_action(
    ctx: &MacroActionCtx<'_>,
    action: &IRAction,
    branches: Vec<MacroBranch>,
) -> Result<Vec<MacroBranch>, String> {
    let step_params = ctx.step_params;

    let mut next = Vec::new();
    for branch in branches {
        let params = merged_branch_params(step_params, &branch.locals);
        match action {
            IRAction::UpdateGroup { .. } => {
                return Err("explicit update groups require the staged encoder".into())
            }
            IRAction::Choose {
                var,
                entity,
                filter,
                ops,
            } => {
                apply_macro_choose(
                    ctx,
                    MacroChooseAction {
                        var,
                        entity,
                        filter,
                        ops,
                    },
                    &branch,
                    &params,
                    &mut next,
                )?;
            }
            IRAction::ForAll { .. } => {
                return Err(
                    "macro-step commands do not yet support for blocks in command bodies"
                        .to_owned(),
                );
            }
            IRAction::Create { entity, fields, .. } => {
                apply_macro_create(ctx, entity, fields, &branch, &params, &mut next)?;
            }
            IRAction::ExprStmt { expr } => {
                apply_macro_expr_stmt(ctx, expr, &branch, params, &mut next)?;
            }
            IRAction::Apply {
                target,
                transition,
                args,
                refs: apply_refs,
            } => {
                apply_macro_apply(
                    ctx,
                    MacroApplyAction {
                        target,
                        transition,
                        args,
                        refs: apply_refs,
                    },
                    &branch,
                    &params,
                    &mut next,
                )?;
            }
            IRAction::CrossCall {
                system,
                command,
                args,
            } => {
                apply_macro_cross_call(ctx, system, command, args, &branch, &params, &mut next)?;
            }
            IRAction::LetCrossCall {
                name,
                system,
                command,
                args,
            } => {
                apply_macro_let_cross_call(
                    ctx,
                    MacroLetCrossCall {
                        name,
                        system,
                        command,
                        args,
                    },
                    &branch,
                    &params,
                    &mut next,
                )?;
            }
            IRAction::Match { scrutinee, arms } => {
                apply_macro_match(ctx, scrutinee, arms, &branch, &params, &mut next)?;
            }
        }
    }
    Ok(next)
}

#[derive(Clone, Copy)]
struct MacroChooseAction<'a> {
    var: &'a str,
    entity: &'a str,
    filter: &'a IRExpr,
    ops: &'a [IRAction],
}

#[derive(Clone, Copy)]
struct MacroApplyAction<'a> {
    target: &'a str,
    transition: &'a str,
    args: &'a [IRExpr],
    refs: &'a [String],
}

struct MacroLetCrossCall<'a> {
    name: &'a str,
    system: &'a str,
    command: &'a str,
    args: &'a [IRExpr],
}

fn apply_macro_choose(
    ctx: &MacroActionCtx<'_>,
    choose: MacroChooseAction<'_>,
    branch: &MacroBranch,
    params: &HashMap<String, SmtValue>,
    next: &mut Vec<MacroBranch>,
) -> Result<(), String> {
    let n_slots = ctx.step.pool.slots_for(choose.entity);
    let entity_ir = ctx.step.entities.iter().find(|e| e.name == *choose.entity);
    for slot in 0..n_slots {
        next.push(encode_macro_choose_slot(
            ctx, choose, branch, params, entity_ir, slot, n_slots,
        )?);
    }
    Ok(())
}

fn encode_macro_choose_slot(
    ctx: &MacroActionCtx<'_>,
    choose: MacroChooseAction<'_>,
    branch: &MacroBranch,
    params: &HashMap<String, SmtValue>,
    entity_ir: Option<&IREntity>,
    slot: usize,
    n_slots: usize,
) -> Result<MacroBranch, String> {
    let pool = ctx.step.pool;
    let step = ctx.step.step;
    let mut slot_ctx = macro_action_slot_ctx(ctx, choose.entity, slot, params.clone());
    bind_scene_candidate(&mut slot_ctx, choose.var);
    let mut conjuncts = vec![branch.formula.clone()];
    if let Some(SmtValue::Bool(active)) = pool.active_at(choose.entity, slot, step) {
        conjuncts.push(active.clone());
    }
    conjuncts.push(try_encode_slot_expr(&slot_ctx, choose.filter, step)?.to_bool()?);

    let mut touched = branch.touched.clone();
    let mut slot_has_action = false;
    let mut nested_touched = HashSet::new();
    let mut nested_extern_calls = Vec::new();
    if let Some(ent_ir) = entity_ir {
        encode_macro_choose_ops(
            ctx,
            choose,
            &slot_ctx,
            ent_ir,
            &mut ChooseSlotState {
                conjuncts: &mut conjuncts,
                touched: &mut touched,
                nested_touched: &mut nested_touched,
                nested_extern_calls: &mut nested_extern_calls,
                slot_has_action: &mut slot_has_action,
            },
        )?;
        if !slot_has_action {
            conjuncts.extend(choose_slot_frame_self(pool, ent_ir, slot, step)?);
        }
        conjuncts.extend(frame_entity_slots_except(pool, ent_ir, slot, step));
    }

    touched.extend(nested_touched);
    for slot in 0..n_slots {
        touched.insert((choose.entity.to_owned(), slot));
    }
    Ok(MacroBranch {
        formula: and_all(conjuncts),
        touched,
        locals: branch.locals.clone(),
        return_value: branch.return_value.clone(),
        extern_calls: {
            let mut extern_calls = branch.extern_calls.clone();
            extern_calls.extend(nested_extern_calls);
            extern_calls
        },
    })
}

struct ChooseSlotState<'a> {
    conjuncts: &'a mut Vec<Bool>,
    touched: &'a mut HashSet<(String, usize)>,
    nested_touched: &'a mut HashSet<(String, usize)>,
    nested_extern_calls: &'a mut Vec<ExternCall>,
    slot_has_action: &'a mut bool,
}

fn encode_macro_choose_ops(
    ctx: &MacroActionCtx<'_>,
    choose: MacroChooseAction<'_>,
    slot_ctx: &SlotEncodeCtx<'_>,
    entity_ir: &IREntity,
    state: &mut ChooseSlotState<'_>,
) -> Result<(), String> {
    if let Some(formula) =
        encode_bound_updates(slot_ctx, entity_ir, choose.var, choose.ops, ctx.step.step)?
    {
        state.conjuncts.push(formula);
        *state.slot_has_action = true;
        state
            .touched
            .insert((choose.entity.to_owned(), slot_ctx.slot));
        return Ok(());
    }
    for op in choose.ops {
        match op {
            IRAction::Apply {
                target,
                transition,
                args,
                refs: apply_refs,
            } if target == choose.var => {
                if let Some(trans) = entity_ir
                    .transitions
                    .iter()
                    .find(|transition_ir| transition_ir.name == *transition)
                {
                    let action_params =
                        try_build_apply_params(slot_ctx, trans, args, apply_refs, ctx.step.step)?;
                    state.conjuncts.push(try_encode_action(
                        ctx.step.pool,
                        ctx.step.vctx,
                        entity_ir,
                        trans,
                        slot_ctx.slot,
                        ctx.step.step,
                        &action_params,
                    )?);
                    *state.slot_has_action = true;
                    state
                        .touched
                        .insert((choose.entity.to_owned(), slot_ctx.slot));
                }
            }
            _ => {
                let (nested_f, nested_slots, nested_extern_calls) = try_encode_nested_op(
                    NestedOpCtx {
                        pool: ctx.step.pool,
                        vctx: ctx.step.vctx,
                        entities: ctx.step.entities,
                        all_systems: ctx.step.all_systems,
                        bound_var: choose.var,
                        bound_ent_name: choose.entity,
                        bound_entity_ir: entity_ir,
                        bound_slot: slot_ctx.slot,
                        step: ctx.step.step,
                        base_params: &slot_ctx.params,
                        depth: ctx.step.depth,
                        outer_bindings: &[],
                    },
                    op,
                )?;
                state.conjuncts.extend(nested_f);
                state.nested_touched.extend(nested_slots);
                state.nested_extern_calls.extend(nested_extern_calls);
            }
        }
    }
    Ok(())
}

fn choose_slot_frame_self(
    pool: &SlotPool,
    entity: &IREntity,
    slot: usize,
    step: usize,
) -> Result<Vec<Bool>, String> {
    let mut conjuncts = Vec::new();
    for field in &entity.fields {
        if let (Some(curr), Some(next_val)) = (
            pool.field_at(&entity.name, slot, &field.name, step),
            pool.field_at(&entity.name, slot, &field.name, step + 1),
        ) {
            conjuncts.push(smt::smt_eq(curr, next_val)?);
        }
    }
    if let (Some(SmtValue::Bool(act_curr)), Some(SmtValue::Bool(act_next))) = (
        pool.active_at(&entity.name, slot, step),
        pool.active_at(&entity.name, slot, step + 1),
    ) {
        conjuncts.push(smt::bool_eq(act_next, act_curr));
    }
    Ok(conjuncts)
}

fn apply_macro_create(
    ctx: &MacroActionCtx<'_>,
    entity: &str,
    fields: &[crate::ir::types::IRCreateField],
    branch: &MacroBranch,
    params: &HashMap<String, SmtValue>,
    next: &mut Vec<MacroBranch>,
) -> Result<(), String> {
    let entity_ir = ctx.step.entities.iter().find(|e| e.name == *entity);
    let create_fields: Vec<(String, IRExpr)> = fields
        .iter()
        .map(|field| (field.name.clone(), field.value.clone()))
        .collect();
    let create = try_encode_create(
        ctx.step.pool,
        ctx.step.vctx,
        entity,
        entity_ir,
        &create_fields,
        ctx.step.step,
        params,
    )?;
    let mut touched = branch.touched.clone();
    for slot in 0..ctx.step.pool.slots_for(entity) {
        touched.insert((entity.to_owned(), slot));
    }
    next.push(MacroBranch {
        formula: branch_and(branch, create),
        touched,
        locals: branch.locals.clone(),
        return_value: branch.return_value.clone(),
        extern_calls: branch.extern_calls.clone(),
    });
    Ok(())
}

fn apply_macro_expr_stmt(
    ctx: &MacroActionCtx<'_>,
    expr: &IRExpr,
    branch: &MacroBranch,
    params: HashMap<String, SmtValue>,
    next: &mut Vec<MacroBranch>,
) -> Result<(), String> {
    let expr_ctx = macro_action_slot_ctx(ctx, "", 0, params);
    let expr_bool = try_encode_action_expr_stmt(&expr_ctx, expr, ctx.step.step)?;
    next.push(MacroBranch {
        formula: branch_and(branch, expr_bool),
        touched: branch.touched.clone(),
        locals: branch.locals.clone(),
        return_value: branch.return_value.clone(),
        extern_calls: branch.extern_calls.clone(),
    });
    Ok(())
}

fn apply_macro_apply(
    ctx: &MacroActionCtx<'_>,
    apply: MacroApplyAction<'_>,
    branch: &MacroBranch,
    params: &HashMap<String, SmtValue>,
    next: &mut Vec<MacroBranch>,
) -> Result<(), String> {
    let ent = resolve_macro_apply_entity(ctx, apply.target, apply.transition)?;
    let trans = ent
        .transitions
        .iter()
        .find(|transition| transition.name == *apply.transition)
        .ok_or_else(|| {
            format!(
                "Apply transition not found in macro-step: entity={}, transition={}",
                ent.name, apply.transition
            )
        })?;
    let target_param_eq = event_param_is_entity(apply.target, ctx.entity_param_types)
        .then(|| params.get(apply.target))
        .flatten();
    // A selected receiver is already a literal slot. Encoding every other
    // receiver would only add branches guarded by unequal integer literals.
    let capacity = ctx.step.pool.slots_for(&ent.name);
    let literal_slot = match target_param_eq {
        Some(SmtValue::Int(id)) => id.as_i64(),
        _ => None,
    };
    let slots = if let Some(id) = literal_slot {
        let Ok(slot) = usize::try_from(id) else {
            return Ok(());
        };
        if slot >= capacity {
            return Ok(());
        }
        slot..slot + 1
    } else {
        0..capacity
    };
    for slot in slots {
        next.push(encode_macro_apply_slot(
            ctx,
            MacroApplySlot {
                entity: ent,
                transition: trans,
                slot,
                target_param_eq,
            },
            apply,
            branch,
            params,
        )?);
    }
    Ok(())
}

struct MacroApplySlot<'a> {
    entity: &'a IREntity,
    transition: &'a IRTransition,
    slot: usize,
    target_param_eq: Option<&'a SmtValue>,
}

fn resolve_macro_apply_entity<'a>(
    ctx: &'a MacroActionCtx<'_>,
    target: &str,
    transition: &str,
) -> Result<&'a IREntity, String> {
    resolve_apply_entity(ctx.step.entities, ctx.var_to_entity, target, transition)
        .ok_or_else(|| {
            format!(
                "Apply target resolution failed in macro-step: target={target}, transition={transition}"
            )
        })
}

fn encode_macro_apply_slot(
    ctx: &MacroActionCtx<'_>,
    slot: MacroApplySlot<'_>,
    apply: MacroApplyAction<'_>,
    branch: &MacroBranch,
    params: &HashMap<String, SmtValue>,
) -> Result<MacroBranch, String> {
    let apply_ctx = macro_action_slot_ctx(ctx, &slot.entity.name, slot.slot, params.clone());
    let selected = if let Some(identity) = slot.target_param_eq {
        smt::smt_eq(
            identity,
            &smt::int_val(
                i64::try_from(slot.slot)
                    .map_err(|_| "receiver slot exceeds identity representation")?,
            ),
        )?
    } else {
        smt::bool_const(true)
    };
    // Selection is a prefix condition, not a condition that may be attached
    // only after recording obligations from every possible receiver.
    let guard = smt::bool_and(&[&branch.formula, &selected]);
    let formula = crate::verify::call_domains::with_guard(guard, || {
        let action_params = try_build_apply_params(
            &apply_ctx,
            slot.transition,
            apply.args,
            apply.refs,
            ctx.step.step,
        )?;
        try_encode_action(
            ctx.step.pool,
            ctx.step.vctx,
            slot.entity,
            slot.transition,
            slot.slot,
            ctx.step.step,
            &action_params,
        )
    })?;
    let parts = vec![branch.formula.clone(), selected, formula];
    let mut touched = branch.touched.clone();
    // This branch updates exactly one receiver. Branch and global framing
    // preserve the remaining slots, including members selected by other branches.
    touched.insert((slot.entity.name.clone(), slot.slot));
    Ok(MacroBranch {
        formula: and_all(parts),
        touched,
        locals: branch.locals.clone(),
        return_value: branch.return_value.clone(),
        extern_calls: branch.extern_calls.clone(),
    })
}

fn apply_macro_cross_call(
    ctx: &MacroActionCtx<'_>,
    system: &str,
    command: &str,
    args: &[IRExpr],
    branch: &MacroBranch,
    params: &HashMap<String, SmtValue>,
    next: &mut Vec<MacroBranch>,
) -> Result<(), String> {
    let call_branches = try_encode_macro_call(ctx, system, command, args, params)?;
    for call_branch in call_branches {
        next.push(branch_with_macro_call(
            branch,
            &call_branch,
            branch.locals.clone(),
        ));
    }
    Ok(())
}

fn apply_macro_let_cross_call(
    ctx: &MacroActionCtx<'_>,
    call: MacroLetCrossCall<'_>,
    branch: &MacroBranch,
    params: &HashMap<String, SmtValue>,
    next: &mut Vec<MacroBranch>,
) -> Result<(), String> {
    let call_branches = try_encode_macro_call(ctx, call.system, call.command, call.args, params)?;
    for call_branch in call_branches {
        let Some(value) = call_branch.return_value.clone() else {
            return Err(format!(
                "macro-step binding requires `{}::{}` to return a value",
                call.system, call.command
            ));
        };
        let mut locals = branch.locals.clone();
        locals.insert(call.name.to_owned(), value);
        next.push(branch_with_macro_call(branch, &call_branch, locals));
    }
    Ok(())
}

fn apply_macro_match(
    ctx: &MacroActionCtx<'_>,
    scrutinee: &crate::ir::types::IRActionMatchScrutinee,
    arms: &[crate::ir::types::IRActionMatchArm],
    branch: &MacroBranch,
    params: &HashMap<String, SmtValue>,
    next: &mut Vec<MacroBranch>,
) -> Result<(), String> {
    let call_branches = macro_match_scrutinee_branches(ctx, scrutinee, branch, params)?;
    for call_branch in call_branches {
        let Some(scrut) = call_branch.return_value.clone() else {
            return Err("macro-step match requires a returned command outcome".to_owned());
        };
        for arm in arms {
            next.extend(macro_match_arm_branches(
                ctx,
                arm,
                branch,
                &call_branch,
                &scrut,
                params,
            )?);
        }
    }
    Ok(())
}

fn macro_match_scrutinee_branches(
    ctx: &MacroActionCtx<'_>,
    scrutinee: &crate::ir::types::IRActionMatchScrutinee,
    branch: &MacroBranch,
    params: &HashMap<String, SmtValue>,
) -> Result<Vec<MacroBranch>, String> {
    match scrutinee {
        crate::ir::types::IRActionMatchScrutinee::Var { name } => {
            let Some(value) = branch.locals.get(name).cloned() else {
                return Err(format!(
                    "macro-step match references unknown local `{name}`"
                ));
            };
            Ok(vec![MacroBranch {
                formula: smt::bool_const(true),
                touched: HashSet::new(),
                locals: HashMap::from([(name.clone(), value.clone())]),
                return_value: Some(value),
                extern_calls: branch.extern_calls.clone(),
            }])
        }
        crate::ir::types::IRActionMatchScrutinee::CrossCall {
            system,
            command,
            args,
        } => try_encode_macro_call(ctx, system, command, args, params),
    }
}

fn macro_match_arm_branches(
    ctx: &MacroActionCtx<'_>,
    arm: &crate::ir::types::IRActionMatchArm,
    branch: &MacroBranch,
    call_branch: &MacroBranch,
    scrut: &SmtValue,
    params: &HashMap<String, SmtValue>,
) -> Result<Vec<MacroBranch>, String> {
    let arm_locals = macro_match_arm_locals(ctx, arm, branch, scrut)?;
    let arm_cond = macro_match_arm_condition(ctx, arm, scrut, params, &arm_locals)?;
    let mut arm_branches = vec![MacroBranch {
        formula: and_all(vec![
            branch.formula.clone(),
            call_branch.formula.clone(),
            arm_cond.clone(),
        ]),
        touched: {
            let mut touched = branch.touched.clone();
            touched.extend(call_branch.touched.clone());
            touched
        },
        locals: arm_locals,
        return_value: branch.return_value.clone(),
        extern_calls: {
            let mut extern_calls = branch.extern_calls.clone();
            extern_calls.extend(call_branch.extern_calls.clone());
            extern_calls
        },
    }];
    // A div/mod in this arm's body is only evaluated when the arm is selected
    // (its pattern matches and any arm guard holds), so guard obligations
    // recorded while encoding the body by the arm condition — a divisor in a
    // non-taken match arm is not falsely flagged.
    crate::verify::property::push_harness_div_guard(arm_cond);
    let body_result = (|| {
        let mut branches = arm_branches;
        for nested in &arm.body {
            branches = try_apply_macro_action(ctx, nested, branches)?;
        }
        Ok::<Vec<MacroBranch>, String>(branches)
    })();
    crate::verify::property::pop_harness_div_guard();
    arm_branches = body_result?;
    for outcome in &mut arm_branches {
        encode::restore_pattern_bindings(&branch.locals, &arm.pattern, &mut outcome.locals);
    }
    Ok(arm_branches)
}

fn macro_match_arm_locals(
    ctx: &MacroActionCtx<'_>,
    arm: &crate::ir::types::IRActionMatchArm,
    branch: &MacroBranch,
    scrut: &SmtValue,
) -> Result<HashMap<String, SmtValue>, String> {
    let mut arm_locals = branch.locals.clone();
    encode::bind_pattern_vars(&arm.pattern, scrut, &mut arm_locals, ctx.step.vctx)?;
    Ok(arm_locals)
}

fn macro_match_arm_condition(
    ctx: &MacroActionCtx<'_>,
    arm: &crate::ir::types::IRActionMatchArm,
    scrut: &SmtValue,
    params: &HashMap<String, SmtValue>,
    arm_locals: &HashMap<String, SmtValue>,
) -> Result<Bool, String> {
    let mut arm_cond =
        encode::encode_pattern_cond(scrut, &arm.pattern, &HashMap::new(), ctx.step.vctx)?;
    if let Some(guard) = &arm.guard {
        let guard_ctx = macro_action_slot_ctx(ctx, "", 0, merged_branch_params(params, arm_locals));
        let guard_bool = try_encode_slot_expr(&guard_ctx, guard, ctx.step.step)?.to_bool()?;
        arm_cond = smt::bool_and(&[&arm_cond, &guard_bool]);
    }
    Ok(arm_cond)
}

fn macro_action_slot_ctx<'a>(
    ctx: &'a MacroActionCtx<'a>,
    entity: &'a str,
    slot: usize,
    params: HashMap<String, SmtValue>,
) -> SlotEncodeCtx<'a> {
    SlotEncodeCtx {
        pool: ctx.step.pool,
        vctx: ctx.step.vctx,
        entity,
        slot,
        params,
        bindings: HashMap::new(),
        system_name: ctx.owning_system_name,
        entity_param_types: ctx.entity_param_types,
        store_param_types: ctx.store_param_types,
    }
}

fn branch_with_macro_call(
    branch: &MacroBranch,
    call_branch: &MacroBranch,
    locals: HashMap<String, SmtValue>,
) -> MacroBranch {
    let mut touched = branch.touched.clone();
    touched.extend(call_branch.touched.clone());
    MacroBranch {
        formula: and_all(vec![branch.formula.clone(), call_branch.formula.clone()]),
        touched,
        locals,
        return_value: branch.return_value.clone(),
        extern_calls: {
            let mut extern_calls = branch.extern_calls.clone();
            extern_calls.extend(call_branch.extern_calls.clone());
            extern_calls
        },
    }
}

fn branch_and(branch: &MacroBranch, formula: Bool) -> Bool {
    and_all(vec![branch.formula.clone(), formula])
}

fn and_all(parts: Vec<Bool>) -> Bool {
    let refs: Vec<&Bool> = parts.iter().collect();
    smt::bool_and(&refs)
}

pub(super) fn event_param_is_entity(
    target: &str,
    entity_param_types: &HashMap<String, String>,
) -> bool {
    entity_param_types.contains_key(target)
}

pub(super) fn try_encode_macro_call(
    ctx: &MacroActionCtx<'_>,
    target_system: &str,
    command_name: &str,
    cross_args: &[IRExpr],
    params: &HashMap<String, SmtValue>,
) -> Result<Vec<MacroBranch>, String> {
    let pool = ctx.step.pool;
    let vctx = ctx.step.vctx;
    let all_systems = ctx.step.all_systems;
    let step = ctx.step.step;

    let Some(target_sys) = all_systems.iter().find(|s| s.name == *target_system) else {
        return Err(format!(
            "CrossCall target system not found: {target_system}"
        ));
    };
    let matching_steps: Vec<_> = target_sys
        .actions
        .iter()
        .filter(|s| s.name == *command_name)
        .collect();
    let arg_ctx = SlotEncodeCtx {
        pool,
        vctx,
        entity: "",
        slot: 0,
        params: params.clone(),
        bindings: HashMap::new(),
        system_name: ctx.owning_system_name,
        entity_param_types: ctx.entity_param_types,
        store_param_types: ctx.store_param_types,
    };
    let mut branches = Vec::new();
    for target_step in &matching_steps {
        if target_step.params.len() != cross_args.len() {
            continue;
        }
        let mut cross_params = HashMap::new();
        let mut arg_values = Vec::new();
        for (target_param, arg_expr) in target_step.params.iter().zip(cross_args.iter()) {
            let val = try_encode_slot_expr(&arg_ctx, arg_expr, step)?;
            arg_values.push(val.clone());
            cross_params.insert(target_param.name.clone(), val);
        }
        let cross_ctx = StepEncodingCtx {
            depth: ctx.step.depth + 1,
            ..ctx.step
        };
        let mut call_branches =
            try_encode_step_branches_dispatch(&cross_ctx, target_step, Some(cross_params))?;
        if is_extern_boundary_system(target_sys) {
            let call = extern_call_from_params(
                target_system,
                command_name,
                &target_step.params,
                arg_values,
            );
            for branch in &mut call_branches {
                branch.extern_calls.push(call.clone());
            }
        }
        branches.extend(call_branches);
    }
    if branches.is_empty() {
        return Err(format!(
            "CrossCall target command not found: {target_system}::{command_name}"
        ));
    }
    Ok(branches)
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn collect_step_prefix_obligations(
    pool: &SlotPool,
    vctx: &VerifyContext,
    entities: &[IREntity],
    systems: &[IRSystem],
    event: &IRSystemAction,
    step: usize,
    params: Option<HashMap<String, SmtValue>>,
) -> Result<Vec<crate::verify::call_domains::Obligation>, String> {
    let ctx = StepEncodingCtx {
        pool,
        vctx,
        entities,
        all_systems: systems,
        step,
        depth: 0,
    };
    sequential::prefix_obligations(
        &ctx,
        event,
        params.map_or_else(|| build_step_params(&event.params, step, vctx), Ok)?,
    )
}

use super::*;

#[test]
fn transfer_replay_rejects_a_changed_debit_receiver() {
    let ir = lower_source_file(
        "transfer.ab",
        include_str!("../../../../abide/tests/fixtures/same-type-transfer.ab"),
    );
    let verify = &ir.verifies[0];
    let result = check_verify_block(
        &ir,
        &VerifyContext::from_ir(&ir),
        &defenv::DefEnv::from_ir(&ir),
        verify,
        &short_solver_regression_config(),
    );
    let witness = result.operational_witness().unwrap();
    let actual = replay_counterexample_witness(&ir, verify, witness);
    assert!(actual.checked && actual.property_violated, "{actual:?}");
    let mut changed = serde_json::to_value(witness).unwrap();
    // The full-depth witness may stutter before the first transfer.
    let transitions = changed["behavior"]["transitions"].as_array_mut().unwrap();
    let transfer = transitions
        .iter_mut()
        .find(|step| step["observations"][0]["name"] != "stutter")
        .expect("a stutter alone cannot change the balance");
    let command = &mut transfer["atomic_steps"][0];
    assert_eq!(command["system"], "Bank");
    assert_eq!(command["command"], "move");
    let debit = &mut command["params"][0];
    assert_eq!(debit["name"], "a");
    assert_eq!(debit["value"]["value"]["entity"], "Acct");
    let slot = &mut debit["value"]["value"]["slot"];
    *slot = serde_json::json!(1 - slot.as_u64().unwrap());
    let forged = serde_json::from_value(changed).unwrap();
    assert!(!replay_counterexample_witness(&ir, verify, &forged).checked);
}

#[test]
fn mixed_nested_receiver_witness_replays_integer_call_arguments() {
    let source = include_str!("../../../tests/fixtures/adversarial/mixed_nested_receivers.ab");
    let ir = lower_source_file("nested.ab", source);
    let vctx = VerifyContext::from_ir(&ir);
    let defs = defenv::DefEnv::from_ir(&ir);
    let result = check_verify_block(
        &ir,
        &vctx,
        &defs,
        &ir.verifies[0],
        &short_solver_regression_config(),
    );
    let witness = result
        .operational_witness()
        .expect("reachable cross-receiver result");
    let report = replay_counterexample_witness(&ir, &ir.verifies[0], witness);
    assert!(report.checked && report.property_violated, "{report:?}");
    for mutant in [
        source.replace("amount == 2", "amount == 1"),
        source.replace("counter.value' = item.x + 1", "counter.value' = 0"),
    ] {
        let ir = lower_source_file("mutant.ab", &mutant);
        assert!(!replay_counterexample_witness(&ir, &ir.verifies[0], witness).checked);
    }
}

#[test]
fn mixed_update_alias_witness_agrees_with_explicit_execution() {
    let ir = lower_source_file(
        "alias.ab",
        include_str!("../../../tests/fixtures/adversarial/mixed_entity_alias.ab"),
    );
    let vctx = VerifyContext::from_ir(&ir);
    let defs = defenv::DefEnv::from_ir(&ir);
    let result = check_verify_block(
        &ir,
        &vctx,
        &defs,
        &ir.verifies[0],
        &short_solver_regression_config(),
    );
    let witness = result
        .operational_witness()
        .expect("reachable state through alias");
    let report = replay_counterexample_witness(&ir, &ir.verifies[0], witness);
    assert!(report.checked && report.property_violated, "{report:?}");
}

#[test]
fn mixed_update_groups_replay_simultaneously_between_calls() {
    let ir = lower_source_file(
        "mixed.ab",
        include_str!("../../../tests/fixtures/adversarial/mixed_entity_updates.ab"),
    );
    let vctx = VerifyContext::from_ir(&ir);
    let defs = defenv::DefEnv::from_ir(&ir);
    let result = check_verify_block(
        &ir,
        &vctx,
        &defs,
        &ir.verifies[0],
        &short_solver_regression_config(),
    );
    let witness = result
        .operational_witness()
        .expect("reachable mixed update");
    let report = replay_counterexample_witness(&ir, &ir.verifies[0], witness);
    assert!(report.checked && report.property_violated, "{report:?}");
    let contradictory = lower_source_file(
        "contradictory.ab",
        &include_str!("../../../tests/fixtures/adversarial/mixed_entity_updates.ab")
            .replace("i.x' = i.y", "i.x' = i.y; i.x' = 1"),
    );
    assert!(
        !replay_counterexample_witness(&contradictory, &contradictory.verifies[0], witness).checked
    );
}

#[test]
fn proc_replay_rejects_forged_outcomes_and_out_of_order_steps() {
    let model = include_str!("../../../../../examples/task-scheduler/processes/model.ab");
    let workflow = include_str!("../../../../../examples/task-scheduler/processes/completion.ab");
    let source = format!(
        "{model}\n{}",
        workflow
            .lines()
            .filter(|line| !line.starts_with("module ")
                && !line.starts_with("include ")
                && !line.starts_with("use "))
            .collect::<Vec<_>>()
            .join("\n")
    );
    let ir = lower_source_file("workflow.ab", &source);
    let vctx = VerifyContext::from_ir(&ir);
    let defs = defenv::DefEnv::from_ir(&ir);
    for verify in &ir.verifies[1..] {
        let result =
            check_verify_block(&ir, &vctx, &defs, verify, &short_solver_regression_config());
        let witness = result
            .operational_witness()
            .expect("reachable workflow outcome");
        assert!(replay_counterexample_witness(&ir, verify, witness).checked);
        let mut mutations = 0;
        for (index, state) in witness.behavior().states().iter().enumerate() {
            for (slot, entity) in state.entity_slots() {
                if !entity.active() {
                    continue;
                }
                for (changed, value) in entity.fields() {
                    if !changed.starts_with("outcome__") {
                        continue;
                    }
                    let op::WitnessValue::Bool(value) = value else {
                        panic!("Boolean outcome");
                    };
                    let mut replacement = op::EntityState::builder(true);
                    for (field, original) in entity.fields() {
                        replacement = replacement.field(
                            field,
                            if field == changed {
                                op::WitnessValue::Bool(!value)
                            } else {
                                original.clone()
                            },
                        );
                    }
                    let corrupted = replace_witness_slot(witness, index, slot, replacement.build());
                    assert!(
                        !replay_counterexample_witness(&ir, verify, &corrupted).checked,
                        "accepted {changed} at {index}"
                    );
                    mutations += 1;
                }
            }
        }
        assert!(mutations > 0);
        let behavior = witness.behavior();
        // A valid bounded witness can end with stuttering. Move an actual
        // workflow node before creation, independent of that solver choice.
        let start = behavior
            .transitions()
            .iter()
            .flat_map(|transition| transition.atomic_steps())
            .next()
            .expect("workflow invocation")
            .command();
        let last = behavior
            .transitions()
            .iter()
            .flat_map(|transition| transition.atomic_steps())
            .rev()
            .find(|step| step.command() != start)
            .expect("workflow node after invocation");
        let mut transitions = behavior.transitions().to_vec();
        transitions[0] = op::Transition::builder()
            .atomic_step(
                op::AtomicStep::builder(
                    op::AtomicStepId::new("corrupted-first-step").unwrap(),
                    last.system(),
                    last.command(),
                )
                .build()
                .unwrap(),
            )
            .build()
            .unwrap();
        let corrupted = op::OperationalWitness::counterexample(
            op::Behavior::from_parts(behavior.states().to_vec(), transitions).unwrap(),
        )
        .unwrap();
        assert!(!replay_counterexample_witness(&ir, verify, &corrupted).checked);
    }
}

#[test]
fn proc_replay_validates_initial_steps_frames_and_completion() {
    let ir = lower_source_file(
        "proc_replay.ab",
        r"
entity Item { done: bool = false; fixed: bool = false; action finish() = { done' = true; } }
system Child(items: Store<Item>) {
  command finish() = { choose i: Item where true { i.finish(); } }
}
program Root(items: Store<Item>) {
  let child = Child { items: items };
  proc run() { finish = child.finish(); }
}
verify reachable [depth: 2] {
  assume { store items: Item[1]; let root = Root { items: items }; proc root.run[0..1]; }
  assert always all i: Item | not i.done;
}",
    );
    let vctx = VerifyContext::from_ir(&ir);
    let defs = defenv::DefEnv::from_ir(&ir);
    let result = check_verify_block(
        &ir,
        &vctx,
        &defs,
        &ir.verifies[0],
        &short_solver_regression_config(),
    );
    let witness = result.operational_witness().expect("reachable completion");
    let replay = replay_counterexample_witness(&ir, &ir.verifies[0], witness);
    assert!(replay.checked && replay.property_violated, "{replay:?}");
    // Every active Boolean field, including generated completion state, is
    // independently checked at every recorded state. This includes initial
    // constraints, the unchanged frame and the called action's actual update.
    for (index, state) in witness.behavior().states().iter().enumerate() {
        for (slot, entity) in state.entity_slots() {
            if !entity.active() {
                continue;
            }
            for (changed, value) in entity.fields() {
                let op::WitnessValue::Bool(value) = value else {
                    continue;
                };
                let mut replacement = op::EntityState::builder(true);
                for (field, original) in entity.fields() {
                    replacement = replacement.field(
                        field,
                        if field == changed {
                            op::WitnessValue::Bool(!value)
                        } else {
                            original.clone()
                        },
                    );
                }
                let corrupted = replace_witness_slot(witness, index, slot, replacement.build());
                assert!(
                    !replay_counterexample_witness(&ir, &ir.verifies[0], &corrupted).checked,
                    "accepted changed {changed} at {index}"
                );
            }
        }
    }
}

#[test]
fn real_external_replay_validates_exact_arguments_outcomes_and_call_count() {
    let ir = lower_source_file(
        "real_extern.ab",
        r"extern Quote { command quote(value: real) -> real; may quote { return value; return -value; } }
system Client { dep Quote; x: real = 0.0; command step(value: real) when value == 1.0 / 3.0 = { let answer = Quote::quote(value); x' = answer; } }
verify exact [depth: 1] { assume { let client = Client {}; stutter; } assert always (x == 0.0); }",
    );
    let state = |x: &str| {
        op::State::builder()
            .system_field("Client", "x", op::WitnessValue::Real(x.to_owned()))
            .build()
    };
    for (next, allowed) in [("1/3", true), ("-1/3", true), ("1/4", false)] {
        for (argument, count) in [("(/ 1.0 3.0)", 1), ("2/3", 1), ("1/3", 0), ("1/3", 2)] {
            let mut transition = op::Transition::builder().atomic_step(
                op::AtomicStep::builder(op::AtomicStepId::new("step").unwrap(), "Client", "step")
                    .param(
                        op::Binding::new("value", op::WitnessValue::Real("1/3".to_owned()))
                            .unwrap(),
                    )
                    .build()
                    .unwrap(),
            );
            for _ in 0..count {
                transition =
                    transition.observation(super::super::walkers::extern_call_observation(
                        "Quote",
                        "quote",
                        &[op::WitnessValue::Real(argument.to_owned())],
                    ));
            }
            let witness = op::OperationalWitness::counterexample(
                op::Behavior::from_parts(
                    vec![state("0.0"), state(next)],
                    vec![transition.build().unwrap()],
                )
                .unwrap(),
            )
            .unwrap();
            let report = replay_counterexample_witness(&ir, &ir.verifies[0], &witness);
            let accepted = allowed && argument == "(/ 1.0 3.0)" && count == 1;
            assert_eq!(
                report.checked, accepted,
                "{next}/{argument}/{count}: {report:?}"
            );
            assert_eq!(report.property_violated, accepted, "{report:?}");
        }
    }
}

#[test]
fn real_initial_replay_validates_constraints_defaults_and_each_slot() {
    for (initializer, value, accepted) in [
        ("", "1/3", true),
        ("where $ > 0.0", "(/ 1.0 3.0)", true),
        ("where $ > 0.0", "-1/3", false),
        ("= 0.5", "1/3", false),
        ("", "(root-obj (+ (^ x 2) (- 2)) 2)", false),
        ("where $ * $ == 0.0", "100000000000000000000", false),
    ] {
        let ir = lower_source_file(
            "initial.ab",
            &format!(
                r"system Numbers {{ x: real {initializer}; command stay() = {{}} }}
verify exact [depth: 1] {{ assume {{ let n = Numbers {{}}; stutter; }} assert always (x == 0.0); }}"
            ),
        );
        let state = op::State::builder()
            .system_field("Numbers", "x", op::WitnessValue::Real(value.to_owned()))
            .build();
        let witness = op::OperationalWitness::counterexample(
            op::Behavior::from_parts(vec![state], vec![]).unwrap(),
        )
        .unwrap();
        let report = replay_counterexample_witness(&ir, &ir.verifies[0], &witness);
        assert_eq!(
            report.checked, accepted,
            "{initializer}/{value}: {report:?}"
        );
        assert_eq!(report.property_violated, accepted, "{report:?}");
    }
    for prefix in ["", "assume "] {
        let ir = lower_source_file(
            "initial_slots.ab",
            &format!(
                r"entity Cell {{ x: real; }} system Numbers(cells: Store<Cell>) {{ command stay() = {{}} }}
verify exact [depth: 1] {{ assume {{ store cells: Cell[2]; let n = Numbers {{ cells: cells }}; {prefix}all c: Cell | c.x > 0.0; stutter; }} assert always (all c: Cell | c.x == 0.0); }}"
            ),
        );
        for (second, accepted) in [("2/3", true), ("-2/3", false)] {
            let mut state = op::State::builder();
            for (slot, value) in ["1/3", second].iter().enumerate() {
                state = state.entity_slot(
                    op::EntitySlotRef::new("Cell", slot),
                    op::EntityState::builder(true)
                        .field("x", op::WitnessValue::Real((*value).to_owned()))
                        .build(),
                );
            }
            let witness = op::OperationalWitness::counterexample(
                op::Behavior::from_parts(vec![state.build()], vec![]).unwrap(),
            )
            .unwrap();
            let report = replay_counterexample_witness(&ir, &ir.verifies[0], &witness);
            assert_eq!(report.checked, accepted, "{prefix}/{second}: {report:?}");
        }
    }
}

#[test]
fn replay_rejects_a_root_call_with_a_false_precondition() {
    for (clause, accepted) in [
        ("requires value > 0.0", true),
        ("when value < 0.0", false),
        ("requires value < 0.0", false),
    ] {
        let ir = lower_source_file(
            "root.ab",
            &r"system Numbers { x: real = 0.0; command set(value: real) CLAUSE = { x' = value; } }
verify exact [depth: 1] { assume { let n = Numbers {}; stutter; } assert always (x == 0.0); }"
                .replace("CLAUSE", clause),
        );
        let state = |x: &str| {
            op::State::builder()
                .system_field("Numbers", "x", op::WitnessValue::Real(x.to_owned()))
                .build()
        };
        let atomic =
            op::AtomicStep::builder(op::AtomicStepId::new("step").unwrap(), "Numbers", "set")
                .param(op::Binding::new("value", op::WitnessValue::Real("1.0".into())).unwrap())
                .build()
                .unwrap();
        let transition = op::Transition::builder()
            .atomic_step(atomic)
            .build()
            .unwrap();
        let witness = op::OperationalWitness::counterexample(
            op::Behavior::from_parts(vec![state("0.0"), state("1.0")], vec![transition]).unwrap(),
        )
        .unwrap();
        let report = replay_counterexample_witness(&ir, &ir.verifies[0], &witness);
        assert_eq!(report.checked, accepted, "{clause}: {report:?}");
        assert_eq!(report.property_violated, accepted, "{clause}: {report:?}");
    }
}

#[test]
fn real_parameter_replay_checks_supplied_inputs_and_guards() {
    let ir = lower_source_file(
        "real_input.ab",
        r"system Numbers { x: real = 0.0; command set(value: real) when value > 0.0 = { x' = value; } }
verify exact [depth: 1] { assume { let n = Numbers {}; stutter; } assert always (x == 0.0); }",
    );
    let state = |x: &str| {
        op::State::builder()
            .system_field("Numbers", "x", op::WitnessValue::Real(x.to_owned()))
            .build()
    };
    let real = |x: &str| op::WitnessValue::Real(x.to_owned());
    for (command, name, value, next, accepted) in [
        ("set", "value", Some(real("(/ 1.0 3.0)")), "1/3", true),
        ("set", "value", Some(real("1/3")), "1/2", false),
        ("set", "value", Some(real("-1/3")), "-1/3", false),
        (
            "set",
            "value",
            Some(op::WitnessValue::Bool(true)),
            "1/3",
            false,
        ),
        ("set", "value", Some(op::WitnessValue::Int(1)), "1.0", false),
        ("set", "wrong", Some(real("1/3")), "1/3", false),
        ("set", "value", None, "1/3", false),
        ("unknown", "value", Some(real("1/3")), "1/3", false),
        (
            "set",
            "value",
            Some(real("(root-obj (+ (^ x 2) (- 2)) 2)")),
            "1/3",
            false,
        ),
    ] {
        let mut atomic =
            op::AtomicStep::builder(op::AtomicStepId::new("step").unwrap(), "Numbers", command);
        if let Some(value) = value {
            atomic = atomic.param(op::Binding::new(name, value).unwrap());
        }
        let transition = op::Transition::builder()
            .atomic_step(atomic.build().unwrap())
            .build()
            .unwrap();
        let witness = op::OperationalWitness::counterexample(
            op::Behavior::from_parts(vec![state("0.0"), state(next)], vec![transition]).unwrap(),
        )
        .unwrap();
        let report = replay_counterexample_witness(&ir, &ir.verifies[0], &witness);
        assert_eq!(
            report.checked, accepted,
            "{command}/{name}/{next}: {report:?}"
        );
        assert_eq!(report.property_violated, accepted, "{report:?}");
    }
}

#[test]
fn exact_real_replay_property_execution_error_is_not_success() {
    let ir = lower_source_file(
        "real_resource.ab",
        r"system Numbers { x: real = 100000000000000000000.0; command stay() = {} }
verify large [depth: 1] { assume { let n = Numbers {}; stutter; } assert always (x * x == 0.0); }",
    );
    let state = op::State::builder()
        .system_field(
            "Numbers",
            "x",
            op::WitnessValue::Real("100000000000000000000".to_owned()),
        )
        .build();
    let witness = op::OperationalWitness::counterexample(
        op::Behavior::from_parts(vec![state], vec![]).unwrap(),
    )
    .unwrap();
    let report = replay_counterexample_witness(&ir, &ir.verifies[0], &witness);
    assert!(!report.checked && !report.property_violated, "{report:?}");
    assert!(report.error.unwrap().contains("resource limit"));

    let ir = lower_source_file(
        "real_successor_resource.ab",
        r"system Numbers { x: real = 1.0; command grow() = { x' = 100000000000000000000.0; } }
verify large [depth: 1] { assume { let n = Numbers {}; stutter; } assert always (x * x == 1.0); }",
    );
    let state = |x: &str| {
        op::State::builder()
            .system_field("Numbers", "x", op::WitnessValue::Real(x.to_owned()))
            .build()
    };
    let transition = op::Transition::builder()
        .atomic_step(
            op::AtomicStep::builder(op::AtomicStepId::new("grow").unwrap(), "Numbers", "grow")
                .build()
                .unwrap(),
        )
        .build()
        .unwrap();
    let witness = op::OperationalWitness::counterexample(
        op::Behavior::from_parts(
            vec![state("1"), state("100000000000000000000")],
            vec![transition],
        )
        .unwrap(),
    )
    .unwrap();
    let report = replay_counterexample_witness(&ir, &ir.verifies[0], &witness);
    assert!(!report.checked && !report.property_violated, "{report:?}");
    let error = report.error.unwrap();
    assert!(
        error.contains("after witness transition 0") && error.contains("resource limit"),
        "{error}"
    );
}

#[test]
fn float_replay_rejects_wrong_zero_frame_and_invalid_nan() {
    let source = r"system Numbers { x: float = -0.0f; fixed: float = 0.0f / 0.0f; command step() = { x' = -x; } }
verify signs [depth: 1] { assume { let n = Numbers {}; stutter; } assert always (1.0f / x < 0.0f); }";
    let ir = lower_source_file("float_replay.ab", source);
    let state = |x: &str, fixed: &str| {
        op::State::builder()
            .system_field("Numbers", "x", op::WitnessValue::Float(x.into()))
            .system_field("Numbers", "fixed", op::WitnessValue::Float(fixed.into()))
            .build()
    };
    for (initial, next, fixed, accepted) in [
        ("-0", "0", "NaN", true),
        ("-0.0", "0.0", "NaN", true),
        ("0", "0", "NaN", false),
        ("-0", "-0", "NaN", false),
        ("-0", "0", "0", false),
        ("-0", "0", "bad", false),
    ] {
        let step = op::Transition::builder()
            .atomic_step(
                op::AtomicStep::builder(op::AtomicStepId::new("step").unwrap(), "Numbers", "step")
                    .build()
                    .unwrap(),
            )
            .build()
            .unwrap();
        let witness = op::OperationalWitness::counterexample(
            op::Behavior::from_parts(vec![state(initial, "NaN"), state(next, fixed)], vec![step])
                .unwrap(),
        )
        .unwrap();
        let replay = replay_counterexample_witness(&ir, &ir.verifies[0], &witness);
        assert_eq!(
            replay.checked, accepted,
            "{initial}/{next}/{fixed}: {replay:?}"
        );
        assert_eq!(replay.property_violated, accepted, "{replay:?}");
    }
}

#[test]
fn exact_real_replay_validates_initial_update_frame_and_property() {
    let source = r"system Numbers { x: real = 0.5; fixed: real = 7.0; command step() when x > 0.0 = { x' = x - 1.0 / 3.0; } }
verify exact [depth: 1] { assume { let n = Numbers {}; stutter; } assert always (x == 0.5); }";
    let ir = lower_source_file("real_replay.ab", source);
    let state = |x: &str, fixed: &str| {
        op::State::builder()
            .system_field("Numbers", "x", op::WitnessValue::Real(x.to_owned()))
            .system_field("Numbers", "fixed", op::WitnessValue::Real(fixed.to_owned()))
            .build()
    };
    let transition = op::Transition::builder()
        .atomic_step(
            op::AtomicStep::builder(op::AtomicStepId::new("step").unwrap(), "Numbers", "step")
                .build()
                .unwrap(),
        )
        .build()
        .unwrap();
    for (initial, next, fixed, accepted) in [
        ("0.5", "1/6", "7", true),
        ("(/ 1.0 2.0)", "(/ 2.0 12.0)", "7.0", true),
        ("0.25", "1/6", "7", false),
        ("0.5", "0.2", "7", false),
        ("0.5", "1/6", "8", false),
        ("0.5", "(root-obj (+ (^ x 2) (- 2)) 2)", "7", false),
    ] {
        let witness = op::OperationalWitness::counterexample(
            op::Behavior::from_parts(
                vec![state(initial, "7.0"), state(next, fixed)],
                vec![transition.clone()],
            )
            .unwrap(),
        )
        .unwrap();
        let replay = replay_counterexample_witness(&ir, &ir.verifies[0], &witness);
        assert_eq!(
            replay.checked, accepted,
            "{initial}/{next}/{fixed}: {replay:?}"
        );
        assert_eq!(replay.property_violated, accepted, "{replay:?}");
        if accepted {
            let safe = lower_source_file(
                "real_safe.ab",
                &source.replace("assert always (x == 0.5)", "assert always (x >= 0.0)"),
            );
            let replay = replay_counterexample_witness(&safe, &safe.verifies[0], &witness);
            assert!(replay.checked && !replay.property_violated, "{replay:?}");
        }
    }
}

#[test]
fn owning_identity_smt_traces_replay_and_reject_identity_corruption() {
    use crate::verify::solver::{set_active_solver_family, SolverFamily};
    let ir = lower_source_file(
        "owning_identity_replay.ab",
        include_str!("../../../tests/fixtures/adversarial/owning_identity_replay.ab"),
    );
    for family in [SolverFamily::Z3, SolverFamily::Cvc5] {
        set_active_solver_family(family).unwrap();
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        // Exercise the SMT producer directly: finite-state dispatch can otherwise
        // generate an explicit witness and bypass the faulty extraction boundary.
        for verify in &ir.verifies {
            let result =
                check_verify_block(&ir, &vctx, &defs, verify, &short_solver_regression_config());
            let witness = result
                .operational_witness()
                .expect("concrete counterexample");
            let replay = replay_counterexample_witness(&ir, verify, witness);
            assert!(replay.checked && replay.property_violated, "{replay:?}");
            if verify.name == "issued_ticket" {
                let active_tickets = |state: &op::State| {
                    state
                        .entity_slots()
                        .iter()
                        .filter(|(slot, entity)| slot.entity() == "Ticket" && entity.active())
                        .count()
                };
                assert_eq!(active_tickets(&witness.behavior().states()[0]), 0);
                assert_eq!(active_tickets(&witness.behavior().states()[1]), 1);
                // Create-slot annotations are optional; the command and exact
                // population change establish creation, and replay checks it.
                assert_eq!(
                    witness.behavior().transitions()[0].atomic_steps()[0].command(),
                    "issue"
                );
            }
            for (index, state) in witness.behavior().states().iter().enumerate() {
                for (slot, entity) in state.entity_slots() {
                    if !entity.active() || !entity.fields().contains_key("key") {
                        continue;
                    }
                    assert_eq!(
                        entity.fields()["key"],
                        op::WitnessValue::Identity(format!("{}#{}", slot.entity(), slot.slot()))
                    );
                    // Another allocated identity, an out-of-range identity, and
                    // a raw SMT label must never be accepted as interchangeable.
                    let other = match (slot.entity(), slot.slot()) {
                        ("Ticket", 0) => "Ticket#1",
                        ("Ticket", _) => "Ticket#0",
                        _ => "Ticket#1",
                    };
                    for wrong in [other, "Ticket#99", "0"] {
                        let mut replacement = op::EntityState::builder(true);
                        for (field, value) in entity.fields() {
                            replacement = replacement.field(
                                field,
                                if field == "key" {
                                    op::WitnessValue::Identity(wrong.to_owned())
                                } else {
                                    value.clone()
                                },
                            );
                        }
                        let corrupted =
                            replace_witness_slot(witness, index, slot, replacement.build());
                        let replay = replay_counterexample_witness(&ir, verify, &corrupted);
                        assert!(!replay.checked, "accepted {wrong} at {slot:?}: {replay:?}");
                    }
                }
            }
        }
    }
    set_active_solver_family(SolverFamily::Z3).unwrap();
}

#[test]
fn replay_executes_called_extern_outcomes_and_checks_observed_arguments() {
    let ir = lower_source_file(
        "extern_replay.ab",
        include_str!("../../../tests/fixtures/adversarial/extern_replay.ab"),
    );
    for accepted in [true, false] {
        for observations in [
            vec!["Gateway::decide(7)"],
            vec![],
            vec!["Gateway::decide(8)"],
            vec!["Gateway::decide(7)", "Gateway::decide(7)"],
        ] {
            let mut transition = op::Transition::builder().atomic_step(
                op::AtomicStep::builder(op::AtomicStepId::new("call").unwrap(), "Client", "work")
                    .build()
                    .unwrap(),
            );
            transition = transition.observation(
                op::TransitionObservation::new(
                    "saw",
                    op::WitnessValue::String("Gateway::notify(3)".to_owned()),
                )
                .unwrap(),
            );
            for observed in &observations {
                transition = transition.observation(
                    op::TransitionObservation::new(
                        "saw",
                        op::WitnessValue::String((*observed).to_owned()),
                    )
                    .unwrap(),
                );
            }
            let state = |value| {
                op::State::builder()
                    .system_field("Client", "accepted", op::WitnessValue::Bool(value))
                    .build()
            };
            let witness = op::OperationalWitness::counterexample(
                op::Behavior::from_parts(
                    vec![state(false), state(accepted)],
                    vec![transition.build().unwrap()],
                )
                .unwrap(),
            )
            .unwrap();
            let report = replay_counterexample_witness(&ir, &ir.verifies[0], &witness);
            assert_eq!(
                report.checked,
                observations == ["Gateway::decide(7)"],
                "{observations:?}: {report:?}"
            );
            if report.checked {
                assert_eq!(report.property_violated, accepted);
            }
        }
    }
}

fn two_slot_choose_witness() -> (IRProgram, op::OperationalWitness) {
    let source = include_str!("../../../../abide/tests/fixtures/shortest_counterexample.ab")
        .replace("depth: 4", "depth: 1")
        .replace("Flag[1..1]", "Flag[2..2]")
        .replace("activate {f0}", "activate {f0, f1}");
    let ir = lower_source_file("choose_two.ab", &source);
    let state = |second_status: &str| {
        let mut state = op::State::builder();
        for (slot, status) in [(0, "Ok"), (1, second_status)] {
            state = state.entity_slot(
                op::EntitySlotRef::new("Flag", slot),
                op::EntityState::builder(true)
                    .field(
                        "status",
                        op::WitnessValue::EnumVariant {
                            enum_name: "Status".to_owned(),
                            variant: status.to_owned(),
                            fields: Default::default(),
                        },
                    )
                    .build(),
            );
        }
        state.build()
    };
    let transition = op::Transition::builder()
        .atomic_step(
            op::AtomicStep::builder(
                op::AtomicStepId::new("0:Flags::fail_one#1").unwrap(),
                "Flags",
                "fail_one",
            )
            .step_name("fail_one#1")
            .build()
            .unwrap(),
        )
        .build()
        .unwrap();
    let witness = op::OperationalWitness::counterexample(
        op::Behavior::from_parts(vec![state("Ok"), state("Bad")], vec![transition]).unwrap(),
    )
    .unwrap();
    (ir, witness)
}

#[test]
fn choice_completion_uses_successor_to_select_nonzero_slot() {
    let (ir, witness) = two_slot_choose_witness();
    assert!(!replay_counterexample_witness(&ir, &ir.verifies[0], &witness).checked);
    let completed =
        explicit::complete_counterexample_choices(&ir, &ir.verifies[0], witness.clone());
    let before = &witness.behavior().transitions()[0].atomic_steps()[0];
    let after = &completed.behavior().transitions()[0].atomic_steps()[0];
    assert_eq!(
        after.choices(),
        &[op::Choice::Choose {
            binder: "f".to_owned(),
            selected: op::EntitySlotRef::new("Flag", 1),
        }]
    );
    assert_eq!(after.id(), before.id());
    assert_eq!(after.step_name(), before.step_name());
    assert_eq!(completed.behavior().states(), witness.behavior().states());
    let replay = replay_counterexample_witness(&ir, &ir.verifies[0], &completed);
    assert!(replay.checked && replay.property_violated, "{replay:?}");
}

#[test]
fn choice_completion_preserves_fabricated_bindings_for_replay_to_reject() {
    let (ir, witness) = two_slot_choose_witness();
    let corrupted = replace_first_choices(
        &witness,
        vec![op::Choice::Choose {
            binder: "f".to_owned(),
            selected: op::EntitySlotRef::new("Flag", 0),
        }],
    );
    let completed =
        explicit::complete_counterexample_choices(&ir, &ir.verifies[0], corrupted.clone());
    assert_eq!(completed, corrupted);
    assert!(!replay_counterexample_witness(&ir, &ir.verifies[0], &completed).checked);
}

#[test]
fn choice_completion_requires_a_matching_successor() {
    let (ir, witness) = two_slot_choose_witness();
    let behavior = witness.behavior();
    let corrupted = op::OperationalWitness::counterexample(
        op::Behavior::from_parts(
            vec![behavior.states()[0].clone(), behavior.states()[0].clone()],
            behavior.transitions().to_vec(),
        )
        .unwrap(),
    )
    .unwrap();
    let completed =
        explicit::complete_counterexample_choices(&ir, &ir.verifies[0], corrupted.clone());
    assert_eq!(
        completed, corrupted,
        "no partial reconstruction without a valid successor"
    );
    assert!(!replay_counterexample_witness(&ir, &ir.verifies[0], &completed).checked);
}

fn nondet_creation_witness() -> (IRProgram, op::OperationalWitness) {
    let ir = lower_source_file(
        "nondet_replay.ab",
        include_str!("../../../tests/fixtures/adversarial/nondet_replay.ab"),
    );
    let results = verify_all(
        &ir,
        &VerifyConfig {
            bounded_only: true,
            ..short_solver_regression_config()
        },
    );
    assert_eq!(results.len(), 1);
    let witness = results[0]
        .operational_witness()
        .expect("explicit creation counterexample")
        .clone();
    let replay = replay_counterexample_witness(&ir, &ir.verifies[0], &witness);
    assert!(replay.checked && replay.property_violated, "{replay:?}");
    (ir, witness)
}

fn replace_witness_slot(
    witness: &op::OperationalWitness,
    index: usize,
    slot: &op::EntitySlotRef,
    replacement: op::EntityState,
) -> op::OperationalWitness {
    let behavior = witness.behavior();
    let original = &behavior.states()[index];
    let mut state = op::State::builder();
    for (key, value) in original.entity_slots() {
        state = state.entity_slot(
            key.clone(),
            if key == slot {
                replacement.clone()
            } else {
                value.clone()
            },
        );
    }
    for (system, fields) in original.system_fields() {
        for (field, value) in fields {
            state = state.system_field(system, field, value.clone());
        }
    }
    let mut states = behavior.states().to_vec();
    states[index] = state.build();
    op::OperationalWitness::counterexample(
        op::Behavior::from_parts(states, behavior.transitions().to_vec())
            .expect("same trace topology"),
    )
    .expect("counterexample envelope")
}

fn ticket_state(active: bool) -> op::EntityState {
    op::EntityState::builder(active)
        .field(
            "status",
            op::WitnessValue::EnumVariant {
                enum_name: "Status".to_owned(),
                variant: "Closed".to_owned(),
                fields: Default::default(),
            },
        )
        .field("weight", op::WitnessValue::Int(71))
        .build()
}

fn assert_replay_ignores_inactive_placeholders(index: usize) {
    let (ir, witness) = nondet_creation_witness();
    let ticket = op::EntitySlotRef::new("Ticket", 0);
    assert!(!witness.behavior().states()[index].entity_slots()[&ticket].active());
    let changed = replace_witness_slot(&witness, index, &ticket, ticket_state(false));
    assert_ne!(
        changed.behavior().states()[index],
        witness.behavior().states()[index]
    );
    let replay = replay_counterexample_witness(&ir, &ir.verifies[0], &changed);
    assert!(replay.checked && replay.property_violated, "{replay:?}");
    assert_eq!(replay.steps, 1);
}

#[test]
fn replay_ignores_inactive_initial_placeholder_values() {
    assert_replay_ignores_inactive_placeholders(0);
}

#[test]
fn replay_ignores_inactive_successor_placeholder_values() {
    assert_replay_ignores_inactive_placeholders(1);
}

fn replace_first_choices(
    witness: &op::OperationalWitness,
    choices: Vec<op::Choice>,
) -> op::OperationalWitness {
    let behavior = witness.behavior();
    let atomic = &behavior.transitions()[0].atomic_steps()[0];
    assert!(atomic.params().is_empty());
    assert!(atomic.result().is_none());
    let mut replacement =
        op::AtomicStep::builder(atomic.id().clone(), atomic.system(), atomic.command());
    for choice in choices {
        replacement = replacement.choice(choice);
    }
    let transition = op::Transition::builder()
        .atomic_step(replacement.build().expect("valid creation step"))
        .build()
        .expect("valid transition");
    op::OperationalWitness::counterexample(
        op::Behavior::from_parts(behavior.states().to_vec(), vec![transition])
            .expect("same one-step topology"),
    )
    .expect("counterexample envelope")
}

#[test]
fn replay_accepts_creation_without_redundant_slot_annotation() {
    let (ir, witness) = nondet_creation_witness();
    assert!(matches!(
        witness.behavior().transitions()[0].atomic_steps()[0].choices(),
        [op::Choice::Create { .. }]
    ));
    // The symbolic witness names the command and carries the complete successor
    // state, but omits the explicit engine's redundant allocation annotation.
    let changed = replace_first_choices(&witness, vec![]);
    let replay = replay_counterexample_witness(&ir, &ir.verifies[0], &changed);
    assert!(replay.checked && replay.property_violated, "{replay:?}");
}

#[test]
fn replay_rejects_fabricated_active_slots_and_missing_fields() {
    let (ir, witness) = nondet_creation_witness();
    for index in [0, 1] {
        for replacement in [ticket_state(true), op::EntityState::builder(false).build()] {
            let changed = replace_witness_slot(
                &witness,
                index,
                &op::EntitySlotRef::new("Ticket", 0),
                replacement,
            );
            let replay = replay_counterexample_witness(&ir, &ir.verifies[0], &changed);
            assert!(!replay.checked, "invalid slot at state {index}: {replay:?}");
        }
    }
}

#[test]
fn replay_rejects_false_allocation_annotations_and_uncreated_successors() {
    let (ir, witness) = nondet_creation_witness();
    let wrong_annotation = replace_first_choices(
        &witness,
        vec![op::Choice::Create {
            created: op::EntitySlotRef::new("Ticket", 0),
        }],
    );
    let replay = replay_counterexample_witness(&ir, &ir.verifies[0], &wrong_annotation);
    assert!(!replay.checked, "false allocation annotation: {replay:?}");

    let op::Choice::Create { created } =
        &witness.behavior().transitions()[0].atomic_steps()[0].choices()[0]
    else {
        panic!("expected allocation");
    };
    let initial = witness.behavior().states()[0].entity_slots()[created].clone();
    let no_annotation = replace_first_choices(&witness, vec![]);
    let no_creation = replace_witness_slot(&no_annotation, 1, created, initial);
    let replay = replay_counterexample_witness(&ir, &ir.verifies[0], &no_creation);
    assert!(
        !replay.checked,
        "command must actually create its entity: {replay:?}"
    );
}

#[test]
fn replay_still_requires_choose_bindings() {
    let ir = lower_fixture("shortest_counterexample.ab");
    let results = verify_all(
        &ir,
        &VerifyConfig {
            bounded_only: true,
            ..short_solver_regression_config()
        },
    );
    let witness = results[0].operational_witness().expect("counterexample");
    assert!(matches!(
        witness.behavior().transitions()[0].atomic_steps()[0].choices(),
        [op::Choice::Choose { .. }]
    ));
    let no_binding = replace_first_choices(witness, vec![]);
    let replay = replay_counterexample_witness(&ir, &ir.verifies[0], &no_binding);
    assert!(!replay.checked, "missing choose binding: {replay:?}");
}

#[test]
fn bmc_counterexample_replay_metadata_accepts_valid_operational_trace() {
    let ir = lower_fixture("shortest_counterexample.ab");
    let results = verify_all(
        &ir,
        &VerifyConfig {
            bounded_only: true,
            ..VerifyConfig::default()
        },
    );
    assert_eq!(results.len(), 1);

    let VerificationResult::Counterexample {
        replay: Some(replay),
        ..
    } = &results[0]
    else {
        panic!(
            "expected counterexample with replay metadata, got {}",
            results[0]
        );
    };

    assert!(replay.checked, "valid operational trace should replay");
    assert!(
        replay.property_violated,
        "replay should confirm property violation"
    );
    assert_eq!(replay.steps, 1);
}

#[test]
fn bmc_counterexample_replay_rejects_corrupted_operational_trace() {
    let ir = lower_fixture("shortest_counterexample.ab");
    let results = verify_all(
        &ir,
        &VerifyConfig {
            bounded_only: true,
            ..VerifyConfig::default()
        },
    );
    let witness = results[0]
        .operational_witness()
        .expect("counterexample should carry operational witness");
    let behavior = witness.behavior();
    let corrupted = op::OperationalWitness::counterexample(
        op::Behavior::from_parts(
            vec![behavior.states()[0].clone(), behavior.states()[0].clone()],
            behavior.transitions().to_vec(),
        )
        .expect("corrupted behavior still has valid topology"),
    )
    .expect("valid operational witness envelope");

    let replay = replay_counterexample_witness(&ir, &ir.verifies[0], &corrupted);

    assert!(!replay.checked, "corrupted transition should not replay");
    assert!(
        replay
            .error
            .as_deref()
            .is_some_and(|error| error.contains("no matching operational successor")),
        "expected successor mismatch, got {replay:?}"
    );
}

#[test]
fn stored_workflow_receivers_reject_forged_parameters_and_stored_values() {
    let ir = lower_source_file(
        "workflow.ab",
        include_str!("../../../../abide/tests/fixtures/workflow-receiver.ab"),
    );
    for verify in &ir.verifies {
        let result = check_verify_block(
            &ir,
            &VerifyContext::from_ir(&ir),
            &defenv::DefEnv::from_ir(&ir),
            verify,
            &short_solver_regression_config(),
        );
        let witness = result
            .operational_witness()
            .expect("reachable terminal outcome");
        let report = replay_counterexample_witness(&ir, verify, witness);
        assert!(report.checked && report.property_violated, "{report:?}");
        let original = serde_json::to_value(witness).unwrap();
        for stored in [true, false] {
            let mut mutant = original.clone();
            let arg = if stored {
                let slots = mutant["behavior"]["states"][1]["entity_slots"]
                    .as_array_mut()
                    .unwrap();
                &mut slots
                    .iter_mut()
                    .find(|s| s["state"]["fields"].get("param__c").is_some())
                    .unwrap()["state"]["fields"]["param__c"]
            } else {
                let params = mutant["behavior"]["transitions"][0]["atomic_steps"][0]["params"]
                    .as_array_mut()
                    .unwrap();
                &mut params.iter_mut().find(|p| p["name"] == "c").unwrap()["value"]
            };
            assert_eq!(arg["value"]["entity"], "Item");
            let slot = &mut arg["value"]["slot"];
            *slot = serde_json::json!(1 - slot.as_u64().unwrap());
            let mutant = serde_json::from_value(mutant).unwrap();
            assert!(!replay_counterexample_witness(&ir, verify, &mutant).checked);
        }
    }
}

#[test]
fn repository_replay_checks_initial_data_guard_and_successor_independently() {
    let source = include_str!("../../../tests/fixtures/adversarial/git_workflow_replay.ab");
    let ir = lower_source_file("git.ab", source);
    let vctx = VerifyContext::from_ir(&ir);
    let defs = defenv::DefEnv::from_ir(&ir);
    let result = check_verify_block(
        &ir,
        &vctx,
        &defs,
        &ir.verifies[0],
        &short_solver_regression_config(),
    );
    let witness = result
        .operational_witness()
        .expect("reachable empty commit");
    let report = replay_counterexample_witness(&ir, &ir.verifies[0], witness);
    assert!(report.checked && report.property_violated, "{report:?}");
    for (original, changed) in [
        ("branch_name: \"main\"", "branch_name: \"other\""),
        ("refs: Map()", "refs: Map(\"main\", \"nonempty\")"),
        ("phase' = @Empty", "phase' = @Stored"),
        ("== c.data.index.blob", "!= c.data.index.blob"),
    ] {
        let changed = source.replace(original, changed);
        assert_ne!(source, changed);
        let ir = lower_source_file("changed.ab", &changed);
        assert!(
            !replay_counterexample_witness(&ir, &ir.verifies[0], witness).checked,
            "{changed}"
        );
    }
    let safe = lower_source_file(
        "safe.ab",
        &source.replace("c.phase != @Empty", "c.phase != @Stored"),
    );
    let replay = replay_counterexample_witness(&safe, &safe.verifies[0], witness);
    assert!(replay.checked && !replay.property_violated, "{replay:?}");
}

#[test]
fn repository_replay_rejects_forged_data_even_in_unchanged_fields() {
    let source = include_str!("../../../tests/fixtures/adversarial/git_workflow_replay.ab");
    let ir = lower_source_file("git.ab", source);
    let vctx = VerifyContext::from_ir(&ir);
    let result = check_verify_block(
        &ir,
        &vctx,
        &defenv::DefEnv::from_ir(&ir),
        &ir.verifies[0],
        &short_solver_regression_config(),
    );
    let witness = result.operational_witness().unwrap();
    let json = serde_json::to_value(witness).unwrap();
    let state = &json["behavior"]["states"][0];
    let index = state["entity_slots"]
        .as_array()
        .unwrap()
        .iter()
        .position(|slot| slot["slot_ref"]["entity"] == "Case")
        .unwrap();
    let fields = &state["entity_slots"][index]["state"]["fields"];
    assert_eq!(fields["data"]["value"]["refs"]["kind"], "map");
    assert_eq!(fields["output"]["kind"], "set");
    assert_eq!(fields["observed"]["kind"], "enum_variant");
    let string = |value: &str| serde_json::json!({"kind":"string","value":value});
    for (name, forged) in [
        ("writer", serde_json::json!({"kind":"int","value":1})),
        (
            "output",
            serde_json::json!({"kind":"set","value":[string("topic")]}),
        ),
        (
            "observed",
            serde_json::json!({"kind":"enum_variant","value":{
            "enum_name":"Head","variant":"Symbolic","fields":{"branch_name":{"kind":"bool","value":false}}}}),
        ),
    ] {
        // Change every snapshot, so checking frame equality alone cannot detect the forgery.
        let mut changed = json.clone();
        for state in changed["behavior"]["states"].as_array_mut().unwrap() {
            state["entity_slots"][index]["state"]["fields"][name] = forged.clone();
        }
        let witness = serde_json::from_value(changed).unwrap();
        assert!(
            !replay_counterexample_witness(&ir, &ir.verifies[0], &witness).checked,
            "{name}"
        );
    }
}

#[test]
fn repository_prepare_reachability_retains_callees_of_every_guarded_clause() {
    let source = include_str!("../../../tests/fixtures/adversarial/git_workflow_replay.ab");
    let source = source.replace(
        "return @Ready;",
        "choose c: Case where true { c.store(); } return @Ready;",
    );
    let ir = lower_source_file("overloads.ab", &source);
    let callees = ir.reachable_operations([("Files".into(), "prepare".into())]);
    for operation in ["empty_commit", "store"] {
        assert!(
            callees.contains(&("entity Case".into(), operation.into())),
            "{callees:?}"
        );
    }
}

#[test]
fn collection_replay_checks_sequence_contents_and_reference_identity() {
    let source = include_str!("../../../../abide/tests/fixtures/collection-state/cpu.ab")
        .replace("v <= 255", "v <= 256");
    let ir = lower_source_file("bad.ab", &source);
    let verify = &ir.verifies[0];
    let mut shallow = verify.clone();
    shallow.depth = Some(1);
    let result = check_verify_block(
        &ir,
        &VerifyContext::from_ir(&ir),
        &defenv::DefEnv::from_ir(&ir),
        &shallow,
        &short_solver_regression_config(),
    );
    let witness = result.operational_witness().expect("CPU counterexample");
    let replay = replay_counterexample_witness(&ir, verify, witness);
    assert!(replay.checked && replay.property_violated, "{replay:?}");
    let safe = lower_source_file("safe.ab", &source.replace("<= 255", "<= 256"));
    let control = replay_counterexample_witness(&safe, &safe.verifies[0], witness);
    assert!(control.checked && !control.property_violated, "{control:?}");
    for (index, state) in witness.behavior().states().iter().enumerate() {
        let (slot, entity) = state.entity_slots().iter().next().unwrap();
        let op::WitnessValue::Seq(regs) = &entity.fields()["regs"] else {
            panic!("opaque registers")
        };
        assert_eq!(regs.len(), 4);
        assert_eq!(regs.contains(&op::WitnessValue::Int(256)), index == 1);
        let mut changed = regs.clone();
        changed[0] = op::WitnessValue::Int(19);
        for (name, wrong) in [
            ("regs", op::WitnessValue::Seq(changed)),
            ("id", op::WitnessValue::Identity("491".into())),
        ] {
            let mut replacement = op::EntityState::builder(true);
            for (field, value) in entity.fields() {
                replacement = replacement.field(
                    field,
                    if field == name {
                        wrong.clone()
                    } else {
                        value.clone()
                    },
                );
            }
            let forged = replace_witness_slot(witness, index, slot, replacement.build());
            assert!(
                !replay_counterexample_witness(&ir, verify, &forged).checked,
                "{name} at {index}"
            );
        }
    }
}

#[test]
fn collection_replay_rejects_forged_channel_counts() {
    let source = include_str!("../../../../abide/tests/fixtures/collection-state/channel.ab")
        .replace(
            "copies(inflight, Seq::head(wire)) + 1",
            "copies(inflight, Seq::head(wire)) + 2",
        );
    let ir = lower_source_file("channel.ab", &source);
    let mut verify = ir
        .verifies
        .iter()
        .find(|v| v.name == "counts_match_wire")
        .unwrap()
        .clone();
    verify.depth = Some(2);
    let result = check_verify_block(
        &ir,
        &VerifyContext::from_ir(&ir),
        &defenv::DefEnv::from_ir(&ir),
        &verify,
        &short_solver_regression_config(),
    );
    let witness = result
        .operational_witness()
        .expect("duplicate counterexample");
    let replay = replay_counterexample_witness(&ir, &verify, witness);
    assert!(replay.checked && replay.property_violated, "{replay:?}");
    let (slot, entity) = witness.behavior().states()[2]
        .entity_slots()
        .iter()
        .next()
        .unwrap();
    let op::WitnessValue::Seq(wire) = &entity.fields()["wire"] else {
        panic!("opaque wire")
    };
    assert_eq!(wire.len(), 2);
    assert_eq!(wire[0], wire[1]);
    let count = |n| op::WitnessValue::Map(vec![(wire[0].clone(), op::WitnessValue::Int(n))]);
    assert_eq!(entity.fields()["inflight"], count(3));
    let mut replacement = op::EntityState::builder(true);
    for (name, value) in entity.fields() {
        replacement = replacement.field(
            name,
            if name == "inflight" {
                count(4)
            } else {
                value.clone()
            },
        );
    }
    let forged = replace_witness_slot(witness, 2, slot, replacement.build());
    assert!(!replay_counterexample_witness(&ir, &verify, &forged).checked);
}

#[test]
fn replay_checks_the_reached_nested_helper_domain() {
    for (value, call, accepted) in [
        (255, "wrap(serial)", true),
        (256, "wrap(serial)", false),
        (256, "if serial < 256 { wrap(serial) } else { 42 }", true),
    ] {
        let ir = lower_source_file("replay_helper.ab", &format!("
            fn fit(x: int): int requires 0 <= x and x < 256 {{ x }}
            fn wrap(n: int): int {{ fit(n) }}
            system Counter {{ serial: int = {value}; command tick() = {{ serial' = ({call}) + 1; }} }}
            verify exact [depth: 1] {{ assume {{ let c = Counter {{}}; stutter; }} assert always serial == {value}; }}"));
        let state = |x| {
            op::State::builder()
                .system_field("Counter", "serial", op::WitnessValue::Int(x))
                .build()
        };
        let step =
            op::AtomicStep::builder(op::AtomicStepId::new("step").unwrap(), "Counter", "tick")
                .build()
                .unwrap();
        let transition = op::Transition::builder().atomic_step(step).build().unwrap();
        let after = if call.starts_with("if") {
            43
        } else {
            value + 1
        };
        let witness = op::OperationalWitness::counterexample(
            op::Behavior::from_parts(vec![state(value), state(after)], vec![transition]).unwrap(),
        )
        .unwrap();
        let report = replay_counterexample_witness(&ir, &ir.verifies[0], &witness);
        assert_eq!(report.checked, accepted, "{value} {call}: {report:?}");
        assert_eq!(
            report.property_violated, accepted,
            "{value} {call}: {report:?}"
        );
    }
}

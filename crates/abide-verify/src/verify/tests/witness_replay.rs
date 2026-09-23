use super::*;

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

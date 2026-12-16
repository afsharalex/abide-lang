//! Source-to-execution acceptance for generated process continuations.
use abide::witness::op::WitnessValue;
use abide::{
    driver,
    verify::{execute_process_schedule, ProcessScheduleStep as Step},
};

fn start(command: &str) -> Step {
    Step::Start {
        system: "Counter".into(),
        command: command.into(),
        args: vec![],
        alternative: 0,
    }
}
fn resume(invocation: usize) -> Step {
    Step::Resume {
        invocation,
        alternative: 0,
    }
}

#[test]
fn process_two_worker_lost_update_and_atomic_control() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("totaler.ab");
    std::fs::write(
        &path,
        r"
        system Counter {
            total: int = 0;
            frame: int = 41;
            command split() { let saved = total; total' = saved + 1; }
            command indivisible() = { total' = total + 1; }
        }
    ",
    )
    .unwrap();
    let lowered = driver::lower_files_for_execution(&[path]).unwrap();
    assert!(lowered.diagnostics.is_empty(), "{:?}", lowered.diagnostics);
    let trace = execute_process_schedule(
        &lowered.ir_program,
        &[
            start("split"),
            start("split"),
            resume(0),
            resume(1),
            resume(0),
            resume(1),
            resume(0),
            resume(1),
        ],
    )
    .expect("valid interleaving must execute, not be collapsed or rejected");
    assert_eq!(trace.states.len(), 9);
    let fields = trace.states.last().unwrap().system_fields();
    assert_eq!(fields["Counter"]["total"], WitnessValue::Int(1));
    assert_eq!(fields["Counter"]["frame"], WitnessValue::Int(41));
    assert_eq!(trace.completed, vec![0, 1]);
    let atomic = execute_process_schedule(
        &lowered.ir_program,
        &[start("indivisible"), start("indivisible")],
    )
    .unwrap();
    assert_eq!(
        atomic.states.last().unwrap().system_fields()["Counter"]["total"],
        WitnessValue::Int(2)
    );
    assert_eq!(atomic.completed, vec![0, 1]);
}

fn program(source: &str) -> abide::ir::types::IRProgram {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("process.ab");
    std::fs::write(&path, source).unwrap();
    let lowered = driver::lower_files_for_execution(&[path]).unwrap();
    assert!(lowered.diagnostics.is_empty(), "{:?}", lowered.diagnostics);
    lowered.ir_program
}
fn invoke(system: &str, command: &str) -> Step {
    Step::Start {
        system: system.into(),
        command: command.into(),
        args: vec![],
        alternative: 0,
    }
}

#[test]
fn process_admission_guard_is_not_rechecked_and_idle_retains_locals() {
    let ir = program(
        r"system Counter {
        total: int = 0; ready: bool = true;
        command split() when ready { let saved = total; total' = saved + 1; }
        command close() = { ready' = false; }
    }",
    );
    let trace = execute_process_schedule(
        &ir,
        &[
            start("split"),
            resume(0),
            start("close"),
            Step::Idle,
            resume(0),
            resume(0),
        ],
    )
    .unwrap();
    assert_eq!(trace.states.len(), 7);
    assert_eq!(
        trace.states.last().unwrap().system_fields()["Counter"]["total"],
        WitnessValue::Int(1)
    );
    assert_eq!(trace.completed, vec![1, 0]);
    assert!(
        execute_process_schedule(&ir, &[start("close"), start("split")])
            .unwrap_err()
            .contains("disabled")
    );
}

#[test]
fn process_adjacent_writes_observe_separate_snapshots() {
    let ir = program(
        r"system Counter {
        first: int = 0; second: int = 0;
        command split() { let saved = first; first' = saved + 1; second' = first; }
        command indivisible() = { first' = first + 1; second' = first; }
    }",
    );
    let trace = execute_process_schedule(
        &ir,
        &[start("split"), resume(0), resume(0), resume(0), resume(0)],
    )
    .unwrap();
    assert_eq!(
        trace.states[2].system_fields()["Counter"]["first"],
        WitnessValue::Int(0)
    );
    assert_eq!(
        trace.states[3].system_fields()["Counter"]["first"],
        WitnessValue::Int(1)
    );
    assert_eq!(
        trace.states[3].system_fields()["Counter"]["second"],
        WitnessValue::Int(0)
    );
    assert_eq!(
        trace.states[4].system_fields()["Counter"]["second"],
        WitnessValue::Int(1)
    );
    let atomic = execute_process_schedule(&ir, &[start("indivisible")]).unwrap();
    assert_eq!(
        atomic.states[1].system_fields()["Counter"]["second"],
        WitnessValue::Int(0)
    );
}

#[test]
fn process_nested_calls_keep_captured_locals_and_return_on_completion() {
    let ir = program(
        r"
        system Leaf {
            total: int = 0;
            command add() -> int { let saved = total; total' = saved + 1; return saved; }
        }
        system Caller {
            answer: int = 99;
            command run() { let value = Leaf::add(); answer' = value; }
        }
    ",
    );
    let trace = execute_process_schedule(
        &ir,
        &[
            invoke("Caller", "run"),
            invoke("Caller", "run"),
            resume(0),
            resume(1), // child admissions
            resume(0),
            resume(1), // both capture zero
            resume(0),
            resume(1), // both publish one
            resume(0),
            resume(1), // child return binds value
            resume(0),
            resume(1), // parent writes
            resume(0),
            resume(1), // parent completions
        ],
    )
    .unwrap();
    let fields = trace.states.last().unwrap().system_fields();
    assert_eq!(fields["Leaf"]["total"], WitnessValue::Int(1));
    assert_eq!(fields["Caller"]["answer"], WitnessValue::Int(0));
    assert_eq!(trace.states.len(), 15);
}

#[test]
fn process_loop_tests_and_statements_remain_individual_boundaries() {
    let ir = program(
        r"system Counter {
        total: int = 0;
        command repeat() {
            var i = 0;
            while i < 2 { i = i + 1; total' = total + 1; }
        }
    }",
    );
    let mut schedule = vec![start("repeat")];
    schedule.extend((0..9).map(|_| resume(0)));
    let trace = execute_process_schedule(&ir, &schedule).unwrap();
    let values: Vec<_> = trace
        .states
        .iter()
        .map(|state| state.system_fields()["Counter"]["total"].clone())
        .collect();
    assert_eq!(
        values,
        [0, 0, 0, 0, 0, 1, 1, 1, 2, 2, 2].map(WitnessValue::Int)
    );
    assert_eq!(trace.completed, vec![0]);
}

#[test]
fn process_cannot_be_hidden_by_an_atomic_wrapper_or_recursive_call_graph() {
    let wrapped = program(
        r"system Counter {
        total: int = 0;
        command split() { total' = total + 1; }
        command wrapper() = { Counter::split(); }
    }",
    );
    let error = execute_process_schedule(&wrapped, &[start("wrapper")]).unwrap_err();
    assert!(
        error.contains("atomic") && error.contains("process"),
        "{error}"
    );
    let recursive = program(
        r"system Counter {
        command left() { Counter::right(); }
        command right() { Counter::left(); }
    }",
    );
    let error = execute_process_schedule(&recursive, &[]).unwrap_err();
    assert!(error.contains("recurs"), "{error}");
}

#[test]
fn process_calls_check_preconditions_before_disabled_guards() {
    let ir = program(
        r"system Gate {
        command accept(n: int) requires n > 0 when false { }
    }
    system Counter { command run() { Gate::accept(0); } }",
    );
    let error = execute_process_schedule(&ir, &[start("run"), resume(0)]).unwrap_err();
    assert!(error.contains("precondition"), "{error}");
    assert!(!error.contains("disabled"), "{error}");
}

#[test]
fn process_blocked_calls_read_live_arguments_and_explicit_captures_differ() {
    let ir = program(
        r"
        system Gate {
            ready: bool = false; received: int = 0;
            command open() = { ready' = true; }
            command accept(n: int) when ready = { received' = n; }
        }
        system Counter {
            latest: int = 1;
            command change() = { latest' = 2; }
            command live() { Gate::accept(latest); }
            command captured() { let saved = latest; Gate::accept(saved); }
        }
    ",
    );
    assert!(execute_process_schedule(&ir, &[start("live"), resume(0)])
        .unwrap_err()
        .contains("disabled"));
    let live = execute_process_schedule(
        &ir,
        &[
            start("live"),
            start("change"),
            invoke("Gate", "open"),
            resume(0),
            resume(0),
        ],
    )
    .unwrap();
    assert_eq!(
        live.states.last().unwrap().system_fields()["Gate"]["received"],
        WitnessValue::Int(2)
    );
    let captured = execute_process_schedule(
        &ir,
        &[
            start("captured"),
            resume(0),
            start("change"),
            invoke("Gate", "open"),
            resume(0),
            resume(0),
        ],
    )
    .unwrap();
    assert_eq!(
        captured.states.last().unwrap().system_fields()["Gate"]["received"],
        WitnessValue::Int(1)
    );
}

#[test]
fn process_entity_actions_preserve_receiver_identity_during_interference() {
    let ir = program(
        r"
        entity Cell {
            total: int = 0; frame: int = 41;
            action split() { var saved = total; total' = saved + 1; }
        }
        system Counter(cells: Store<Cell>) {
            command seed() = { create Cell in cells { total = 0; frame = 41; } }
            command run() { choose c: Cell where true { c.split(); } }
        }
    ",
    );
    let trace = execute_process_schedule(
        &ir,
        &[
            start("seed"),
            start("run"),
            start("run"),
            resume(1),
            resume(2), // receiver selection
            resume(1),
            resume(2), // entity child admission
            resume(1),
            resume(2), // captured read
            resume(1),
            resume(2), // publish
            resume(1),
            resume(2), // child completion
            resume(1),
            resume(2), // root completion
        ],
    )
    .unwrap();
    let state = trace.states.last().unwrap();
    let active: Vec<_> = state
        .entity_slots()
        .values()
        .filter(|slot| slot.active())
        .collect();
    assert_eq!(active.len(), 1);
    assert_eq!(active[0].fields()["total"], WitnessValue::Int(1));
    assert_eq!(active[0].fields()["frame"], WitnessValue::Int(41));
}

#[test]
fn process_nested_cross_receiver_calls_preserve_each_entity_and_frame() {
    let ir = program(
        r"
        entity Cell {
            id: int = 0; total: int = 0; frame: int = 0;
            action split() { var saved = total; total' = saved + 1; }
        }
        system Counter(cells: Store<Cell>) {
            command seed() = {
                create Cell in cells { id = 1; total = 0; frame = 41; }
                create Cell in cells { id = 2; total = 0; frame = 73; }
            }
            command run(which: int) { choose c: Cell where c.id == which { c.split(); } }
            command bundle() { Counter::run(1); Counter::run(2); }
        }
    ",
    );
    let trace = execute_process_schedule(
        &ir,
        &[
            start("seed"),
            start("bundle"),
            Step::Start {
                system: "Counter".into(),
                command: "run".into(),
                args: vec![WitnessValue::Int(2)],
                alternative: 0,
            },
            resume(1),
            resume(2), // admit run(1); select cell 2
            resume(1),
            resume(2), // select cell 1; admit cell 2 child
            resume(1), // admit cell 1 child
            resume(1),
            resume(2), // captures
            resume(1),
            resume(2), // independent writes
            resume(1),
            resume(2), // entity completions
            resume(1),
            resume(2), // run(1) returns to bundle; run(2) root completes
            resume(1),
            resume(1),
            resume(1), // admit run(2), select cell 2, admit child
            resume(1),
            resume(1),
            resume(1), // capture, write, child completion
            resume(1),
            resume(1), // nested run(2), then bundle completes
        ],
    )
    .unwrap();
    let state = trace.states.last().unwrap();
    let active: Vec<_> = state
        .entity_slots()
        .values()
        .filter(|slot| slot.active())
        .collect();
    assert_eq!(active.len(), 2);
    for slot in active {
        match slot.fields()["id"] {
            WitnessValue::Int(1) => {
                assert_eq!(slot.fields()["total"], WitnessValue::Int(1));
                assert_eq!(slot.fields()["frame"], WitnessValue::Int(41));
            }
            WitnessValue::Int(2) => {
                assert_eq!(slot.fields()["total"], WitnessValue::Int(2));
                assert_eq!(slot.fields()["frame"], WitnessValue::Int(73));
            }
            ref other => panic!("receiver identity changed: {other:?}"),
        }
    }
    assert_eq!(trace.completed, vec![0, 2, 1]);
}

#[test]
fn process_trace_records_admission_entry_completion_and_nested_outcome() {
    use abide::verify::ProcessEventKind as Kind;
    let ir = program("system Child { command done() -> int { return 7; } } system Counter { command run() { let r = Child::done(); } }");
    let trace =
        execute_process_schedule(&ir, &[start("run"), resume(0), resume(0), resume(0)]).unwrap();
    assert_eq!(trace.invocations.len(), 2);
    assert_eq!(
        trace
            .events
            .iter()
            .map(|event| event.kind)
            .collect::<Vec<_>>(),
        [
            Kind::Admission,
            Kind::Admission,
            Kind::Completion,
            Kind::Completion
        ]
    );
    assert_eq!(trace.invocations[0].id, 0);
    assert_eq!(trace.invocations[1].parent, Some(0));
    assert_eq!(trace.invocations[1].entry_state, 1);
    assert_eq!(trace.invocations[1].completed_at, Some(3));
    assert_eq!(trace.invocations[1].result, Some(WitnessValue::Int(7)));
    assert_eq!(trace.invocations[0].completed_at, Some(4));
}

#[test]
fn process_fault_retains_committed_prefix_while_atomic_fault_publishes_nothing() {
    let ir = program(
        r"system Counter {
        total: int = 0;
        command split() { total' = 1; let invalid = 1 / 0; }
        command indivisible() = { total' = 1; var invalid = 1 / 0; }
    }",
    );
    let process =
        execute_process_schedule(&ir, &[start("split"), resume(0), resume(0)]).unwrap_err();
    assert!(process.contains("zero"), "{process}");
    let prefix = process
        .prefix
        .expect("fault must retain the committed prefix");
    assert_eq!(
        prefix.states.last().unwrap().system_fields()["Counter"]["total"],
        WitnessValue::Int(1)
    );
    assert!(prefix.completed.is_empty());
    let atomic = execute_process_schedule(&ir, &[start("indivisible")]).unwrap_err();
    let prefix = atomic
        .prefix
        .expect("atomic failure must identify its unchanged entry state");
    assert_eq!(
        prefix.states.last().unwrap().system_fields()["Counter"]["total"],
        WitnessValue::Int(0)
    );
    assert!(prefix.completed.is_empty());
}

#[test]
fn process_resource_limits_are_not_disabledness_or_proofs() {
    use abide::verify::{execute_process_schedule_with_config, ProcessExecutionConfig};
    let ir = program("system Counter { command split() { } }");
    let bounded = ProcessExecutionConfig {
        max_boundaries: 1,
        ..Default::default()
    };
    let error = execute_process_schedule_with_config(&ir, &[start("split"), resume(0)], &bounded)
        .unwrap_err();
    assert!(
        error.contains("limit") && !error.contains("disabled"),
        "{error}"
    );
    let bounded = ProcessExecutionConfig {
        max_live_roots: 1,
        ..Default::default()
    };
    let error =
        execute_process_schedule_with_config(&ir, &[start("split"), start("split")], &bounded)
            .unwrap_err();
    assert!(
        error.contains("limit") && !error.contains("disabled"),
        "{error}"
    );
}

#[test]
fn process_replay_rejects_altered_intermediate_states_and_completions() {
    use abide::verify::replay_process_schedule;
    let ir = program("system Counter { total: int = 0; command split() { total' = 1; } }");
    let schedule = [start("split"), resume(0), resume(0)];
    let trace = execute_process_schedule(&ir, &schedule).unwrap();
    replay_process_schedule(&ir, &schedule, &trace).unwrap();
    let mut changed = trace.clone();
    changed.states.swap(1, 2);
    assert!(replay_process_schedule(&ir, &schedule, &changed).is_err());
    let mut changed = trace;
    changed.completed.clear();
    assert!(replay_process_schedule(&ir, &schedule, &changed).is_err());
}

#[test]
fn process_entity_statement_let_is_immutable_and_captures_one_step() {
    let source = "entity Cell { total: int = 0; action split() { let saved = total; total' = saved + 1; } } system Counter(cells: Store<Cell>) { command seed() = { create Cell in cells { total = 0; } } command run() { choose c: Cell where true { c.split(); } } }";
    let ir = program(source);
    let trace = execute_process_schedule(
        &ir,
        &[
            start("seed"),
            start("run"),
            resume(1),
            resume(1),
            resume(1),
            resume(1),
            resume(1),
            resume(1),
        ],
    )
    .unwrap();
    assert_eq!(trace.completed, vec![0, 1]);
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("immutable.ab");
    std::fs::write(
        &path,
        source.replace("total' = saved + 1;", "saved = 2; total' = saved; "),
    )
    .unwrap();
    assert!(
        driver::lower_files_for_execution(&[path]).is_err(),
        "mutation of an immutable process binding must fail"
    );
}

#[test]
fn process_assertions_are_boundaries_and_failures_are_not_disabledness() {
    let ir = program(
        "system Counter { command good() { assert true; } command bad() { assert false; } }",
    );
    let trace = execute_process_schedule(&ir, &[start("good"), resume(0), resume(0)]).unwrap();
    assert_eq!(trace.states.len(), 4);
    assert_eq!(trace.completed, vec![0]);
    let error = execute_process_schedule(&ir, &[start("bad"), resume(0)]).unwrap_err();
    assert!(
        error.contains("assertion") && !error.contains("disabled"),
        "{error}"
    );
    assert!(error.prefix.unwrap().completed.is_empty());
}

#[test]
fn process_scheduler_choose_commit_retry_finish_preserves_steps() {
    let ir = program(
        r"
        enum Decision = Retry | Commit;
        entity Job { ticket: int = 0; finished: bool = false; frame: int = 41;
            action finish() { let saved = ticket; ticket' = saved + 1; finished' = true; }
        }
        system Scheduler(jobs: Store<Job>) {
            epoch: int = 0; retries: int = 0;
            command create_job() = { create Job in jobs { ticket = 0; } }
            command interfere() = { epoch' = epoch + 1; }
            command decide(saved: int) -> Decision { return if saved == epoch { @Commit } else { @Retry }; }
            command dispatch() {
                let saved = epoch;
                choose j: Job where not j.finished {
                    match Scheduler::decide(saved) {
                        Retry => { retries' = retries + 1; }
                        Commit => { j.finish(); }
                    }
                }
            }
        }
    ",
    );
    let first = vec![
        invoke("Scheduler", "create_job"),
        invoke("Scheduler", "dispatch"),
        resume(1),
        resume(1),
        invoke("Scheduler", "interfere"),
        resume(1),
        resume(1),
        resume(1),
        resume(1),
        resume(1),
    ];
    let retry =
        execute_process_schedule(&ir, &first).expect("a stale selection returns Retry normally");
    assert_eq!(retry.completed, vec![0, 2, 1]);
    assert_eq!(
        retry.states.last().unwrap().system_fields()["Scheduler"]["retries"],
        WitnessValue::Int(1)
    );
    let mut schedule = first;
    schedule.push(invoke("Scheduler", "dispatch")); // root 4; child 3 already completed
    schedule.extend((0..11).map(|_| resume(4))); // includes entity and root completions
    let trace = execute_process_schedule(&ir, &schedule).unwrap();
    let state = trace.states.last().unwrap();
    let job = &state.entity_slots()[&abide::witness::op::EntitySlotRef::new("Job", 0)];
    assert_eq!(job.fields()["ticket"], WitnessValue::Int(1));
    assert_eq!(job.fields()["finished"], WitnessValue::Bool(true));
    assert_eq!(job.fields()["frame"], WitnessValue::Int(41));
    assert_eq!(trace.completed, vec![0, 2, 1, 4]);
    assert!(trace
        .invocations
        .iter()
        .any(|i| i.parent == Some(4) && i.command == "finish"));
}

#[test]
fn process_argument_domain_is_checked_before_partial_contract() {
    let ir = program(
        r"system Counter {
        command run(n: int { $ > 0 }) requires 1 / n > 0 when false { }
    }",
    );
    let call = Step::Start {
        system: "Counter".into(),
        command: "run".into(),
        args: vec![WitnessValue::Int(0)],
        alternative: 0,
    };
    let err = execute_process_schedule(&ir, &[call]).unwrap_err();
    assert!(
        err.contains("domain"),
        "domain failure must precede division: {err}"
    );
}

#[test]
fn process_execution_rejects_ambiguous_store_wiring_and_invented_outcomes() {
    let ir = program(
        r"entity Cell { value: int = 0; }
        system Counter(left: Store<Cell>, right: Store<Cell>) {
            command run() { create Cell in left { value = 1; } }
        }",
    );
    assert!(
        execute_process_schedule(&ir, &[start("run")]).is_err(),
        "unwired distinct stores must not be collapsed into one entity pool"
    );
    let mut ir = program("system Counter { command run() -> int { return 1; } }");
    ir.systems[0].actions[0].return_expr = None;
    assert!(
        execute_process_schedule(&ir, &[start("run"), resume(0)]).is_err(),
        "nonvoid process must not fabricate a void completion"
    );
}

#[test]
fn process_nested_statement_let_retains_lexical_scope() {
    let ir = program(
        r"system Counter {
        total: int = 0;
        command run() {
            let saved = 7;
            if true { let saved = 3; total' = saved; }
            total' = total + saved;
        }
    }",
    );
    let mut steps = vec![start("run")];
    steps.extend((0..6).map(|_| resume(0)));
    let trace = execute_process_schedule(&ir, &steps).unwrap();
    assert_eq!(
        trace.states[5].system_fields()["Counter"]["total"],
        WitnessValue::Int(3)
    );
    assert_eq!(
        trace.states.last().unwrap().system_fields()["Counter"]["total"],
        WitnessValue::Int(10)
    );
}

#[test]
fn process_exact_execution_does_not_invent_an_initial_integer() {
    let ir = program("system Counter { total: int where $ >= 0; command run() { } }");
    assert!(
        execute_process_schedule(&ir, &[start("run")]).is_err(),
        "an abstract integer region is not an exact initial state"
    );
}

#[test]
fn process_positional_constructor_matches_declared_payload_order() {
    let source = r"enum Answer = Got { z: int, a: int }; system Counter {
        total: int = 0;
        command run() {
            let answer: Answer = @Got(3, 7);
            match answer { Got { z: x, a: y } => { total' = x * 10 + y; } }
        }
    }";
    for decl in ["let", "var"] {
        for value in [
            "@Got { a: 7, z: 3 }",
            "@Got(3, 7)",
            "@Answer::Got(3, 7)",
            "@Got(7, 3)",
        ] {
            let ir = program(
                &source
                    .replace("let answer", &format!("{decl} answer"))
                    .replace("@Got(3, 7)", value),
            );
            let mut schedule = vec![start("run")];
            schedule.extend((0..4).map(|_| resume(0)));
            let trace = execute_process_schedule(&ir, &schedule).unwrap();
            assert_eq!(trace.completed, vec![0], "{decl} {value}");
            assert_eq!(
                trace.states.last().unwrap().system_fields()["Counter"]["total"],
                WitnessValue::Int(if value == "@Got(7, 3)" { 73 } else { 37 }),
                "{decl} {value}"
            );
        }
    }
}

#[test]
fn process_match_payload_cannot_overwrite_outer_parameter() {
    let ir = program(
        r"enum Answer = Got { value: int }; system Counter {
        total: int = 0;
        command run(saved: int) {
            let answer: Answer = @Got { value: 3 };
            match answer { Got { value: saved } => { total' = saved; } }
            total' = total + saved;
        }
    }",
    );
    let mut schedule = vec![Step::Start {
        system: "Counter".into(),
        command: "run".into(),
        args: vec![WitnessValue::Int(7)],
        alternative: 0,
    }];
    schedule.extend((0..5).map(|_| resume(0)));
    let trace = execute_process_schedule(&ir, &schedule).unwrap();
    assert_eq!(
        trace.states[4].system_fields()["Counter"]["total"],
        WitnessValue::Int(3)
    );
    assert_eq!(
        trace.states.last().unwrap().system_fields()["Counter"]["total"],
        WitnessValue::Int(10)
    );
}

#[test]
fn process_rejected_abstract_creation_cannot_fabricate_completion() {
    let ir = program(
        r"entity Cell { total: int where $ >= 0; }
        system Counter(cells: Store<Cell>) { command run() = { create Cell in cells { } } }",
    );
    let err = execute_process_schedule(&ir, &[start("run")]).unwrap_err();
    let prefix = err.prefix.unwrap();
    assert_eq!(prefix.states.len(), 1);
    assert!(prefix.completed.is_empty());
    assert!(prefix.events.is_empty());
    assert!(prefix.invocations.is_empty());
}

#[test]
fn atomic_match_payload_scope_control_uses_the_same_lexical_identities() {
    let ir = program(
        r"enum Answer = Got { value: int }; system Counter {
        total: int = 0;
        command run(saved: int) = {
            let answer: Answer = @Got { value: 3 };
            match answer { Got { value: saved } => { total' = saved; } }
            total' = total + saved;
        }
    }",
    );
    let trace = execute_process_schedule(
        &ir,
        &[Step::Start {
            system: "Counter".into(),
            command: "run".into(),
            args: vec![WitnessValue::Int(7)],
            alternative: 0,
        }],
    )
    .unwrap();
    assert_eq!(
        trace.states.last().unwrap().system_fields()["Counter"]["total"],
        WitnessValue::Int(10)
    );
}

#[test]
fn process_outcome_match_preserves_each_enabled_operational_alternative() {
    let source = r"enum Decision = Yes | No; system Counter {
        total: int = 0;
        command run() {
            let decision: Decision = @Yes;
            match decision { _ => { total' = 1; } _ => { total' = 2; } }
        }
    }";
    let ir = program(source);
    for (alternative, expected) in [(0, 1), (1, 2)] {
        let trace = execute_process_schedule(
            &ir,
            &[
                start("run"),
                resume(0),
                Step::Resume {
                    invocation: 0,
                    alternative,
                },
                resume(0),
                resume(0),
            ],
        )
        .unwrap();
        assert_eq!(
            trace.states.last().unwrap().system_fields()["Counter"]["total"],
            WitnessValue::Int(expected)
        );
        let atomic = program(&source.replace("command run() {", "command run() = {"));
        let trace = execute_process_schedule(
            &atomic,
            &[Step::Start {
                system: "Counter".into(),
                command: "run".into(),
                args: vec![],
                alternative,
            }],
        )
        .unwrap();
        assert_eq!(
            trace.states.last().unwrap().system_fields()["Counter"]["total"],
            WitnessValue::Int(expected)
        );
    }
}

#[test]
fn atomic_postcondition_failures_are_faults_that_publish_nothing() {
    let source = r"entity Cell {
        x: int = 0;
        action bump() ensures x' < 1 = { x' = x + 1; }
    }
    system Counter(cells: Store<Cell>) {
        seen: int = 7;
        command make() = { create Cell in cells { x = 0; } }
        command run() = { seen' = 0; choose c: Cell where true { c.bump(); } }
    }";
    let ir = program(source);
    let err = execute_process_schedule(&ir, &[start("make"), start("run")]).unwrap_err();
    assert!(
        err.contains("postcondition") && err.contains("Cell::bump"),
        "{err}"
    );
    assert!(!err.contains("disabled"), "{err}");
    // The failing atomic call publishes none of its writes (not even `seen`).
    let prefix = err.prefix.unwrap();
    assert_eq!(prefix.completed, vec![0]);
    assert_eq!(
        prefix.states.last().unwrap().system_fields()["Counter"]["seen"],
        WitnessValue::Int(7)
    );
    // Control: a true completion clause executes normally.
    let ir = program(&source.replace("ensures x' < 1", "ensures x' == x + 1"));
    let trace = execute_process_schedule(&ir, &[start("make"), start("run")]).unwrap();
    assert_eq!(trace.completed, vec![0, 1]);
}

const SNAPSHOTS: &str = r"system Counter {
    total: int = 0;
    command bump() = { total' = total + 1; }
    command run() ensures total' == total + 2 { total' = total + 1; total' = total + 1; }
}";

#[test]
fn process_postconditions_relate_admission_to_actual_completion() {
    let ir = program(SNAPSHOTS);
    // Uninterfered: admission 0, completion 2.
    let quiet = [start("run"), resume(0), resume(0), resume(0)];
    let trace = execute_process_schedule(&ir, &quiet).unwrap();
    assert_eq!(trace.completed, vec![0]);
    // Interference between admission and the first statement: the entry
    // snapshot is the admission state (0), not the first-step state (1).
    let early = [start("run"), start("bump"), resume(0), resume(0), resume(0)];
    let err = execute_process_schedule(&ir, &early).unwrap_err();
    assert!(
        err.contains("postcondition") && err.contains("Counter::run"),
        "{err}"
    );
    // Interference after the last write but before completion: the clause is
    // checked against the actual completion state (3), not the last write.
    let late = [start("run"), resume(0), resume(0), start("bump"), resume(0)];
    let err = execute_process_schedule(&ir, &late).unwrap_err();
    assert!(
        err.contains("postcondition") && err.contains("Counter::run"),
        "{err}"
    );
    // A process fault keeps its committed writes and reports no completion.
    let prefix = err.prefix.unwrap();
    assert_eq!(prefix.completed, vec![1]);
    assert_eq!(
        prefix.states.last().unwrap().system_fields()["Counter"]["total"],
        WitnessValue::Int(3)
    );
    // A clause stable under this interference holds on both schedules.
    let stable =
        program(&SNAPSHOTS.replace("ensures total' == total + 2", "ensures total' >= total + 2"));
    for schedule in [&early[..], &late[..]] {
        execute_process_schedule(&stable, schedule).unwrap();
    }
}

#[test]
fn nested_postconditions_use_the_callee_admission() {
    let ir = program(
        r"system Counter {
        total: int = 0;
        command add(n: int) ensures total' == total + n = { total' = total + n; }
        command twice() ensures total' == total + 10 = { Counter::add(5); Counter::add(5); }
        command run() { Counter::add(5); Counter::add(5); }
    }",
    );
    execute_process_schedule(&ir, &[start("twice")]).unwrap();
    execute_process_schedule(&ir, &[start("run"), resume(0), resume(0), resume(0)]).unwrap();
}

#[test]
fn nested_atomic_calls_check_argument_domains_before_partial_contracts() {
    let ir = program(
        r"system Gate {
        hits: int = 0;
        command accept(n: int { $ > 0 }) requires 1 / n > 0 when false = { hits' = hits + 1; }
    }
    system Counter {
        command wrapper(n: int) = { Gate::accept(n); }
        command run() { Counter::wrapper(0); }
    }",
    );
    // Process -> atomic wrapper -> nested atomic call.
    let nested = execute_process_schedule(&ir, &[start("run"), resume(0)]).unwrap_err();
    // Root atomic wrapper -> nested atomic call.
    let root = Step::Start {
        system: "Counter".into(),
        command: "wrapper".into(),
        args: vec![WitnessValue::Int(0)],
        alternative: 0,
    };
    let atomic = execute_process_schedule(&ir, &[root]).unwrap_err();
    for err in [nested, atomic] {
        assert!(
            err.contains("domain"),
            "domain failure must precede division: {err}"
        );
        assert!(!err.contains("disabled"), "{err}");
    }
}

#[test]
fn nested_atomic_calls_check_preconditions_before_disabled_guards() {
    let ir = program(
        r"system Gate {
        hits: int = 0;
        command accept(n: int) requires n > 0 when false = { hits' = hits + 1; }
    }
    system Counter {
        command wrapper(n: int) = { Gate::accept(n); }
        command run() { Counter::wrapper(0); }
    }",
    );
    let err = execute_process_schedule(&ir, &[start("run"), resume(0)]).unwrap_err();
    assert!(err.contains("precondition"), "{err}");
    assert!(!err.contains("disabled"), "{err}");
}

#[test]
fn nested_atomic_results_are_checked_against_declared_domains() {
    let ir = program(
        r"type Pos = int { $ > 0 };
    system Gate {
        command make() -> Pos = { return 0; }
    }
    system Counter {
        seen: int = 7;
        command run() { let r = Gate::make(); seen' = r; }
    }",
    );
    let err = execute_process_schedule(&ir, &[start("run"), resume(0), resume(0)]).unwrap_err();
    assert!(err.contains("domain"), "{err}");
}

fn seen_and_before(trace: &abide::verify::ProcessTrace) -> (WitnessValue, WitnessValue) {
    let fields = trace.states.last().unwrap().system_fields();
    (
        fields["Counter"]["seen"].clone(),
        fields["Counter"]["before"].clone(),
    )
}

#[test]
fn nested_atomic_results_through_atomic_wrappers_are_checked() {
    let ir = program(
        r"type Pos = int { $ > 0 };
    system Gate {
        command make() -> Pos = { return 0; }
        command make_ok() -> Pos = { return 3; }
    }
    system Counter {
        seen: int = 7;
        before: int = 0;
        command wrapper() = { let r = Gate::make(); seen' = r; }
        command deep() = { Counter::wrapper(); }
        command wrapper_ok() = { let r = Gate::make_ok(); seen' = r; }
        command deep_ok() = { Counter::wrapper_ok(); }
        command run() { before' = 1; Counter::wrapper(); }
        command run_deep() { before' = 1; Counter::deep(); }
    }",
    );
    // Root atomic wrappers, one and two levels deep: fault, publish nothing.
    for root in ["wrapper", "deep"] {
        let err = execute_process_schedule(&ir, &[start(root)]).unwrap_err();
        assert!(err.contains("domain"), "{root}: {err}");
        let prefix = err.prefix.expect("atomic fault identifies its entry state");
        assert_eq!(
            seen_and_before(&prefix),
            (WitnessValue::Int(7), WitnessValue::Int(0)),
            "{root}"
        );
        assert!(prefix.completed.is_empty(), "{root}");
    }
    // Processes reaching the same nested calls retain their committed prefix.
    for root in ["run", "run_deep"] {
        let err = execute_process_schedule(&ir, &[start(root), resume(0), resume(0)]).unwrap_err();
        assert!(err.contains("domain"), "{root}: {err}");
        let prefix = err
            .prefix
            .expect("process fault retains its committed prefix");
        assert_eq!(
            seen_and_before(&prefix),
            (WitnessValue::Int(7), WitnessValue::Int(1)),
            "{root}"
        );
        assert!(prefix.completed.is_empty(), "{root}");
    }
    // Valid results still execute through the same paths.
    for root in ["wrapper_ok", "deep_ok"] {
        let trace = execute_process_schedule(&ir, &[start(root)]).unwrap();
        assert_eq!(
            seen_and_before(&trace),
            (WitnessValue::Int(3), WitnessValue::Int(0)),
            "{root}"
        );
        assert_eq!(trace.completed, vec![0], "{root}");
    }
}

// ---------------------------------------------------------------------------
// Process contracts under legal interference (abide-69cg.6 slice C)
// ---------------------------------------------------------------------------

const WITHDRAWALS: &str = r"system Counter {
    balance: int = 100;
    command deposit() when balance < 110 = { balance' = balance + 5; }
    command withdraw_atomic() when balance >= 90 ensures balance' == balance - 10 = { balance' = balance - 10; }
    command withdraw() when balance >= 90 ensures balance' == balance - 10 { balance' = balance - 10; }
    command withdraw_floor() when balance >= 90 ensures balance' >= balance - 10 { balance' = balance - 10; }
}";

fn scope(roots: &[&str]) -> abide::verify::ProcessContractScope {
    abide::verify::ProcessContractScope {
        roots: roots
            .iter()
            .map(|command| abide::verify::ProcessRoot {
                system: "Counter".into(),
                command: (*command).into(),
                args: vec![],
            })
            .collect(),
        max_boundaries: 64,
        max_live_roots: 1,
        max_call_depth: 4,
        slots_per_entity: 1,
        max_alternatives: 4,
    }
}

#[test]
fn atomic_withdrawal_contract_holds_under_every_schedule() {
    let ir = program(WITHDRAWALS);
    let outcome =
        abide::verify::check_process_contracts(&ir, &scope(&["withdraw_atomic", "deposit"]))
            .unwrap();
    assert!(
        matches!(
            outcome,
            abide::verify::ProcessContractOutcome::Exhausted { .. }
        ),
        "{outcome:?}"
    );
}

#[test]
fn unstable_process_contract_is_refuted_by_a_replayable_interleaving() {
    let ir = program(WITHDRAWALS);
    // A successful supplied schedule is not a universal proof.
    let quiet = [start("withdraw"), resume(0), resume(0)];
    assert!(execute_process_schedule(&ir, &quiet).is_ok());
    let outcome =
        abide::verify::check_process_contracts(&ir, &scope(&["withdraw", "deposit"])).unwrap();
    let abide::verify::ProcessContractOutcome::Violation { schedule, error } = outcome else {
        panic!("the interleaving must refute the contract: {outcome:?}");
    };
    assert!(
        error.contains("postcondition") && error.contains("Counter::withdraw"),
        "{error}"
    );
    // Replay the reported witness against the executor: same fault, same
    // committed prefix, and the completion boundary is the failing decision.
    let replay = execute_process_schedule(&ir, &schedule).unwrap_err();
    assert_eq!(replay.message, error.message);
    let prefix = replay.prefix.unwrap();
    let withdraw = prefix
        .invocations
        .iter()
        .find(|invocation| invocation.command == "withdraw")
        .unwrap();
    assert_eq!(withdraw.completed_at, None, "a fault is not a completion");
    assert_eq!(
        prefix.states[withdraw.entry_state].system_fields()["Counter"]["balance"],
        WitnessValue::Int(100)
    );
    assert_eq!(
        prefix.states.last().unwrap().system_fields()["Counter"]["balance"],
        WitnessValue::Int(95)
    );
    assert!(
        matches!(replay.decision, Some(Step::Resume { invocation, .. }) if invocation == withdraw.id)
    );
    // The user's schedule: admit at 100, withdraw 10, deposit 5 after the last
    // write and before completion; completion is 95, not 90.
    let late = [start("withdraw"), resume(0), start("deposit"), resume(0)];
    let late = execute_process_schedule(&ir, &late).unwrap_err();
    assert!(late.contains("postcondition"), "{late}");
}

#[test]
fn stable_process_contract_holds_under_the_same_interference() {
    let ir = program(WITHDRAWALS);
    let outcome =
        abide::verify::check_process_contracts(&ir, &scope(&["withdraw_floor", "deposit"]))
            .unwrap();
    assert!(
        matches!(
            outcome,
            abide::verify::ProcessContractOutcome::Exhausted { .. }
        ),
        "{outcome:?}"
    );
}

#[test]
fn entity_process_contract_counterexamples_keep_the_receiver() {
    let ir = program(
        r"entity Wallet {
        balance: int = 100;
        action withdraw() when balance >= 90 ensures balance' == balance - 10 { balance' = balance - 10; }
        action deposit() when balance < 110 = { balance' = balance + 5; }
    }
    system Counter(wallets: Store<Wallet>) {
        command make() = { create Wallet in wallets { balance = 100; } }
        command take() { choose w: Wallet where true { w.withdraw(); } }
        command give() = { choose w: Wallet where true { w.deposit(); } }
    }",
    );
    let outcome =
        abide::verify::check_process_contracts(&ir, &scope(&["make", "take", "give"])).unwrap();
    let abide::verify::ProcessContractOutcome::Violation { schedule, error } = outcome else {
        panic!("{outcome:?}");
    };
    assert!(
        error.contains("postcondition") && error.contains("Wallet::withdraw"),
        "{error}"
    );
    let replay = execute_process_schedule(&ir, &schedule).unwrap_err();
    assert_eq!(replay.message, error.message);
    let prefix = replay.prefix.unwrap();
    let child = prefix
        .invocations
        .iter()
        .find(|invocation| invocation.command == "withdraw")
        .unwrap();
    let receiver = child
        .receiver
        .clone()
        .expect("entity invocation keeps its receiver");
    assert_eq!(
        receiver,
        abide::witness::op::EntitySlotRef::new("Wallet", 0)
    );
    assert_eq!(child.completed_at, None);
    let balance = |state: &abide::witness::op::State| {
        state.entity_slots()[&receiver].fields()["balance"].clone()
    };
    assert_eq!(
        balance(&prefix.states[child.entry_state]),
        WitnessValue::Int(100)
    );
    assert_ne!(
        balance(prefix.states.last().unwrap()),
        WitnessValue::Int(90)
    );
}

// ---------------------------------------------------------------------------
// Inferred write footprints (abide-69cg.6 slice D)
// ---------------------------------------------------------------------------

#[test]
fn inferred_footprints_cover_direct_transitive_receiver_and_allocation_writes() {
    let ir = program(
        r"entity Cell { x: int = 0; y: int = 0; action bump() = { x' = x + 1; } }
    system Counter(cells: Store<Cell>) {
        a: int = 0;
        b: int = 0;
        command own() = { a' = 1; }
        command via() { Counter::own(); }
        command touch() = { choose c: Cell where true { c.bump(); } }
        command make() = { create Cell in cells { x = 0; } }
    }",
    );
    let footprints = abide::verify::operation_footprints(&ir).unwrap();
    let system = |op: &str| footprints[&format!("Counter::{op}")].system_fields.clone();
    let entity = |op: &str| footprints[&format!("Counter::{op}")].entity_fields.clone();
    let field = |owner: &str, name: &str| (owner.to_owned(), name.to_owned());
    assert!(system("own").contains(&field("Counter", "a")));
    assert!(system("via").contains(&field("Counter", "a")), "transitive");
    assert!(!system("via").contains(&field("Counter", "b")));
    assert!(
        entity("touch").contains(&field("Cell", "x")),
        "any selected receiver"
    );
    assert!(!entity("touch").contains(&field("Cell", "y")));
    assert!(
        entity("make").contains(&field("Cell", "y")),
        "allocation initializes every field"
    );
}

#[test]
fn frames_constrain_own_writes_but_not_environment_writes() {
    let source = r"entity Wallet {
        balance: int = 100;
        hold: int = 0;
        action spend() when balance > 98 ensures true { balance' = balance - 1; }
        action poke() when hold < 2 = { balance' = balance + 1; hold' = hold + 1; }
    }
    system Counter(wallets: Store<Wallet>) {
        command make() = { create Wallet in wallets { balance = 100; } }
        command take() { choose w: Wallet where true { w.spend(); } }
        command nudge() = { choose w: Wallet where true { w.poke(); } }
    }";
    let ir = program(source);
    // Environment writes to the same receiver (an alias of the suspended
    // invocation's receiver), inside and outside its footprint, are allowed.
    let schedule = [
        start("make"),
        start("take"),
        resume(1),
        start("nudge"),
        resume(1),
        resume(1),
    ];
    execute_process_schedule(&ir, &schedule).unwrap();
    // A frame does not make an environment-writable field stable: the claim
    // that `hold` is unchanged across `spend` is refuted by interference.
    let unstable = program(&source.replace("ensures true", "ensures hold' == hold"));
    assert_ne!(
        source,
        source.replace("ensures true", "ensures hold' == hold")
    );
    let outcome =
        abide::verify::check_process_contracts(&unstable, &scope(&["make", "take", "nudge"]))
            .unwrap();
    assert!(
        matches!(&outcome, abide::verify::ProcessContractOutcome::Violation { error, .. } if error.contains("Wallet::spend")),
        "{outcome:?}"
    );
    // Without that interference the same claim holds.
    let quiet =
        abide::verify::check_process_contracts(&unstable, &scope(&["make", "take"])).unwrap();
    assert!(
        matches!(
            quiet,
            abide::verify::ProcessContractOutcome::Exhausted { .. }
        ),
        "{quiet:?}"
    );
}

// ---------------------------------------------------------------------------
// Process loop invariants and measures (abide-69cg.6 slice E)
// ---------------------------------------------------------------------------

const LOOPS: &str = r"system Counter {
    total: int = 0;
    command reset() = { total' = 0; }
    command countdown() { var n = 3; while n > 0 decreases n { n = n - 1; } }
    command fill() when total == 0 {
        var i = 0;
        while i < 2 invariant total >= i decreases 2 - i { total' = total + 1; i = i + 1; }
    }
    command drain() -> int {
        var n = 3;
        while n > 0 decreases n { n = n - 1; }
        return n;
    }
}";

fn exhausted(outcome: &abide::verify::ProcessContractOutcome) -> bool {
    matches!(
        outcome,
        abide::verify::ProcessContractOutcome::Exhausted { .. }
    )
}

fn violation(outcome: &abide::verify::ProcessContractOutcome, text: &str) -> bool {
    matches!(outcome, abide::verify::ProcessContractOutcome::Violation { error, .. } if error.contains(text))
}

#[test]
fn process_loop_measures_check_local_progress_at_loop_heads() {
    let ir = program(LOOPS);
    let outcome = abide::verify::check_process_contracts(&ir, &scope(&["countdown"])).unwrap();
    assert!(exhausted(&outcome), "{outcome:?}");
    // A measure that does not decrease is a fault at the next head visit.
    let stuck = program(&LOOPS.replace("decreases n { n = n - 1; }", "decreases n { n = n; }"));
    let outcome = abide::verify::check_process_contracts(&stuck, &scope(&["countdown"])).unwrap();
    assert!(violation(&outcome, "does not decrease"), "{outcome:?}");
    // Without a measure the same non-terminating loop has no reachable fault:
    // exhaustion claims the checked contracts, not progress or completion.
    let unmeasured = program(&LOOPS.replace("decreases n { n = n - 1; }", "{ n = n; }"));
    let outcome =
        abide::verify::check_process_contracts(&unmeasured, &scope(&["countdown"])).unwrap();
    assert!(exhausted(&outcome), "{outcome:?}");
}

#[test]
fn process_loop_invariants_must_survive_actual_interference() {
    let ir = program(LOOPS);
    let quiet = abide::verify::check_process_contracts(&ir, &scope(&["fill"])).unwrap();
    assert!(exhausted(&quiet), "{quiet:?}");
    let outcome = abide::verify::check_process_contracts(&ir, &scope(&["fill", "reset"])).unwrap();
    let abide::verify::ProcessContractOutcome::Violation { schedule, error } = outcome else {
        panic!("{outcome:?}");
    };
    assert!(error.contains("loop invariant"), "{error}");
    let replay = execute_process_schedule(&ir, &schedule).unwrap_err();
    assert_eq!(replay.message, error.message);
}

#[test]
fn a_process_loop_then_return_completes_with_its_result() {
    let ir = program(LOOPS);
    let outcome = abide::verify::check_process_contracts(&ir, &scope(&["drain"])).unwrap();
    assert!(exhausted(&outcome), "{outcome:?}");
    // Admission, initializer, four loop tests (the last one false), three
    // body steps and the returning completion.
    let schedule: Vec<_> = std::iter::once(start("drain"))
        .chain((0..9).map(|_| resume(0)))
        .collect();
    let trace = execute_process_schedule(&ir, &schedule).unwrap();
    assert_eq!(trace.completed, vec![0]);
    assert_eq!(trace.invocations[0].result, Some(WitnessValue::Int(0)));
}

#[test]
fn early_returns_from_process_loops_are_rejected_not_approximated() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("early.ab");
    std::fs::write(
        &path,
        "system Counter { command first() -> int { var n = 3; while n > 0 decreases n { if n == 2 { return n; } n = n - 1; } return 0; } }",
    )
    .unwrap();
    let Err(error) = driver::lower_files_for_execution(&[path]) else {
        panic!("an early return inside a process loop must be rejected");
    };
    assert!(
        format!("{error:?}").contains("early or nested function returns"),
        "{error:?}"
    );
}

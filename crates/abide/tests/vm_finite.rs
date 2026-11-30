//! Exhaustive comparison scope: all 585 programs over eight instructions,
//! lengths 0..3, with an independent bottom-first operational reference.
use abide::driver;
use abide::ir::types::{IRExpr, IRProgram, IRType, LitVal};
use abide::verify::{explore_verify_state_space, verify_all, VerificationResult, VerifyConfig};
use abide::witness::op::{State, WitnessValue};
use std::collections::{HashSet, VecDeque};
use std::fmt::Write;

#[derive(Clone, Copy, Debug)]
enum Instruction {
    Push(i64),
    Add,
    Sub,
    Pop,
    PrintTop,
    Halt,
}

impl Instruction {
    fn name(self) -> &'static str {
        match self {
            Self::Push(_) => "Push",
            Self::Add => "Add",
            Self::Sub => "Sub",
            Self::Pop => "Pop",
            Self::PrintTop => "PrintTop",
            Self::Halt => "Halt",
        }
    }
    fn operand(self) -> i64 {
        if let Self::Push(value) = self {
            value
        } else {
            0
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct Snapshot {
    pc: usize,
    stack: Vec<i64>,
    output: Vec<i64>,
    stopped: bool,
    ok: bool,
}

impl Snapshot {
    fn initial(pc: usize, stack: Vec<i64>) -> Self {
        Self {
            pc,
            stack,
            output: vec![],
            stopped: false,
            ok: true,
        }
    }
    fn resume(&self) -> Self {
        Self::initial(self.pc, self.stack.clone())
    }
    fn tick(&self, code: &[Instruction]) -> Self {
        assert!(!self.stopped);
        let mut next = self.clone();
        let Some(op) = code.get(self.pc).copied() else {
            next.stopped = true;
            next.ok = true;
            return next;
        };
        let needed = match op {
            Instruction::Add | Instruction::Sub => 2,
            Instruction::Pop | Instruction::PrintTop => 1,
            _ => 0,
        };
        if self.stack.len() < needed {
            next.stopped = true;
            next.ok = false;
            return next;
        }
        match op {
            Instruction::Push(value) => next.stack.push(value),
            Instruction::Add | Instruction::Sub => {
                let rhs = next.stack.pop().unwrap();
                let lhs = next.stack.pop().unwrap();
                next.stack.push(if matches!(op, Instruction::Add) {
                    lhs + rhs
                } else {
                    lhs - rhs
                });
            }
            Instruction::Pop => {
                next.stack.pop();
            }
            Instruction::PrintTop => next.output.push(*next.stack.last().unwrap()),
            Instruction::Halt => {
                next.stopped = true;
                return next;
            }
        }
        next.pc += 1;
        next
    }
}

fn integers(value: &WitnessValue) -> Vec<i64> {
    let WitnessValue::Seq(values) = value else {
        panic!("expected sequence: {value:?}")
    };
    values
        .iter()
        .map(|value| {
            let WitnessValue::Int(value) = value else {
                panic!("small-program integer: {value:?}")
            };
            *value
        })
        .collect()
}

fn snapshot(state: &State) -> Snapshot {
    let entity = state.entity_slots().values().next().unwrap();
    assert!(entity.active());
    let fields = entity.fields();
    let WitnessValue::Int(pc) = fields["pc"] else {
        panic!("cursor")
    };
    let WitnessValue::Bool(stopped) = fields["stopped"] else {
        panic!("stopped")
    };
    let WitnessValue::Bool(ok) = fields["ok"] else {
        panic!("ok")
    };
    let mut stack = integers(&fields["stack"]);
    stack.reverse(); // Abide's representation is top-first; the oracle is bottom-first.
    Snapshot {
        pc: pc.try_into().unwrap(),
        stack,
        output: integers(&fields["output"]),
        stopped,
        ok,
    }
}

fn source(code: &[Instruction], initial: &Snapshot, interactive: bool) -> String {
    let codes = code
        .iter()
        .map(|op| format!("@{}", op.name()))
        .collect::<Vec<_>>()
        .join(", ");
    let operands = code
        .iter()
        .map(|op| op.operand().to_string())
        .collect::<Vec<_>>()
        .join(", ");
    let stack = initial
        .stack
        .iter()
        .rev()
        .map(ToString::to_string)
        .collect::<Vec<_>>()
        .join(", ");
    let mut source = include_str!("fixtures/vm/vm.ab")
        .replace(
            "code: Seq<Instruction> = Seq()",
            &format!("code: Seq<Instruction> = Seq({codes})"),
        )
        .replace(
            "operands: Seq<int> = Seq()",
            &format!("operands: Seq<int> = Seq({operands})"),
        )
        .replace("pc: int = 0", &format!("pc: int = {}", initial.pc))
        .replace(
            "stack: Seq<int> = Seq()",
            &format!("stack: Seq<int> = Seq({stack})"),
        );
    source.push_str(
        r"
system InteractiveRunner(machines: Store<Machine>) {
  command tick() = { choose vm: Machine where not vm.stopped { vm.tick(); } }
  command reset() = { choose vm: Machine where true { vm.reset(); } }
  command resume() = { choose vm: Machine where vm.stopped { vm.resume(); } }
}
",
    );
    let system = if interactive {
        "InteractiveRunner"
    } else {
        "Runner"
    };
    write!(
        source,
        r"
verify safety {{
  assume {{ store machines: Machine[1]; let runner = {system} {{ machines: machines }}; }}
  assert always all vm: Machine | vm.pc >= 0;
}}
"
    )
    .unwrap();
    if !interactive {
        source.push_str(
            r"
verify fair_termination {
  assume { store machines: Machine[1]; let runner = Runner { machines: machines }; fair Runner::tick; }
  assert all vm: Machine | eventually vm.stopped;
}
",
        );
    }
    source
}

fn reference_states(
    code: &[Instruction],
    initial: Snapshot,
    interactive: bool,
) -> HashSet<Snapshot> {
    let mut queue = VecDeque::from([initial.clone()]);
    let mut seen = HashSet::from([initial]);
    while let Some(state) = queue.pop_front() {
        let mut successors = Vec::new();
        if !state.stopped {
            successors.push(state.tick(code));
        }
        if interactive {
            successors.push(Snapshot::initial(0, vec![]));
            if state.stopped {
                successors.push(state.resume());
            }
        }
        for next in successors {
            if seen.insert(next.clone()) {
                queue.push_back(next);
            }
        }
    }
    seen
}

fn lower_program(code: &[Instruction], initial: &Snapshot, interactive: bool) -> IRProgram {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("vm.ab");
    std::fs::write(&path, source(code, initial, interactive)).unwrap();
    driver::lower_files(&[path]).unwrap().ir_program
}

fn check_program(code: &[Instruction], initial: &Snapshot, interactive: bool) -> usize {
    check_lowered_program(
        &lower_program(code, initial, interactive),
        code,
        initial,
        interactive,
    )
}

fn check_vm_edge(
    code: &[Instruction],
    from: &Snapshot,
    to: &Snapshot,
    label: &str,
    interactive: bool,
) {
    let expected = if label == "stutter" {
        from.clone()
    } else if label.contains("::tick") {
        from.tick(code)
    } else if label.contains("::reset") {
        assert!(interactive);
        Snapshot::initial(0, vec![])
    } else if label.contains("::resume") {
        assert!(interactive && from.stopped);
        from.resume()
    } else {
        panic!("unexpected edge: {label}")
    };
    assert_eq!(*to, expected, "{code:?}: {label}: {from:?} -> {to:?}");
    if label == "stutter" || label.contains("::tick") {
        // Alloy's single-run safety properties, checked on every edge of
        // the closed graph (including every loopback, with no lasso bound).
        assert!(to.pc >= from.pc);
        assert!(to.output.starts_with(&from.output));
        if from.stopped {
            assert_eq!(from, to);
        }
        if label.contains("::tick") {
            let remaining = |s: &Snapshot| {
                if s.stopped {
                    0
                } else {
                    code.len().saturating_sub(s.pc) + 1
                }
            };
            assert!(remaining(to) < remaining(from));
            if to.stopped {
                assert_eq!(
                    (to.pc, &to.stack, &to.output),
                    (from.pc, &from.stack, &from.output)
                );
            }
            if !to.ok {
                assert!(!from.stopped && from.pc < code.len());
                let needed = match code[from.pc] {
                    Instruction::Add | Instruction::Sub => 2,
                    Instruction::Pop | Instruction::PrintTop => 1,
                    _ => 0,
                };
                assert!(from.stack.len() < needed);
            }
        }
    }
    // Initially ok is true; only the underflow edge above can introduce
    // Error, and reset/resume clear it. Thus every Error has a past cause.
    assert!(to.ok || to.stopped);
}

fn check_lowered_program(
    ir: &IRProgram,
    code: &[Instruction],
    initial: &Snapshot,
    interactive: bool,
) -> usize {
    // General helper contracts are proved separately by vm_full_run. This
    // check evaluates their actual bodies for every reachable concrete state.
    let config = VerifyConfig {
        no_fn_verify: true,
        no_prop_verify: true,
        unbounded_only: true,
        overall_timeout_ms: 2000,
        ..VerifyConfig::default()
    };
    let graph = explore_verify_state_space(ir, &ir.verifies[0], &config)
        .unwrap()
        .expect("VM must have a complete explicit graph");
    assert_eq!(graph.depth_bound, None);
    let states: Vec<_> = graph.states.iter().map(snapshot).collect();
    let expected = reference_states(code, initial.clone(), interactive);
    assert_eq!(
        states.iter().cloned().collect::<HashSet<_>>(),
        expected,
        "{code:?}, interactive={interactive}"
    );
    assert_eq!(&states[graph.initial_state], initial);
    let original = graph.states[graph.initial_state]
        .entity_slots()
        .values()
        .next()
        .unwrap()
        .fields();
    for state in &graph.states {
        let fields = state.entity_slots().values().next().unwrap().fields();
        assert_eq!(fields["code"], original["code"]);
        assert_eq!(fields["operands"], original["operands"]);
    }
    for edge in &graph.transitions {
        check_vm_edge(
            code,
            &states[edge.from],
            &states[edge.to],
            &edge.label,
            interactive,
        );
    }
    for (index, state) in states.iter().enumerate() {
        let edges: Vec<_> = graph
            .transitions
            .iter()
            .filter(|edge| edge.from == index)
            .collect();
        assert!(edges.iter().any(|e| e.label == "stutter"));
        if !state.stopped {
            assert!(edges.iter().any(|e| e.label.contains("::tick")));
        }
        if interactive {
            assert!(edges.iter().any(|e| e.label.contains("::reset")));
            if state.stopped {
                assert!(edges.iter().any(|e| e.label.contains("::resume")));
            }
        }
    }
    let results = verify_all(ir, &config);
    assert_eq!(results.len(), if interactive { 1 } else { 2 });
    assert!(results.iter().all(|r| matches!(r, VerificationResult::Proved { method, .. } if method.contains("explicit-state"))), "{code:?}: {results:#?}");
    states.len()
}

#[test]
fn exhaustive_vm_family_matches_reference_states_edges_and_fair_termination() {
    let alphabet = [
        Instruction::Push(-1),
        Instruction::Push(0),
        Instruction::Push(1),
        Instruction::Add,
        Instruction::Sub,
        Instruction::Pop,
        Instruction::PrintTop,
        Instruction::Halt,
    ];
    let mut programs = 0;
    let mut run_states = 0;
    let mut interactive_states = 0;
    for length in 0..=3 {
        for mut index in 0..8_usize.pow(length) {
            let code: Vec<_> = (0..length)
                .map(|_| {
                    let op = alphabet[index % 8];
                    index /= 8;
                    op
                })
                .collect();
            run_states += check_program(&code, &Snapshot::initial(0, vec![]), false);
            interactive_states += check_program(&code, &Snapshot::initial(0, vec![]), true);
            programs += 1;
        }
    }
    assert_eq!(
        (programs, run_states, interactive_states),
        (585, 1611, 1683)
    );
    println!("VM finite scope: {programs} programs; {run_states} single-run states; {interactive_states} interactive states; exact edges and fair termination checked");
}

#[test]
fn named_vm_scenarios_match_reference_state_counts() {
    use Instruction::{Add, Halt, Pop, PrintTop, Push, Sub};
    assert_eq!(
        check_program(
            &[Push(8), Push(3), Sub, Halt],
            &Snapshot::initial(0, vec![]),
            false
        ),
        5
    );
    assert_eq!(
        check_program(
            &[
                Push(10),
                Push(2),
                Push(3),
                Push(2),
                Sub,
                PrintTop,
                Pop,
                Add,
                PrintTop,
                Halt
            ],
            &Snapshot::initial(0, vec![]),
            false
        ),
        11
    );
    assert_eq!(
        check_program(&[Halt, Sub], &Snapshot::initial(1, vec![8, 3]), false),
        3
    );
    assert_eq!(
        check_program(
            &[Push(7), PrintTop, Pop, Pop],
            &Snapshot::initial(0, vec![]),
            false
        ),
        5
    );
    assert_eq!(
        check_program(&[Pop], &Snapshot::initial(20, vec![8]), false),
        2
    );
}

#[test]
fn vm_termination_needs_fairness_and_excludes_arbitrary_resets() {
    let code = [Instruction::Push(1), Instruction::Pop, Instruction::Halt];
    for interactive in [false, true] {
        let mut input = source(&code, &Snapshot::initial(0, vec![]), interactive);
        if interactive {
            input.push_str(r"
verify fair_termination {
  assume { store machines: Machine[1]; let runner = InteractiveRunner { machines: machines }; fair InteractiveRunner::tick; }
  assert all vm: Machine | eventually vm.stopped;
}
");
        } else {
            input = input.replace("fair Runner::tick;", "");
        }
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("negative.ab");
        std::fs::write(&path, input).unwrap();
        let ir = driver::lower_files(&[path]).unwrap().ir_program;
        let results = verify_all(
            &ir,
            &VerifyConfig {
                no_fn_verify: true,
                no_prop_verify: true,
                unbounded_only: true,
                overall_timeout_ms: 2000,
                ..VerifyConfig::default()
            },
        );
        assert!(
            matches!(&results[1], VerificationResult::LivenessViolation { .. }),
            "interactive={interactive}: {results:#?}"
        );
    }
}

// Reuse the production-lowered model and specialize ONLY input defaults. The
// TLA gate above separately parses/lowers every program; wider value coverage
// need not reparse identical function/transition bodies tens of thousands of times.
fn specialize_program(ir: &mut IRProgram, code: &[Instruction]) {
    let machine = ir
        .entities
        .iter_mut()
        .find(|entity| entity.name == "Machine")
        .unwrap();
    for field in &mut machine.fields {
        if !matches!(field.name.as_str(), "code" | "operands") {
            continue;
        }
        let Some(IRExpr::SeqLit { elements, ty, .. }) = &mut field.default else {
            panic!("sequence default")
        };
        let IRType::Seq { element } = ty else {
            panic!("sequence type")
        };
        *elements = code
            .iter()
            .map(|op| {
                if field.name == "code" {
                    let IRType::Enum { name, .. } = element.as_ref() else {
                        panic!("instruction type")
                    };
                    IRExpr::Ctor {
                        enum_name: name.clone(),
                        ctor: op.name().to_owned(),
                        args: vec![],
                        span: None,
                    }
                } else {
                    IRExpr::Lit {
                        ty: IRType::Int,
                        value: LitVal::Int {
                            value: op.operand(),
                        },
                        span: None,
                    }
                }
            })
            .collect();
    }
}

fn check_alloy_integer_scope(shard: usize) {
    let mut alphabet: Vec<_> = (-16..=15).map(Instruction::Push).collect();
    alphabet.extend([
        Instruction::Add,
        Instruction::Sub,
        Instruction::Pop,
        Instruction::PrintTop,
        Instruction::Halt,
    ]);
    let initial = Snapshot::initial(0, vec![]);
    let mut single = lower_program(&[], &initial, false);
    let mut interactive = lower_program(&[], &initial, true);
    let mut programs = 0;
    let mut checked = 0;
    let mut single_states = 0;
    let mut interactive_states = 0;
    for length in 0..=3 {
        for mut index in 0..37_usize.pow(length) {
            let code: Vec<_> = (0..length)
                .map(|_| {
                    let op = alphabet[index % 37];
                    index /= 37;
                    op
                })
                .collect();
            let pushes: HashSet<_> = code
                .iter()
                .filter_map(|op| match op {
                    Instruction::Push(value) => Some(*value),
                    _ => None,
                })
                .collect();
            // Alloy scope 7 = five mandatory instructions + at most two Push
            // atoms. Two atoms may have equal values; identity is unobservable.
            if pushes.len() > 2 {
                continue;
            }
            let selected = programs % 4 == shard;
            programs += 1;
            if !selected {
                continue;
            }
            specialize_program(&mut single, &code);
            specialize_program(&mut interactive, &code);
            single_states += check_lowered_program(&single, &code, &initial, false);
            interactive_states += check_lowered_program(&interactive, &code, &initial, true);
            checked += 1;
        }
    }
    assert_eq!(programs, 22300);
    assert_eq!(checked, 5575);
    println!("Alloy value scope shard {shard}: {checked} programs, {single_states} single-run states, {interactive_states} interactive states; exact arithmetic and complete graphs");
}

#[test]
fn alloy_value_scope_shard_0() {
    check_alloy_integer_scope(0);
}
#[test]
fn alloy_value_scope_shard_1() {
    check_alloy_integer_scope(1);
}
#[test]
fn alloy_value_scope_shard_2() {
    check_alloy_integer_scope(2);
}
#[test]
fn alloy_value_scope_shard_3() {
    check_alloy_integer_scope(3);
}

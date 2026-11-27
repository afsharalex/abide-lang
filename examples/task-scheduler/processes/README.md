# Process surfaces: current syntax and executable probes

`.done` is the built-in completion fact; `step` is its shorthand. `.Approved`
and `.Declined` below are the user's `Decision` enum variants. `.ok`/`.err` have
no special status unless the user declares those variants. Outcome qualifiers
require an enum result and must name its variants. `.done` is special even if an
enum happens to declare a variant spelled `done`.

| File | Existing form illustrated |
| --- | --- |
| `completion.ab` | Bare completion, explicit `.done`, custom outcomes, unconditional/outcome-gated successors |
| `arrows.ab` | Named-node arrow chains, qualified source outcomes |
| `joins.ab` | Repeated prerequisites are AND; independently enabled branches |
| `conditions.ab` | `and`, `or`, `not`, parentheses over completion/outcome facts |
| `match.ab` | Outcome match; comma-separated successors both become eligible |
| `reusable.ab` | Top-level proc instantiated with program `use` |
| `nested-use.ab` | Static proc composition, `as` alias, `checks::node` references |
| `system-owned.ab` | System-local proc using `self`, proc-start `requires` |
| `scene-operators.ab` | Scene `->`, `&`, `||`, `|`, `^|`, optional occurrences |

The program-root examples declare one package and a workflow instance pool
`[0..1]`, with a depth of six transitions. Both Z3 and CVC5 check ordering safety
and find approved/publication and declined/rejection witnesses. These are bounded
results, not unbounded termination or fairness proofs. The top-level reused proc
has the same explicit pool bound and controls as the inline variants.
Separate invocations require separate instance slots; completing an invocation
does not automatically restart or reset it.

Selecting a program schedules its proc transitions; its called systems remain
available for calls without becoming independent entry points. Explicitly selecting
a called system additionally exposes its ordinary commands. `system-owned.ab`
keeps the same safety assertion as a negative control: its public `publish` and
`reject` commands can run outside the proc, so that assertion correctly produces
a counterexample. Declaring a proc does not make commands private.

The commands deliberately omit duplicated ordering guards. Permanent CLI
regressions remove a publish dependency and separately select the called system;
both mutations must break safety. This distinguishes workflow enforcement from
vacuous safety or ordering enforced elsewhere. The witness assertions deliberately
negate reachability, so their expected counterexamples are positive existence
controls rather than faults in the implementation. Trace controls require the selected
workflow root and concrete endpoint fields. The seven program variants also
require successful explicit-state replay for both outcomes. Replay checks the
initial state and every transition independently of the solver; regression
controls reject forged outcome flags and out-of-order steps. Replay is a separate
reported result, and other fragments may still report a replay capability limit.

`check_processes.py` checks all eight frontend variants, every bounded workflow
contract and positive/negative scene outcomes on both backends. The historical
`--probe-workflows` flag remains accepted; workflow checks now always run.

```sh
python3 examples/task-scheduler/processes/check_processes.py --abide /path/to/abide
python3 examples/task-scheduler/processes/check_processes.py --abide /path/to/abide --probe-workflows
```

Other limits:

- `a -> (b || c) -> d`, direct command-call chains, `&`, `|`, `^|`, and a keyword
  `xor` are not accepted as general proc-body composition expressions. Named-node
  chains, Boolean prerequisites and outcome match are the current proc grammar.
- Scene `||` and `|` do not impose a relative order in the present ordering
  encoder. Neither should be described as a general CSP choice operator.
- `&` has restrictions: this probe uses commands on separate entity types.
  Compatible writes to the same entity type are still rejected by this route.
- `^|` constrains event occurrence. Each branch uses `{lone}` so exactly one may
  fire. Requiring both occurrences and XOR simultaneously is inconsistent.
- Named outcome tags work; general proc payload forwarding is not implemented.
- Boolean start guards and entity-valued proc parameters have separate executable
  regression controls. This does not establish the main scheduler's complete
  parameterized workflow as a proved end-to-end implementation.
- Direct entity updates can be interleaved with calls and nested operations.
  Adjacent assignments to the same receiver are simultaneous; subsequent
  operations read their resulting state. Guards, frames and FSM edges apply at
  each operation. Iteration captures active members on entry and uses slot order.
  Exact mixed-body and both-backend replay controls live in `proc_workflows.rs`.
- Proc dependency cycles are rejected. Recurrence/retry is not obtained by making
  a cyclic needs graph, and fairness is never implied by an edge or join.

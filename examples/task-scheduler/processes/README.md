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

The inline proc probes declare one package and a workflow instance pool `[0..1]`.
The reusable top-level example currently cannot name that imported proc in a
verify pool bound; it remains an elaboration-only demonstration.
Separate invocations require separate instance slots. The pool is bounded here;
this is not automatic restart/reset of an already completed invocation.

**Verification boundary discovered while writing these probes:** the proc
programs elaborate, but their end-to-end verification must not yet be advertised
as a correct implementation of the intended dependency graph. Direct primed
field assignments inside selected command bodies produced safety and
unreachability CHECKED results together. Using equivalent entity actions exposed
counterexamples with bare `publish`/`reject` events, outside the intended graph.
The model deliberately leaves those operations unguarded so this boundary cannot
be hidden by duplicating all the graph constraints in the commands themselves.
`workflow_safety` remains the intended requirement; it has not been weakened.
Publication/rejection witness targets must be counterexamples to their negated
reachability claims, and their traces still need workflow provenance.

`check_processes.py` checks all eight front-end variants and exact positive and
negative **scene** outcomes on both backends. It does NOT label the proc programs
verified. `--probe-workflows` additionally requires each proc safety obligation
to pass and both reachability controls to fail; it currently fails, intentionally
keeping this verification gap visible. The scheduler's original passing safety
suite remains independent. This is a capability demonstration and a collection
of regression probes, not a workaround for missing proc guarantees.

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
- Meaningful parameterized proc-start guards and entity-valued proc parameters
  exposed additional lowering issues during this review; existing parser/lowering
  tests do not establish their execution correctness. The main project's
  parameterized procs remain structural demonstrations, not proved workflows.
- Proc dependency cycles are rejected. Recurrence/retry is not obtained by making
  a cyclic needs graph, and fairness is never implied by an edge or join.

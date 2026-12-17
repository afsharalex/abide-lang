# CLI Reference

Use `abide --version` (or `-V`) to print the CLI version and ask the linked
Z3 and CVC5 libraries for their versions. This works without a project or
separately installed solver executables.

The `abide` binary exposes these subcommands:

- `lex`
- `parse`
- `elaborate`
- `emit-ir`
- `export-temporal`
- `verify`
- `run`
- `simulate`
- `trace`
- `qa`
- `repl`

## `abide lex`

Lex a source file or every `.ab` source under a directory and print tokens.

```sh
abide lex spec.ab
abide lex specs/
```

## `abide parse`

Parse a source file or every `.ab` source under a directory and print the AST.

```sh
abide parse spec.ab
abide parse specs/
```

## `abide elaborate`

Load one or more source files or directories, resolve names, and print elaborated output.

```sh
abide elaborate types.ab system.ab checks.ab
abide elaborate specs/
```

## `abide emit-ir`

Emit the lowered IR as JSON.

```sh
abide emit-ir spec.ab
abide emit-ir specs/
```

## `abide export-temporal`

Export compiled temporal formulas for verify blocks as JSON.

```sh
abide export-temporal spec.ab
abide export-temporal specs/
```

## `abide verify`

Run verification across verify blocks, scenes, theorems, props, and function contracts.

```sh
abide verify spec.ab
abide verify specs/
abide verify spec.ab --solver auto --stream
abide verify spec.ab --bounded-only
abide verify spec.ab --report json reports/
abide verify examples/relations.ab --witness-semantics relational
```

Selected flags:

- `--solver {z3,cvc5,auto,both}`
- `--chc-solver {z3,cvc5,auto}`
- `--bounded-only`
- `--finite-bmc` (experimental finite safety route, Z3)
- `--unbounded-only`
- `--timeout <secs>`
- `--bounded-timeout <secs>`
- `--proof-timeout <secs>`
- `--induction-timeout <secs>`
- `--bmc-timeout <secs>`
- `--prop-bmc-depth <depth>`
- `--no-bmc-iterative-deepening`
- `--ic3-timeout <secs>`
- `--ic3`
- `--cvc5-sygus`
- `--no-prop-verify`
- `--no-fn-verify` skips standalone function contracts. Generated atomic
  operation bodies still require safety and termination checks. Computed
  constants that require initializer verification remain unavailable.
- `--no-relational-symmetry-breaking`
- `--stream` — print completed verification results as targets finish
- `--witness-semantics {operational,relational}`
- `--verbose`
- `--debug-evidence`
- `--report <format> [output_dir]`
- `--target <target>`
- `--trace-artifact <path>`

With `use Commerce::* as C;`, select an imported function with
`--target fn:C::total` or `--target fn:Commerce::total`. A unique name
also works without the kind, as in `--target Commerce::total`. If a
selected import and a lemma both use `total`, specify `fn:total` or
`lemma:total`. Reports use the defining module's name for the imported
function. Focused checks retain required dependencies.

`CHECKED` is the bounded trace-prefix result kind. It means no counterexample
was found within the explored transition depth. The depth can include stutter
steps, and it is not exhaustive reachable-state exploration or all-instance
coverage.

Human `verify` output is formatted for terminal scanning. Each result row
shows verdict, target, duration, and detail columns. Long detail text wraps
under the detail column, and wrapped rows are separated with a blank line.
When the terminal supports color, successful verdicts such as `PROVED`,
`CHECKED`, and `PASS` are green; trusted or admitted verdicts are yellow; and
failing verdicts such as `COUNTEREXAMPLE`, `UNPROVABLE`, `FAILED`, `DEADLOCK`,
and liveness violations are red. Captured or piped output is kept plain.

Do not parse human terminal output for automation. Use `--report json`,
`--report markdown`, `--report html`, or `--trace-artifact` when scripts need
stable machine-readable verification results or evidence.

Ordinary `verify` runs bounded/exploration checking by default with a
30-second bounded timeout. Theorem, lemma, function-contract, and IC3/PDR proof
workflows use a separate 120-second proof timeout by default. `--timeout`
sets a generic timeout for every class that does not have a more granular
override. `--bounded-timeout` applies to bounded workflows and BMC fallbacks;
`--proof-timeout` applies to proof workflows, theorem/lemma induction, function
contracts, and IC3/PDR. Backend-specific flags are most specific:
`--bmc-timeout` overrides `--bounded-timeout`, while `--induction-timeout` and
`--ic3-timeout` override `--proof-timeout`. A timeout value of `0` disables that
timeout class.

JSON reports and trace artifacts include the resolved timeout policy:
`overall_timeout_ms`, `bounded_timeout_ms`, `proof_timeout_ms`, and the concrete
backend timeouts. This makes it clear whether a result used bounded or proof
timeout policy. When a bounded `CHECKED` result may need an unbounded proof
attempt, Abide reports that and suggests an explicit proof-mode rerun. Use
`--ic3` to opt verify blocks into IC3/PDR proof search, or `--unbounded-only`
when you want proof search without the bounded fallback. Scenes and
`run`/`simulate` remain bounded/execution workflows and do not use proof
engines.

`run`/`simulate` sample numeric and other non-enumerated command parameters.
Finding no enabled sample is not evidence that no command can execute: an
incomplete parameter search reports an inconclusive execution error and does not
emit a deadlock artifact. This also applies when finite parameter combinations
exceed the sampling cap. Exact real execution reports unsupported representations
or resource limits without rounding or restricting the mathematical real domain.
Verification reports disclose that domain and the partial execution capability in
`numeric_semantics.real`; concrete replay status is reported separately when
attempted.

`--finite-bmc --solver z3` explicitly selects the experimental finite bounded
safety route for verify blocks. It checks every prefix from depth zero through
the declared bound and reports `CHECKED`, never `PROVED`. With `no stutter`, a
reachable deadlock is checked before extending each prefix; a deadlock at the
final bound is outside that check. Inconsistent initialization is an input error.
Counterexamples require both finite-core and source-level concrete replay;
deadlocks require finite-core replay. Reports preserve source locations and
include `finite_store_scope` assumptions with each store's exact minimum and
capacity. [The payment regression](../crates/abide/tests/fixtures/finite/payment.ab)
is a runnable example:

```sh
abide verify crates/abide/tests/fixtures/finite/payment.ab --finite-bmc --solver z3
```

The initial fragment supports one system, Boolean and fieldless-enum state,
state invariants, sequential direct system assignments and chosen entity actions
with simultaneous field updates. Stores must be explicit, with one store per
entity type and their parameter names retained. Minimum active population is
currently limited to zero, one or full capacity; population is fixed during a
trace. Equality, Boolean connectives and entity quantifiers are supported.
Unsupported inputs fail explicitly, including inside empty scopes. Numeric
state, identity, creation, command parameters, choose-binder shadowing, cross-system
calls, fairness and temporal goals beyond invariant `always` wrappers are outside
this route. It does not fall back to another verifier. Other commands and the
default verification route retain their existing behavior. Hard wall deadlines
use the existing CLI worker supervisor; library calls do not gain process
isolation from this flag.

Behavioral `PROVED` results disclose the entity capacities actually used by their
backend. Induction and IC3 remove the time-depth bound, not the entity bound;
explicit-state exhaustion covers the reachable finite model. JSON results include
one assumption per entity type, for example:

```json
{"kind": "finite_entity_scope", "entity": "Order", "slots": 2}
```

These entries are sorted by entity name. Capacities can be inferred or enlarged
for proof search, so use the reported values rather than inferring them from the
source store declarations. The human-readable method includes the same capacities.
`CHECKED` remains a bounded trace-prefix result; `ADMITTED` remains a trusted
admission. Existing JSON readers must accept the new assumption kind.

Scene outcomes distinguish evidence from execution errors. `scene_pass` means a
witness was found; `scene_fail` means the scenario is unsatisfiable.
`scene_unknown` carries `category: "timeout"` or `"solver_unknown"` when the
solver cannot decide. `verification_error` carries `category: "unsupported"`,
`"invalid_input"`, or `"internal"` when verification cannot run correctly.
Errors and unknowns include `phase` and `backend`, plus the source location when
available. They are failures for the command exit status, but do not claim a
counterexample or an impossible scene. Other completed results remain in the
report. Clients should inspect these fields instead of parsing reason text.

If the verifier establishes that no initial state satisfies a `verify` block's
assumptions and declared initial values, the command exits unsuccessfully.
The result has `kind: "verification_error"`, `category: "invalid_input"`
and `phase: "initial_state"`. Check for conflicts between initial predicates,
field defaults and store sizes. This diagnostic is distinct from a deadlock
in a reachable state.

CLI verification runs native solvers in child processes. A native crash reports
`verification_error` with `phase: "worker"` and `category: "internal"`; expiration
of the overall command deadline reports `category: "timeout"`. Completed results
survive either failure. With `--solver both`, each backend runs separately; if one
fails, its error retains the other backend's verdict in `completed_results`, with
the backend name. That partial verdict does not count as agreement between solvers.
Streaming output also preserves results emitted before failure. The overall
timeout covers both backend runs together; setting it to zero disables this
process deadline. Direct library calls remain in-process.

Safety BMC searches depths incrementally by default so counterexamples stop at
the first failing bound. Use `--no-bmc-iterative-deepening` to run the selected
bound directly when stuttering is allowed. With `no stutter`, BMC always checks
every shorter prefix, including the initial state: a terminal branch may violate
safety even though it cannot extend to the selected bound.

Props are first tried with the proof-oriented tiers. If a prop falls back to
bounded checking, `--prop-bmc-depth` controls that fallback depth.

`--solver cvc5` can use cvc5 for supported SMT checks. Cvc5
SyGuS invariant synthesis is experimental and disabled by default. Use
`--solver cvc5 --cvc5-sygus` or `--solver both --cvc5-sygus` to enable it.
CLI workers enforce the overall deadline even though the cvc5 Rust API has no
hard cancellation hook; library callers must supply their own isolation. Unsupported
SyGuS fragments report `Unprovable` under `--unbounded-only`; otherwise the
verifier falls back to the ordinary bounded tiers instead of claiming a proof.

Relation counterexamples use the normal verify result path. With relational
witness evidence available, human output shows derived tuple sets and JSON
reports include the same witness envelope.

## `abide run`

Run one seeded model execution without the solver.

```sh
abide run spec.ab --steps 25
abide run spec.ab --seed 7 --slots 8
abide run spec.ab --scope Order=12 --system Commerce
abide run spec.ab --trace-artifact traces/run.json
```

Selected flags:

- `--steps <n>`
- `--seed <n>`
- `--slots <n>`
- `--scope Entity=SLOTS`
- `--system <name>`
- `--trace-artifact <path>`

`run` currently resolves runnable candidates from the source files passed on
the command line. If more than one system exists, choose one with `--system`.
Directory target support and a future `--target` selector are tracked
separately.

For supported atomic commands and entity actions, `run` checks `ensures`
when the operation completes. In `ensures balance' == balance + n`, the
two balances are the values after and before that particular call.
This includes delegated calls and operations evaluated while looking for
executable candidates. A false postcondition stops the run with the
operation name. An evaluation error, such as incomplete quantifier
coverage, also stops the run and explains what could not be checked.
Neither error writes a successful trace. A successful run covers only
the executions sampled.

When sampling a state assertion such as
`assert always all x: Cell in cells | x.value >= 0;`, `run` checks only
active slots in the named store. Each `verify` block assigns separate
ranges to stores of the same entity type in declaration order. For two
`Cell[0..1]` stores, slot 0 belongs to the first and slot 1 to the second.
Use `--scope Cell=2` to provide both slots. If a live cell falls outside
the declared ranges, evaluating a store-qualified assertion reports an error.
The simulation still starts with empty stores and uses its own slot limits.
Sampling an assertion does not apply the block's other assumptions.

## `abide simulate`

`simulate` has the same behavior and flags as `run`.

## `abide trace`

Inspect structured artifacts emitted by `verify --trace-artifact` or `run --trace-artifact`.

```sh
abide trace traces/run.json
abide trace traces/run.json draw
abide trace traces/run.json state 1
abide trace traces/run.json diff 0 1
abide trace traces/run.json --artifact 2 json
```

Subcommands:

- `list`
- `draw`
- `state <index>`
- `diff <from> <to>`
- `json`

`draw` prints selected transitions, nondeterministic choices, observations, and state changes. Liveness artifacts are lasso-shaped when native liveness evidence is available; `list`, `draw`, and `state` show the loop-start frame.

Flags:

- `--artifact <id>`

## `abide qa`

Run one QA script or every `.qa` script under a directory.

```sh
abide qa checks.qa -f .
abide qa checks.qa -f specs --format json
abide qa qa/ -f specs
```

Flags:

- `-f, --from <dir>`
- `--format {human,json}`

With `--format json`, read one JSON object per line of standard output and
check the exit status. See [QA output and overlays](qa-language.md#execution-model).

## `abide repl`

Start the interactive REPL.

```sh
abide repl
abide repl .
abide repl . --vi
```

## File conventions

Current command behavior is driven by the subcommand, not the extension.

Common conventions:

| Extension | Typical use |
| --- | --- |
| `.ab` | Abide source files |
| `.qa` | QA scripts |

`lex` and `parse` accept one source file or one source directory. When given a
directory, they recursively discover `.ab` files, ignore QA scripts, process
files in deterministic path order, and group output by file.

`elaborate`, `emit-ir`, `export-temporal`, and `verify` accept any mix of `.ab`
files and directories. Directories are recursively expanded to `.ab` files,
deduplicated, and loaded in deterministic path order. This lets you run commands
against a project directory while still supporting C-compiler-style explicit
file lists.

`qa` accepts either one `.qa` script or a directory of QA scripts. Directory
targets recursively discover `.qa` files in deterministic path order and print
one aggregate QA summary. Use `-f, --from` to load the Abide source file or
directory that the QA scripts should inspect.

# Task scheduler: ownership, retries, credit, and policy publication

This is a multi-module specification project, with executable scenarios,
mathematical contracts, bounded safety checks, and deliberately failing controls.
It extends the smaller commerce and scheduler examples into a resource-owning
service with external decisions and several interacting lifecycles.

Start with [src/project.ab](src/project.ab), then read
[the requirements](checks/safety.ab) and [the stories](checks/stories.ab).
Run the acceptance suite before changing the model. A green suite means its
**listed obligations and negative controls produced their exact expected
verdicts**. It does not mean every possible deployment or entity population is
correct.

## Run it

Use an already-built `abide` CLI and Python 3.9 or later. From `abide-lang`:

```sh
python3 examples/task-scheduler/check.py --abide /path/to/abide \
  --report-dir /tmp/scheduler-review
```

The default suite runs Z3 and CVC5 **sequentially**, including all mutations.
IEEE telemetry uses Z3 only. Each invocation has a wall deadline; the runner
terminates its process group if exceeded. Reports and logs stay outside the
example. Use a new report directory for each run. No Cargo build is started.
`--solvers z3` selects a one-backend investigation, not the full default gate.

Individual entry points:

```sh
abide elaborate examples/task-scheduler/src/project.ab
abide verify examples/task-scheduler/checks/safety.ab --bounded-only
abide verify examples/task-scheduler/checks/stories.ab --bounded-only
abide verify examples/task-scheduler/src/algorithms.ab --solver cvc5
abide verify examples/task-scheduler/checks/planning.ab --bounded-only
abide verify examples/task-scheduler/checks/telemetry.ab --solver z3 --bounded-only
abide qa examples/task-scheduler/qa/structure.qa
abide qa examples/task-scheduler/qa/hypotheticals.qa
```

The project file is an Abide `program`, not a TOML manifest. Its wiring capacities
(eight jobs, four workers, two policies) are **not** the scopes of the checks.
Every stateful check declares its own stores. Verifying `project.ab` alone does
not run the separate acceptance files. Do not recursively verify this entire
directory expecting success: `controls/` contains expected failures, and
`ambitions/` records unproved boundaries.

## Process composition examples

[Process variants](processes/README.md) cover completion/outcome references,
arrow chains, joins, Boolean prerequisites, outcome matches, reusable/nested and
system-local procs, and scene composition operators. Their dedicated runner checks
bounded ordering and both decision outcomes on Z3 and CVC5. A selected system's
ordinary commands remain public; the system-owned example preserves this as a
negative control. These probes do not establish unbounded workflow termination.
The main `execute_job` proc uses the existing arrow shorthand.

## Model and business rules

```mermaid
flowchart LR
  Executor[External executor: approved or declined] --> Admission
  Admission --> Job
  Control[Control: resize, requeue, cancel] --> Job
  Scheduler[Scheduler: reserve, complete, retry, exhaust, cancel] --> Job
  Scheduler --> Worker
  Planning[Planning: create, tune, publish] --> QueuePolicy
```

A job starts queued with one unit of demand, two allowed attempts, and one exact
credit. Before its first attempt, its demand may be resized to one, two, or three
units; resizing clears authorization. Workers each have capacity two and execute
at most one job at a time. An approved three-unit job therefore cannot dispatch.
This deliberately distinguishes provider approval from local capacity.

Admission records the executor's **actual** response. Both responses remain
possible; no assumption restricts the provider to approval. Dispatch requires
approval, a queued job, an available worker with enough capacity, a remaining
attempt, and sufficient credit. It atomically establishes both ownership links
and reserves a quarter credit. `identity id` exposes an intrinsic unique ID;
`worker: identity` and `job: identity` are references, whose consistency must be
verified rather than assumed from their type.

Completion moves held credit to spent credit and releases the worker. A failed
first attempt refunds its reservation and becomes retryable. Requeue clears its
authorization, so another provider response is needed. Failure of the second
attempt is terminal. Cancellation of a running job also refunds and releases;
queued/retryable cancellation requires no worker. **This billing policy charges
only successful attempts.** Failed computation is free in this model; that is a
business decision, not a claim about all schedulers.

A worker can retire only when idle. A succeeded or cancelled job cannot reopen.
The FSM declarations make the intended graph visible; the action guards and
verification assertions establish the checked behavior. FSM syntax alone is not
the safety evidence.

Queue policy publication is a separate subsystem. It creates a draft, tunes one
priority, one tenant limit, and one record field, then publishes. Frame
requirements preserve neighboring values. The policy is **not automatically
applied to job dispatch**: this example does not claim that the policy's weights
control fairness or that its tenant limits enforce a tenant-wide quota.

The reusable `execute_job` process and inline `retry_job` process describe
command dependencies with `needs`. They do not assume that an approval occurs,
that a command is enabled, or that other commands cannot interleave. The safety
check binds the systems directly and permits their command interleavings.

## What is verified

| Entry point | Requirement and scope | Expected result |
| --- | --- | --- |
| `checks/safety.ab` | Two initially active jobs and two workers, depth six, default stuttering, no fairness. Credit conservation/nonnegativity, attempt bound, approval before running, reservation/settlement, capacity, ownership in both directions, exclusive assignment, and stable success/cancellation. Demand resizing is included. | `CHECKED` |
| `checks/stories.ab` | Reachable decline, reservation, completion, refund on cancellation, retry then success, retry exhaustion, cancellation before dispatch, concurrent use of two workers, and a capacity-sized job. Each starts with the model's defaults. | Nine `scene_pass` results |
| `checks/planning.ab` | Empty initial policy pool with capacity two, depth four; creation, update frames, tuning before publication. Separate scenes witness allocation and publication. | `CHECKED`, two `scene_pass` results |
| `src/systems/admission.ab` | Named proposition: Admission alone does not reserve or spend credit. Dispatch is outside this subsystem property. | Bounded `CHECKED` fallback, depth ten; **not** an unbounded theorem |
| `src/algorithms.ab` | Ten function contracts: arithmetic, checked increment, sequence/map/record updates, generic ADT projections, a loop and recursion; three mathematical lemmas, including an `under` context. | `fn_contract_proved` and `proved` |
| `checks/algorithms.ab` | Concrete immutable sequence and map update results. | Static `CHECKED`, depth zero |
| `checks/dependencies.ab` | Exact transitive closure of a four-stage dependency graph, excluding backward edges and cycles. | `CHECKED` |
| `checks/telemetry.ab` | Three exact-real increments total exactly 0.3; three binary64 increments by 0.1f exceed 0.3f. Depth three and a reachable scene. | Z3 `CHECKED` and `scene_pass` |

`CHECKED` concerns explored bounded trace prefixes within the stated populations;
it is neither arbitrary-depth proof nor exhaustive reachable-state exploration.
A scene establishes existence, not inevitability. Function/lemma proofs concern
their stated mathematical contracts. They do not prove the Rust implementation
or a deployed scheduler. The separate dependency relation is not automatically
proved equivalent to the process DAG.

No eventual-success claim is made: rejection, cancellation, retirement, and
stuttering are possible. Weak fairness on an admission command would not force
an approved response. Retrying forever is also not the intended contract; the
attempt bound is checked explicitly.

The seven-step retry scenes go beyond the depth-six safety check. They witness
those specific longer executions; they do not extend universal safety coverage
to seven or more steps.

## Why the requirements are not vacuous

The stories witness the important antecedents: running, succeeded, cancelled,
second attempt, failed, busy workers, and published policy. Empty-policy
verification is paired with actual creation and publication scenes. The
concurrency positive uses `activate {a, b}` to name two distinct existing jobs;
`one Job in jobs` is not a substitute for naming both members of a two-job pool.

The suite requires an unsatisfiable double-booking scene and an unsatisfiable
oversized-dispatch scene. It also copies the model to temporary directories and
applies ten implementation mutations:

- omit the reservation debit or completion charge;
- leave capacity allocated after release;
- record the wrong worker identity or use a nonunique identity reference;
- jump the attempt counter beyond its limit or bypass approval;
- publish an untuned policy or corrupt a neighboring priority;
- reverse the sign of the arithmetic charge.

The unchanged safety/planning assertions must find counterexamples; the charge
contract must fail. Contracts, expected verdicts, bounds, and fairness are never
weakened for mutants. Unknown, unsupported, admission, timeout, parser errors,
and internal errors do not satisfy a negative control. The runner checks complete
result-name/verdict inventories, exit statuses, and source hashes. These controls
make the example sensitive to realistic mistakes; they are not a proof of the
verifier's soundness. Counterexample reports retain their native evidence; the
suite does not claim universal concrete replay support.

## Language and tooling coverage

| Surface | Where it is exercised |
| --- | --- |
| Modules, includes, wildcard imports, project wiring, reusable/inline process DAGs | `src/project.ab` and the domain/service modules |
| Entities, owning/reference identities, actions, FSMs, derived fields, invariants | `src/domain/`, `src/planning.ab` |
| Systems, commands, queries, entity parameters, identity-based selection | Admission, Scheduler, Control, Planning; completion calls the ownership query in its guard |
| Interface and external outcomes | ExecutionProvider and Executor, with both approve and decline reachable |
| Predicates and propositions | `balanced`, `runnable`, `admission_does_not_charge` |
| Requires/ensures, refinements, match guards, loops/invariants/decreases, recursion | `src/algorithms.ab` |
| Mathematical integers/reals and binary64 | Accounting/algorithms and isolated `checks/telemetry.ab` |
| Enums, records, aliases, generic ADTs | Job/worker/policy statuses; Reservation; natural/positive/byte refinements; `Attempt<T>` and `Outcome<T,E>` concretely instantiated in functions |
| Sequences, maps, sets, tuples, relations, immutable updates | Algorithms, policy state, finite set selection and dependency closure |
| Verify/assume store scopes, activation, scenes, ordered events and external observations | `checks/` and `controls/` |
| Lemmas, `under`, theorem and external-proof surfaces | Checked math lemmas in algorithms; explicitly unproved/admitted examples in `ambitions/` |
| QA assertions, discovery, explanations, overlays | `qa/structure.qa`, `qa/hypotheticals.qa`, paired failing `qa/negative.qa` |

`Natural`, `PositiveUnits`, and `ByteValue` are refinements of mathematical
`int`. `increment_byte` requires a value below 255: it does not silently wrap.
The aliases `Units`, `RetryLimit`, and `Credit` illustrate vocabulary; the entity
fields use base types, and their intended state restrictions are checked
explicitly. Real accounting uses exact mathematical semantics; concrete real
execution is partial exact rational arithmetic, with explicit resource limits.
Floating-point telemetry never participates in the credit invariant.

QA graph reachability is an overapproximation that ignores numerical guards.
For example, it can display a retry cycle without establishing infinitely many
feasible retries. Complex Job guards also make its terminal-state summary
imprecise. The SMT scene and attempt-bound requirement carry the corresponding
semantic claims. QA output lists some generated process declarations as well as
source entities; those names are implementation artifacts.

## Current boundaries and ambitions

These are deliberately visible, rather than silently replaced by assumptions:

- **Value-indexed generics:** generic enum type parameters work here. Generic
  struct/function declarations and type-level value parameters such as a vector
  length are not implemented. `ambitions/type-and-proof-sketches.ab` contains
  commented intent, not accepted syntax. A value argument with a precondition
  and a length postcondition is useful today, but is not a dependent type.
- **Numbers.** The scheduler uses mathematical refinements for bounded inputs.
  For modular arithmetic see [four-bit rollover](../bitvectors/packet.ab).
  The [wire example](../bitvectors/wire.ab) uses `bv<8>` and `bv<16>` to
  specify byte order explicitly. The scheduler's telemetry uses binary64.
- **Unbounded system proof.** Run
  `abide verify ambitions/unbounded.ab --unbounded-only --timeout 15`
  from this example directory. Repeat with `--solver cvc5`. Both solvers
  prove credit conservation by induction over any number of transitions,
  including the imported `runnable` guard. The theorem shares one job and
  one worker. The separate `credit_is_conserved` proposition uses an inferred
  pool of six jobs and two workers. Neither proof covers arbitrary populations.
  Omitting `--unbounded-only` also requests bounded checks, which can exceed
  this deadline.
- **Automatic policy proposition.** `ambitions/policy-proposition.ab` retains
  the larger implicit proof context. Both solvers reached the 15-second
  command deadline in this example. The explicit depth-four check in
  `checks/planning.ab` covers only its declared policy scope.
- **Static set selection.** Z3 and CVC5 report `CHECKED` for the standalone
  comprehension in [static-set.ab](ambitions/static-set.ab). It checks a
  specific input set. The planning example also checks selection in a system.
- **External proofs:** `ambitions/external-proof.ab` records claims with `by`
  paths. They are **ADMITTED**, not checked Lean/Agda artifacts. Paths are
  explicitly placeholders. No such admission is imported into the main checks.
- **QA output.** The structure script returns valid JSON for quoted contracts.
  Run `abide qa examples/task-scheduler/qa/hypotheticals.qa --format json`
  to see four lines. The first assertion finds no cycle, the overlay adds
  `reopen`, the second assertion finds a cycle, and the explanation shows
  the path back to `@Draft`. The overlay changes only this QA session.
  The human summary counts two passing assertions and three executed queries.
  Exact terminal-set assertions for Worker and QueuePolicy have positive and
  negative controls;
  Job's graph summary remains informational because of its complex guards.
- **Query and execution limits.** The dispatch scene checks both
  `scheduler.owns(j, w)` and `admission.accepted(j)` against the final state
  alongside the corresponding field assertions. Forward execution of the collection policy currently rejects its
  map-literal default; SMT verification and scenes do support this model.
- **Module boundaries.** Planning's record and algorithms share a module
  across files. Map constructors take alternating keys and values.
  For coverage of imported records and aliases see the
  [module checks](../../crates/abide/tests/module_declaration_scope.rs).
- **Execution/verification and composition:** atomic model commands do not
  establish distributed transaction atomicity. No refinement mapping, deployment
  correspondence, general process-algebra law, or new composition semantics is
  claimed. A future proof language should connect such obligations explicitly.

The scheduler's `check.py` excludes the ambition files. The separate
[induction tests](../../crates/abide/tests/system_induction.rs) require
the credit theorem to prove at its declared scope on both solvers.
Inspect other claims by name and check each result's assumptions.

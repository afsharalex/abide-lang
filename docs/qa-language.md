# The QA Language

QA scripts inspect declarations and extracted state graphs, run verification or simulation, and inspect the resulting evidence. Ordinary statements occupy one line. A multi-line `abide { ... }` block embeds Abide source. Its contents use the [Abide language reference](operators-by-context.md).

QA runs in two contexts:
- **Interactive** — via `/qa` mode in the [REPL](repl.md)
- **Scripted** — via `abide qa script.qa` for CI/CD

## Statement Types

| Statement | Purpose | Output |
|-----------|---------|--------|
| `ask <query>` | Query, print result | Informational |
| `explain <query>` | Query with reasoning trace | Verbose informational |
| `assert <query>` | Query, fail if false | CI/CD gate (non-zero exit) |
| `load "path"` | Load specs from file or directory | N/A (scripts only) |
| `verify` | Run verification on the current in-memory spec and store evidence-bearing results as artifacts | Verification results + stored artifacts |
| `simulate [options]` | Run one seeded forward simulation and store the run as an artifact | Simulation summary + stored artifact |
| `explore [options]` | Enumerate the supported operational state space, optionally up to a transition depth | State-space artifact |
| `abide { ... }` | Embed Abide source in the current session | Updated in-memory model |
| `artifacts` | List stored artifacts from earlier `verify`, `simulate`, or `explore` statements | Artifact summaries |
| `show artifact <selector>` | Show artifact metadata and evidence summary | Artifact details |
| `draw artifact <selector>` | Draw a timeline view when the artifact is temporal | Timeline |
| `state artifact <selector> <n>` | Inspect a specific artifact state | State dump |
| `diff artifact <selector> <a> <b>` | Compare two artifact states | State diff |
| `export artifact <selector> json` | Print raw artifact JSON | JSON |

## Query Vocabulary

The following forms can follow `ask`, `explain` or `assert`. An assertion needs a Boolean answer. The separate `ask { ... }` table form is described under [Block-form queries](#block-form-queries).

| Form | What the answer describes |
| --- | --- |
| `entities`, `systems`, `types`, `interfaces` | Lists of declarations in the loaded model. |
| `reachable E.f -> @B`, `path E.f @A -> @B` | Reachability from the initial state, or a graph path between the supplied endpoints. |
| `initial E.f`, `terminal E.f`, `cycles E.f` | Initial value, sinks, or cycles in the extracted field graph. |
| `transitions from E.f == @A`, `updates on E.f @A -> @B`, `events on E.f` | Outgoing edges from A, updates responsible for the specified edge, or events affecting the field. |
| `fsms on E`, `transitions of E::f`, `terminal states of E::f` | Declared FSMs, their declared edges, or their declared terminal states. |
| `invariants on Owner`, `contracts on E.action`, `match-coverage E.f` | Declared invariants, operation contract information, or match coverage for the field. Listing a contract supplies no proof of it. |
| `cross-calls from S`, `deadlock S` | Cross-system calls, or whether a field graph of the system or a participating entity has a reachable sink. A sink in one field can coexist with enabled commands elsewhere. |
| `always [options] [on Owner] expr`, `eventually [options] [on Owner.f] expr` | Temporal property over the selected target. Both operators accept an owner or a field target. Inspect the result mode and bounds to see what was checked. |
| `not query`, `initial E.f == { @A }`, `terminal E.f == {}`, `terminal states of E::f == { @B }` | Negate a Boolean answer, or compare one of the three state-set queries with an exact set. |

**Why `from` and `of` matter.** Suppose the FSM permits `Ready -> Done` and `Ready -> Hidden`, and the only action updates `Ready` to `Done`. Then `ask transitions of Job::phase` lists **two** allowed edges. `ask transitions from Job.phase == @Ready` lists **one** extracted action edge. Both answers are useful when checking whether a documented lifecycle has an implementation.

### QA words and punctuation by context

| Spelling | Meaning |
| --- | --- |
| `on`, `from`, `of`, `states`, `.`, `::` | Identify a query target or its source. Write `E.f` for a field graph, `E.action` for a contract, and `E::f` after `transitions of` or `terminal states of` for the FSM declaration. |
| `@`, `->`, `==`, `{}`, `,` | State name, directed edge, or equality. In `transitions from E.f == @A`, equality selects the edge source. After a state-set query it compares the entire result. Commas separate set elements. |
| `ask { ... }`, `for`, `where`, `not`, `select` | Bind columns from the extracted graph, filter rows, exclude matches and project columns. `not` inside a block applies to its following predicate. |
| `state`, `initial`, `terminal`, `transition`, `(...)`, `from:`, `to:` | The four block predicates take arguments. A transition can be restricted by either endpoint. The statement `state artifact ...` instead reads a stored trace state. |
| `artifact`, `:`, `json` | Identify an artifact for inspection or export. A selector can be a session ID, a name, or `kind:name`. `export artifact selector json` emits the artifact itself. |
| `--steps`, `--seed`, `--depth`, `--system` | `simulate` accepts a step limit and random seed. `explore` accepts a depth. Both accept a system selector. |
| `--slots`, `--scope E=N`, `=` | Default finite slot count and per-entity overrides for `simulate`, `explore`, and semantic temporal queries. The equals sign binds an entity name to a count. |
| `"path"`, `//`, newline | Quote a load path. A double slash outside a quoted string starts a comment. A newline ends an ordinary script statement, including a block-form `ask`. |

The `--format json` option belongs to the CLI invocation. Slash commands such as `/qa` belong to the [interactive REPL](repl.md).

### State Machine Queries

```
ask terminal Order.status                    // sink states (no outgoing transitions)
ask initial Order.status                     // initial value recorded for the field
ask reachable Order.status -> @Shipped       // can @Shipped be reached?
ask path Order.status @Pending -> @Shipped   // transition path between states
ask cycles Order.status                      // circular transitions
ask transitions from Order.status == @Paid   // outgoing transitions from @Paid
```

These queries read the extracted graph of a finite lifecycle field on an entity or system. An edge summarizes a possible field update. Other state and guards may constrain whether a full execution can take that edge.

### Block queries

```qa
ask { for e, f, s where state(e, f, s) not transition(e, f, from: s) select e, f, s }
```

This lists states with no outgoing transitions. Use `state(e, f, s)`,
`initial(e, f, s)` or `terminal(e, f, s)` for a state, and
`transition(e, f)` with optional `from:` and `to:` filters for edges.
An unknown predicate, wrong argument count or invalid named filter is an
error even under `not` or on an empty graph. A script containing a query error exits
with a nonzero status. A valid query can return zero rows.

### Discovery Queries

```
ask entities                                 // list all entities
ask systems                                  // list all systems
ask types                                    // list all types
ask invariants on Account                    // declared entity invariants (listing, not proof)
ask invariants on Banking                    // declared system invariants (listing, not proof)
ask contracts on Account.deposit             // when, requires, ensures and updates
ask events on Order.status                   // which events touch this field
ask match-coverage Order.status              // match arm completeness
```

### Cross-System Queries

```
ask cross-calls from Commerce                // outgoing cross-system command calls
ask updates on Order.status @Pending -> @Paid  // what causes this transition
```

### Temporal Assertions

`always` and `eventually` assertions can run against a finite field graph or, when a bound is supplied, through bounded semantic verification:

```text
assert always on Order.status (status == @Pending or status == @Shipped)
assert always --slots 4 --scope Order=2 on Commerce (true)
assert eventually --slots 3 on Order (status == @Shipped)
```

`--slots` sets the default finite store scope. `--scope Entity=N` overrides one entity type. Scope overrides must name an entity used by the query; unknown or unused overrides fail instead of being ignored. Results that use semantic verification include the effective bound in their mode, such as `semantic:proved[slots=3]` or `semantic:counterexample[scopes=Order=2,Payment=4]`.

A field graph can check each owner's lifecycle, for example `assert always on Worker.status (all w: Worker | w.status == @Ready)`. Counting owners, selecting from a collection, or combining population claims inside a Boolean expression requires the semantic verifier. Its result reports the store scope. For example, with exactly two workers, `one w: Worker | true` is false. An unsupported collection expression produces a diagnostic.

The temporal body uses Abide expression syntax. The field-graph evaluator supports Boolean connectives and nested `always` and `eventually` over the selected field. It cannot establish how many entities satisfy a property. For example, this assertion previously passed incorrectly in `graph:field-projection` mode:

```qa
assert always on Job.phase (one j: Job in Set() | true)
```

Exactly one member cannot exist in an empty set. The old field projection dropped the binder's source and evaluated its body on the selected field. The current checker sends this claim to semantic verification. For a local Job declaration it returns a counterexample. Inspect the effective scope and any unsupported-query diagnostic. [Temporal evaluator](../crates/abide-qa/src/qa/exec.rs)

### Diagnostic Queries (`explain`)

`explain` gives the reasoning behind a result — not just the answer, but why:

```
explain reachable Order.status -> @Shipped
  true — path exists: @Pending -> submit -> @Confirmed -> ship -> @Shipped

explain not reachable Order.status -> @Refunded
  false — no action produces Order.status' = @Refunded;

explain terminal Order.status
  @Shipped, @Cancelled — no actions have when status == @Shipped or @Cancelled

explain cycles Order.status
  none — all transitions are acyclic
```

### Assertions (for CI/CD)

```
assert reachable Order.status -> @Shipped          // fail if not reachable
assert not cycles Order.status                     // fail if cycles exist
assert terminal Order.status == { @Shipped, @Cancelled }  // fail if terminals don't match
```

Assertions require a Boolean result and return a non-zero exit code on false or
an error. A collection is not implicitly true: use `ask terminal Order.status`
to inspect it, or compare it explicitly as above. State-set equality is exact;
order and repeated entries do not matter. `{}` is the empty set. It is also
available for `initial E.field` and `terminal states of E::field`. `not` negates
the complete Boolean query, including a set comparison or temporal query; it
does not turn an error into a successful assertion.

These structural comparisons describe the extracted graph or declared FSM,
not feasible executions or an unbounded system proof. Temporal queries retain
their documented graph/bounded evaluation modes. Fixed-form queries reject
extra trailing input; `//` comments are allowed outside quoted strings.

## QA Scripts

QA scripts are `.qa` files containing `load`, `ask`, `explain`, `assert`, `verify`, `simulate`, `explore`, and artifact inspection statements. `verify`, `simulate`, and `explore` store native artifacts in the current script session; the artifact commands inspect those stored objects rather than scraping terminal output.

```
// commerce.qa
load "src/commerce/"

ask entities
ask systems

assert reachable Order.status -> @Shipped
assert reachable Order.status -> @Cancelled
assert not cycles Order.status
assert terminal Order.status == { @Shipped, @Cancelled }

explain not reachable Order.status -> @Refunded
```

Run with:

```sh
$ abide qa commerce.qa
Loaded module Commerce (3 entities, 1 system)

ask entities: Order, Customer, PaymentIntent
ask systems: Commerce, Billing

assert reachable Order.status -> @Shipped: PASS
assert reachable Order.status -> @Cancelled: PASS
assert not cycles Order.status: PASS
assert terminal Order.status == { @Shipped, @Cancelled }: PASS

explain not reachable Order.status -> @Refunded:
  false — no action produces Order.status' = @Refunded;

4/4 assertions passed
```

## Artifacts In QA Scripts

`verify` runs the normal verification pipeline against the current in-memory spec and stores any evidence-bearing results as session-local artifacts. `simulate` runs one seeded forward execution and stores the resulting timeline as a native simulation artifact. Semantic temporal queries also store an artifact when the verifier produces evidence for a failed temporal query.

```qa
load "src/commerce/"

verify
simulate --steps 8 --seed 7 --system Commerce
artifacts
show artifact order_safety
draw artifact simulation:Commerce
state artifact simulation:Commerce 0
state artifact counterexample:order_safety 0
export artifact order_safety json
```

Artifact selectors can be:
- a numeric session ID (`1`)
- a source name (`order_safety`)
- a kind-qualified name (`counterexample:order_safety`)

Plain names resolve to the latest stored artifact with that source name in the current session. Numeric IDs remain available as low-level handles.

Artifacts are invalidated when the script changes the in-memory spec with an `abide { }` block, because the old evidence may no longer correspond to the new model.

Today, QA stores:
- evidence-bearing verification results that already emit native evidence objects: counterexamples, liveness violations, deadlocks, and admitted proof-artifact references
- evidence-bearing semantic temporal query failures
- native simulation runs produced by `simulate`
- bounded operational state spaces produced by `explore`

Scene results are still printed by `verify`, but they do not yet produce native artifacts.

`explore` builds a bounded operational state-space artifact from the loaded systems:

```text
explore [--depth N] [--slots N] [--scope Entity=N]... [--system NAME]
```

`--slots` sets the default store/system scope, `--scope` overrides the store slot count for a specific entity type, and `--system` restricts exploration to one loaded system. If `--depth` is supplied, exploration includes states reachable within that many transitions. If it is omitted, QA enumerates the finite operational fragment exhaustively.

With `--format json`, a semantic temporal query that stores evidence emits a
second JSON line describing the stored artifact:

```json
{"verb":"artifact","status":"stored","id":1,"name":"qa_temporal_always_on_commerce_true","kind":"deadlock","selector":"deadlock:qa_temporal_always_on_commerce_true"}
```

## Embedded Abide

An `abide { ... }` statement extends the in-memory model. An extension to a loaded entity uses its module. QA rebuilds the model and invalidates earlier artifacts when the specification changes. Keep the closing brace on its own line for a multi-line block. [Runnable example](../examples/lsp-commerce/qa/hypotheticals.qa)

## Execution Model

QA is its own small language. Query statements (`ask`/`explain`/`assert`), load/overlay statements (`load`, `abide { }`), and verification-artifact statements (`verify`, `simulate`, `explore`, `artifacts`, `show`, `draw`, `state`, `diff`, `export`) are parsed directly by the QA runner.

Structural QA queries execute against a FlowModel — a precomputed graph of state transitions extracted from the IR. Bounded temporal assertions with explicit scopes use semantic verification and disclose the effective finite bounds in their result mode.

**Interleavable operations are structural summaries.** An atomic operation (`= { ... }`) is one edge. An interleavable operation (a plain `{ ... }` body) is one edge per statement boundary that writes the field, labelled `run (interleavable, boundary k/n)`. The first boundary starts from the guard's state, and each later one from the operation's own previous write. A conditional write (`if` or `match` whose arms are all states) contributes one edge per alternative. A write QA cannot read is shown as `[unanalyzed write]` edges to every state, for atomic and interleavable operations alike, so an incomplete graph never supports `assert not reachable`. Other invocations may interleave between boundaries, and this graph does not model that, so `explain` paths through such edges carry a `structural summary` note. `abide verify` checks the exact interleavings.

**`explain` over `why_not`.** One keyword for both positive and negative diagnostics. `explain reachable ...` tells you why something is reachable. `explain not reachable ...` tells you why not.

**Reading action contracts.** `ask contracts on E.action` lists the enabledness
guard (`when`), each caller obligation (`requires`), the postcondition (`ensures`)
if present, and the updates. An action with `when true` can still have caller
obligations. Record updates use bracket notation, such as
`updates data' = data[objects := data.objects[oid := obj]]`. This is a structural
view of the compiled model. Use verification to check the claims.

**JSON output for CI.** With `--format json`, parse each line of standard
output as a JSON object and check the exit status. The [scheduler overlay
example](../examples/task-scheduler/qa/hypotheticals.qa) emits this event between
two passing assertions.

```json
{"verb":"abide","status":"ok","invalidated":0}
```

`invalidated` counts discarded artifacts. An overlay adds no assertion or
executed query. A failed block gives a nonzero exit and emits errors with
`status` set to `error`, a `stage` of `lex`, `parse` or `rebuild`, and a
`message`. Verification, simulation and exploration summaries use
`status` set to `result`, which carries no proof guarantee. An explicit
`export artifact ... json` emits the artifact itself on one line.

## Block-Form Queries

A block-form `ask` is a single QA statement. Write it on one line in a script.

```qa
ask { for e, f, s where state(e, f, s) not transition(e, f, from: s) select e, f, s }
```

The current evaluator starts with extracted (entity, field, state) rows. `for` names the columns positionally, `where` keeps rows matching a predicate, `not` excludes matching rows, and `select` projects output columns. `state(e,f,s)`, `initial(e,f,s)` and `terminal(e,f,s)` test the named state. `transition(e,f, from: s1, to: s2)` tests an edge; either named endpoint can be omitted. An empty result is a table with zero rows. [Evaluator](../crates/abide-qa/src/qa/exec.rs)

An unknown block predicate previously evaluated to false without a diagnostic. On a three-state field, `where statte(e, f, s)` therefore returned zero rows and `not statte(e, f, s)` returned all three. Both had status `ok`. Both now report the unknown name and fail the script.

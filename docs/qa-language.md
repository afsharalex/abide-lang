# The QA Language

QA (Query Abide) is a small, purpose-built language for querying specifications structurally. It answers questions about your spec without running the solver — what states are reachable, where are the cycles, what transitions exist, what events touch a field.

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
| `artifacts` | List stored artifacts from earlier `verify`, `simulate`, or `explore` statements | Artifact summaries |
| `show artifact <selector>` | Show artifact metadata and evidence summary | Artifact details |
| `draw artifact <selector>` | Draw a timeline view when the artifact is temporal | Timeline |
| `state artifact <selector> <n>` | Inspect a specific artifact state | State dump |
| `diff artifact <selector> <a> <b>` | Compare two artifact states | State diff |
| `export artifact <selector> json` | Print raw artifact JSON | JSON |

## Query Vocabulary

### State Machine Queries

```
ask terminal Order.status                    // sink states (no outgoing transitions)
ask initial Order.status                     // source states (default values)
ask reachable Order.status -> @Shipped       // can @Shipped be reached?
ask path Order.status @Pending -> @Shipped   // transition path between states
ask cycles Order.status                      // circular transitions
ask transitions from Order.status == @Paid   // outgoing transitions from @Paid
```

These queries operate on the entity's state graph — the graph of possible transitions derived from actions and their guards.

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
ask contracts on Account.deposit             // guards/ensures on an action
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

## Hypothetical Scenarios

QA scripts can test "what if" scenarios using inline `abide { }` blocks that extend existing entities with new actions. The block must declare its module so the extension merges correctly:

```
// tests/refund.qa
load "src/commerce/"

abide {
  module Commerce;

  entity Order {
    action refund() when status == @Confirmed = {
      status' = @Refunded;
    }
  }
}

assert reachable Order.status -> @Refunded
explain path Order.status @Pending -> @Refunded
```

The `abide { }` block adds the `refund` action to the existing `Order` entity in-memory. The original spec files are not modified. This lets you explore design alternatives without changing production specs.

**Key rules:**
- `abide { }` blocks must include a `module` declaration matching the loaded specs
- Actions and fields are merged into existing entities (new actions added, existing ones preserved)
- `load` stays pure — it loads Abide files normally; duplicate entities across files are errors
- The `FlowModel` is rebuilt after each `abide { }` block

## Name Disambiguation

QA commands (`ask reachable ...`) and user function calls (`ask(x)`) are syntactically disjoint. The parser distinguishes by the second token — a QA subcommand keyword vs a parenthesis:

```
ask reachable Order.status -> @Shipped    // QA command (ask + reachable)
ask(42)                                    // user function call (ask + parenthesis)
```

If a user-defined name shadows a QA subcommand keyword, the module qualifier resolves the ambiguity: `Commerce::reachable(x)`.

## Execution Model

QA is its own small language. Query statements (`ask`/`explain`/`assert`), load/overlay statements (`load`, `abide { }`), and verification-artifact statements (`verify`, `simulate`, `explore`, `artifacts`, `show`, `draw`, `state`, `diff`, `export`) are parsed directly by the QA runner.

Structural QA queries execute against a FlowModel — a precomputed graph of state transitions extracted from the IR. Bounded temporal assertions with explicit scopes use semantic verification and disclose the effective finite bounds in their result mode.

**Interleavable operations are structural summaries.** An atomic operation (`= { ... }`) is one edge. An interleavable operation (a plain `{ ... }` body) is one edge per statement boundary that writes the field, labelled `run (interleavable, boundary k/n)`. The first boundary starts from the guard's state, and each later one from the operation's own previous write. A conditional write (`if` or `match` whose arms are all states) contributes one edge per alternative. A write QA cannot read is shown as `[unanalyzed write]` edges to every state, for atomic and interleavable operations alike, so an incomplete graph never supports `assert not reachable`. Other invocations may interleave between boundaries, and this graph does not model that, so `explain` paths through such edges carry a `structural summary` note. `abide verify` checks the exact interleavings.

**`explain` over `why_not`.** One keyword for both positive and negative diagnostics. `explain reachable ...` tells you why something is reachable. `explain not reachable ...` tells you why not.

**`--format json` for CI.** Machine-readable output for automated pipelines. Each result is a JSON object.

## Block-Form Queries

For power users, advanced relational queries:

```
ask {
  for e, f, s where state(e, f, s)
  not transition(e, f, from: s)
  select e, f, s
}
```

Available predicates: `state`, `transition`, `initial`, `terminal`. This is a small relational query language over the FlowModel.

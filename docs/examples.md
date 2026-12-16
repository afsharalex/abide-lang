# Examples

Curated examples live in [`abide-lang/examples/`](../examples/). Examples with
top-level `verify` blocks are intended to run with the bounded verifier, either
as a whole file or by selecting a specific target:

```bash
abide verify examples/<name>.ab
abide verify examples/<name>.ab --target verify:<target>
```

Ordinary `verify` defaults to bounded/exploration checking. Add `--ic3` or
`--unbounded-only` only when you intentionally want proof-search behavior.

Some syntax-focused examples contain only functions, predicates, scenes, or data
model declarations. Use `--no-fn-verify` or `--no-prop-verify` for quick parser
and elaboration smoke checks when you do not want implicit proof obligations.

Intentional failure examples are listed separately at the end. Run them by
target name because the expected outcome is a verifier failure.

Expected bounded verify targets (Z3):

| Example | Target | Expected bounded verdict |
| --- | --- | --- |
| `advanced_temporal.ab` | `until_and_history` | `CHECKED` |
| `banking.ab` | `account_safety` | `CHECKED` |
| `collections.ab` | `set_source_comprehension` | `CHECKED` |
| `collections.ab` | `typed_set_source_comprehension` | `CHECKED` |
| `collections.ab` | `seq_source_comprehension` | `CHECKED` |
| `commerce.ab` | `paid_orders_have_positive_totals` | `CHECKED` |
| `healthcare.ab` | `admitted_patients_have_rooms` | `CHECKED` |
| `ledger.ab` | `deposits` | `CHECKED` |
| `bitvectors/packet.ab` | `first_two_packets` | `CHECKED` |
| `order.ab` | `shipped_orders_have_positive_totals` | `CHECKED` |
| `orchestration.ab` | `published_documents_leave_draft` | `CHECKED` |
| `proofs_and_boundaries.ab` | `closed_tickets_stay_closed` | `CHECKED` |
| `proofs_and_boundaries.ab` | `open_tickets_eventually_close` | `CHECKED` |
| `relations.ab` | `stage_lane_join` | `CHECKED` |
| `relations.ab` | `transpose_flips_columns` | `CHECKED` |
| `relations.ab` | `lifecycle_reachability` | `CHECKED` |
| `relations.ab` | `lifecycle_reachability_with_identity` | `CHECKED` |
| `relations.ab` | `product_cardinality` | `CHECKED` |
| `relations.ab` | `projection_keeps_order_ids` | `CHECKED` |
| `relations.ab` | `filtered_relation_comprehension_matches_join` | `CHECKED` |
| `relations.ab` | `store_backed_relation_reachability` | `CHECKED` |
| `state_modeling.ab` | `state_modeling_smoke` | `CHECKED` |
| `updates.ab` | `updates_preserve_frames` | `CHECKED` |

## One ledger, three checks

[Ledger](../examples/ledger.ab) accepts a symbolic positive deposit. Its
command updates the balance and promises the exact increase on completion.
The system has no entity store. Run both checks from the repository root.

```sh
abide verify examples/ledger.ab --bounded-only --target verify:deposits
abide verify examples/ledger.ab --unbounded-only --target theorem:nonnegative
```

The first command returns `CHECKED` at depth three. It compares neighboring
totals and checks every state, including the final one. The second returns
`PROVED` by induction for any number of transitions. Try changing only
`total' >= total` to `total' > total` in a copy. A stutter refutes the
stronger assertion while the nonnegativity theorem still holds.

## Fixed-width arithmetic and byte order

[Packet](../examples/bitvectors/packet.ab) shows four-bit rollover in a
scene and checks the first two steps. [Wire](../examples/bitvectors/wire.ab)
proves both byte-order round trips for every 16-bit instruction. It also
checks a known byte pair independently, so consistently swapping encoder
and decoder cannot hide an ordering mistake. See [bitvectors](bitvectors.md).

## A larger scheduler project

See [Task scheduler](../examples/task-scheduler/README.md) for a multi-module
project covering worker ownership, capacity, retries, exact credit accounting,
external approval/decline, and collection-based policy publication. It includes
contracts and lemmas, bounded safety requirements, reachable scenes, process
wiring, QA scripts, and a serial Z3/CVC5 acceptance runner with semantic mutations.
IEEE telemetry is a separate Z3 check. The [credit theorem](../examples/task-scheduler/ambitions/unbounded.ab)
proves conservation for one shared job and one worker over unbounded time.
The proposition in that file has a larger inferred scope. Generic type
sketches and external proof admissions are separate from checked claims.

Run its `check.py` entry point rather than recursively verifying the directory:
negative controls are expected to fail, and capability probes may be unsupported.
The README records exact scopes, verdict expectations, and current tool limits.

## Minimal order lifecycle

See: [`examples/order.ab`](../examples/order.ab)

Highlights:
- store-backed system constructor: `system Orders(orders: Store<Order>)`
- public identity-based `command` bodies
- public read-only `query`
- private entity `action` calls inside commands
- `verify` with `assume { store ...; let ... }`

```abide
system Orders(orders: Store<Order>) {
  query payable(order: Order) =
    order.status == @Pending and order.total > 0;

  command confirm_order(order_id: identity) = {
    choose order: Order where order.id == order_id and order.status == @Pending and order.total > 0 {
      order.confirm();
    }
  }
}
```

## Banking

See: [`examples/banking.ab`](../examples/banking.ab)

Highlights:
- entity actions with guards
- `create` and `choose`
- store-bounded verification
- existential witness scenes

```abide
system Banking(accounts: Store<Account>) {
  command deposit(account_id: identity, amount: real)
    when amount > 0 = {
    choose a: Account where a.id == account_id {
      a.deposit(amount);
    }
  }
}
```

## Commerce and billing

See: [`examples/commerce.ab`](../examples/commerce.ab)

Highlights:
- multiple systems sharing stores
- cross-system command calls
- public `query` surface

```abide
system Billing(orders: Store<Order>, intents: Store<PaymentIntent>) {
  command process_payment(intent_id: identity) = {
    choose p: PaymentIntent where p.id == intent_id {
      p.capture();
      Commerce::confirm_payment(p.order_id);
    }
  }
}
```

The commerce check establishes only that paid orders have positive totals.
It does not prove capture occurred, that the captured amount matched the order,
or that every order will ship. The separate external-payment example proves
paid-only-after-approval while retaining approved and declined outcomes.

## Healthcare

See: [`examples/healthcare.ab`](../examples/healthcare.ab)

Highlights:
- multiple entity types
- multiple systems over shared stores
- predicates reused in command guards

## Command orchestration

See: [`examples/orchestration.ab`](../examples/orchestration.ab)

Highlights:
- `proc` dependency graphs
- `program` composition roots
- `needs` edges

```abide
proc release(editorial: Editorial) {
  submit = editorial.submit_pending();
  approve = editorial.approve_pending();
  publish = editorial.publish_pending();

  approve needs submit;
  publish needs approve;
}

program Publishing(documents: Store<Document>[..4]) {
  let editorial = Editorial { documents: documents };
  use release(editorial);
}
```

## Collection comprehensions

See: [`examples/collections.ab`](../examples/collections.ab)

Highlights:
- set comprehensions over finite `Set(...)` sources
- set comprehensions over finite `Seq(...)` sources
- binder type inference from source collections
- explicit binder type annotations when desired

```abide
assert { x * 2 | x in Set(1, 2, 3) where x > 1 } == Set(4, 6);

assert { amount | amount in Seq(10.0, 25.0, 50.0) where amount >= 25.0 }
  == Set(25.0, 50.0);
```

The finite comprehension examples (`collections.ab`, `map_comprehensions.ab`)
are checked on Z3 and CVC5. The [capability matrix](capabilities.md) distinguishes
these tested cases from broader quantified collection combinations; an unknown
result or encoding error is not a counterexample or a proof.

## Functions and imperative verification

See:
- [`examples/algorithms.ab`](../examples/algorithms.ab)
- [`examples/contracts.ab`](../examples/contracts.ab)
- [`examples/imperative.ab`](../examples/imperative.ab)

Highlights:
- `requires`, `ensures`, `decreases`
- recursion and termination
- imperative `var` / `while` / invariants

`abs`, `larger_of`, and `clamp` specify their exact results, including the
interior case of clamping. Returning zero for every absolute value, returning
the maximum plus one, or always returning the lower clamp bound violates these
contracts. `sum_to` specifies the exact arithmetic sum and proves loop termination.
`fibonacci` proves exact agreement with a terminating recursive recurrence model.

`factorial`, `gcd`, and `gcd_imperative` currently specify positivity and
termination, **not full mathematical correctness**. A function without a checked
contract has no corresponding correctness proof merely because its file loads.
`ack` proves nonnegative results and termination for nonnegative inputs. Its
`decreases m, n` tuple orders recursive calls; the inner call's proved nonnegative
result establishes the outer call's input requirement. This is not a separate
proof of closed-form values or complexity bounds.
`countdown_unchecked` deliberately omits termination checking and reports
`UNPROVABLE`; an external proof reference in another example reports `ADMITTED`.
Neither is a proof. See the per-target CLI results when running a mixed file.

## Immutable updates

See [`examples/updates.ab`](../examples/updates.ab). The same notation applies to
map keys, sequence indices and record field labels:

```abide
m[key := value]
xs[index := value]
cell[value := 9]
```

These expressions return new values. Sequence updates require a proved
`0 <= index and index < #xs` condition and preserve length and other elements.
Record updates preserve other fields. The example proves general function
contracts, checks system-state frames, and includes a reachable update scene.
The [update regressions](../crates/abide/tests/uniform_updates.rs) reject wrong
values, wrong locations, unknown fields, wrong types and invalid indices.

## Advanced: proofs and external boundaries

See: [`examples/proofs_and_boundaries.ab`](../examples/proofs_and_boundaries.ab)

Highlights:
- refinement type aliases and contract checking
- lemma, axiom, and theorem result reporting
- `by "..."` proof-artifact references as unchecked trusted references
- liveness/fairness in bounded verification
- extern `dep` declarations and disclosed extern assumptions

## Interface and extern contract boundaries

See: [`examples/external_payment_provider.ab`](../examples/external_payment_provider.ab)

Highlights:
- `interface` declarations as contract metadata over concrete systems and externs
- `extern StripeGateway implements PaymentProcessor`
- extern `may` blocks describing allowed command results
- concrete extern calls authorized by `dep`
- `saw StripeGateway::authorize(...)` in a scene to observe the boundary call
- `ask interfaces` in QA to list interface declarations and implementors

```abide
interface PaymentProcessor {
  command authorize(order_id: identity, amount: int) -> string;
}

extern StripeGateway implements PaymentProcessor {
  command authorize(order_id: identity, amount: int) -> string;

  may authorize {
    return "approved";
    return "declined";
  }
}
```

An interface does not run by itself. It records the command/query contract that
concrete systems or externs claim to implement. If an implementor omits a
required command/query, the missing command or query is a conformance error
during checking; a command with a different return type is also rejected.
Verification and scenes still name the concrete system or extern boundary.

## Advanced temporal operators

See: [`examples/advanced_temporal.ab`](../examples/advanced_temporal.ab)

Highlights:
- `under { ... }` shared assumptions
- `until`, `historically`, and `since`
- extern-boundary `saw`
- scene checking with observed extern calls

The temporal requirements check progress under the declared fairness, no return
to the start after completion, and completion following the middle phase. A
nonempty population and a complete start-to-finish scene accompany these checks.
The standalone `temporal_tautology` lemma is labeled as a syntax demonstration;
it supplies no behavioral guarantee.

## Fairness: starting work versus advancing it

See [`examples/fairness/`](../examples/fairness/). Run each file with
`abide verify`:

| File | Check | Result | Why |
| --- | --- | --- | --- |
| `delivery.ab` | `some_delivery` | `PROVED` | `fair Network::deliver` gives the atomic delivery a turn |
| `delivery.ab` | `second_is_delivered` | `LIVENESS VIOLATION` | one fair action is not fairness for each message |
| `dispatch.ab` | `dispatches_with_fairness` | `PROVED` | `fair Scheduler::dispatch` rules out idling |
| `dispatch.ab` | `old_job_runs` | `LIVENESS VIOLATION` | the dispatcher always prefers the newer job |
| `payments.ab` | `settles_with_start_fairness` | `LIVENESS VIOLATION` | the payment is claimed, then its settlement step never runs |
| `payments.ab` | `settles_with_fair_star` | `CHECKED` | `fair*` covers starting and stepping in one annotation |
| `handoff.ab` | `first_call_finishes` | `CHECKED` | start fairness keeps supplying the second caller |
| `handoff-fixed.ab` | `last_client_finishes` | `LIVENESS VIOLATION` | with a fixed workload the last caller waits forever |

## State modeling surface

See: [`examples/state_modeling.ab`](../examples/state_modeling.ab)

Highlights:
- `interface` conformance
- entity and system `invariant` declarations
- `fsm` transition tables
- `derived` fields

The lifecycle check requires delivery to follow placement and to advance the
sequence counter exactly twice. Its scene witnesses both transitions; bypassing
placement or corrupting the counter violates the requirement.

## Pattern matching

See: [`examples/matching.ab`](../examples/matching.ab)

Highlights:
- ADTs with payloads
- guarded match arms
- wildcard and rest patterns

## Intentional failures

See:
- [`examples/intentional_failures.ab`](../examples/intentional_failures.ab)
- [`examples/intentional_timeout.ab`](../examples/intentional_timeout.ab)

Expected failure commands:

```bash
abide verify examples/intentional_failures.ab --target verify:violated_claim --bounded-only
abide verify examples/intentional_failures.ab --target verify:violated_invariant --bounded-only
abide verify examples/intentional_failures.ab --target verify:deadlocked_without_stutter --bounded-only
abide verify examples/intentional_timeout.ab --target verify:large_scope_search --bounded-only --timeout 1
```

The first two commands demonstrate counterexamples, the third demonstrates
deadlock reporting under explicit `no stutter`, and the timeout example is a
budget-stress demo whose exact outcome depends on local solver speed.

The ticket and publishing examples use nonempty initial populations and reachable
scene witnesses. Their history requirements reject reopening and approval bypass
mutations. These are bounded checks, not unbounded proofs.

`external_payment_provider.ab` retains both approved and declined outcomes. With
`--ic3`, Z3 proves `paid_requires_approval` for the declared one-order scope;
CVC5 checks the declared depth of 2. Separate scenes witness approved payment and
declined nonpayment, alongside the original call-observation scene. The example
uses a command-level external result binding and an explicit entity parameter;
nested result bindings inside selection bodies are outside this supported slice.

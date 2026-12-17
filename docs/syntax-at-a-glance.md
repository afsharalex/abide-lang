# Syntax at a Glance

A quick reference to syntax accepted by the current implementation.

## Modules

```abide
module Checkout;
include "commerce.ab";
use Commerce::* as C;
fn is_paid(status: C::Status): bool = status == @C::Status::Paid;
```

`C::Status` names the original `Commerce::Status` type. The prefix keeps
the imported names separate from local declarations. To bring names into
scope directly use `use Commerce::*;` or select one with
`use Commerce::Status as OrderStatus;`.

## Types

```abide
enum OrderStatus = Pending | Paid | Shipped;

struct Address {
  street: string,
  city: string
}

type Positive = int { $ > 0 };
```

### Fixed-width words

```abide
type Byte = bv<8>;

fn next(x: Byte): Byte
  requires x == 255
  ensures result == 0
{ x + 1 }
```

Arithmetic wraps at each word operation. Use `bv<8>(n)` to check that an
integer fits, or `truncate<8>(n)` to keep the low byte. `unsigned(x)` and
`signed(x)` give integer readings. See [word operations](bitvectors.md).

### Immutable record values

Construct a record by supplying each named field exactly once. Field order is
irrelevant. Records are nominal types; values of the same record type compare
by their fields. Pure functions can accept and return records, including nested
records, collection fields, and enum payload fields:

```abide
struct Position { pc: int, code: Seq<int> }
fn advance(s: Position): Position
  ensures result.pc == s.pc + 1 and result.code == s.code
{ Position { code: s.code, pc: s.pc + 1 } }
```

A functional update constructs a new value and explicitly copies fields that
must be preserved. These helpers work in function contracts, simulation, and
state-update expressions. Existing system record fields remain flattened state
fields; update their individual fields with primed assignments.

### Numeric literals

`int` denotes mathematical integers. Literals and arithmetic preserve exact
values beyond machine ranges, including in simulation and counterexample
artifacts. Integer division and remainder are Euclidean: `-7 / 2 == -4` and
`-7 % 2 == 1`. Division or remainder by zero is rejected.

`real` denotes mathematical real numbers, including irrational numbers. Its
meaning is the same in systems, functions and proofs. Unsuffixed decimals denote
exact rational values within that domain: `0.0000009` is nonzero, and
`9007199254740993.25` retains its fractional part. A decimal with an `f` suffix,
such as `0.5f`, is a separate binary64 `float` literal.

The compiler currently stores real literals as checked rational numbers with
signed 128-bit components. After removing trailing fractional zeros, both the
integer coefficient (the digits with the decimal point removed) and the
power-of-ten denominator must fit that range before reduction. Literals outside
this range produce an error rather than rounding or saturating. Scientific
notation and non-finite real literals are not supported.

Solver `real` arithmetic is exact and may produce algebraic witnesses such as
√2. Decimal approximations are not substitutes for those exact witnesses.
Concrete simulation is a **partial exact evaluator**: it uses rational arithmetic
and reports an execution resource limit if an intermediate representation exceeds
its supported range. This does not bound the mathematical type or invalidate a
solver witness. Unsupported representations are rejected without rounding.
Explicit counterexample replay supports scalar real state, supplied rational
command arguments, exact rational arithmetic and declared external outcomes. It
validates supplied initial values against defaults and initial predicates, then
checks guards, transitions, call observations and the violated property. This
does not enumerate the real domain. Algebraic values, unsupported expressions
and exact-arithmetic resource exhaustion report that replay was not checked.
A symbolic counterexample does not imply successful concrete replay; see
[capabilities](capabilities.md) for the remaining initialization and value-shape
limits.
Simulation samples command parameters; if no enabled command is found in an
incomplete parameter search, it reports inconclusive execution rather than
claiming deadlock. This includes real/rational samples and truncated combinations
of finite parameter domains. Successfully executed samples remain ordinary
simulation traces, not exhaustive coverage.

Verification reports disclose the real domain and execution limits in
`numeric_semantics.real` (JSON) and a numeric-semantics explanation (Markdown/HTML).
Per-result replay evidence, when present, states whether replay was checked;
absence of that evidence does not imply a replay check. Bounded transition depth
does not restrict real values to a finite sample. `real` and `float` do not mix
implicitly; IEEE arithmetic is not ordinary real arithmetic with a range constraint.

Bounded Z3 checking supports scalar `float` state, action/command parameters,
and extern arguments. For example, `0.1f + 0.2f != 0.3f` reflects binary64
rounding. Assignments preserve NaN and the sign of zero; source comparisons use
IEEE rules, so NaN is unequal to itself and positive and negative zero compare
equal. Forcing `--solver cvc5` on a float program reports unsupported.

For finite operands and a nonzero divisor, `float` `%` computes the exact
Euclidean remainder and rounds once to binary64, nearest with ties to even.
The result is nonnegative, but rounding can make it equal to the divisor's
magnitude: `-0.00000000000000005551115123125783f % 1.0f == 1.0f`.
It is not mapped back to zero. Exact zero becomes positive zero. Either signed
zero divisor is undefined; otherwise any NaN or infinite operand produces NaN.
This operation has the same meaning in function contracts, imperative code,
and system checks. Mathematical `int` and `real` remainder remain exact.

Explicit checking can start from concrete float defaults. Counterexample
replay checks scalar binary64 inputs, updates and unchanged fields, preserving
the sign of zero and treating NaNs as one stored value. Check the replay
status on each result. The CHC proof encoder rejects float obligations.
Default verification can still fall back to bounded Z3 checking.

## Entities and actions

```abide
entity Order {
  identity id;
  status: OrderStatus = @Pending;
  total: real = 0;

  action mark_paid()
    when status == @Pending
    when total > 0 = {
    status' = @Paid;
  }
}
```

## Systems

```abide
system Commerce(orders: Store<Order>) {
  command pay(order_id: identity) = {
    choose order: Order where order.id == order_id and order.status == @Pending {
      order.mark_paid();
    }
  }

  query payable(order: Order) =
    order.status == @Pending and order.total > 0;

  pred non_negative(order: Order) =
    order.total >= 0;
}
```

Notes:
- `Store<T>` constructor params are the current entity-pool surface.
- Store constructor params may optionally carry cardinality contracts: `Store<Order>[N]`, `Store<Order>[lo..hi]`, or `Store<Order>[..hi]`.
- Concrete checking scopes belong in `store` declarations inside `assume` or `given` blocks. The lower bound is the active floor and the upper bound is store capacity. Explicit `activate {o1} in orders` clauses bind named instances to initial slots; anonymous slots satisfy any remaining nonzero floor. Create actions may grow the active population up to the upper bound.
- In a bounded atomic `verify` block, `activate {a, b} in orders;` lets initial assumptions and assertions refer to those same two orders. For example, `assert always a.total >= 0;` reads the current total of the first order at each state. Another store of orders can be empty independently.
- `command` declares the public API and may carry its executable body inline.
- `query` is public and pure.
- `action` is private implementation behavior called by commands or other internal behavior.
- `pred` is internal and pure.

## Predicate-shaped choices

| Need | Construct |
| --- | --- |
| Public read-only observation | `query` |
| Private Boolean helper | `pred` |
| Reusable pure computation | `fn` |
| Computed entity/system field | `derived` |
| Durable entity/system state fact | `invariant` |
| Auto-verified system proposition | `prop` |
| Reusable proof fact | `lemma` |
| Proof-style obligation | `theorem` |

## Verification

```abide
verify order_safety {
  assume {
    store orders: Order[0..8];
    let commerce = Commerce { orders: orders };
    fair Commerce::pay;
  }
  assert always all o: Order | o.total >= 0;
}
```

### Checking a transition

In the [ledger](../examples/ledger.ab), `total' = total + amount;` makes
an update and `ensures total' == total + amount` checks its completion.
The following bounded check includes stutters. Its second assertion
also checks the last state, which has no outgoing edge in the trace.

```abide
verify deposits [depth: 3] {
    assume { let book = Ledger {}; stutter; }
    assert always total' >= total;
    assert always total >= 0;
}
```

## Theorems, lemmas, axioms

```abide
lemma positive_totals {
  all o: Order | o.total >= 0;
}

theorem shipped_orders_have_value =
  always all o: Order | o.status == @Shipped implies o.total > 0;

axiom external_fact = true by "proofs/external.agda";
```

`by "..."` is a trusted proof-artifact reference. Abide records and reports the
locator and inferred backend, but it does not check the external proof file in
the current verifier pipeline; results disclose these as unchecked trusted
references.

## Extern Dependencies

```abide
extern Stripe {
  command charge(order_id: int) -> Outcome;
  may charge { return @ok; }
}

system Billing(orders: Store<Order>) {
  dep Stripe;

  command submit(order_id: identity) = {
    Stripe::charge(order_id);
  }
}
```

`dep` declarations are validation-only metadata. They authorize calls from a
system to a declared `extern`, but they do not import names, instantiate runtime
objects, or add verifier assumptions by themselves. Extern behavior comes from
the extern block's `may` clauses and from actual calls that appear in commands.

The SMT verifier currently supports at most one call to each extern command in
an atomic step. A potentially repeated call reports `UNPROVABLE` with a
`repeated extern call` explanation, including calls through other commands and
`for` blocks whose store capacity exceeds one. This check is conservative: it
does not use guards to rule out repetition, and equal arguments still count as
two calls. Alternative `may` outcomes and selecting one entity with `choose`
do not themselves count as repeated calls.

## Interfaces and Extern Boundaries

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

system Checkout(orders: Store<Order>) {
  dep StripeGateway;

  command checkout(order_id: identity) = {
    choose o: Order where o.id == order_id {
      StripeGateway::authorize(o.id, o.total);
    }
  }
}
```

Interfaces are contract metadata over concrete systems and externs. They do not
create runtime stores, schedule events, or introduce a verifier target by
themselves. A `system ... implements Interface` or
`extern ... implements Interface` declaration must provide the command and query
surface declared by the interface; a missing command or query is a conformance
error, and command return types must match.

Use the concrete system or extern name when behavior matters. System commands
call extern commands through an explicit `dep`, and temporal observations use
the concrete boundary event, for example `saw StripeGateway::authorize(_, _)`.
Tooling also exposes interface metadata: `ask interfaces` in QA lists interface
declarations and their system or extern implementors, and editor completions can
offer declared interface names.

## Scenes

```abide
scene successful_payment {
  given {
    store orders: Order[1];
    activate {o} in orders;
    let commerce = Commerce { orders: orders };
    o.total == 25;
  }
  when {
    commerce.pay(o);
  }
  then {
    assert o.status == @Paid;
  }
}
```

## Sequence slices and membership

```abide
fn header(packet: Seq<int>): Seq<int>
    requires #packet >= 2
    ensures result == Seq(packet[0], packet[1])
{
    packet[..2]
}
```

For `xs = Seq(10, 20, 20, 30)`, `xs[1..3]` gives `Seq(20, 20)`,
`xs[2..]` gives `Seq(20, 30)` and `xs[4..]` is empty.
Slices start at zero and exclude the upper endpoint. The verifier checks
`0 <= lo and lo <= hi and hi <= #xs`. Bounds never clip. Use
`when #xs >= 2` if an operation should wait for two elements.

Use `20 in xs` to check for a value. Use `0 <= i and i < #xs` to check an
index. Here `0 in xs` is false even though `xs[0]` exists.

## Immutable updates

```abide
map[key := value]       // insert or replace a map entry
set[element := true]    // include an element (false removes it)
xs[index := value]      // replace an existing sequence element
record[field := value] // replace a declared field
xs[i := a][j := b]      // chained updates, left to right
```

The base is unchanged. Sequence updates preserve length and all other elements;
the index must be an integer proved to satisfy `0 <= index and index < #xs`.
Record selectors are field labels, even when a local variable has the same name.
Replacement values must match the selected element/field type. Unknown fields,
wrong types and unproved bounds cannot produce a successful proof. In actions,
assign the new value with a prime, for example `cells' = cells[i := value]`.
Set membership updates require an element of the set's type and a Boolean
value. They are supported by the tested SMT verification paths; concrete
simulation of Set updates is not yet supported.
See [the executable example](../examples/updates.ab).

## Collections

Set comprehensions can filter a typed domain:

```abide
{ o: Order where o.status == @Paid }
```

They can also project/map each selected value:

```abide
{ o.total | o: Order where o.status == @Paid }
```

For finite collection sources, add `in source`. The binder type can be written
explicitly or inferred from the source collection:

```abide
{ x * 2 | x: int in Set(1, 2, 3) where x > 1 }
{ amount | amount in Seq(10.0, 25.0, 50.0) where amount >= 25.0 }
```

## Programs and procs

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

## Temporal operators

```abide
always p
eventually p
p until q
historically p
once p
previously p
p since q
saw Commerce::pay(_)
```

## Quantifiers and aggregates

```abide
all o: Order | o.total >= 0
exists o: Order | o.total > 0
some o: Order | o.total > 0
no o: Order | o.status == @Cancelled
lone o: Order | o.status == @Draft

count o: Order in orders | o.total > 0
sum o: Order in orders | o.total
max o: Order in orders | o.total
```

With a float body, fold order affects rounding. For example,
`sum b: bool | 0.1f + 0.2f` adds two separately rounded terms.
An empty sum is `+0` and an empty product is `1`. Float extrema propagate
NaN and require nonempty input. See the [fold rules](language-definition.md)
and [verification limits](capabilities.md).

## Relations

Relations are finite sets of tuples. Unary relations are ordinary sets, and
binary or wider relations use tuple elements:

```abide
enum OrderStage = Draft | Paid | Shipped
enum FulfillmentPhase = Open | Complete
enum HandlingLane = Manual | Automated

type StagePhaseRel = Rel<OrderStage, FulfillmentPhase>
type StagePhaseLaneRel = Rel<(OrderStage, FulfillmentPhase, HandlingLane)>

Rel(@Draft, @Paid)
Rel((@Draft, @Open), (@Shipped, @Complete))
```

Relation operations are associated operations on the first-class `Rel` type:

```abide
Rel::join(
  Rel((@Draft, @Open), (@Paid, @Open), (@Shipped, @Complete)),
  Rel((@Open, @Manual), (@Complete, @Automated))
)

Rel::transpose(Rel((@Draft, @Open)))
Rel::closure(Rel((@Draft, @Paid), (@Paid, @Shipped)))
Rel::reach(Rel((@Draft, @Paid), (@Paid, @Shipped)))
Rel::product(Rel(@Draft, @Paid), Rel(@Manual))
Rel::project(Rel((@Draft, @Open, @Manual)), 0)
Rel::field(orders, Order::status)

Rel((@Draft, @Open), (@Paid, @Open))
  |> Rel::join(Rel((@Open, @Manual)))
```

Store-backed comprehensions can be passed to the same operations:

```abide
Rel::reach(Rel((a, b) | a: Node in nodes, b: Node in nodes where a.next_id == b.id))
```

Static relation checks support equality, subset, and cardinality:

```abide
verify stage_lane_join {
  assert Rel((@Draft, @Open), (@Paid, @Open), (@Shipped, @Complete))
    |> Rel::join(Rel((@Open, @Manual), (@Complete, @Automated)))
    == Rel((@Draft, @Manual), (@Paid, @Manual), (@Shipped, @Automated));
}

verify product_size {
  assert #Rel::product(Rel(@Draft, @Paid), Rel(@Manual)) == 2;
}

verify lifecycle_reachability {
  assert Rel::reach(Rel((@Draft, @Paid), (@Paid, @Shipped))) == Rel(
    (@Draft, @Draft),
    (@Paid, @Paid),
    (@Shipped, @Shipped),
    (@Draft, @Paid),
    (@Paid, @Shipped),
    (@Draft, @Shipped)
  );
}
```

Relation comprehensions over finite stores use a tuple projection, one or more
typed store bindings, and a `where` filter:

```abide
Rel((o, c) | o: Order in orders, c: Customer in customers where o.customer_id == c.id)
```

## Imperative functions

```abide
fn gcd(a: int, b: int): int
  requires a > 0
  requires b >= 0
  ensures result > 0
  decreases b
{
  var x = a;
  var y = b;
  while y != 0
    invariant x > 0
    decreases y
  {
    var tmp = y;
    y = x % y;
    x = tmp;
  }
  x
}
```

## Structural patterns

- Systems are declared over explicit `Store<T>` pools.
- Public operations are described with `command` and `query`.
- Orchestration is described with `proc` and `program`.

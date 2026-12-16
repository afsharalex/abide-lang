# Core Concepts

Abide models stateful systems, their public command surfaces, and the properties they must satisfy.

## Modeling ladder

The usual path is:

1. Define durable state with `entity`.
2. Put public behavior behind a `system`.
3. Expose mutation with `command`.
4. Expose read-only observations with `query`.
5. Keep `action` as private implementation behavior called by commands.
6. Use `verify` for universal checks.
7. Use `scene` for concrete examples and witnesses.
8. Reach for `theorem` and `lemma` only when you need proof-style obligations.
9. Use QA, the REPL, `run`, and `explore` to inspect a model while you refine it.

## Entities

Entities are stateful domain objects with identity, fields, and private actions.
Use `identity id` to expose an entity's intrinsic identity as `entity.id`.
The member can have another name, such as `identity key`.

```abide
entity Account {
  identity id;
  balance: real = 0;

  action deposit(amount: real)
    when amount > 0 = {
    balance' = balance + amount;
  }
}
```

- Fields describe persistent state.
- `action` bodies describe guarded implementation transitions.
- Primed fields such as `balance'` refer to post-state values.

## Systems

A system can own fields directly. The [ledger](../examples/ledger.ab) tracks
one total and accepts a deposit amount as a command parameter. It needs no
entity store. Its bounded check compares consecutive totals. A separate
theorem proves nonnegativity by induction from the declared initial total.
See [how the three uses of a prime differ](operators-by-context.md#reading-a-prime).

For a population of accounts, supply an explicit entity pool:

```abide
system Banking(accounts: Store<Account>) {
  command deposit(account_id: identity, amount: real)
    when amount > 0 = {
    choose account: Account where account.id == account_id {
      account.deposit(amount);
    }
  }
}
```

Key points:
- `Store<T>` constructor parameters define the entity pools the system can operate over.
- Store parameter bounds are optional cardinality contracts: `[N]` for exact size, `[lo..hi]` for a range, and `[..hi]` for at most `hi`.
- Concrete checking scopes belong in `store` declarations inside `assume` or `given` blocks. The lower bound is the active floor for that check or scene; the upper bound is the materialized capacity. Explicit `activate` clauses bind named instances to initial slots, and anonymous slots are used when needed to satisfy a nonzero lower bound.

For `verify` blocks, explicitly declared store capacities stay fixed across
bounded checking and proof search. Increasing the transition depth or adding
quantifiers does not allocate more entities. Multiple stores of one entity type
own disjoint ranges whose capacities add together; a zero-capacity store stays
empty. Entity types without an explicit checking store may receive an inferred
capacity, which a proof result discloses in its assumptions.
- `command` declares public operations and may include executable bodies inline.
- `query` exposes pure read-only observations.
- Public application-shaped commands usually take identity or value parameters and choose the target entity inside the command. Entity-valued parameters are still useful for concise specs and closed-world examples.
- An action receiver passed as an entity-valued parameter uses that parameter's declared type and selected member. A parameter name may match an entity type name; it still refers to the parameter.
- Entity and system `action` declarations are private implementation behavior, not the public API.
- `pred` stays internal to the system.

### Identity and application identifiers

An `identity NAME` declaration exposes a unique, immutable identity allocated by
the language. An entity may expose at most one such member. Actions cannot assign
it, and `create` must omit it. Distinct entities have different identities,
including across stores and entity types; state updates preserve identity.

A field declared `user_id: identity` holds an identity reference value. Many
sessions can share the same user reference while having different identities of
their own. This type alone does not enforce that the referenced entity exists or
has a particular entity type.

```abide
type ExternalUserId = string;

entity User {
  identity id;
  external_id: ExternalUserId;
}

entity Session {
  identity id;
  user_id: identity;
}
```

Ordinary application identifiers use value types, such as the alias above.
The alias does not imply uniqueness; express business uniqueness as a property
over the intended population. Duplicate external identifiers remain modelable.

To migrate an owning field previously written `id: identity`, write `identity id`.
Keep reference fields such as `user_id: identity` unchanged. The declaration,
rather than the member's name, determines whether it exposes intrinsic identity.

Current slot-based verification supports identity through initialization,
creation, and state updates. Destruction and recreation with reused storage slots
are not supported lifecycle operations. CHC proof encoding currently declines
intrinsic identity; finite backends decline unconstrained reference domains and
allow the SMT path to handle them.

## Predicate-shaped constructs

When several constructs could name a Boolean or fact, choose by audience:

- Public read-only observation: use `query`.
- Private Boolean helper: use `pred`.
- Reusable pure computation: use `fn`, even when it returns `bool`.
- Computed entity/system field: use `derived`.
- Durable entity/system state fact: use `invariant`.
- Named system proposition that should be auto-verified: use `prop`.
- Reusable proof fact: use `lemma`.
- Proof-style obligation: use `theorem`.

## Verification blocks

`verify` checks universal properties:

```abide
verify no_negative_balances {
  assume {
    store accounts: Account[0..8];
    let banking = Banking { accounts: accounts };
  }
  assert always all a: Account | a.balance >= 0;
}
```

The `assume` block establishes:
- finite store bounds
- instantiated systems
- explicitly activated initial entities, when a scenario needs pre-existing objects
- bare Boolean predicates over stores that must hold in the initial state
- fairness, stutter, and related execution assumptions when needed

For bounded checking, `verify safety [depth: k]` sets a transition horizon
independent of store capacity: a store with four slots does not turn depth one
into depth four. Depth zero checks only initial states and requires no outgoing
transition. Ordinary finite-state exploration respects an explicit depth too.
When no violation is found, unexplored boundary states yield `CHECKED`. If the
entire reachable graph is explored before that boundary, it can return `PROVED`
for the disclosed finite model.

When depth is omitted, bounded backends infer a default horizon and finite-state
search may explore to exhaustion. `--bounded-only` always requests a bounded
result. Explicit proof-search modes such as `--ic3` and `--unbounded-only` may
search beyond the declared depth to establish an unbounded result.

A `CHECKED` result means Abide did not find a counterexample on the explored
bounded trace prefixes. The reported depth is a transition bound and may include
stutter steps when stutter is enabled. It is not a TLC-style exhaustive
reachable-state result and not an Alloy-style all-instance result. Ordinary
`verify` uses this bounded/exploration workflow by default; when you want an
unbounded proof attempt for a verify block, rerun with an explicit proof-search
flag such as `--ic3` or use `theorem` for proof-oriented claims.

Choose verification and inspection constructs by the question you are asking:

- Could this fail? Use `verify`.
- Can this happen? Use `scene`.
- Should this reusable system proposition be checked automatically? Use `prop`.
- Does this need an unbounded proof-style obligation? Use `theorem`.
- Is this a reusable proof fact? Use `lemma`.
- Is this an external trust boundary? Use `axiom`.
- Is this a structural or CI question? Use QA `ask`, `explain`, or `assert`.
- Do you want one concrete execution? Use `simulate` or `run`.
- Do you want a bounded state-space artifact? Use `explore`.

## Theorems and lemmas

`theorem` expresses a proof obligation; `lemma` defines a reusable fact.
Behavioral proofs by induction or IC3 are unbounded in **time**, within the
finite entity capacities used by the verifier. A proof over two `Order` slots
does not establish the property for three or more orders. The result lists each
entity capacity in its method and structured `finite_entity_scope` assumptions,
including automatically selected capacities when no explicit bound was given.

Read the verdict together with its method and assumptions:

| Result | Meaning |
| --- | --- |
| `CHECKED` | No counterexample on explored bounded trace prefixes; no claim of exhaustive coverage. |
| `PROVED`, explicit-state exhaustive search | The reachable finite model was exhausted; the disclosed entity capacities still apply. |
| `PROVED`, induction or IC3 | A proof for arbitrary transition depth within the disclosed entity capacities and assumptions. |
| `ADMITTED` | Accepted through a trusted proof-side mechanism, not an internal automatic proof. |

Pure lemmas have no allocated entity pool and carry no finite entity capacity
assumption. None of these verdicts alone implies correctness for every entity count.

For example:

```abide
theorem shipped_orders_have_value =
  always all o: Order | o.status == @Shipped implies o.total > 0;

lemma positive_amounts {
  all o: Order | o.total >= 0;
}
```

## Scenes

`scene` checks existential witnesses:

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

Use scenes when you want to show that some behavior is possible, not that it is universally required.
In a scene, `store items: Item[lo..hi]` permits an initial population between
`lo` and `hi`, including anonymous members that are not named by a `given`
binding. Existing members occupy slots: creating another member requires spare
capacity. Explicit store capacities do not grow with the event count or the
number of bindings. Quantifiers with `in items` count only members of that
named store, even when other stores hold the same entity type. An empty store
has no matching members for `exists` or `one`, and satisfies `all` and `lone`.

Active initial members receive field defaults or initial `where` constraints;
fields without either remain unconstrained. An explicit `given` field condition
can override initialization for that named member, while its other fields and
anonymous members retain their initial conditions. A `one` binding requires
exactly one active member matching its predicate.

#### Unique matching and distinct participants

The chosen scene semantics treat `one` as a lookup of the unique active match
in the initial state. With `in items`, only members of that store count. No
matches or multiple matches make the binding unsatisfiable; without a filter,
the domain must contain exactly one active member.

Two names can denote the same entity. Repeating a lookup with the same domain
and predicate must select the same unique member. Scenarios requiring different
participants must constrain their identities to differ. The name keeps its
entity identity throughout the scene, even if later field updates change which
members match the original predicate.

A binding constrains the initial state; it is not an activation action and does
not reserve a new slot per name. Store capacity stays fixed, while `create`
activates an inactive slot. A successful scene with a `one` binding establishes
uniqueness in that initial witness, not a system-wide uniqueness invariant.

**Implementation status:** `one` lookups can share a member in stores of any
capacity, including explicitly activated members. Lookup predicates can refer
to existing activation names and earlier lookup bindings. The SMT scene checker
searches candidate assignments within the fixed capacity and checks each against
the entire scene. Larger combinations may exhaust the shared timeout; an
incomplete search is inconclusive, not evidence that the scene is impossible.
Arbitrary witness selection when several members match will use a separate
form; its scene syntax is not yet settled.

**Targeted activation:** scene commands consisting of one direct
`create Entity in parameter { ... }` use the called system instance's store
binding. Different instances of the same system can activate different stores.
A full or zero-capacity target cannot borrow space from another store; other
members keep their state. These multi-store scenes use SMT checking. This
fragment supports guards and initializers built from literals, scalar command
parameters, enum constructors, unary/binary operations, and bounded entity
queries (`exists`, `all`, `one`, `lone`). Queries can read fields of their bound
members and use any store parameter wired on the called instance. They read
the state immediately before that event, so a later event sees earlier
activations. Nested queries use the same instance's store bindings.
Return expressions currently support only the scalar forms.

A command may also delegate to another command in the same system instance,
through a finite chain with one call per body and a final body of explicit creates
(with the supported entity actions described below).
Every caller and callee guard must hold. Arguments are evaluated in the caller's
scope before binding the callee's parameters; guards and store queries read the
event's pre-state throughout the chain. Delegation accepts scalar arguments and
forwards declared entity parameters to callee parameters of the same entity type.
Forwarding preserves the selected member, including aliases; it does not select
or activate another member. All arguments read the caller's bindings before any
callee parameter is bound, so swapping parameters is safe. Other entity-valued
expressions and commands with return expressions remain unsupported.

A final body may contain multiple creates, including repeated creates of the
same entity type. Each create activates a distinct inactive member in its own
target store, even when its initializer matches another create. All targets must
have enough capacity for every create in the event; no store grows or borrows
another store's capacity. Members not selected for activation retain their state. All guards and initializer queries read the same
pre-state; a create cannot observe another create from that event. The whole
command, declared with `= { ... }`, takes one atomic step. These compound scenes use SMT checking even when
each entity type has only one store.

A direct command or the final body of a delegation chain may combine creates
with entity actions on explicitly passed entity parameters, such as `m.mark()`.
Each receiver must already be active before the event. Multiple action calls
run in source order within the atomic event. When parameters refer to the same
member, each call reads the fields left by the preceding call on that member;
its guard must hold at that point. Calls on distinct members update each
member separately. Assignments within one entity action remain simultaneous.
Creates of that same type activate different, previously inactive members in their target stores. Unselected members retain
both their fields and activity, including inactive slots. Action arguments use
the scalar forms above; reference arguments are not supported. The entity
action's guard must hold.
Initializer queries still read the event's pre-state, regardless of whether the
action appears before or after the create. These mixed scenes use SMT checking,
including when there is only one store per type.

A direct command or the final body of a delegation chain may also consist of
one `choose` block containing only explicit creates. The filter and create
initializers may read that member's fields, test store membership, and use the
bounded queries described above. At least one active member must match in the
event's pre-state. Multiple matches are allowed: the command selects one member
and executes the create body once. Every initializer in that body reads the
same selected member, including across multiple creates and inside queries.
All reads use the event's pre-state. Copying the selected member's owning
identity into an ordinary identity-valued field creates a reference; the newly
activated member keeps its own distinct identity. Selection leaves existing
members unchanged. Actions on the selected member and deeper or mixed selection
bodies remain unsupported in this scene fragment. These scenes use SMT checking,
including when there is only one store per type.

For commands consisting of a single create, `let made = instance.add()` can bind the member activated
by one mandatory firing (`{one}`, the default, or `{1}`). The binding follows
the actual inactive slot selected in the target store, even when that store
already contains members. It does not allocate another member. Assertions can
read its fields and owning identity; later event arguments can use them too.
A consuming event must occur strictly after the creating event. These referenced
results use SMT checking, including scenes with only one store.

**Current limits:** multi-store activation through cross-system delegation or
other mixed action bodies (including selection bodies beyond the create-only
form above, deeper nesting, or calls mixed with other effects),
with function/predicate calls or other unsupported expressions,
or without an explicit target reports `SCENE UNKNOWN` with an
unsupported-routing diagnostic. Referenced results from explicitly wired creates
with multiple creates or mixed bodies, optional, repeated or exclusive-choice firings,
multiple implementing clauses, or references from the initial `given` state are
also unsupported.
Unreferenced events with `{no}` or `{0}` do not run and do not trigger the routing
limitation. Other single-store activation retains its existing support.

#### Scene events

Events listed in a `when` block run in textual order by default. To ask for a different shape, bind event calls with `let` and add an explicit `assume` using composition operators: `->` for sequence, `&` for same-step, `||` for concurrent, `|` for unordered composition, or `^|` for exclusive choice. Unordered composition does not select one alternative: each event retains its declared occurrence constraints.
Use `implies` for logical implication in assertions and properties; `->` is reserved for sequence composition and function types.

Event cardinalities remain constraints when composition operators are present.
For an exclusive choice between two event calls, give each alternative `{lone}`:

```abide
when {
  let pay = commerce.pay(o){lone};
  let cancel = commerce.cancel(o){lone};
  assume pay ^| cancel;
}
```

Exactly one alternative must occur. Requiring both with `{one}` (or `{1}`)
makes that exclusive choice unsatisfiable; the operator does not relax their
cardinalities. In a same-step group, an event with `{no}` (or `{0}`) has no
occurrence and no effects. A skipped `{lone}` event also leaves its state
unchanged. SMT same-step groups currently support at most one occurrence per
event, with occurring events touching different entity types.

## Temporal logic

Abide’s temporal surface includes:
- `always`
- `eventually`
- `until`
- past-time operators such as `historically`, `once`, `previously`, `since`
- `saw` for observation-style command reasoning

Assertions in `verify` blocks are implicitly global. Use explicit `always`
when writing response requirements so their intended scope is clear.
The parser binds temporal prefixes more tightly than `and` and `or`:
`always P and Q` parses as `(always P) and Q`. Within a `verify` assertion,
the implicit outer `always` makes this equivalent to `always (P and Q)`
for state predicates. Safety checking recognizes both forms, including repeated
`always` prefixes and conjunctions of invariants. This is not a general
precedence rewrite: `eventually P and Q` and `eventually (P and Q)` differ,
as do `(always P) or Q` and `always (P or Q)` in general. Parenthesize
the complete intended operand when mixing temporal and logical operators.
The finite checker distinguishes recurrence (`always eventually P`) from
persistence (`eventually always P`): persistence needs permanent satisfaction
after some point, while recurrence permits repeated changes between true and
false. See the [capability matrix](capabilities.md) for supported contexts and
the distinction between bounded checking and proof.

Fairness is declared at the verification site, not on commands:

```abide
verify fair_toggle {
  assume {
    store signals: Signal[0..3];
    let traffic = Traffic { signals: signals };
    fair Traffic::toggle;
    strong fair Traffic::reset;
  }
  assert always all s: Signal | s.color == @Red implies eventually s.color == @Green;
}
```

## Relations

Relations model finite links between values. `Rel<T...>` is the
first-class collection type for finite tuple relations:

```abide
enum OrderStage = Draft | Paid | Shipped;
enum FulfillmentPhase = Open | Complete;
enum HandlingLane = Manual | Automated;

type StagePhaseRel = Rel<OrderStage, FulfillmentPhase>;
type StagePhaseLaneRel = Rel<(OrderStage, FulfillmentPhase, HandlingLane)>;

verify stage_lane_links {
  assert Rel((@Draft, @Open), (@Paid, @Open), (@Shipped, @Complete))
    |> Rel::join(Rel((@Open, @Manual), (@Complete, @Automated)))
    == Rel((@Draft, @Manual), (@Paid, @Manual), (@Shipped, @Automated));
}
```

`Rel<A, B>` is a binary relation. `Rel<(A, B, C)>` is an explicit
n-ary relation. Relation literals use `Rel(...)`; each element is either a
single value for a unary relation or a tuple for a multi-column relation.

Supported relation operations:

- `Rel::join(left, right)` composes two relations by matching the last column of `left` with the first column of `right`. Joining `Rel<(OrderStage, FulfillmentPhase)>` with `Rel<(FulfillmentPhase, HandlingLane)>` yields `Rel<(OrderStage, HandlingLane)>`.
- `Rel::transpose(relation)` reverses the columns of a binary relation. `Rel<(OrderStage, FulfillmentPhase)>` becomes `Rel<(FulfillmentPhase, OrderStage)>`.
- `Rel::closure(relation)` computes the transitive closure of a homogeneous binary relation. It includes paths of one or more edges.
- `Rel::reach(relation)` computes the reflexive transitive closure of a homogeneous binary relation. It includes the same paths as `closure`, plus identity pairs for every value in the relation's finite domain.
- `Rel::product(left, right)` computes the cartesian product of two relations. Product appends the columns of `right` after the columns of `left`.
- `Rel::project(relation, column)` keeps one column from a relation. Columns are zero-based.
- `Rel::field(store, Entity::field)` derives the current store-backed relation from active entities to one of their finite fields.

Pipeline form is supported when the relation operation remains fully qualified:

```abide
Rel((@Draft, @Open), (@Paid, @Open))
  |> Rel::join(Rel((@Open, @Manual)))
```

Examples:

```abide
verify relation_examples {
  assert Rel::transpose(Rel((@Draft, @Open)))
    == Rel((@Open, @Draft));

  assert Rel::closure(Rel((@Draft, @Paid), (@Paid, @Shipped)))
    == Rel((@Draft, @Paid), (@Paid, @Shipped), (@Draft, @Shipped));

  assert #Rel::product(Rel(@Draft, @Paid), Rel(@Manual)) == 2;

  assert Rel::project(Rel((@Draft, @Open, @Manual)), 0)
    == Rel(@Draft);
}
```

`Rel::field(orders, Order::status)` derives the finite relation of active store
members to their field values:

```abide
assert always Rel::field(orders, Order::status)
  <= Rel::field(orders', Order::status);
```

Relation comprehensions build finite relations from active store members:

```abide
assert always Rel((o, c) | o: Order in orders, c: Customer in customers where o.customer_id == c.id)
  <= (Rel::field(orders, Order::customer_id) |> Rel::join(Rel::transpose(Rel::field(customers, Customer::id))));
```

The same relation operations compose over store-backed comprehensions. For
example, `Rel::reach(Rel((a, b) | a: Node in nodes, b: Node in nodes where a.next_id == b.id))`
checks finite reachability through the active node store.

Static relation verification supports equality, subset, and cardinality over
finite relation expressions. Counterexamples render the computed tuples so
the mismatch can be inspected directly.

## Collection comprehensions

Set comprehensions filter finite domains and can project each selected value:

```abide
{ o: Order where o.status == @Paid }
{ o.total | o: Order where o.status == @Paid }
```

When the source is an explicit finite collection, use `in source`. The binder
type may be written or inferred from `Set<T>` and `Seq<T>` sources:

```abide
{ x * 2 | x: int in Set(1, 2, 3) where x > 1 }
{ amount | amount in Seq(10.0, 25.0, 50.0) where amount >= 25.0 }
```

## Programs and procs

For command orchestration, Abide provides `proc` and `program`:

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

## Terminology

- `command` is the public system operation surface.
- `query` is the public read-only system observation surface.
- `action` is private executable behavior inside an entity or system.
- `program` and `proc` describe orchestration structure.

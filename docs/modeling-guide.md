# Modeling Guide

This guide is about how to structure Abide models with the syntax and verification model the compiler accepts today.

## Start with types and entities

Types define vocabulary. Entities define persistent state and private transitions.

```abide
enum OrderStatus = Pending | Confirmed | Shipped;

entity Order {
  identity id;
  status: OrderStatus = @Pending;
  total: real = 0;

  action confirm()
    when status == @Pending
    when total > 0 = {
    status' = @Confirmed;
  }
}
```

Use:
- `enum` for finite state vocabularies
- `struct` for plain product data
- `type` for aliases and refinements
- `entity` for stateful things with identity

## Systems are store-backed boundaries

Current Abide systems take explicit store pools:

```abide
system Commerce(orders: Store<Order>) {
  command confirm_order(order_id: identity) = {
    choose o: Order where o.id == order_id {
      o.confirm();
    }
  }
}
```

Model systems over explicit finite `Store<T>` pools and route behavior through commands and queries.
Callers use commands and queries. A command can invoke an action on a selected
entity. Calls to private system actions are currently unsupported. To keep a
group of updates in one atomic command, write the updates in its `= { ... }` body.

## Commands, actions, queries, predicates

Use the system surface deliberately:

- `command` — public callable mutation, with its body inline when needed
- `action` — private executable behavior inside an entity or system
- `query` — public pure observation
- `pred` — internal pure helper

```abide
system Billing(orders: Store<Order>) {
  query payable(order: Order) =
    order.status == @Pending and order.total > 0;

  command charge(order_id: identity) = {
    choose order: Order where order.id == order_id and order.status == @Pending and order.total > 0 {
      order.mark_paid();
    }
  }
}
```

Use `fn` instead of `pred` when the helper is general reusable computation, has
contracts, is recursive, or belongs outside a particular system. Use `derived`
when a computed fact should read like a field, `invariant` when a state fact must
always hold, `prop` when a named system fact should be auto-verified, and
`lemma`/`theorem` only for proof-layer facts and goals.

## Use identity params when selection matters

For public application APIs, identity-based command params are usually clearer than exposing unrestricted entity picks:

```abide
command ship_order(order_id: identity) = {
  choose order: Order where order.id == order_id {
    order.ship();
  }
}
```

This makes witness traces and cross-system routing easier to read.
Entity-valued command parameters remain useful for concise formal examples and closed-world specs, but they are not the default shape for an application-facing API.

## Verification uses explicit assumptions

Current verify blocks do not use `for System[0..N]`. They use an `assume` block with stores and instantiated systems:

```abide
verify shipped_orders_have_value {
  assume {
    store orders: Order[0..6];
    let commerce = Commerce { orders: orders };
  }
  assert always all o: Order | o.status == @Shipped implies o.total > 0;
}
```

That assumption block is also where fairness and stutter settings live:

```abide
verify fair_progress {
  assume {
    store orders: Order[0..6];
    let commerce = Commerce { orders: orders };
    fair Commerce::confirm_order;
    strong fair Commerce::ship_order;
  }
  assert always all o: Order | o.status == @Confirmed implies eventually o.status == @Shipped;
}
```

For an interleavable command (one whose body takes several steps), choose the
fairness target deliberately:

- `fair X` gives an eligible call of `X` a fair opportunity to start. For an
  atomic command that is all there is: `fair Network::deliver` gives delivery a
  turn, but it does not choose which message, and `fair Scheduler::dispatch`
  does not stop a dispatcher that always prefers newer jobs from starving an
  older one. Fair selection belongs in the model.
- `fair* X` adds fair scheduling of each started call's next step, in one
  annotation: `fair* Payments::processNext` covers picking up a submitted
  payment and carrying it through to settlement. It does not create work: with
  no payment pending the guard is false and nothing is started.
- Start fairness on a public operation also assumes that callers keep arriving
  while it is eligible. A call that waits for a second caller can then appear
  to finish. To check the last caller, model a fixed workload (for example a
  counter of remaining clients) rather than relying on new arrivals.

Ordinary safety checks need no fairness. `assert returns X;` checks that every
started call of `X` reaches its own completion, and is usually paired with
`fair* X`; a scene that starts `X` shows the claim is not vacuous.

## Scenes are existential witnesses

Use scenes to demonstrate reachability or successful command flows:

```abide
scene paid_order_can_ship {
  given {
    store orders: Order[1];
    let commerce = Commerce { orders: orders };
    let o = one Order in orders where o.status == @Confirmed;
  }
  when {
    commerce.ship_order(o.id);
  }
  then {
    assert o.status == @Shipped;
  }
}
```

## Command orchestration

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

Use `proc` when you want dependency-structured command execution, branching on outcomes, or reusable orchestration logic.

## Cross-system coordination

System commands can call other systems directly:

```abide
command process_payment(intent_id: identity) = {
  choose p: PaymentIntent where p.id == intent_id {
    p.capture();
    Commerce::confirm_payment(p.order_id);
  }
}
```

This is the right place to model service-to-service orchestration.

## Functions are for local computation

Keep business computations in `fn` declarations with contracts:

```abide
fn clamp(x: int, lo: int, hi: int): int
  requires lo <= hi
  ensures result >= lo
  ensures result <= hi
{
  if x < lo { lo } else { if x > hi { hi } else { x } }
}
```

Use imperative function bodies when they make the logic clearer:

```abide
fn sum_to(n: int): int
  requires n >= 0
{
  var total = 0;
  var i = 0;
  while i <= n
    invariant total >= 0
    decreases n - i
  {
    total = total + i;
    i = i + 1;
  }
  total
}
```

## Recommended modeling order

1. Define enums, structs, and refinement aliases.
2. Define entities and actions.
3. Define systems over explicit `Store<T>` pools.
4. Add `command`, `query`, and `pred`.
5. Add `verify` and `scene` blocks.
6. Add `proc` / `program` only when orchestration structure matters.

This keeps the model readable and makes verification failures easier to diagnose.

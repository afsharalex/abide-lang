# Abide keywords and operators by context

Read a spelling together with its enclosing construct and operand types. For example, `a * b` multiplies numbers or intersects sets. In `fair* bank.pay`, the star changes a scheduling assumption. The tables cover the 88 reserved words and 39 symbol tokens in the [source lexer](../crates/abide-syntax/src/lex.rs), multi-token forms and contextual names. The [QA language reference](qa-language.md) covers the separate script language. For precedence see the [grammar](grammar.md), for a word-by-word lookup see the [keyword reference](keywords.md), and for verification routes see [tested capabilities](capabilities.md).

## Reading a prime

The [ledger example](../examples/ledger.ab) uses the same field in three places.

| Context | Example | Which values participate |
| --- | --- | --- |
| Update | `total' = total + amount;` | Assign the next total. The right side reads the state before this update group. |
| Operation contract | `ensures total' == total + amount` | Check the actual completion value against the value at admission. An interleavable operation can span several transitions, including steps by other callers. |
| Bounded atomic safety | `assert always total' >= total;` | Compare the successor and current state on every actual edge, including a stutter. This also checks edges taken by other operations. |

The assignment specifies behavior. The contract checks that behavior and
cannot remove a failing execution. The assertion checks the system. A stutter
satisfies `>=` and violates `>`. At depth zero there are no edges to compare.
Keep `assert always total >= 0;` separate to check the initial and final states
even on a trace with no transition. See [limits on primed assertions](capabilities.md#primed-assertions-over-transitions).

## Operations and their owners

| Declaration | What it lets the modeler say | What distinguishes it |
| --- | --- | --- |
| `entity E { action move[other: E](n: int) ... }` | Change the selected entity. In a call such as `item.move[peer](3)`, the receiver, reference arguments and ordinary value arguments have separate roles. | The action requires a body. It has no declared result type. Its `when` guard applies to this receiver. |
| `system S { action move(n: int) ... }` | Define an operation private to the system. | Shares the atomic/process body forms with a command. The header has no result type or bracketed entity-reference parameter list. A system action and a public command cannot share a name. Calling a private system action from a command is unsupported. |
| `system S { command decide() -> Reply ... }` | Expose a callable system operation, optionally with a typed result. A command can select entities, invoke entity actions and call dependencies. | `= { ... }` takes one atomic transition; a plain body can interleave. Repeated compatible command clauses can offer alternative executions. The [scheduler's two clauses](../examples/task-scheduler/processes/model.ab) return different outcomes. A bodyless signature denotes an abstract atomic operation. Guards and caller/completion contracts on bodyless commands are currently rejected. |
| `interface I { command decide() -> Reply; query ready() -> bool; }` | Specify the callable signatures of implementing systems. | A signature supplies neither a transition body nor a query expression. |
| `extern G { command decide() -> Reply; may decide { ... } }` | Model a dependency through permitted responses. Each `return` in `may` contributes an alternative. | A client can branch on the particular reply. The extern grammar has command signatures, `may` and `assume`; a query signature belongs in an interface. |
| `query ready() = e;`, `derived ready = e;`, `pred ready(...) = e;` | A system query exposes a read-only calculation. A derived member computes a field-like value on a system or entity. A predicate names a Boolean expression at top level or in a system. | The query has a parameter list, a derived field has none, and a predicate can be reused in a formula. Evaluating one of these does not schedule an update. |
| `fn`, `prop`, `invariant` | A function computes a typed value and can have contracts. A proposition (`prop`) names a formula, optionally scoped with `for`. An invariant in an entity or system declares a condition on its state. | In a loop, `invariant` introduces initialization and preservation obligations. Use the [capability matrix](capabilities.md) to identify what a given verification route checks. |

## Workflow notation by context

The same symbols occur in several grammars. A **process** (`proc`) declares dependencies between named calls. A **scene** constrains occurrences in one requested witness. An **FSM** declares allowed successors of a field. A proc can have two eligible successors without requiring them to execute simultaneously.

| Spelling | Proc body | Scene, FSM or value |
| --- | --- | --- |
| `a -> b` | Shorthand for `b needs a;`. In `a.Approved -> b -> c;` each adjacent pair adds a dependency. Only a source may carry an outcome. | In a scene, order occurrences. In an FSM, `@A -> @B;` permits a field transition. In a signature, introduce the result type; in a function type, map an argument type to a result type. |
| `a \| b` | Rejected directly between nodes. Use `publish needs build or scan;` for an inclusive prerequisite. | Scene operands have no relative ordering. In an FSM row the bar separates allowed successors. In types and patterns it separates variants and pattern alternatives. In quantifiers, aggregates and comprehensions it separates a binder or projection from the rest of the expression. |
| `a \|\| b` | Rejected directly. Independent enabled nodes may run in either order. | Concurrent scene composition leaves the relative order free in the current encoder. A witness in one order says nothing about reachability of the reverse order. |
| `a & b` | Rejected directly. `publish needs build and scan;` requires both predecessor facts, irrespective of when they occurred. | In a scene, require both occurrences in the same step. This has compatibility restrictions on participating updates. |
| `a ^\| b` | Rejected directly. For branching on a returned enum, use outcome-qualified dependencies or a proc `match`. | In a scene require exactly one side to occur. Use optional occurrences such as `{lone}` if each branch must be able to occur alone. |
| `match`, `@`, `=>`, `,` | In `match decide { @Approved => build, scan @Declined => reject }`, approval enables both listed successors, subject to their other prerequisites. | A value match chooses an arm and produces its value. An operation match executes a branch. A lambda also uses `=>`. |
| `needs`, `.done`, `.Outcome`, `and`, `or`, `not`, `(...)` | A prerequisite is a Boolean combination of node facts. Bare `a` means `a.done`. Qualifiers like `.ok` and `.err` name user-declared enum variants. Repeated `needs` clauses on one target all apply. | Boolean expressions elsewhere range over model values. A scene's `saw` observes a matching event and `assert returns` checks invocation completion. |
| `use`, `as`, `::`, `self`, `=` | `use Checks(s) as checks;` requires the alias in a nested proc. `checks::build` refers to its node. `a = self.run();` binds a node to a call on the owning system. | Program-level `use Checks(s);` takes no alias. A module-level `use` imports names. In a scene's `when`, `let a = s.run();` names an occurrence. |
| `when`, `proc`, `[lo..hi]` | A proc header can guard the start of an invocation with `when`. | In verification setup, `proc workflow.release[0..1];` bounds an invocation pool. Selecting the program exposes the workflow. Selecting a component system separately also exposes its public commands, which can bypass the workflow's ordering. |

The [workflow examples](../examples/task-scheduler/processes/README.md) exercise arrow chains, joins, outcome matching, nesting and component exposure. The [scene controls](../examples/task-scheduler/processes/scene-operators.ab) include both orderings and a scene that must fail when both exclusive alternatives are required.

For a [program proc in a scene](../crates/abide/tests/fixtures/git-proc-completion.ab), the occurrence extends through completion. In a chain, a mismatched outcome can end the call early. A disabled required successor leaves it incomplete. See the [scene limits](capabilities.md) for supported shapes.

## Choosing a value, choosing a transition, and binding a name

| Where you write it | What it means | What you can conclude |
| --- | --- | --- |
| Command body: `choose job: Job where P { ... }` | Select one eligible active job and run the body with that receiver. Several matches give alternative executions. | A scene can exhibit one such execution. A safety property must hold for every allowed alternative in the checked scope. Selection by identity and selection of *any* queued job both use this form. It imposes neither uniqueness nor fairness among jobs. |
| Update or return: `value' = choose n: int where P;`, `return choose t: Ticket where P;` | Supply a value satisfying the predicate. No block follows. An external `may` result can also contain a choice inside a constructor. | An update can introduce different successor values. One simulation samples a witness. The integer transition regression accepts a counterexample or an explicit inability to verify, and rejects a successful safety verdict obtained by always picking the lower bound. |
| Initial field default: `value: int = choose n: int where n == 1 or n == 2;` | The expression parses in a field initializer. Fields also have dedicated `in {...}` and `where` initialization syntax. | Both solvers reported unsupported initial-field encoding for scenes using this choice expression. That verdict leaves reachability unanswered. |
| External operation: `may authorize { return A; return B; }` | One call can produce either declared response. `return` entries are alternatives. | Even with no literal `choose`, calling code must handle both results. The payment example has separate approved and declined scenes and a safety claim relating payment to approval. [Payment provider](../examples/external_payment_provider.ab) |
| External return payload: `return @Approved { id: choose n: int where P };` | One response alternative can itself contain many permitted values. | A witness for one ID establishes reachability of that ID. A property of every approval must survive every permitted ID within the check's scope. Choosing an ID supplies no freshness or uniqueness across calls. |
| Boolean verifier property: `let n = choose i: int where P in Q` | On the bounded SMT property path, a witness must satisfy **both** the filter and the body. Repeated uses of `n` inside this binding refer to that same witness. Direct choice terms can also be normalized into bindings. | This can establish existence. It cannot establish that every eligible value satisfies `Q`. A singleton-domain example hides the difference. Express universal claims with `all`. |
| Function body: `choose i: int where P` | A value expression of the indicated type. A contract about `result` is a separate obligation. | There is a verifier unit test for a uniquely determined result (`candidate == x + 1`). A source function choosing 1 or 2 with the postcondition “result is 1 or 2” returned `UNPROVABLE` on both backends in the audit. |
| Scene setup: `let t = one Ticket in tickets where P;` | Bind the **unique** active member satisfying the filter in the specified store. | Zero or multiple matches cannot satisfy this binding. Two distinct binders can still name the same member unless the scene requires them to differ. |

The [scheduler](../examples/task-scheduler/src/systems/scheduler.ab) selects a job by ID, state and attempt count. The [storefront](../examples/lsp-commerce/src/systems/storefront.ab) selects a payment and then its order. Expression examples live principally in tests:

- [CLI integration tests](../crates/abide/tests/integration.rs): `explicit_state_verifier_supports_entity_choose_cross_call_returns` returns an open ticket to another command. `verify_rejects_bounded_int_choose_transition_instead_of_fixing_lower_bound` checks the claim that a value chosen in 0 through 10 never equals 7.
- [CLI integration tests](../crates/abide/tests/integration.rs): `verifier_supports_pure_choose_in_verify_theorem_lemma_and_scene` uses singleton integers and an entity projection. `scene_with_extern_crosscall_and_choose_return_passes` puts a positive ID inside a successful payment response. Its scene asserts `true`, so it exercises the call path without checking which ID came back.
- [Verifier tests](../crates/abide-verify/src/verify/tests.rs) put dependent choices inside match arms and set projections. [Simulation](../crates/abide/src/simulate.rs) checks that its concrete evaluator picks 1 for `0 < n < 3` in a particular run.
- A scene can pass a chosen value as a call argument (`app.set_one(choose n: int where n == 1);`). The external-call tests also select an active request and call the gateway with *that request's* value. Several eligible requests and several allowed gateway replies still represent one call per selected execution. [Scene argument test](../crates/abide-verify/src/verify/tests.rs) · [Extern observation tests](../crates/abide/tests/extern_observations.rs)

### Nondeterministic payment responses

Each external command needs a `may` block. A command with a result type needs at least one `return` in that block. For a command declared as `command notify();`, write `may notify {}` to allow completion without a value. An empty block does not model a missing reply. To model a request that can stay pending, separate sending from receiving and allow a run that never schedules receipt.

```abide
enum Reply = Approved { id: int } | Declined;
extern Gateway {
  command authorize() -> Reply;
  may authorize {
    return @Approved { id: choose n: int where n == 11 or n == 22 };
    return @Declined;
  }
}
```

A client called `authorize` once and recorded the returned ID, or 0 on decline. Its bill started at −1. On Z3 and CVC5, separate scenes reached 11, 22 and 0. A scene requiring 33 failed as unsatisfiable. At depth 2 the allowed-values property was `CHECKED`, and “the receipt never equals 22” produced a counterexample. Both reports marked concrete counterexample replay unsupported for this fragment. A second probe with a scalar `return choose ...;` and `return 0;` gave the same verdicts.

Inside this external return filter, `$` can also refer to the candidate. Changing the filter to `(n == 11 or n == 22) and $ != 11` made the scene for 11 unsatisfiable while the scenes for 22 and decline still passed on both solvers.

An ordinary system command can also return a nondeterministic value. Replacing the external provider with a local command whose only return was `@Approved { id: choose n: int where n == 11 or n == 22 }` kept both approval scenes reachable and made decline unreachable on both solvers. An entity action can use a choice in a state update; its declaration has no typed return slot. An operation's `ensures` must hold for every permitted successful outcome. It cannot serve as a filter that silently removes an inconvenient result.

Here `choose` expresses **nondeterminism in the behavior being checked**. Once the gateway returns a reply, the client receives that particular value. A scene needs one allowed execution; a universal safety assertion covers all allowed executions in its scope. The property-level witness form below has a different consequence: its own Boolean body participates in finding a witness.

**Read the two meanings of `in` separately.** In `let n = choose i: int where i > 0 in n == 7`, the final `in` belongs to `let`: it introduces the expression that can use `n`. The choice expression can stand alone. For an existential claim, `exists i: int | i > 0 and i == 7` says the same thing on this property path and makes the intended quantifier visible.

In `choose w: Worker where w in workers and w.idle { ... }`, `in` tests **store membership**. There is no dedicated `in source` slot after the type in either choice grammar. In expression position, `(choose i: int) in S` is an ordinary Boolean membership test. The similar-looking `all w: Worker in workers | P` *does* have a source slot. Inside a `let` binding, group a membership test so the outer `in` still introduces the body. Both `let present = (2 in Seq(1, 2)) in present` and `let n = choose i: int where (i in S) in Q` use this rule. [Expression parser](../crates/abide-syntax/src/parse/expr.rs) · [command parser](../crates/abide-syntax/src/parse/system.rs) · [store-filter regression](../crates/abide-verify/src/verify/tests/scene_stores.rs)

The following depth-1 property probe distinguishes these readings. Use each row as the body of a separate `verify` assertion in the same model. Both Z3 and CVC5 gave the stated verdicts with `--bounded-only`.

```abide
entity Worker { idle: bool = true; }
system Pool(workers: Store<Worker>) {}
verify one_eligible [depth: 1] {
  assume { store workers: Worker[2]; let p = Pool { workers: workers }; }
  assert always (let n = choose i: int where i == 1 or i == 2 in n == 1);
}
```

| Filter | Body after `in` | Verdict |
| --- | --- | --- |
| `i == 1 or i == 2` | `n == 1` | CHECKED |
| Same | `n == 2` | CHECKED |
| Same | `n == 1 and n == 2` | COUNTEREXAMPLE |
| Same | `n == 3` | COUNTEREXAMPLE |
| `i != i` | `true` | COUNTEREXAMPLE |

## Values, collections and logic

| Name or literal | Source meaning |
| --- | --- |
| `bool`, `int`, `real`, `float`, `string`, `identity` | Built-in scalar type names. `7` is an integer literal, `0.5` is an exact decimal real literal, and `0.5f` is a binary64 float literal. A leading minus is an operator. Double quotes delimit strings, including file paths; the lexer does not decode backslash escapes. |
| `Set<T>`, `Seq<T>`, `Map<K,V>`, `Rel<A,B>`, `Store<E>` | A set, ordered sequence, finite key/value map, relation with typed columns, or store of entities. Value constructors include `Set(1, 2)`, `Seq(1, 1)`, `Map(1, 7, 2, 8)` (alternating keys and values) and `Rel((1, 2))`. A store is wired into a system or program. Its finite scope belongs to the modeled environment. |
| `enum Option<T>`, `<...>`, `(...)`, `{...}` | Enum declarations accept type parameter names. Variants can be nullary, have positional payloads (parentheses or angle brackets in the declaration), or have named fields. Type arguments on a use such as `Option<int>` are distinct from the value arguments to a constructor. Struct and alias declarations currently lack their own generic parameter lists. |
| `_`, `..`, `$` | Ignore a value in a match, comprehension binder or `saw` argument; omit remaining fields in a record pattern; refer to the candidate in a refinement or supported choice filter. These placeholders refer to different things. |

| Spelling | Context and meaning | Notes and limits |
| --- | --- | --- |
| `true`, `false` | Boolean literals in guards, filters, contracts and assertions. | `where true` leaves the selection unfiltered. `then { assert true; }` places no requirement on the result of a scene. |
| `+`, `-`, `*` | Numeric addition, subtraction and multiplication. Prefix `-x` negates. On sets and relations the corresponding binary operations are union, difference and intersection. | Type-directed lowering distinguishes these from arithmetic. The operand type selects mathematical arithmetic, binary64 arithmetic or [word arithmetic](#fixed-width-words). |
| `/`, `%` | Numeric quotient and remainder. Integer division and remainder are Euclidean. Real division/remainder are exact where defined. Word operands use unsigned division and remainder. | For finite float operands and a nonzero divisor, float remainder rounds the exact Euclidean remainder once, so it can equal the divisor's magnitude. See the [numeric contracts](language-definition.md) for zero and non-finite operands. |
| `==`, `!=` | Equality and inequality between compatible values. | For floats, NaN compares unequal to itself and signed zeros compare equal. In a state predicate `x == 1` observes a value. |
| `<`, `<=`, `>`, `>=` | Numeric comparisons. `a <= b` also expresses subset on sets and supported relations. | In a type such as `Map<K,V>`, angle brackets enclose type arguments. |
| `<>`, `!*` | `<>` gives set union, ordered sequence concatenation or right-biased map merge. `a !* b` tests set disjointness. | `Seq(1) <> Seq(2)` yields `Seq(1, 2)`. In `Map(1, 4) <> Map(1, 7)` the right side wins for key 1. [Function and lemma tests](../crates/abide/tests/diamond_operator.rs) |
| `#x` | Cardinality: distinct set elements, sequence length, distinct map keys, or relation tuples. | Counting sequence elements includes duplicates. Cardinality alone says nothing about which values occur. |
| `x in c` | Test for an element in a sequence or set, a map **key**, an active entity in a store, or a tuple in a relation. A unary relation also accepts a scalar. | `2 in Seq(2, 2)` is true. This compares element values. Test an index separately with `0 <= i and i < #s`. |
| `s[lo..hi]`, `s[..hi]`, `s[lo..]` | Take a zero-based sequence slice including `lo` and excluding `hi`. Missing endpoints default to 0 and `#s` respectively. | Supply at least one endpoint and establish `0 <= lo and lo <= hi and hi <= #s`. Equal endpoints give an empty sequence. Store ranges use inclusive bounds. |
| `a[k]` | Sequence index, finite map lookup, or set membership according to the receiver. | Sequence indices must be in bounds. A map read requires a present key, even if the value type has a zero. A missing set member gives false. |
| `a[k := v]` | Construct an updated value. Map: insert/replace. Sequence: replace in bounds. Set: include/remove using a Boolean. Record: replace the named field. | The base is unchanged. A record selector is a field label. Concrete simulation of set updates has a [coverage limit](capabilities.md). |
| `not`, `and`, `or`, `implies` | Boolean negation, both, inclusive either, and material implication. | A false antecedent suffices for implication. A separate scene can establish that the case of interest occurs. |
| `x \|> f`, `f(x)` | Pipe a value into a function, or apply the function directly. A pipeline can supply the first argument to a partially written call. | For example, `r \|> Rel::join(s)` composes relations. The operator `.` accesses members, while relational join is a named function. [Relation examples](core-concepts.md#relations) |
| `fn(x: T) => e`, `if` / `else`, `match` / `=>` | Anonymous function, conditional selection, and pattern-based selection. A match arm uses `pattern => body`; a pattern can use `\|` for alternatives and `_` for a wildcard. | Higher-order encoding depends on the verification route. A pipeline or lambda in a value does not schedule a process. |
| `pattern if P => e` | A guard restricts when a matching arm applies. Adjacent expression match arms have no comma between them. | `if` here qualifies a pattern; it does not open a conditional block. |

A guard-only arm `if P => e` supplies an implicit wildcard pattern. A lambda can annotate its result as `fn(x: T): U => e`. Quantifiers and aggregates require a typed binder even when a source follows it. A set comprehension can instead use `{x in source where P}` and can destructure a tuple when projecting. [Expression parser](../crates/abide-syntax/src/parse/expr.rs)

Some familiar mathematical operators use *qualified function names* in Abide. These matter particularly when translating a relational model.

| Family | Operations | Context or limit |
| --- | --- | --- |
| Set | `Set::union`, `Set::intersect`, `Set::diff`, `Set::subset`, `Set::disjoint`, `Set::member` | The first three produce a set; the last three test a relationship or membership. `Set::member(x, s)` puts the element first. |
| Sequence | `Seq::head`, `Seq::tail`, `Seq::concat`, `Seq::length`, `Seq::empty` | Observe the first element or remaining sequence, concatenate, count elements, or test emptiness. Concatenation preserves order and repetitions. |
| Map | `Map::has`, `Map::domain`, `Map::range`, `Map::merge` | Test key presence, obtain keys or values, or merge with right-hand precedence. Reading an absent key is undefined. |
| Relation | `Rel::field`, `Rel::product`, `Rel::project`, `Rel::join`, `Rel::transpose`, `Rel::closure`, `Rel::reach` | Lift a field to a relation, take a Cartesian product, project columns, join on a shared column, reverse a binary relation, or take transitive/reflexive-transitive closure. `closure` requires a positive-length path; `reach` includes zero-length paths over the supported finite domain. [Relational examples and restrictions](core-concepts.md#relations) |

### Fixed-width words

`bv<4>` stores four bits. The width must be a literal from 1 through 65535.
For a word `x` holding 15, `x + 1` wraps to zero. An `int` restricted to
the same range still computes 16. See the [packet](../examples/bitvectors/packet.ab)
and [wire format](../examples/bitvectors/wire.ab) examples.

| Form | Meaning | Obligation or limit |
| --- | --- | --- |
| `bv<N>(n)`, `truncate<N>(n)` | Construct a word from an integer. The first preserves the input. The second keeps the low N bits. | The checked form requires 0 ≤ n < 2ᴺ. For example, `bv<4>(16)` fails the fit check and `truncate<4>(16)` gives zero. |
| `+`, binary and unary `-`, `*` | Reduce each word result modulo 2ᴺ. | A literal operand must fit. Different widths require explicit conversion. |
| `/`, `%`, ordering | Unsigned quotient, remainder and comparison. | The divisor must be nonzero. Compare `signed(x)` with an integer for signed ordering. |
| `unsigned(x)`, `signed(x)` | Read the bits as a mathematical integer. | For four bits holding 15 the results are 15 and −1. |
| `truncate<N>(x)`, `zero_extend<N>(x)`, `sign_extend<N>(x)` | Narrow a word, widen preserving the unsigned reading, or widen preserving the signed reading. | Narrowing and widening require a strictly smaller and larger destination respectively. |
| `bit_and`, `bit_or`, `bit_xor`, `bit_not` | Operate on bits. | Binary bitwise operations support widths through 256. Scene `&` specifies a shared step. |
| `shl`, `shr`, `ashr`, `rotl`, `rotr` | Shift with zero fill, shift right with sign fill, or rotate within a word. | Counts are literals from zero through the width. See [word operations and conversions](bitvectors.md). |

## Binders, filters and contracts

Read the source before binding the new name. In
`let x = 1 in all x: int in Seq(x) | x == 1`, the sequence contains the outer
`x` and the equality tests the inner one. Likewise `one right: Item in right | true`
counts items in the enclosing store. To test membership that depends on the
candidate itself, write it in the body, as in `all x: int | x in Seq(x)`.
Relation sources bind distinct names left to right.

| Spelling | Context and meaning | Notes and limits |
| --- | --- | --- |
| `all`, `exists`, `some`, `no`, `one`, `lone` | In `all x: T in source \| P` the source is optional and the bar introduces the predicate. Respectively: all match, at least one, at least one, zero, exactly one, at most one. | A universal over an empty domain is true. To require an actual participant use an existential or a population constraint. Store binders range over active members. |
| `sum`, `product`, `min`, `max`, `count` | `sum x: T in source \| e` sums the body, product multiplies, min/max take extrema and count counts matches. | Float folds follow [domain order](language-definition.md). Empty sums and products yield +0 and 1 respectively. Extrema require nonempty input. See [solver limits](capabilities.md). |
| `{e \| x in source where P}`, `Rel(... \| ... where P)` | Comprehension: draw from the source, filter and project. A set collapses duplicate results. A relation can bind multiple columns/sources. | Here `in` supplies the source and `where` filters candidates. Neither introduces the scope of a `let`. |
| `let x = e in body`, `let x = e;`, `var x = e;` | In an expression, bind a name for the body. In an imperative block, bind a local for subsequent statements; `var` permits reassignment. | A command's `let t = Other::op();` binds a call result. In a scene's `when`, `let a = service.op();` names an occurrence for ordering constraints. |
| `for x: E { ... }`, `for System` | Iterate over active entity members in an operation, or identify the subject of a scoped property/theorem declaration. | Iterating runs a body. Quantifying with `all` constructs a Boolean. Selecting with a `choose` block runs its body for one eligible member. |
| `where`, `in` in declarations and setup | A field can constrain its initial value by predicate or allowed values. `create E in store` targets a store; `activate {a, b} in store` names initial members. | These forms constrain or establish state. A membership expression alone never creates an entity. |
| `when`, `requires`, `ensures` | Operation guard, caller obligation, successful-completion obligation. A function uses `requires` and `ensures` for its input and result contract. | A false guard disables. A violated precondition at a reached call is a contract fault. In an operation postcondition, bare owner fields denote admission values, primed fields denote completion values, and `result` denotes the returned value. |
| `invariant`, `decreases`, `decreases *` | A loop invariant must hold initially and survive each iteration. A decreases measure supports termination checking for a loop or recursive function. | A wildcard supplies no decreasing measure. An entity/system invariant describes states. The parser also admits named program invariants and theorem-header invariants. Operation-level `invariant` and `decreases` clauses are currently rejected. |
| `assert`, `assume`, `show` | An assertion or proof goal needs evidence. An assumption restricts what is considered. Scene `then` constraints select a witness. | A scene passing, a bounded safety check passing, and a proved lemma answer different questions. `sorry`, `todo` and trusted axioms supply no independently checked proof. |

## Time, scheduling and composition

| Spelling | Context and meaning | Notes and limits |
| --- | --- | --- |
| `always`, `eventually`, `until` | At every position from now, at some position from now, and “left holds up to a position where right holds.” | Prefix operators bind more tightly than `and`/`or`. Write `always (P and Q)` when both belong inside. A bounded prefix check and an unbounded liveness proof have different guarantees. |
| `historically`, `once`, `previously`, `since` | At all positions through now, at some position through now, at the preceding position, and the past counterpart of `until`. | Check the route's supported past/future combinations before interpreting a result. |
| `saw`, `assert returns X;` | On the supported process route `saw east.pay(_)` observes a successful matching completion on east, persistently thereafter. `returns` requires every admitted invocation of the target to complete successfully. | A field write and an admission can precede a return. `saw Extern::op(...)` observes an external boundary. Name the replica when the type is ambiguous. |
| `fair X`, `fair* X`, `strong fair X`, `strong fair* X` | Bare fairness targets eligible starts. The star includes start fairness **and** the next enabled step of each live invocation. Weak fairness applies to continuous enabling; strong fairness to repeated enabling. | Fairness is an assumption about a named target. Steps can still block. For an atomic root the star adds no separate step. See the [fairness guide](compiler/fairness-stuttering.md). |
| `stutter`, `no stutter` | Allow or exclude modeled unchanged-state stutter steps. | A depth bound can count stutter steps. Removing them changes the behaviors being checked. |
| `a -> b`, `a & b` in a scene | Constrain named occurrences to be ordered, or to share a step. | The supported same-step fragment has write/entity restrictions. An arrow supplies ordering, while `implies` connects propositions. |
| `a \|\| b`, `a \| b`, `a ^\| b` in a scene | Concurrent and unordered composition both leave relative order unconstrained in the current ordering encoder. Exclusive composition constrains exactly one side to occur. | Neither unordered spelling makes required events optional. For XOR, declare branch events optional, e.g. `let a = s.op(){lone};`. Occurrence modifiers `{one}`, `{lone}`, `{some}`, `{no}` mean exactly one, at most one, at least one and zero. [Executable scene pairs](../examples/task-scheduler/processes/scene-operators.ab) |
| `a -> b`, `needs`, `.done`, `.Outcome` in a proc | Wire named nodes, require completion/outcome facts, or refer to an explicitly named enum outcome. Bare node facts abbreviate completion. Boolean prerequisites use `and`, `or`, `not`. | A general expression such as `a -> (b \|\| c)` is outside the proc grammar. Multiple prerequisites can make several successors eligible without imposing same-step execution. [Workflow examples and limits](../examples/task-scheduler/processes/README.md) |
| `@A -> @B \| @C;` in an FSM | Declare allowed successor states of the named field. An empty target list denotes a terminal row. | This specifies legal edges. A command, its guards and the surrounding state determine whether an edge is reachable. |

## Declarations, state and punctuation

| Spelling | Meaning by context | Notes and limits |
| --- | --- | --- |
| `module`, `include`, `use`, `as` | Declare module membership, include a file by path, import names, or alias a selected import. Inside a workflow, `use` composes a reusable proc and `as` can name the instance. | `use M::*;` is a wildcard import. `use M::* as C;` exposes `C::X` without importing bare `X`. |
| `const`, `type`, `struct`, `enum` | Define a constant, a type, a record with named fields, or a set of variants with optional payloads. `type T = U;` is an alias; `type T(U);` declares a nominal wrapper. | `enum Reply = Approved { id: int } \| Declined;` declares possible values. The operations returning them determine which are reachable. |
| `entity`, `system`, `store`, `create`, `activate` | Declare a stored entity or a system with operations. `store` in setup bounds a population; `activate` names initial active members; `create` allocates a member during an operation. | `Store<E>` is a type. Allocation needs capacity. A choice from active members neither allocates nor activates a member. |
| `action`, `command`, `query`, `return` | In a defined command the final `return` supplies its result. In an extern `may` block each `return` supplies a possible result for the same call. | A function body can use a final value expression or an explicit, outermost `return e;`. Early and nested function returns are rejected. See [operations and their owners](#operations-and-their-owners). |
| `interface`, `implements`, `extern`, `dep`, `may` | Declare an operation interface, associate a system or extern with it, describe an external dependency, declare a system's dependency on it, and specify possible replies per external command. | `dep` alone supplies no implementation, fairness, or outcome constraint. A `may` alternative can be a constant, constructor, or constrained value. |
| `program`, `proc`, `fsm`, `derived` | Compose instances at a program root, describe a workflow of named calls, declare allowed field transitions, or compute a field from other values. | A `proc` can have its own start guard (`when`). FSM edges constrain transitions; a derived field observes state. |
| `pred`, `prop`, `verify`, `scene` | Define a reusable Boolean predicate, name a proposition, check assertions over behaviors, or ask for an execution satisfying a scenario. | A named predicate is an expression. A verdict depends on the invoked verification target, assumptions and evidence. |
| `given`, `when`, `then` | Scene setup, scheduled occurrences/order constraints, and required observations in the resulting witness. | In an operation header `when` controls enabledness. An `if` expression takes a brace-delimited branch, with optional `else`. |
| `theorem`, `lemma`, `axiom`, `by`, `under` | State a proof goal, reusable fact, or trusted premise. A theorem can cite a lemma using `by`; a file reference identifies external evidence. `under` groups theorem/lemma declarations with shared assumptions. | `by "file"` is an unchecked trust boundary. A `verify` block cannot be nested inside `under`. |
| `mut`, `while`, `sorry`, `todo` | Mark a parameter in an operation, query, predicate or proc header, loop in an imperative body, or supply an explicit stub. Named functions and lambdas use a separate parameter grammar without `mut`. | Local mutability uses `var`. Loop invariants and decreases measures have distinct obligations. A stub supplies no proof. |
| `=`, `'`, `;` | Define a value/type, initialize a field, bind a name or assign a mutable local. In an operation `x' = e;` sets an owner field. `;` terminates simple statements and declarations. | `=` and `==` have different jobs. A semicolon within a pure function introduces no interleaving. Complete control blocks and function value tails have specific terminator exceptions. |
| `= { ... }` / `{ ... }` | For a defined command/action: atomic operation or interleavable process respectively. In functions, braces group computation. | An atomic body may have several possible outcomes. A process has distinct admission, scheduled steps and completion. A semicolon inside an atomic body never overrides that envelope. [Operation grammar](grammar.md#systems-and-external-interfaces) |
| `.`, `::`, `@` | Instance field/member, qualified name, and enum/state atom or constructor. Examples include `job.status`, `Bank::pay`, `@Paid`, `@Status::Paid` and the module-qualified `@Commerce::Status::Paid`. | `.` also qualifies proc outcomes and receiver-specific observations. Qualified event and instance paths identify different targets when there are replicas. |
| `:`, `,`, `(...)` | Type annotations, record fields/patterns and named pairs; list separators; grouping, calls, tuple values/types and payloads. | Parentheses around one value group it. `fn f(x: T): U` annotates a result type. A command signature or function type can instead use `->`. |
| `[...]`, `..` | Index, slice or update an expression, declare action reference parameters, or specify store/process scopes and verification depth. A range such as `[0..2]` supplies lower and upper bounds; `..` can also mark omitted record-pattern fields. | `[depth: 2]` bounds transitions. A store bound restricts population. These have different effects on a verdict. |
| `{...}`, `$` | Blocks, record construction/patterns, collection syntax, occurrence modifiers, or refinement predicates. In `int { $ > 0 }`, `$` names the refined value. | A refinement restricts values of an existing type. Braces alone do not imply either atomicity or a refinement. |
| `\|`, `=>`, `_`, `*`, `//` | Bars separate enum variants, pattern alternatives, or a binder/projection from its body. Fat arrows introduce match arms and lambda bodies. Underscore ignores a pattern value or observation argument. Star imports names in `use M::*;`. Double slash starts a line comment. | `=>` does not express propositional implication. The meanings of bar and star in scenes, arithmetic and fairness are listed above. |
| `call(){N}`, `field: T in {a, b}` | Braces following a scene call give occurrence cardinality, including a numeric count. Braces following a field's `in` enumerate permitted initial values. | Neither spelling is a general `choose {a, b}` expression. In an operation `choose` block the braces enclose executable items. |
| `identity`, `result`, `self`, `depth`, `returns`, `done` | These are contextual names. `identity id;` exposes an entity's intrinsic identity; `id: identity;` is an ordinary identity-valued field. `result` names a contract result; `self` refers to the owning system in a system-local proc; `depth` names a verification bound. `returns` introduces a completion claim, and `.done` denotes a proc node's completion. | An integer or string returned as a provider ID gains no identity or uniqueness guarantee merely by being named `id`. Other proc outcome qualifiers name user-declared variants. |

Historical specimens also use bare `choose`, `choose {a, b}`, `choose 0..1`, and `choose x: T | P`. The current typed expression production is `choose x: T` with an optional `where P`; the operation selection block requires `where P { ... }`. Spell logical conjunction/disjunction with `and`/`or`. Spell a workflow with `proc`; the current lexer treats `event`, `workflow` and `step` as ordinary identifiers. Bitwise spellings such as `<<` and `>>` have no infix shift production. [Expression grammar](../crates/abide-syntax/src/parse/expr.rs) · [Operator binding powers](grammar.md#expression-binding-powers)

### Contexts easy to miss

| Spelling | Where it changes meaning |
| --- | --- |
| `assert`, `assume` | A verify block asserts properties of its admitted behaviors. A scene can use `when assume P;` and `then assert Q;` to constrain its witness. In a function body an assertion generates an obligation and an assumption supplies a premise. A direct `assert P;` is also a process-body statement; atomic system command bodies reject that statement at the event-item boundary. An extern's `assume` block describes its environment. |
| `given`, `when`, `then`, `for` | A scene has a block or single-item `given`, a `when` for calls or constraints, and a `then` for assertions. Set up receivers in `given`. The old `scene name for System` and `verify name for System` headers are rejected. `for` remains meaningful on scoped properties and theorems and inside operations. |
| `let`, `:`, `=`, `,`, `in` | `let x: T = e, y = f in body` scopes value bindings over an expression. In operation statements `let` can bind an ordinary local or a command result. In setup `let p = S { jobs: jobs };` constructs an instance over a store. An `in` after a choice can belong to an enclosing `let`. In `t: int { t > 0 }` the named refinement binder gives the candidate a local name; in `int { $ > 0 }` the placeholder names it. |
| `store`, `Store`, `[N]`, `[..N]`, `[L..H]` | Store declaration bounds are respectively exact, zero through N, and L through H. Constructor parameters accept `Store<E>` or lowercase `store<E>`. A proc pool explicitly gives both bounds. A verification depth counts transitions. |
| `create`, `=`, `'`, `:=` | A create initializer writes `field = value;` on a new entity. A transition writes `field' = value;` on the owner. A local assignment writes `x = value;`. An update like `r[field := value]` produces a new value for its enclosing expression. |
| `;`, newline, `//`, `///` | Simple statements require a semicolon. A function's value tail has none; adding one discards that value. Complete control blocks delimit themselves. Newlines and line comments are skipped by the source lexer; triple-slash documentation lines also start with `//`. |
| `use M::{X as Y, Z};`, `use M::*;`, `as` | Import and optionally rename individual names, or import all. A brace list belongs to the module import grammar. `use M::* as C;` binds the module prefix `C`. Proc reuse has its own alias rules above. |

Names are case-sensitive. An identifier starts with an ASCII letter and may continue with letters, digits or underscores. In positions handled by the general name parser, `activate` and `store` can also be names. After `::`, an aggregate word such as `sum` can be a qualified name segment. These exceptions do not introduce new operators. [Lexical grammar](grammar.md)

## Where the language overlaps

### Scenes, field lifecycles and processes

| Construct | What an edge connects | Where the rule applies |
| --- | --- | --- |
| `fsm phase { @Draft -> @Published; @Published ->; }` | Values of one field. The first row permits a change and the second declares a terminal state. | Updates of that field on supported routes, including updates made outside a named process. Declaring an edge does not supply an action that takes it. |
| `proc` with `publish needs scan;` | A node that invokes a command and a prerequisite in the same process invocation. | Scheduling that process. A separately exposed public command can still run independently. Dependencies can join multiple command completions and discriminate returned outcomes. |
| `when { let s = staging.scan(); let p = staging.publish(); assume s -> p; }` in a scene | Two occurrences requested by a scenario. | The witness sought by that scene. Other executions of the model remain available to other checks. |

For a release, the lifecycle question is whether the package can move from Draft to Published. The scheduling question is whether this invocation has finished its scan before it calls publish. The witness question is whether the developer can actually reach publication after a scan. A scene that prescribes scan before publish can still pass after the process loses that prerequisite. An independent safety assertion such as “every published package was scanned” checks the missing case within the chosen verification scope. [Process with independent build and scan](../examples/task-scheduler/processes/joins.ab) · [Scenes over the component commands](../examples/task-scheduler/processes/scene-operators.ab)

### Overlapping spellings

| Candidate for simplification | What would have to be preserved |
| --- | --- |
| `exists` and `some` with a binder | Both lower to existential quantification. Only `some` also spells the one-or-more scene occurrence modifier. |
| `a -> b;` and `b needs a;` in a proc | Both construct the same dependency. Arrows make chains readable; `needs` can express compound prerequisites. Two separate prerequisites on one target also express a conjunction. |
| `a \| b` and `a \|\| b` in a scene | Both leave relative ordering unconstrained in the current scene encoder. Deciding whether to merge them requires deciding whether the language should ever distinguish choice from concurrency here. `^\|` already imposes an observable exclusivity constraint. |
| `action` and `command` | The body syntax overlaps. The owner, callable public interface, reference parameters and typed result differ. Removing one word would require another way to express those distinctions. |
| `choose` and `exists` | In a Boolean property a witness can make the enclosing assertion true. In an operation, choosing a successor introduces behavior that every universal safety claim must cover. Replacing both with one existential reading changes what safety means. |

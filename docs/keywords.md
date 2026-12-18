# Keyword reference

This reference follows the current lexer and parser. A keyword being accepted
in a context does not mean every combination has an executable or proof backend;
see [Tested Capabilities](capabilities.md) for those guarantees and limits.
For meanings by owner and operand, see [Keywords and operators by context](operators-by-context.md). For complete examples, see [Syntax at a Glance](syntax-at-a-glance.md),
[Core Concepts](core-concepts.md), and [Examples](examples.md).

Keywords are case-sensitive. Declaration names are identifiers; use doc comments
for prose descriptions. Type names such as `int`, `real`, `float`, `bool`, `Seq`,
`Set`, `Map`, `Rel`, and `Store` are parsed as names, rather than reserved keywords.
The same is true of context-specific names such as `identity` and the `depth`
verification option. In `bv<8>` the 8 supplies a literal width. See
[word types and conversions](operators-by-context.md#fixed-width-words)
for the roles of `bv`, `truncate`, `zero_extend` and `sign_extend`.
The table covers the specification language. The
[QA language](qa-language.md) has its own command vocabulary.

## Declarations and composition

| Keyword | Legal context and meaning |
|---|---|
| `module` | File-level module membership declaration. |
| `include` | File-level inclusion of a quoted source path. |
| `use` | Module imports; also reusable process composition inside programs and processes. |
| `as` | Alias for an imported name or a reused process. |
| `const` | Top-level named constant. |
| `fn` | Top-level function declaration, or anonymous function expression. |
| `type` | Top-level alias (including a refinement alias) or nominal wrapper, e.g. `type Amount(int);`. |
| `enum` | Top-level enumeration declaration, including constructors with payloads. |
| `struct` | Top-level record type declaration. |
| `entity` | Top-level stored entity declaration with fields and actions. |
| `interface` | Top-level command/query interface declaration. |
| `extern` | External system declaration describing command signatures and possible outcomes. |
| `system` | Top-level system declaration with store parameters, state, commands, and queries. |
| `implements` | Interface conformance in a system or external system declaration header. |
| `dep` | Dependency declaration inside a system. |
| `action` | Entity or system action declaration. Entity actions update state; their headers have no return type. |
| `command` | System command, or command signature in an interface/external system. |
| `query` | System query or interface query signature. |
| `pred` | Named predicate at top level or inside a system. |
| `prop` | Top-level named proposition, optionally scoped with `for`. |
| `derived` | Computed field declaration inside an entity or system. |
| `fsm` | State-machine declaration inside an entity or system, naming a state field and transition rows. |
| `program` | Top-level composition of system instances, process uses, processes, and invariants. |
| `proc` | Named process declaration at top level or inside a system or program. In verification assumptions, bound a process invocation pool. |
| `needs` | Dependency condition for a named process node. |
| `under` | Top-level block sharing assumptions among theorems and lemmas. A nested `verify` is rejected. |

## Verification and scenarios

| Keyword | Legal context and meaning |
|---|---|
| `verify` | Named bounded/tiered verification block. Its `assume` block specifies instances, stores, and execution assumptions. |
| `theorem` | Named unbounded proof obligation, scoped with `for`. |
| `lemma` | Named reusable proof declaration. |
| `axiom` | Named trusted assertion, optionally accompanied by an external proof file. |
| `by` | External proof reference or named lemma justification where accepted by a proof declaration. External trust is disclosed separately from a verified proof. |
| `for` | Scope in theorem/property headers; also iteration over entities in a command body. |
| `assert` | Verification or scene requirement, assertion in a function, or a direct assertion statement in a process operation. |
| `show` | Goal inside a theorem or lemma. |
| `invariant` | Entity, system, program, theorem, or imperative loop invariant, according to its enclosing declaration. |
| `assume` | Verification assumption block, external-system assumptions, scene execution constraints, or an assumption expression. |
| `fair` | Weak fairness assumption naming its target, at the verification site or in external assumptions: `fair X` is start fairness for an eligible root `X`; `fair* X` adds, as a separate constraint, fairness for the next enabled step of each live invocation of `X` (equal to `fair X` for an atomic `X`; verification sites only). |
| `strong` | Modifier in `strong fair X` / `strong fair* X`, requiring progress under repeated enabling rather than continuous enabling. |
| `admit` / `continue` | Ordinary names. The retired `fair admit X` is rejected in favor of `fair X`; the continuation-only `fair continue X` is rejected with no exact replacement (`fair* X` also adds start fairness). |
| `returns` | Contextual: `assert returns X;` in a verify block claims that every admitted invocation of `X` eventually reaches its own successful completion. An ordinary name elsewhere. |
| `stutter` | Permit unchanged-state steps in verification assumptions; `no stutter` opts out. |
| `store` | Declare a bounded entity store in verification assumptions or a scene's `given` block. |
| `activate` | Activate named initial instances in a store: `activate {a, b} in items`. Accepted in initial scope declarations. |
| `scene` | Named existential scenario with `given`, `when`, and `then` sections. |
| `given` | Scene initial scope, bindings, and constraints. |
| `when` | Operation/workflow availability guard; scene command occurrences and composition constraints. |
| `then` | Scene result assertions. The branch of an `if` expression uses braces. |
| `saw` | Observe a matching external call or a successful completion on a supported system receiver. Arguments can constrain the observation. Inspect the returned value through a call-result binding. |

State safety assertions in `verify` cover each state in scope. A bounded
atomic assertion such as `assert always total' >= total;` covers the
[actual transitions](capabilities.md#primed-assertions-over-transitions).
Fairness restricts the executions under consideration. A successful scene
establishes the existence of a witness.

## Expressions, updates, and contracts

| Keyword | Legal context and meaning |
|---|---|
| `let` | Immutable expression binding; also named system/entity bindings in initial scopes, command result bindings, and scene command occurrences. |
| `var` | Mutable local in an imperative function body. |
| `mut` | Mutable parameter modifier in a parameter declaration. |
| `return` | Final result of a system command, or a listed external outcome inside `may`. A function block can end in a value expression or an explicit outermost `return e;`. |
| `requires` | Caller precondition on a function or supported operation. A violation at a reached call is a contract fault. Use `when` for enabledness. [Operation coverage](capabilities.md) |
| `ensures` | Function postcondition or operation completion obligation. In an operation, compare fields at admission with [primed fields at completion](operators-by-context.md#reading-a-prime). |
| `decreases` | Termination measure in a function contract or imperative loop. |
| `while` | Imperative loop in a function body. |
| `if` | Conditional expression or imperative conditional. |
| `else` | Alternative branch of a conditional. |
| `match` | Pattern matching in expressions, command bodies, or process branches. |
| `choose` | Express nondeterminism in a modeled operation: select an active entity, supply a successor value, or return any permitted result or payload, including inside an external `may` response. In a bounded Boolean property, a let-bound choice can satisfy the assertion with one witness. [Examples and controls](operators-by-context.md#choosing-a-value-choosing-a-transition-and-binding-a-name) |
| `where` | Restrict a choice, comprehension, initial field value or scene entity lookup with a predicate. |
| `create` | Create an entity in a command body. Capacity constraints still apply. |
| `may` | Specify permitted replies to one external command. A value-returning command requires at least one `return`. Each reply can contain `choose`. Use an empty block for a command with no result. [Payment example](operators-by-context.md#nondeterministic-payment-responses) |
| `true`, `false` | Boolean literals. |
| `not`, `and`, `or` | Boolean negation, conjunction, and disjunction. |
| `implies` | Logical implication. Temporal sequence uses `->`. |
| `in` | Test membership, specify the source of a quantifier/aggregate/comprehension, or name the store of a binding, activation or creation. In `let x = e in body` it introduces the body. A choice binder accepts a `where` predicate. |
| `all` | Universal quantification. |
| `exists`, `some` | Existential quantification. |
| `no` | No satisfying member; also zero occurrence cardinality or `no stutter`, depending on context. |
| `one` | Exactly one satisfying member; unique entity lookup in a scene binding; exactly one command occurrence. |
| `lone` | At most one satisfying member or command occurrence. |
| `sum`, `product` | Arithmetic aggregation over a quantified domain. |
| `min`, `max` | Minimum/maximum aggregation over a quantified domain. |
| `count` | Counting aggregation over a quantified domain. |
| `sorry`, `todo` | Explicit stubs. Their presence does not establish a verified proof. |

## Temporal expressions

| Keyword | Meaning within a temporal formula |
|---|---|
| `always` | The operand holds at every future position. |
| `eventually` | The operand holds at some future position, including the current one. |
| `until` | The right operand eventually holds, and the left holds at all preceding positions. |
| `historically` | The operand holds at every past position, including the current one. |
| `once` | The operand holds at some past position, including the current one. |
| `previously` | The operand holds at the preceding position. |
| `since` | Past-time counterpart of `until`. |

Formula meaning and backend coverage are distinct: in particular, accepting
past-time syntax does not imply support in every liveness or theorem route.
Unsupported combinations must be reported as such rather than counted as proofs.

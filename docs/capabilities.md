# Tested capabilities and verification limits

Language acceptance, execution, and proof support are separate promises. This
matrix describes tested combinations, rather than implying that every accepted
type works with every backend. Links point to executable regression probes; their
assertions require the stated verdicts and run in the workspace test gate.

`PROVED` establishes the reported obligation under its assumptions. `CHECKED`
covers the reported trace bound. A scene witness establishes existence only.
`UNPROVABLE`/unknown and timeout are inconclusive; unsupported and internal errors
provide no evidence about the proposition. `ADMITTED` records trust, not a checked
proof. **Untested** below means no claim is made for that combination.

| Context | Tested support and evidence | Boundary |
| --- | --- | --- |
| Parsing and elaboration | [Exact integer literals](../crates/abide/tests/exact_integers.rs); [ordinary record values, nested fields and enum payloads](../crates/abide/tests/record_values.rs) | Malformed, missing, duplicate and wrongly typed record fields are rejected before lowering. Acceptance alone is not a verification result. |
| Imported pure definitions | [Defining-module helper scope, literal constants, selected aliases, transitive imports and contract/refinement controls on Z3/CVC5](../crates/abide/tests/module_function_scope.rs) | Imported function bodies and contracts retain their defining scope. Internal imported function names include the module; constants have distinct global identities so helper expansion cannot capture caller-local variables. [Computed constants](../crates/abide/tests/module_declaration_scope.rs) have separate definedness checks. The report uses function-contract rows with the qualified constant name. Success establishes a defined initializer. References use its definition. These checks are required even for a call with an unused result. A focused check can omit unrelated invalid definitions. A wildcard namespace alias (`use Commerce::* as C;`) gives qualified access through `C::X` without importing `X` bare. Focused verification accepts imported aliases and canonical names. |
| Imported declarations and nominal identity | [Predicates/properties, entity actions, system queries and aliases, records/enums/newtypes/generic aliases, FSMs, external outcomes and diagnostic controls](../crates/abide/tests/module_declaration_scope.rs) | Tested imported declarations retain their defining module and type identity. Two aliases of one type remain the same type; same-named types from different modules remain distinct. Project-wide loads retain same-named declarations from different modules. Structural QA accepts a short owner name only when it is unambiguous. Flat-system properties in these tests use bounded checking; unbounded verification without entity-backed state is still unsupported. This does not establish every cross-module combination. Module-qualified type annotations and imported verification targets are accepted. Standalone QA scripts use the declaring module name, since an import prefix is local to the importing Abide module. General function-contract proofs with entity-typed parameters remain unsupported; their type admission is tested separately. |
| Function result domains | [Impossible integer contracts, typed constants, match payloads, exact real embedding and nominal boundaries](../crates/abide/tests/function_result_sorts.rs) | Declared return domains are checked before proving contracts, with an independent encoded-result sort check. Mixed integer/real branch joins inside arithmetic still have unsupported encodings; mathematical reals are not silently replaced with floats. |
| Simulation and defaults | [Ordered and empty sequence defaults, helper calls, all shared VM cases](../crates/abide/tests/sequence_simulation.rs); [record construction/projection](../crates/abide/tests/record_values.rs); [exact integer arithmetic and trace output](../crates/abide/tests/exact_integer_runtime.rs) | A run is one execution, not exhaustive exploration. Record-valued state beyond the tested helper/default combinations is untested here. |
| Simulation of pure calls | [Direct, nested and zero-argument helpers](../crates/abide/tests/simulation_errors.rs) and [nested replay checks](../crates/abide-verify/src/verify/tests/witness_replay.rs) | `run` evaluates arguments in the caller and checks reached preconditions before executing the body. A false requirement stops simulation. A quantifier that needs more than the available samples or more than 32 nested precondition checks can leave the call unevaluable. |
| Scenes | [Sequence guards, updates, empty enum sequences and cardinality](../crates/abide/tests/sequence_state.rs); [exact signed integer arguments](../crates/abide/tests/exact_integers.rs); [22 VM run/reset/replay fixtures](../tools/check_vm.py) | Fixed entity capacity and the scene's ordering/initial predicates constrain each witness. The full VM runner uses CVC5 with a 15-second budget; arbitrary larger cases are not promised. |
| Bounded safety | [Sequence helpers in state transitions](../crates/abide/tests/sequence_state.rs); [record helpers in updates](../crates/abide/tests/record_values.rs) | These tests require `CHECKED`, not an unbounded proof. Record helpers are covered on Z3 and CVC5; arbitrary symbolic record-valued state combinations remain untested here. |
| [Bitvectors](bitvectors.md) | [Four-bit rollover, arithmetic, projections, masks, shifts, symbolic command inputs and replay](../crates/abide/tests/bitvectors.rs) on the tested paths with Z3 and CVC5. Simulation checks all four-bit pairs. | Literal widths 1–65535. Binary bitwise operations up to 256 bits. Literal shift and rotate counts from zero through the width. No implicit width changes. |
| [Checked construction and width changes](bitvectors.md#constructing-and-resizing-words) | [Function contracts, guarded command inputs, rejected overflow, simulation, scene and replay](../crates/abide/tests/bitvectors.rs) and [byte-order proofs](../examples/bitvectors/wire.ab) on the tested Z3 and CVC5 routes. | Literal destination widths. Word truncation strictly narrows and extensions strictly widen. Property fit checks can require a local guard. |
| Sequence slices and membership | [Half-open bounds, symbolic indexing, splitting, membership, state changes and scene checks](../crates/abide/tests/collection_type_diagnostics.rs) | A slice requires a proof of its bounds wherever it is evaluated. `in` compares one element. The same solver and concrete value limits apply as for the element type. Text, set and map slicing are outside this feature. |
| Immutable bracket updates | [General length/read/frame proofs, aliases, nesting, mutation controls, system checks/scenes and execution](../crates/abide/tests/uniform_updates.rs) | Maps, sequences and records on Z3/CVC5 in the tested paths. Sequence bounds must be proved from the local verification context; unknown or out-of-range indices are rejected, never assumed safe. This does not expand the opt-in finite backend's type fragment. |
| Sampled set comprehensions | [Scheduler planning](../examples/task-scheduler/checks/planning.ab) and [positive and negative controls](../crates/abide/tests/operation_contracts.rs) | `run` evaluates an explicit finite set source once and filters each member before projecting. Equal results count once. Set order is immaterial. An undefined reached expression stops the run. Type domains without a concrete source remain unsupported. |
| Set membership updates | [Insertion, deletion, unchanged-member and false-claim controls](../crates/abide/tests/collection_type_diagnostics.rs) | `set[element := bool]` on the tested Z3/CVC5 SMT paths. The key must have the element type and the value must be Boolean. Concrete simulation of Set updates remains unsupported and reports an error. |
| Experimental finite safety | [Explicit `--finite-bmc` acceptance and guard/frame mutations](../crates/abide/tests/finite_bmc.rs); [512 independent Boolean model comparisons](../crates/abide-verify/src/verify/finite_bmc/engine.rs); [corrupted witness rejection](../crates/sequent-core/tests/replay.rs) | Z3 only, opt-in Bool/fieldless-enum fragment with explicit fixed stores. Every prefix including zero; `CHECKED` never implies an unbounded proof. Counterexamples require source and core replay; deadlocks require core replay. Unsupported inputs, inconsistent initialization and solver failures cannot pass. See [exact restrictions](cli.md). |
| Temporal safety and liveness | [Sequence drain and unfair negative control](../crates/abide/tests/sequence_temporal.rs); [complete VM graphs and reset/fairness controls](../crates/abide/tests/vm_finite.rs) | Finite graph closure can establish `PROVED` for that model. It is not arbitrary-input temporal verification. Infinite/growing state spaces must not be reported as exhausted: see `explicit_sequence_with_unbounded_elements_never_claims_finite_closure` in [the explicit-state tests](../crates/abide-verify/src/verify/explicit.rs). |
| Store-qualified state predicates | [Global/store binder parity, unequal stores, nested predicates and replayed negative controls](../crates/abide/tests/imperative_system_helpers.rs); [inactive-slot and expression-context controls](../crates/abide-verify/src/verify/explicit.rs) | `all`, `exists`, `one` and `lone` use active members of the named store. Proof by complete graph closure retains the declared entity-capacity limits. |
| Induction and IC3 | [Specialized multi-slot and cross-entity IC3 with signed integers outside machine range](../crates/abide/tests/ic3_exact_integers.rs) | Removes time-depth bounds, not entity-capacity bounds. The VM's sequence temporal acceptance uses explicit graph closure, not a claim of general sequence/record IC3 support. General record and payload-enum IC3 combinations are untested by this matrix. |
| Function verification | [Exact run/refinement/termination and semantic mutants](../crates/abide/tests/vm_full_run.rs); [sequence extensional equality, nonnegative lengths and helper contracts](../crates/abide/tests/sequence_state.rs); [immutable records and enum payload fields](../crates/abide/tests/record_values.rs) | Z3 and CVC5 prove the tested arbitrary-input contracts and reject deliberately false contracts. Recursive calls require verified termination/contracts. This is a manually stated refinement proof, not automatic refinement inference. |
| External proof artifacts | `theorem_by_file_is_admitted_with_proof_artifact_evidence` in [the verifier tests](../crates/abide-verify/src/verify/tests.rs) | An external filename records an admission and provenance. Abide does not check a Lean, Rocq or Agda certificate through this route. No external artifact is used to satisfy the VM acceptance gate. |
| Failure reporting | [SAT/UNSAT versus encoding errors](../crates/abide/tests/scene_error_categories.rs); [native worker failure](../crates/abide/src/solver_worker.rs); [backend fault-injection controls](../crates/abide-verify/src/verify/tests/backend_failures.rs) | Unsupported, invalid input, internal failure, backend API failure (`backend_failure`), timeout and solver unknown stay separate from counterexamples and unsatisfiable scenes. Checked backend failures invalidate the solver session and stop proof-dependency reuse; failed datatype construction and model reads cannot supply substitute terms or witnesses. Completed backend results survive CLI worker crashes. See [CLI reports](cli.md). |

## Workflow and QA reporting boundaries

[Workflow regressions](../crates/abide/tests/proc_workflows.rs) check bounded
program-root ordering with both approved and declined outcomes on Z3 and CVC5,
including removed-edge and independently selected callee controls. Only selected
roots are autonomous; their callees remain callable. Selecting a system also
exposes its ordinary commands, even when it declares a proc. This is not a proof
of general process-algebra laws, termination or implicit fairness.

Direct entity updates retain entity-action framing and FSM constraints. Adjacent
assignments to the same receiver are simultaneous. Calls, receiver changes and
nested operations separate those groups and observe preceding updates. Mixed
bodies support nested selections, iteration, allocation, calls on other receivers,
cross-system calls, returned values and outcome matches. Each operation retains
its guards, frames and FSM edges; intermediate states do not add trace steps.
Iteration captures active members on entry and processes them in slot order.
The [mixed-operation regressions](../crates/abide/tests/proc_workflows.rs) check
exact reachable results, unchanged fields, mutation controls and witness replay
on Z3 and CVC5. For these mixed bodies, SMT fairness uses existence of a complete
legal operation, including intermediate guards and effects, as enabledness.
For enum-valued command returns, the declared result and payload field types
select the owner of a bare constructor such as `@Done`. An explicit owner
such as `@TicketStatus::Done` must agree with the declared type.
Binding a command result requires its explicit return expression; a final bare
call does not implicitly forward a result. Existing limits on repeated external
calls in one atomic step still apply. A nested `let` that calls a command and then matches its returned outcome
has an unsupported encoding path. Mixed update bodies can bind an integer
returned by a call and use it in later receiver updates. Binding a result
before the nested block and using it inside is covered by the
[imported command-result controls](../crates/abide/tests/module_declaration_scope.rs).
In symbolic scenes, `then` can call a bound system's query, as in
`assert scheduler.owns(j, w);`. Arguments must match its signature and
satisfy parameter refinements. The query reads the final state through
the receiver's store bindings. Multiple receivers of the same system with
private state require separate replica support.

For [symbolic scene selections](../crates/abide/tests/state_expression_soundness.rs),
`choose r: Repository where r in repos { r.publish(); }` selects an active
member of the store wired to `repos` at that step. This works on a direct
command and through a program proc node. An empty store supplies no candidate,
even if another store contains a repository. Use `where true` to allow any
active repository across stores.

In a symbolic scene, `when { git.commit(c, false); }` requests a **completed**
program proc. The trace includes admission and a separate transition for
each executed node. In `prepare.Ready -> write -> publish`, returning
`Ready` requires both later steps to run. A different return such as
`NothingToCommit` ends this chain after preparation. If preparation returns
`Ready` and the write is disabled, the call has no completed witness.
An ordering edge to the next occurrence starts after the last executed node.
This existential check gives no guarantee of eventual completion on all runs.

The [commit scenes](../crates/abide/tests/fixtures/git-proc-completion.ab)
use one occurrence per proc with literal or given-handle arguments. Supported
workflows have a single node or a chain with plain or outcome-qualified
dependencies and atomic components. Repeated invocations, branching graphs,
nonsequential scene operators around proc calls and proc calls on the
interleavable interpreter route are unsupported. The entry state alone
cannot satisfy the request. A partial map read in a scene assertion reports
the lookup and observed state when the solver finds that its key can be absent.
In a verify block, an explicit pool bound on one proc leaves other procs of the
selected program schedulable. To model a single command in isolation, give the
other proc pools an upper bound of zero.

Atomic command bodies can call entity actions in either arm of a statement
`if`. Calls see earlier effects in the selected arm. A nested selection can
read one entity while writing another, including when both have the same type.
The [Git regression scenes](../crates/abide/tests/state_expression_soundness.rs)
check the executed arm, an unreachable sibling fault and unchanged reader state.

A workflow node that branches on a command result checks the command's
`requires` when an active invocation with matching arguments can reach the
node. A zero-capacity invocation pool leaves that call unreachable.

Parameterized proc and reused-proc pool-bound controls cover the tested cases,
not every combination of types and workflow features.

The tested bounded workflow witnesses replay independently, including approved
and declined outcomes. Replay checks initial state, selected roots, commands,
completion/outcome flags and unchanged fields. A proc can retain a selected
entity as an argument across nodes. Replay checks both the invocation's
argument and its stored receiver against the modeled slot. Corrupted outcomes and reordered
steps are rejected. This extends supplied-trace replay, not automatic explicit
state-space exploration. Other replay restrictions still apply; inspect
`replay.checked` and `replay.error` for each result.

For a supplied workflow counterexample, replay evaluates the recorded commands and
their callees against the original initial constraints, store capacities, active
slot fields and safety assertion. It can resolve closed data initializers such
as a function that constructs a repository. It checks string arguments and
payload constructors, preserves literal strings and assigns distinct concrete
strings to fresh solver atoms. An empty map or set is materialized when the
producing model confirms equality with the empty collection. Replay can
also decode finite `Map<int, int>` values after the model confirms equality
with the reconstructed map. Unsupported array shapes can remain opaque. The replay result reports whether the trace executed
and, separately, whether that execution violated the assertion.
[Repository workflow regression](../crates/abide-verify/tests/fixtures/adversarial/git_workflow_replay.ab)

[QA reporting regressions](../crates/abide/tests/qa_reporting.rs) require valid
JSON for quoted contracts and distinguish declared entity/system invariants from
action enabledness guards. `ask invariants` lists declarations; it does not prove them.
An owner with no invariants yields an empty list; an unknown owner yields an error.

For simple atomic store models the exhaustive and bounded relational checkers can
ignore an ordinary uninitialized `identity` field when the transitions, guards
and claim are independent of it. Its values may alias. Reading or writing that
field requires a route that supports reference values. A fair progress proof
covers every fair execution in the reported store capacity. A bounded relational
check covers only the reported depth and store scope.

## Numeric and collection boundaries

In a `let` expression, the ungrouped `in` separates the bindings from the
body. Group membership in a binding value, for example
`let present = (2 in Seq(1, 2)) in present`. The same rule applies to a
choice predicate, as in `let n = choose i: int where (i in Set(1, 2)) in n`.

Arithmetic and ordering operators take `int`, `real`, `float` or compatible
[fixed-width word](bitvectors.md) operands. On words, arithmetic wraps at
each operation and comparisons use unsigned values.
`+`, `-`, `*` and the comparison operators also apply to two sets or relations.
A `string` supports only `==` and `!=`: concatenation, ordering, length and
indexing have no specified meaning, so `"a" + "b"`, `"a" < "b"`, `#s` and
`s[i]` are rejected with a diagnostic before any verification or execution
route runs. The same rule rejects ordering or arithmetic on enum constructors,
identities, booleans and nominal wrappers of non-numeric types.
[String operator controls](../crates/abide/tests/string_operators.rs) require
the rejection on Z3 and CVC5 in functions, lemmas, system expressions, scenes
and execution commands, and preserve string equality, distinct literals and
collection operations over string elements. Model text whose content matters
as a `Seq<int>` of code units.

Bounded system checks give symbolic command arguments their declared sorts.
A `Pixel` containing byte fields ranges over valid pixels, and a
`Seq<Byte>` ranges over sequences of valid bytes. An entity field without
an initializer starts in its declared domain. A reachable write outside
that domain violates the field invariant even when the user asserts only
`true`. Finite maps over integers can have arbitrarily large finite support.
Their domain constraints can require quantified solver reasoning.
Recursive enum command inputs are never enumerated from their shallow
constructor signatures. The symbolic route supports direct recursion with
Boolean fields, fieldless enum tags and integer fields with simple range
refinements. It checks each active constructor, including descendants beyond
the pattern the command reads. A valid input must belong to a set of values
whose members satisfy the field restrictions and whose children also belong
to that set. This does not limit the depth of inputs. More complex shapes or
refinements can remain unsupported, and quantified checks can be inconclusive.

Replay can check a supplied finite tree of a directly recursive enum with
Boolean, integer, range-refined integer or fieldless enum payloads. It checks
constructor names, exact fields and descendant domains before executing the
command. This does not let the explicit explorer enumerate an unbounded input
domain. Check the replay status separately for unsupported shapes or expressions.

A refinement restricts every value of its type wherever the type occurs:
directly, as a tuple component, a record field, an enum payload, or the element, key or
value type of a sequence, set or map. In function verification the full
declared domain of each parameter is a precondition (assumed in the body,
proved at every call site), the declared result domain is an obligation of
the definition whether or not it states an `ensures`, a store into a typed
local or parameter is proved in range at its declaration and at each
reassignment, and a record or enum constructor must prove each field value in
its declared domain under the conditions reaching the construction. A caller
relies on a result domain only through the callee's checked postcondition.
When the verifier cannot prove a local or parameter store, the diagnostic
points to the declaration or assignment and names the variable and type,
such as `size` and `U16`. Anonymous refinements use an abbreviated label
such as `int { … }`. A failed store obligation remains unproved unless a
concrete violation is established. Explicit `assert` statements retain
their own diagnostic.
[Refinement domain controls](../crates/abide/tests/refinement_domains.rs)
cover boundary values, empty collections, guarded construction and too-tight
claims on Z3 and CVC5. For a recursive list of bytes, every head is in
range, including a head reached through several tails. The compiler emits
a structurally decreasing membership check. A recursive traversal can use
the declared range in its own proof. A quantifier over the list ranges over
values satisfying the refinement throughout their subtrees. Diagnostic work
limits can leave a candidate input unconfirmed. Mutual recursion across
different refined enum types can reach an unsupported termination obligation.
A map keyed by a fieldless enum can contain an entry only at a declared
constructor. Two such maps with no entries compare equal. Two maps that
assign 7 and 8 to the same key compare unequal, even though their key sets
match. Function diagnostics can display both maps, and bounded checks can
replay a difference in an entity's enum-keyed map fields.
For quantified integer-keyed maps, finite support means that every present
key lies between two integer bounds. These bounds belong to the quantified
map and impose no global limit on keys or map size. Quantified map
obligations can yield an inconclusive solver result.

System routes still have separate limits. A transition that leaves an entity
field's declared domain has no corresponding obligation yet. A command or
action parameter with a quantified domain can report an unsupported encoding.

`int` uses exact mathematical integers in the tested parser, simulator, function
VCs, scene encoders and specialized IC3 paths. [Integer regressions](../crates/abide/tests/exact_integers.rs)
require exact counterexample values as well as proofs; [runtime regressions](../crates/abide/tests/exact_integer_runtime.rs)
cross the machine-integer boundary without wrapping. Collection indices, state
counts, entity capacities and host memory remain finite implementation resources.
These limits do not authorize silently narrowing arithmetic or dropping states.

`real` denotes mathematical reals in every language context, distinct from
binary64 `float`. Literals are exact rationals within that domain. The SMT
encoding admits algebraic values: Z3 can return an
exact root expression for a counterexample satisfying `x * x == 2.0`.
Such a solver value need not be executable by the rational concrete evaluator.
[Real-number regressions](../crates/abide/tests/real_literals.rs)
check exact decimal distinctions, false-contract controls, exported literals and
solver witnesses on Z3/CVC5. Concrete real arithmetic uses checked 128-bit rational
components and can report execution resource exhaustion; those components do
not bound the mathematical domain. Explicit replay validates supplied rational values for scalar real system/entity
initial state and command arguments without enumerating the real domain. It
supports exact rational arithmetic and comparisons, equivalent rational solver
spellings, and declared external return alternatives with exact call arguments.
It checks original defaults and initial predicates, guards, updates, unchanged
fields, external call counts and the violated property; evaluation failures
cannot produce a successful replay report. Algebraic execution remains
unsupported, as do real values nested inside collections and general
unspecified real-valued allocation. The regressions exercise initial assumptions
on system fields, field `where` predicates and quantified entity predicates. This does not
enable exhaustive exploration of real-valued state or authorize rounding or
rational-only search over the real domain. Reports disclose the domain and partial execution capabilities separately
from per-result replay status; a symbolic counterexample is not a replay claim.
[Exact rounded remainder controls](../crates/abide/tests/float_remainder.rs)
compare concrete execution, expression/imperative function contracts, and bounded
system checks against independently calculated exact rational results rounded
once to binary64. They cover quotient overflow, subnormals, ties to even, the
rounded endpoint, and signed zero, with false-contract and counterexample
controls. Special-value contracts retain NaN behavior and zero-divisor rejection.
These concrete cases do not constitute a machine-checked proof for all binary64
inputs.

[Float regressions](../crates/abide/tests/float_semantics.rs) cover concrete
scalar state, supplied arguments, external outcomes, and independent replay of
binary64 counterexamples. The explicit engine can follow deterministic scalar
defaults and concrete updates. It does not enumerate arbitrary binary64 inputs.
The Z3 route supports scalar float sums and products on finite domains and
unfiltered extrema over nonempty finite enums and Booleans. Symbolic extrema
over entity pools or filtered domains are refused because they may be empty.
CHC and forced CVC5 float checking remain unsupported. These checks establish
no general support for float collections or simulation of aggregates.
See the [numeric rules](syntax-at-a-glance.md) for details.

The sequence tests cover empty values, enum element sorts, ordered contents,
length, concatenation and tail behavior used by the VM. The VM uses nullary
instruction enums with a parallel exact operand sequence. Payload enums are
separately covered in record/function contracts; that does not certify every
payload-enum temporal/backend combination.

Finite map indexing is partial. A function can require membership, read
after inserting the key, or handle absence in a conditional. A bounded
safety check or a scene can establish membership from the reached state.
A verification route that cannot establish presence must report that limit.
The Git regressions cover both a stored zero and an absent key, including
an assertion comparing an absent lookup with itself. Temporal checks can
establish a literal lookup before reducing a helper. A lookup in a future
response that needs a state-specific membership proof may remain unprovable.
[Map and state-expression checks](../crates/abide/tests/state_expression_soundness.rs)

CVC5 supports the tested symbolic `Set::union`, `Map::domain`, `Map::range` and
right-biased `Map::merge` contracts. [Collection regressions](../crates/abide/tests/cvc5_binders.rs)
require both true contracts to prove and deliberately false contracts to fail on
Z3 and CVC5. [Isolated and dual-solver runs](../crates/abide/tests/solver_isolation.rs)
also complete for symbolic union. The finite comprehension examples are checked
on both backends. These results do not promise every quantified collection
combination: unknown remains inconclusive, and unsupported whole symbolic-array
model extraction does not invent a concrete value. An internal error is never a
false contract or an impossible scene.

[Short collection checks](../crates/abide/tests/collection_state.rs) cover the
register machine at depth three and the lossy channel at depth four on both
solvers. For a single active slot and simple command dispatch, the checker
can split a quantified safety check by action order, keeping integer inputs
symbolic. It checks every prefix, including the initial state. This shortcut
can establish bounded safety only. Counterexamples come from the original
transition relation. The CPU and channel counterexamples replay with ordered
sequences, integer maps and supplied identity references. Entity-owned
identities still come from the allocated slots.

For `all i: int | i >= 0 and i < #xs implies …`, replay can enumerate the
indices of a concrete sequence. For the channel count equality it checks
all map keys and sequence values plus one integer outside their union.
This works because the quantified integer appears only in membership,
lookup and equality against fixed sequence positions. The latter check
does not generalize to arbitrary arithmetic on that integer. These replay
paths decline collections with more than 256 indices or distinct support
values instead of sampling them.

For a direct sequence replacement in an entity action, such as
`xs' = xs[i := 1];`, the verifier checks `0 <= i and i < #xs` whenever
the write can execute. An initial sequence literal suggests a length.
The checker can reuse that length after proving it initially and across
transitions, so a fixed-size buffer need not repeat its size in each
`when`. If induction fails, checking reached prefixes can justify a bounded
result only. An out-of-range index is a failed obligation and cannot
disable the action. Nested update expressions may still need a local bound.

[System induction tests](../crates/abide/tests/system_induction.rs) exercise
Z3 and CVC5 with symbolic integer command parameters. A system with fields
can be a proof target without an entity store. Defaults constrain the base
case. The step must preserve the claim from an arbitrary state satisfying
the induction hypotheses. A failed step alone does not establish reachability.
See the [ledger example](../examples/ledger.ab) for a bounded edge check
and an independent induction proof over the same command.
Propositions over multiple systems check each selected system, including
when a proof attempt falls back to bounded verification.

The [scheduler credit theorem](../examples/task-scheduler/ambitions/unbounded.ab)
uses a single shared job and one worker. Its proof covers unbounded time
at the reported finite scope. Explicit theorem stores support one store per
entity type, with the declared lower bound active initially. Use `verify`
for named activations, additional initial predicates or distinct stores of
the same type. A proposition without explicit wiring has its own inferred
scope, which may differ from a theorem in the same file.

The [register-machine theorem](../crates/abide/tests/fixtures/collection-state/induction.ab)
uses induction over any number of steps with two CPU slots. For simple
integer-indexed reads, Z3 can expand an explicitly guarded interval of up
to eight integers. A short sequence literal also suggests a size at which
a replacement can be checked by comparing length and each position.
The encoding tests the actual length and index first and uses ordinary
sequence equality outside that case. Neither optimization restricts
the lengths a sequence can reach or the keys a map can contain.
[Induction controls](../crates/abide-verify/src/verify/tests/proof_scopes.rs)
include invalid writes at both register endpoints and memory address 1,000,000.

When a `verify` block supplies explicit initial predicates, the standard SMT
route checks that at least one initial state satisfies them together with
declared defaults and store bounds. This check includes depth zero. For
example, a field initialized to 3 and assumed to equal 2 leaves no initial
state. Abide reports an input error before checking assertions. A deadlock
requires a feasible state with no enabled successor. Division and remainder
in initial predicates must be defined wherever evaluated. Guard a potentially
zero divisor within the expression, as in `n != 0 implies 10 / n > 0`.
Feasibility alone says nothing about whether a later event or the antecedent
of an implication can occur.

With `no stutter`, bounded safety includes terminal and initial prefixes, as
enforced by [the terminal-prefix regressions](../crates/abide/tests/terminal_prefix.rs).
Deadlock evidence reports trace depth, checked by [the depth regression](../crates/abide/tests/deadlock_depth.rs).
On Z3 and CVC5 the two-account transfer can debit and credit distinct accounts
or the same account in one atomic step. From balances 10 and 10, debiting 3
and crediting 5 reaches total 22 in either case. The counterexample replays
the receiver arguments and sums the balances of the active accounts. CVC5
also detects a reachable terminal state beside a live branch for the tested
Boolean and integer transitions. Symbolic deadlock checks outside the supported
term fragment may return `UNPROVABLE`. The finite VM acceptance uses complete
explicit-state graphs. [Transfer and deadlock controls](../crates/abide/tests/state_expression_soundness.rs)

### Primed assertions over transitions

In bounded atomic system verification, `assert always n' >= n;` compares the
successor value with the current value on each actual transition. A stutter
counts, so `n' > n` fails if stuttering is permitted. A trace of depth three
has three edges and four states. There is no extra edge after the last state.
At depth zero a transition assertion holds vacuously.

The whole assertion containing a prime is checked on edges. Keep state
requirements separate so they also cover the final state.

```abide
assert always n' >= n;
assert always n <= 10;
```

For `assert always all c: C | c.n' >= c.n;` the quantifier selects the
current slots and compares each with the same slot in the successor.
Partial reads still need defined keys. Replay compares adjacent states only
after matching the operation and its actual successor. Use bounded atomic
safety checks for these assertions. Nested temporal operators, multiple
successor levels, process boundaries and single-state sampling are unsupported.
The result has the reported depth and store bounds.

## Atomic actions and imperative functions

When a file fails the operation capability check, each selected verification
target reports `UNPROVABLE` with the blocking reason. For instance,
`twice'()` cannot name a query's completion value. The capability check
precedes verification, so this diagnostic establishes no result about the
assertions themselves.

Entity actions written with `= { ... }` describe one atomic next-state relation.
Plain `{ ... }` operation bodies are interleavable processes. Bounded `verify`
safety checks and single-call scenes run them with their exact process
semantics (see [system verification with interleavable operations](#system-verification-with-interleavable-operations));
other routes reject them. `when` is an enabledness guard;
operation `requires` is a caller obligation. Function `requires`/`ensures`
remain supported.

Operation caller contracts are checked on `verify` and `theorem` before any
proof route runs, at every reached call: declared argument domains, then
`requires`, then `when`. A nested call (including one through an atomic
wrapper) must establish the callee's declared parameter domain and its
`requires`; root invocations are strict, so the environment may pass any value
in a parameter's declared domain and a root `requires` that some such value
violates is reported. A failed requirement is reported even when the guard is
false; a valid request with a false guard is merely disabled, and a declared
`Declined` outcome completes normally. A violation is reported as unprovable
naming the callee (`precondition of 'Wallet::pay' ...` or `argument domain of
Account::credit ...`). Unbounded results need an unbounded proof of every
obligation (local guards or proved invariants); otherwise at most `CHECKED`.
There is no syntax yet for assuming contract-respecting environment inputs.
Contracts on interface/extern signatures are rejected, and `abide run` reports
operation caller contracts as unsupported. A scene that can reach an operation
stating `requires` or `ensures` (one of its events, or anything they call,
transitively) runs on the process interpreter for atomic definitions too,
where an atomic body is one transition. It reports a false `when` as never
admitted (no witness), and an invalid call or a broken postcondition as a
`contract_violation` that names the operation. Such scenes have that route's
limits on initial stores, event arguments and ordering described under
[system verification with interleavable operations](#system-verification-with-interleavable-operations). Otherwise an entirely atomic scene can use the symbolic route when it has
no repeated flat-state receivers. A disabled call there is also a scene
failure, though its reason does not name the guard. The
[caller-obligation regressions](../crates/abide/tests/operation_contracts.rs)
cover valid wrappers, insufficient funds, negative amounts with false guards,
strict roots, declined outcomes and a filter mutant on Z3 and CVC5.
Unbounded proofs of system-field properties with integer parameters are a
separate induction limitation; entity-field obligations prove unbounded on Z3.

Calls into another operation are part of the calling root's transition on the
symbolic routes, including callee writes to system fields and writes inside
match arms or selection bodies; untouched fields keep their frame.

Operation `ensures` on entity actions, commands and system actions is a
two-state contract to check, never a transition constraint: a bare field reads
the invocation's admission state, a primed field (`field'`) its actual
completion state, and `result` its returned value. Nested calls are admitted at
their own call state, including inside atomic bodies. `verify` and `theorem`
discharge every reached completion before any proof route runs, on the same
bounded/unbounded scopes as caller obligations (a violation is reported as
unprovable naming the operation; a transition is never discarded); explicit
exploration and exact execution use the same meaning. In exact execution an
atomic postcondition failure is a fault that publishes nothing; a process
checks its clause at its completion boundary against its admission snapshot,
after any interference since its last write, and a failure keeps the earlier
committed steps. Only `field'` of the operation's own owner may be primed;
other primed forms are diagnosed. SyGuS invariant synthesis and scenes report
operation postconditions as unsupported rather than ignoring or assuming them.
[Operation contract regressions](../crates/abide/tests/operation_contracts.rs)
and [process regressions](../crates/abide/tests/process_execution.rs) cover
admission versus completion clauses, mixed clauses, nested admission, body
mutants, the admission/first-step and last-write/completion distinctions, and
a false postcondition that must not filter reachable transitions.
When an atomic command calls actions repeatedly on a selected entity,
bounded verification checks each action against its own admission and
completion values. Only the final state is visible at the command boundary.

`abide run` checks the same two-state `ensures` expressions for supported
atomic commands and entity actions. Each delegated call has its own
admission and completion snapshots. Return expressions observe completed
writes. A false postcondition during execution or candidate selection
stops simulation, rolls back the enclosing step and names the operation.
An unevaluable clause is reported separately. For example, exhausting
a sample of integers cannot establish a universal claim. Simulation does
not prove postconditions for other inputs or schedules.

Deterministic field-only atomic bodies support `var`, local assignments,
statement `if` and terminating `while` computations. A command can capture
an immutable local such as `let candidate = v;` before a conditional update.
Contiguous primed updates
read one shared snapshot. A local/control statement ends that update group;
subsequent computation reads the resulting private state. Only the final state
is published as one system transition. For example:

```abide
action swap_then_adjust() = {
  x' = y;
  y' = x;       // simultaneous swap
  var saved = y;
  x' = saved + 1;
}
```

The compiler retains the executable computation, including RHS snapshot locals,
in checked internal functions. These have mandatory body-safety and loop checks,
without a fabricated postcondition. Their successful check is not a new user
postcondition theorem. System checks still verify the actual resulting relation.
Failed or skipped body checking cannot enable exact-body proof reuse.
The `--no-fn-verify` flag skips standalone function proofs. It still checks
these internal functions, including the safety of unused initializers.

In an operation local such as `let answer: Answer = @Got(3);`, positional
payloads follow declaration order. For `enum Answer = Got { value: int };`
this gives the same value as `@Got { value: 3 }`. If a function called `Got`
is also in scope, use `@Answer::Got(3)` for the constructor. The checker
rejects an ambiguous positional call before execution.

System atomic bodies also retain operational locals across receiver selection,
creation, iteration, constructor matches and stateful calls. Immutable `let`
and mutable `var` bindings have lexical scope; captures and final returns read
the appropriate private state. Contiguous primed writes to one receiver form a
simultaneous group, separated by local computations or calls. These groups are
explicit in serialized operational IR. System FSM edges are checked at each
private group, so a legal `A → B → C` computation does not require a direct
`A → C` edge. Local type annotations check every value-returning branch, and
refinement predicates are reached obligations at initialization and mutation;
a later disabled guard cannot hide a violation.

In a verification block with `let k = Bank {};`, `k.a` reads the stored field
of that receiver. For example, `assert always k.a + k.b == 100;` observes each
intermediate process state and the boundary of each atomic operation. A process
invariant uses the fields of its own receiver even if another system has fields
with the same names.

For atomic systems an initial constraint such as `assume n.x == 1.0 / 3.0;`
inside the assumption block applies at step zero. Later operations may change
`x`. A bare field must be unambiguous. Process verification still rejects
initial constraints it cannot execute.

Scenes can contain system state without entity stores. Final assertions resolve
explicit scene aliases such as `s.total`; bare system field names are accepted
only when unambiguous among the in-scope systems. Scene frames preserve untouched
system fields on ordinary, optional and idle steps. Same-step groups support
disjoint stateful systems; overlapping stateful-system footprints are explicitly
unsupported.

[Operational acceptance controls](../crates/abide/tests/atomic_computation.rs)
check exact outcomes, frames, constructor alternatives, negative mutations and
counterexample replay on both solvers. Value expressions cannot hide mutations
or unchecked loop/proof statements; use a checked pure helper for those
imperative computations.

The field-only entity computation route still excludes FSM-bearing bodies,
reference parameters, field-shadowing locals/parameters, nondeterministic
value choices and repeated writes in one computed group. The staged system
route does not add arbitrary imperative loops or nested effect forms: supported
pure computation can be supplied by the same checked helper used in proofs.
The field-only computation route rejects bare Boolean expression statements.

For a top-level atomic command, `abide run` supports immutable `let` bindings
interleaved with groups of flat system field updates. For example,
`let fit: int = 8; serial' = fit;` writes 8 even if a derived field is also
named `fit`. Each group reads one snapshot. The next binding and the final
return see earlier writes. A failing local refinement or expression stops
the simulation without publishing partial updates.

Simulation of these explicit groups excludes mutable locals, nested effects,
field projections as write targets and system FSMs.
Use verification and replay for the wider operational fragment. Simulation
samples executions and does not establish contract correctness.

The library now has an explicit supplied-schedule process execution route:
`driver::lower_files_for_execution`, `execute_process_schedule_with_config`, and
`replay_process_schedule`. This is exact execution evidence, **not** model
checking, a contract proof, or a claim that all invocations terminate. No route
silently treats a process body as atomic.

A process body `{ ... }` generates private locals and call continuations from
its own source. Admission, each local/shared statement, assertion, statement
`if`/`while` test, system outcome match and completion are separate boundaries. Calls to `= { ... }` bodies
remain indivisible. Operational outcome matches preserve every enabled arm as
an explicit selectable alternative. Nested process calls suspend the parent and bind their
result on child completion. Entity selection retains receiver identity. Root
invocations may interleave on the same receiver without an implicit lock.
Arguments are read when a call is admitted; an earlier explicit `let` captures
instead. Parameter domains precede caller `requires`, which precede header
`when`; a false requirement is a fault even if the guard is false. Nested
atomic calls inside atomic bodies, including calls through atomic wrappers at
any depth, follow the same order. A nested call's result is checked against
its declared result type and domain before it is bound, even when the caller
discards it; an invalid result is an atomic fault that publishes nothing, and
a process reaching it keeps only its earlier committed steps. Header guards are
not rechecked on subsequent body steps.

Process contracts under interference are checked by the library-level
`check_process_contracts` explorer, and by `verify` blocks as described below.
QA graphs show each boundary as its own edge but are structural summaries, not exact interleavings.
Given candidate root invocations, it explores every interleaving of their
admissions and boundaries and checks every contract the executor checks at its
own boundary: argument domains, `requires`, result domains, two-state
`ensures` (admission to actual completion), assertions, loop invariants and
loop measures. Every feasible alternative of a decision (atomic outcomes,
match arms, selections) is explored up to `max_alternatives`, which must be at
least 1. Its outcomes are distinct: `Exhausted` (the reachable configuration
graph closed with every feasible alternative explored: the checked contracts
hold for every schedule of those roots with at most the configured number of
live process roots, within entity capacity and call depth; `scope_limits`
names the live-root or call-depth scope that blocked an eligible decision, and
the claim then holds for that scope only), `Checked` (no fault up to the
stated boundary depth), `Incomplete` (a feasible alternative beyond
`max_alternatives` was not explored, so no claim is made; the result names a
schedule reaching it) and `Violation` (a legal in-scope schedule that replays
through the executor to the same typed fault and committed prefix).
A fault belongs to the alternative that raised it: when one match arm of an
atomic body calls an operation whose `requires` fails, only that arm's
alternative is a fault; its siblings still complete, a nonexistent
alternative is absent, and a violation selects the failing arm, whether the
atomic body is a root or is called from a process step. An entity action
called from an atomic body is checked on the receiver each alternative
selects. The receiver and every reference and value argument are resolved in
the caller's scope, then bound to the action's formals. Passing the same slot
to two reference formals makes them compare equal inside the action, even if
a caller local shares a formal's name. The checks then run in order: declared parameter domains
first, then `requires` in order, then `when`. A failed domain or `requires` is
a fault of that receiver's alternative and rolls back the whole atomic
command, including entities it created earlier; it is never treated as a
disabled call. A satisfied contract with a false `when` leaves the call
disabled. A failure before an
atomic body branches (its arguments or its admission, such as a failed
`requires`) is that invocation's single alternative: it is reported at index 0
and every higher index is absent, while a satisfied contract with a false
`when` is disabled. When a branch cannot be evaluated (for example a
`requires` the explicit evaluator cannot establish), the number of
alternatives it contributes is unknown: its own index and every later index
are unsupported, never absent and never a later sibling's fault, while earlier
independently known alternatives remain selectable. The explorer then reports
an unsupported result rather than exhaustion, a violation or an incomplete
search.
Scheduling eligibility precedes every contract: a start that the live-root or
call-depth scope cannot admit evaluates no `requires`, and a nested system or
entity process call beyond the call-depth scope evaluates neither its
arguments nor its contracts, both in the explorer and in supplied-schedule
execution, while atomic operations still interleave with an occupied process
slot. Every failure carries a typed category (a
contract fault and its kind, a disabled guard, an absent alternative, a scope
limit, an input error or an unsupported construct) decided where it is
detected; diagnostics and operation names never change a verdict. An unknown
or malformed root, or a zero alternative budget, is an input error before any
exploration. Capacity validation is also an input check: every entity
reference in a root argument, whether passed directly or inside a tuple,
sequence, record or enum payload, must name a slot within the modeled entity
capacity. Activity is checked separately, at admission, and only for
references passed directly as arguments: a direct reference to a modeled but
inactive slot is a fault at admission. Admission does not yet check the
activity of references nested inside composite arguments. Pure helpers in command `ensures` are expanded as in `requires`;
a helper whose own precondition fails, like any unsupported evaluation, is
neither a proof nor a refutation.
An interleavable body is never collapsed into one
atomic edge: an atomic withdrawal's `balance' == balance - 10` is exhausted,
while the same process withdrawal is refuted by a deposit between its last
write and its completion (completion 95), and the stable
`balance' >= balance - 10` is exhausted under the same deposits. A successful
supplied schedule is never a universal proof.

Each operation has a conservative inferred write footprint (its own and
transitive writes, applied entity actions at entity-type granularity, which
covers every receiver and alias, and allocations), available from
`operation_footprints`. The executor checks on every boundary that the
executing invocation's changes stay inside its footprint. Writes by other
invocations while it is suspended are never attributed to it, so a footprint
is not a lock and does not make an environment-writable field stable. A
footprint does not show that the author intended a smaller one; user-written
`modifies` is not available.

Process loop invariants are checked at every loop-head visit against the
current shared state, so interference that breaks one is a fault. A process
loop `decreases` measure must be a non-negative integer (tuple) at each head
visit that enters an iteration and lexicographically smaller than at the
previous visit of the same loop instance; `decreases *` is unsupported. This
establishes local progress of that loop only: it supplies no scheduling
fairness and does not show that the invocation, or a suspended caller,
completes. Exhaustion of a loop without a measure claims the checked contracts,
not termination. An early `return` inside a process loop is rejected; a return
after the loop completes with its value.

[Process execution acceptance](../crates/abide/tests/process_execution.rs)
compares split-read/write lost updates with atomic increments, exercises
scheduler retry/finish and nested receivers, and checks fault prefixes and
mutated replay evidence. Traces distinguish admission from completion and
retain parent, receiver, arguments, entry state and results. A failed process
statement preserves earlier committed effects; an atomic failure publishes no
successor. A disabled requested admission is reported separately in the error
message and makes no transition; supplied idle decisions permit waiting without
implying fairness.

This initial route uses one system instance per declaration, one entity pool
per entity type and a configured slot capacity. Multiple same-type store
parameters/instance wiring, external systems, system FSMs, derived fields,
workflow `proc` composition, universal entity iteration, entity-body statement
matches, field-shadowing entity parameters, early returns and
recursive operation calls are unsupported. Initial system values must be
unique and concrete. Mathematical integers and exact rational real values are
supported; float, set, map and function arguments are not admitted. Loop
invariants are checked at reached tests; loop decreases and entity completion
contracts await contract integration. Completion evidence is not a reusable
proof of interference stability. Boundary, live-root and call-depth cutoffs are
resource failures, distinct from modeled entity capacity, disabledness and
proof results. None supplies a default fairness or termination guarantee.

Ordinary function bodies support sequential variables, conditionals and loops;
[the exact VM run proof](../crates/abide/tests/fixtures/vm/full_run.ab) connects
such an imperative loop to a recursive pure execution model.

System checks and scenes can also use imperative scalar helpers with a proved
exact return expression, such as `ensures result == n + 1`. Local mutation and
loops remain internal to the call: they do not introduce additional system
steps. Every loop needs a proved, non-wildcard `decreases` measure. The
[helper integration regressions](../crates/abide/tests/imperative_system_helpers.rs)
check equivalent expression, local-variable and loop bodies on Z3 and CVC5,
including false contracts, false properties and exact one-step scene witnesses.

The scalar summary route supports closed `int`, `real` and `bool` arithmetic and
conditionals, without parameter mutation, nested calls, collections, division,
floating point or admissions. It requires a complete result equality, not just
a bound on the result. An additional proof establishes that equality and loop
termination for every typed input before replacing the body during encoding.
Skipped, failed or inconclusive proofs never enable the replacement. Original
function contracts are retained; this bridge still requires the equality for
every typed input, not only inputs satisfying `requires`. Unsupported bodies
continue to report unsupported verification rather than approximate witnesses.

A second route specializes the actual checked imperative body at a call site.
It preserves local mutation, lexical scope and conditional computation, and
executes loops only when every iteration and the final exit test can be determined
exactly. For example, a scan over a sequence literal can retain symbolic element
values while its length determines the loop count. A partial postcondition does
not become an approximate transition: the original body supplies the result.
Discarded computations remain evaluated, including their definedness and call
obligations. Compiler resource limits or an undetermined loop test leave the
body unsupported; they never truncate execution and publish a partial result.
This route requires successful function verification and currently excludes
assertions, admissions and parameter mutation. It does not add system steps.

An atomic guard can also call a [recursive ancestry test](../crates/abide/tests/fixtures/recursive_guard.ab)
with a fixed integer argument such as `reaches(parent, tip, target, 3)`.
The function checks equality before testing for zero remaining links, so a
target exactly three parents away is reachable. An absent parent ends the
search. Those choices come from the function body. The verifier expands
the actual conditional branches, preserving argument and precondition checks.
This route requires a single integer ranking parameter, a literal or closed
subtraction in the range 0 through 63, and at most one remaining self-call
with a strictly smaller nonnegative rank per expansion. The base case must
be recognizable without evaluating symbolic data. An unresolved call or
exhausted expansion budget is unsupported and cannot prove a property.

The [atomic computation controls](../crates/abide/tests/atomic_computation.rs)
exercise collection loops and false-result/false-contract controls on both
solvers. The original general scheduler selector, with record/set inputs and
quantified priority/FIFO contracts, proves and composes on Z3 and CVC5.
Changing the expected winner of a tie from index 0 to index 1 yields a
one-step counterexample that replays through the original selection loop.
Both solvers also prove the length and element-by-element ordering of
[recursive removal](../crates/abide/tests/fixtures/record_removal.ab)
for arbitrary input lengths and valid indices. Other quantified contracts
can still time out. The same original scan is also tested directly inside an
atomic entity action. Independent replay executes actual bodies and checks call
domains, loop invariants and decreases; it never treats a postcondition as an
execution. Replay may still report unsupported when exact computation cannot
finish within its resource limits. No interleavable process execution is added.

Contiguous primed assignments to the same receiver form a simultaneous update
group: every right-hand side reads the group's entry state. Calls separate
groups and thread private intermediate state; those states are not extra trace
steps. Bounded verification and concrete counterexample replay preserve this
rule, including flat system fields and conflicting writes.

Atomic definedness and helper-call obligations are checked at reached execution
prefixes, including discarded command returns. A later false `when` can prevent a completed transition, but cannot
hide an earlier division by zero or invalid call. An earlier disabled guard
prevents execution of the subsequent computation. Checks retain receiver choice
and group entry states, so faults on an unselected receiver are not reported as
reached faults. Unsupported operation forms remain capability failures. Scenes apply declared
system-field initial constraints, including systems reached through calls, just
as bounded verification does.

Executable helper calls also generate precondition obligations. System checks
validate every bounded prefix, including terminal prefixes; an unbounded result
requires a separate unbounded call-domain proof. Declared state invariants can
support that proof only after their initial case and preservation are proved.
If only bounded domain evidence is available, the result can be `CHECKED`, never
`PROVED`. Scene checks
validate calls in the requested execution and final assertions before assuming
the requested outcome. The helper regressions cover guarded branches, disabled
actions, unused arguments and calls that become invalid at a later depth on both
solvers. A call's `requires` is not added as a guard that silently removes the
invalid execution. Unbounded domain reasoning currently uses local guards or
supported inductive state invariants. Invariants requiring stronger induction or unsupported
expressions may still leave this check inconclusive.

Local `let` bindings retain inferred record types, and branch-local variables
do not escape their scope. Verified recursive postconditions are available to
subsequent calls within their proved preconditions. The
[escrow contract regressions](../crates/abide/tests/escrow_contracts.rs) cover
exact arbitrary-length bulk cancellation and retry idempotency on both solvers,
plus accounting and termination mutation controls. Targeted function checks
also verify their transitive prerequisites.
A selected `verify` block checks the function contracts it depends on through
its assertions, scoped operations, input domains and named lemmas. A failed
prerequisite blocks the selected result. An unrelated function can be checked
separately or as part of whole-file verification.

The `fn:` and `verify:` selectors narrow function checks. A focused lemma,
scene, proposition or theorem retains the ordinary file-wide function checks.
These select their own constant dependencies in addition to those of the
target. An unrelated failed function can therefore still fail a command
that reports a proved lemma, or block a scene.

The obligation inventory includes termination-only recursive prerequisites even
when they have no `ensures` clause.

A lemma body may call a recursive function whose contract was proved in the
same run. Such a lemma is checked like a function contract: each call's
`requires` is an obligation, the callee's contract is available, and its
definition is unfolded as needed. The
[lemma call regressions](../crates/abide/tests/lemma_recursive_calls.rs) cover
proofs from the contract and by unfolding, refuted claims, and a call outside
the callee's precondition, on both solvers.

On sequences `a <> b` is `Seq::concat(a, b)`, and on maps it is the
right-biased `Map::merge(a, b)`; on sets it is union. The
[diamond regressions](../crates/abide/tests/diamond_operator.rs) check these in
lemmas and function bodies on both solvers.

Inside function-contract proofs, a call to a non-recursive function with a loop
first tries exact execution of the actual body; literal arguments, such as a
sequence literal, stay available for this. If a loop remains undetermined, the
caller may use the callee's contract only after that contract was proved in the
same run without admissions, with a non-wildcard `decreases` on every loop and
no assignment to parameters. The caller still checks the callee's `requires`;
the reused result is constrained only within that domain. A failed, admitted or
partially correct callee is never reused, and the diagnostic names it. A
reported counterexample through a reused contract means every result the
contract admits violates the caller's claim; otherwise the result is
inconclusive. System checks, scenes and replay never substitute a contract for
a body. The [operation contract regressions](../crates/abide/tests/operation_contracts.rs)
compose the original scheduler selector at an ordinary call site on Z3 and
reject tie-breaking, affinity, termination and admission mutants. A loop
without a non-wildcard `decreases` measure can establish partial correctness
only. When the other contract checks succeed, the function reports
`UNPROVABLE` with a partial-correctness explanation. Its postconditions
hold if it returns, but termination has not been established.

Enum fields can use generic enums, including `Opt<Chain>` inside `Chain`.
An inline argument such as `Opt<int { $ >= 0 and $ < 256 }>` keeps its
payload restrictions separate from `Opt<int>`. Inline integer and Boolean
predicates may use `$`, integer and Boolean literals, comparisons, Boolean
connectives and integer addition, subtraction, negation and multiplication.
Whitespace and redundant parentheses do not change the instance. Different
predicate expressions need not share an instance even if mathematically
equivalent. For other predicates use a named refinement such as `Opt<Byte>`.
The elaborator rejects recursive generic definitions that change the type
arguments during expansion, such as a `Grow<T>` containing `Grow<Seq<T>>`.

Each concrete recursive enum needs a finite constructor path. For example,
`enum U = Loop { next: U };` is rejected at elaboration. A base case in
another enum in the same cycle or an empty sequence or map can supply
that path. This structural check does not prove that arbitrary refinement
predicates are satisfiable.

On Z3 and CVC5, [recursive enum contracts](../crates/abide/tests/recursive_types.rs)
can use records and tuples containing children of the enum, including paths
through mutually recursive enum types. A value cannot equal a larger tree
that contains it. Both solvers also handle children in sequence elements
and finite map values. Recursive map keys and set elements remain
unsupported on both solvers.

For example, a counterexample can distinguish an empty object from one
with key `7` mapped to `@Null`. No finite map contains every integer key.
The verifier recognizes a direct claim of the form `all k: int | k in m`
for a fixed map. More complicated quantified formulas can still be
inconclusive. If a solver proposes an infinite array as a counterexample,
Abide cannot report it as a finite map.

CVC5 can reject symbolic formulas involving nested recursive datatypes.
In that case Abide can still prove a claim by checking a weaker set of
constraints with CVC5. For instance, a child selected from a map differs
from its parent under the matching constructor and key membership guards.
Only unsatisfiability of the weakened counterexample query establishes the
claim. A model of that query is never a counterexample. If the exact
query yields no validated witness and the proof fails, the obligation
remains inconclusive. This route does not switch solvers.

A self-recursive function can use `decreases tree` when a constructor
contains a child of the same enum type directly or through another enum,
records, tuples, sequence elements or map values. Match each enclosing
constructor and establish the
bounds or membership of each read along the path. For example, this function
counts the number of consecutive objects with a given field.

```abide
enum Json = Null | Obj { fields: Map<string, Json> };

fn hops(j: Json, k: string): int
  ensures result >= 0
  decreases j
{
  match j {
    Obj { fields: fs } =>
      if k in fs { 1 + hops(fs[k], k) } else { 0 }
    _ => 0
  }
}
```

A field holding `@Null` contributes one hop. An absent field contributes
zero. Sequence traversal similarly requires `0 <= i and i < #items`.
The verifier recognizes direct reads through these paths. A computed
transformation of a collection may leave the decrease unproved.
Lexicographic measures can mix tree and integer components. Calling the
function on a reconstructed parent still requires a separate decrease.
A small example can disprove a decrease, but only the unrestricted check
can prove it.

The tiny compiler example proves that executing the compiled code for any
finite expression pushes its evaluated value and preserves the entire
initial stack. The proof states the literal instruction effect and applies
a checked concatenation lemma in the inductive cases. For this fragment the
verifier can first leave calls on arbitrary children symbolic while exposing
the equations for the induction root and literal instruction sequences.
Only an unsatisfiable negated obligation establishes the claim in this pass.
A concrete refutation still goes through the ordinary verification route.
See [the tiny compiler](../examples/tiny_compiler.ab).

The [fuel-based compiler regression](../crates/abide/tests/fixtures/proof-composition/compiler.ab)
proves the same stack property for every nonnegative fuel value, including
zero. Its recursive calls must decrease the integer fuel. The verifier can
also expose the effect of executing a literal sequence returned by a
compiler branch. This proof uses the same branch conditions and function
preconditions as the original definitions. It still needs the explicit
calls to the concatenation lemma and the induction hypotheses.

In the [decimal codec regression](../crates/abide/tests/fixtures/proof-composition/codec.ab),
the parser consumes any integer sequence and the encoder produces ASCII
digits for a nonnegative integer. The proof first establishes that parsing
a concatenation is equivalent to parsing each part in order. Induction on
the input integer then uses this lemma to prove the round trip. The
deliberately wrong off-by-one theorem remains unproved. A separate [CLI
control](../crates/abide/tests/recursive_types.rs) checks the concrete
failure at zero.

[Nested recursion regressions](../crates/abide/tests/nested_recursion.rs) prove
Ackermann's nonnegative result and lexicographic termination on Z3/CVC5.
A recursive call's domain and decrease are checked before its postcondition is
used, under the branch where the call occurs. These are local induction
hypotheses; callers receive the contract only after the complete proof succeeds.
Wrong measures, false base cases and invalid nested-call inputs cannot prove.

[Identity-free trace regressions](../crates/abide/tests/identity_free_traces.rs)
cover initial and reachable counterexamples on Z3/CVC5. If the relational route
finds a violation of a shared state predicate but cannot construct the requested
operational trace, the SMT route checks it and extracts the trace. A user
identity field is not required. Relational-only assertions retain their native
counterexample verdict and explicitly report unavailable operational evidence;
relational witness semantics provide the corresponding relational evidence.
These regressions independently replay the initial state, transitions and
property violation, both with and without owning `identity key` fields.
SMT extraction uses the same `Entity#slot` identity labels as explicit replay,
including parameters and external-call observations. [Replay mutation controls](../crates/abide-verify/src/verify/tests/witness_replay.rs)
cover multiple entity types, initial and created identities, and reject changed
or substituted identities. Replay can take an ordinary `id: identity`
reference from the supplied initial state and checks its value at subsequent
steps. It cannot enumerate unconstrained references for exploration. Standalone
identity command parameters remain outside the supported replay fragment.
Concrete evidence alone does not imply successful replay;
check the report's `replay.checked` and `replay.error` fields. Older SMT witnesses
with raw numeric identity labels are not automatically relabeled by replay.

Recursive functions that themselves contain imperative loops currently report
`UNPROVABLE`: their termination analysis cannot yet compose loop post-states
with recursive calls. It must not use stale pre-loop values to claim termination.
Nonrecursive imperative loops retain their separate invariant/decreases checks.
Quantified whole-ledger and collection frame proofs can still time out; the
successful recursive-predicate encoding does not establish universal support for
equivalent quantified encodings.

The nested token parser in `examples/nested_token_parser.ab` uses mutually
recursive functions. Entering a group consumes an opening token; parsing an
item at the same cursor decreases the second component of the ranking tuple.
A failed precondition, decrease, postcondition, or an admitted member prevents
the entire group from supplying a checked contract to callers. The example
includes exact results for a balanced input and a truncated input.

Function counterexamples decode records, tuples, enum payloads and sequences.
For map and set inputs, the verifier checks that a finite collection built from
the reported entries equals the solver's collection in the same model. For
example, an SMT array containing every integer key cannot witness a failure on
a finite Abide map. If extraction fails, the verifier can search for another
input. An inconclusive search yields an unprovable result. Evidence decoding
has a 10,000-node work budget and a nesting limit of 128. Proof queries still
range over the full declared input domain.

[Function-domain regressions](../crates/abide/tests/function_domains.rs) cover
closed enum parameters, record and variant payloads, and nested sequences,
maps and sets. Invalid enum representations cannot serve as source
counterexamples. Empty collections and the last declared variant remain valid
inputs. These checks impose type membership, not a size bound on collections.
They do not extend the transition-state encoder to unrestricted quantified
collection domains.

A satisfiable modular verification condition can reflect a weak recursive
contract or loop invariant rather than an actual program error. The
[countermodel regressions](../crates/abide/tests/function_countermodels.rs)
require corroboration before reporting a function counterexample. Diagnostic
unfolding of already verified recursive definitions is bounded; exhausting it
leaves `UNPROVABLE`, and finding no violation during that search is never a
proof. An unproved recursive induction hypothesis or a possibly nonterminating
loop exit cannot by itself establish a concrete violation. Stronger contracts
can still be necessary to prove callers.

[Recursive composition](../crates/abide/tests/redo_composition.rs) can expose
additional defining equations for already verified, terminating functions at
the caller's original symbolic arguments. This supplemental search also reuses
proved, domain-guarded postconditions when nested body unfolding stops. A proof
still requires UNSAT over
all inputs; the expansion budget never bounds that domain or assigns a value
to an unexpanded call. Concrete redo-log overwrite checks use this path.
For sequence folds whose first argument has the result type and whose ranking
measure is the length of another argument, Abide also tries a checked
idempotence helper. It copies the algorithm and proves both its ordinary result
and repeated-application equation using the same contract and termination
checker. Only a successful proof contributes a reusable postcondition; timeout
or failure contributes nothing. This proves the arbitrary-length redo batch
retry regression without a user-written helper. It is a narrow induction
strategy, not general lemma discovery. Explicit checked helpers remain usable,
including during targeted verification.

An explicit [zero-argument function call](../crates/abide/tests/imperative_system_helpers.rs)
such as `fit()` invokes the function and checks its preconditions, even when
a field or parameter is also named `fit`. The bare name reads the bound value.
For example, if the field is 5 and the function returns 42, `fit() + fit`
evaluates to 47 when the call is allowed. If only the zero-argument
function is in scope, writing `fit` produces a source error suggesting
`fit()`. The compiler never inserts the call implicitly.

Commands can read a system's `derived` field by name. For example, with
`derived next = serial + 1;`, the update `serial' = next;` computes the
value from that receiver's current state on each call. Simulation, bounded
verification, scenes and replay use the same expression. Calls inside it
retain their preconditions on the paths that evaluate them. A parameter
named `next` shadows the field, and `next()` explicitly calls a function.
Computed fields are read-only. Lowering rejects captures of a dependency by
a local binding and limits expansion to 64 levels and 4,096 uses per system.

A system can store a record and replace it as a whole. A scene can observe
the updated value through its instance binding, for example
`repo.index.staged`. Assigning one member preserves its siblings. A
zero-argument initializer that builds closed data can call other such
initializers. This case requires that each helper has no preconditions.
The checkout regressions check the new value, reject the old value and verify
that another system's index stays unchanged.

[Quantified prefix and record temporal regressions](../crates/abide/tests/quantified_prefix.rs)
exercise sequence construction identities and named record values. Sequence
normalization retains native out-of-bounds terms and does not bound the input
sequence. The record VM's fair termination proof exhausts its reachable graph
from the specified initial state; it does not quantify over arbitrary programs
or initial states. Removing fairness or disabling the final instruction yields
a replay-checked liveness violation. State-only helper requirements may be
tried as invariant candidates, but their initial validity and preservation must
be proved before they can justify unbounded call-domain checks.

[Nested sequence updates](../crates/abide/tests/sequence_update_composition.rs)
retain the caller's index bounds when checking helper preconditions.
[Eager argument checks](../crates/abide/tests/discarded_arguments.rs) retain
call-domain and arithmetic-definedness obligations even for arguments unused
by the callee's result. [Record-update helpers in scenes](../crates/abide/tests/record_helper_scenes.rs)
preserve lexical bindings and unchanged fields on both solvers.
[Ordered record VM scenes](../crates/abide/tests/record_vm_scenes.rs) cover
arithmetic, reset/replay and opposite-outcome controls. Scene encoding specializes
event placements only after proving that the scheduling constraints admit a
unique step vector. Optional firing choices remain symbolic; non-unique or
inconclusive scheduling keeps the complete encoding, with unchanged bounds.
[System record execution](../crates/abide/tests/system_record_runtime.rs)
covers interleaved whole-record and field assignments with consistent trace
values and atomic reads of the pre-state.

### System verification with interleavable operations

When a program contains an interleavable body, `abide verify` checks its
`verify` blocks and scenes with the process interpreter instead of the atomic
routes. Every operation keeps its own semantics: an atomic `= { ... }` body is
one transition, and an interleavable body is admitted, runs each statement as
a separate boundary and completes at its own boundary. The same system-level
assertion therefore holds for declarative, atomic imperative and mixed
definitions of an operation, and is checked at every state between the
boundaries of an interleaved one:

```abide
system Bank {
    a: int = 100;
    b: int = 0;
    command transfer() when a >= 10 { a' = a - 10; b' = b + 10; }
}
verify conserved [depth: 6] {
    assume { let k = Bank {}; stutter; }
    assert always a + b == 100;
}
```

With `transfer() when a >= 10 = { a' = a - 10; b' = b + 10; }` the claim is
`CHECKED`. With the interleaved body above it is a counterexample: admission
leaves `100/0`, the debit leaves `90/0`, and that state violates the claim
before the credit runs. Two admitted transfers can both debit first, reaching
`80/0`. A scene `when { k.transfer(); }` denotes the call's completion; its
witness lists the admission, both writes and the completion (`100/0`, `100/0`,
`90/0`, `90/10`, `90/10`) before the final assertions are checked.

Binding `let east = Payments {}; let west = Payments {};` in a process scene
or verification block gives each replica its own flat state. Two calls on
`east` update the same fields. Calls from either replica to the singleton
`Provider::charge` update the same provider. A process trace names the
receivers `Payments[east]` and `Payments[west]`. Follow a charge's root
invocation to its admission to see which replica charged. Library callers
can reproduce the trace by constructing `ProcessInstances` from the reported
scene or verification block and replaying its schedule on the scoped IR.
Process scenes initialize the bound systems and their transitive callees.
An unrelated system's fields do not require initial values for that scene.
Checks that bind multiple instances of a system with flat fields also use
this interpreter when all bodies are atomic.
A verification block can name the same receiver in its fairness assumption,
completion observation and return claim.

```abide
verify east_finishes [depth: 5] {
    assume { let east = Payments {}; let west = Payments {}; stutter; fair* east.pay; }
    assert returns east.pay;
}
```

The fairness assumption covers eligible starts on `east` and enabled steps of
each live `east.pay` invocation. West can still starve. Replacing the claim
with `assert returns west.pay;` checks that different obligation under the
same assumptions. With several payment replicas, `Payments::pay` has no
unique target for fairness or returns. Name the receiver explicitly.

In a verification assertion, `saw east.pay()` becomes true at a successful
completion on east and stays true through later steps and stuttering.
Admission, a write setting `paid`, and a successful return on west leave the
observation false until east completes. An atomic operation completes on its
single committed transition. `saw east.pay(_)` matches any admitted argument
of a one-parameter call that completed. `saw east.pay(true)` matches the
recorded argument. Argument expressions are evaluated where the assertion
is checked. The existing `saw Extern::command(...)` observes an external
boundary on the supported external-call routes.

Every reported counterexample and scene witness is replayed through the
supplied-schedule executor before it is reported (`replay.engine` is
`process-interpreter`). Each witness transition carries the invocation, its
root invocation, the selected alternative and the boundary, and names its kind
(`admission`, `step`, `completion` or `atomic`), so one call is never shown as
one atomic occurrence. A contract fault on a legal schedule, such as an
argument outside a callee's declared domain, is reported as unprovable with
the fault and its boundary; the schedule is not discarded and the call does
not silently block.

A false `when` and an invalid call are different results. A root whose
`when` is false is never admitted; a scene invoking it fails with "never
admitted". An admitted invocation that reaches a call whose `when` is false
waits there with no retry step; a scene invoking it fails with "admitted but
blocks", naming the call. A false `requires`, an argument outside a declared
domain or a broken `ensures` at completion is a contract fault: `verify`
reports it as unprovable and a scene as unknown with category
`contract_violation`, never as a disabled or impossible call. With
`assume { no stutter; }` a reached configuration where no root can be admitted
and every live invocation is blocked is a `DEADLOCK`, with the blocked call
and the disabled admissions listed and the schedule replayed; a configuration
cut by an analysis scope is never a deadlock, and with stuttering a blocked
invocation idles instead.

The environment invokes the commands of the systems the block selects, any
number of times; called systems run only through their callers. Results
state their scope: the transition depth counts admissions, statement
boundaries and completions; live roots and call depth are at most the depth,
so neither cuts the search; entity stores share one fixed capacity; idle
steps are permitted unless `no stutter` is assumed. Each result lists this
scope as a `process_scope` entry of its assumptions (transition depth, live
roots, call depth, entity slots, root operations and the root argument
domain), separately from stuttering and other assumptions. `CHECKED` covers every schedule within that depth. With
`--bounded-only` a closed configuration graph is still reported as
`CHECKED`; otherwise a closed graph with no scope limit is `PROVED`, scoped to
the stated entity capacity. A decision with more alternatives than the search
explores is unprovable, never a pass.

A scene may invoke several operations. `assume x -> y` admits `y` only after
`x` has completed; `assume x || y` lets them interleave, so two transfers
from an account holding 10 can both be admitted before either debits, which
an atomic definition cannot do. Events without an ordering run in their
textual order (`->`), as on the other routes. Same-step `&`, `|`, `^|` and
other cardinalities are unsupported on this route. Scene arguments may be
Boolean constants, literals and their negations (`k.pay(true)`,
`k.pay(not false)`); an argument that reads state is unsupported. A scene
assertion may read a system
through its alias, including a parameterless query (`k.total()` stands for
the query body over that system's fields) on every route.

Liveness claims (`eventually P`, `always eventually P`,
`always (P implies eventually Q)`) are checked over the same configurations.
There is no default fairness, and every fairness assumption names its
scheduling target:

```abide
verify finishes [depth: 10] {
    assume {
        let j = Job {};
        stutter;
        fair* Job::run;  // an eligible run is eventually started, and each
                         // started run eventually takes its next step
    }
    assert eventually done;
}
```

`fair X` constrains starting a continuously eligible root invocation of `X`
(for an atomic `X`, its single transition), so it means the same thing whether
`X` is atomic or interleavable. `fair* X` makes two promises, checked as
separate constraints: the start promise of `fair X`, and the next enabled step
of every live invocation of `X`, including one called by another operation. A
step belongs to the frame that executes it, and a caller waiting for its callee
is not enabled. New starts never discharge a live invocation's step obligation,
and neither does progress by a sibling with identical arguments: a reported
cycle is checked per invocation. `fair X; fair* X;` is the same as `fair* X;`,
and for an atomic `X`, `fair* X` is the same as `fair X`. Either may be prefixed
by `strong` (`strong fair X`, `strong fair* X`): weak fairness rules out a
decision that stays enabled continuously, strong fairness one that is enabled
infinitely often; combined assumptions keep the strongest strength for each
target separately. Completion is not a separate target: it follows from steps.
A step waiting at a call whose `when` is false is not enabled, so no fairness
makes it return, and no fairness creates work: with no eligible start, start
fairness has nothing to schedule. If a root operation stays eligible, its start
fairness excludes executions in which no further call arrives, so a call that
waits for a second caller can appear to finish; to check the last caller, model
a fixed workload. Fairness of a parameterized operation on this route would be
per argument tuple and is reported as unsupported. The earlier `fair admit X`
is rejected in favor of `fair X`; the continuation-only `fair continue X` is
rejected with no exact replacement (the diagnostic suggests `fair* X` and says
that it adds start fairness). Reports list each effective component with its
strength (`WF start Job::run`, `WF step Job::run`; JSON `process_fairness` with
`target` `start` or `step` and `strong`), and a liveness counterexample's
fairness analysis shows each component's status on the cycle; fairness of an
atomic operation keeps its weak/strong fairness entry. A violation is a `liveness_violation` with
a lasso: the stem and one traversal of the cycle replay through the
supplied-schedule executor, the cycle returns to its first configuration, and
`fairness_analysis` reports each assumption on the cycle. The cycle is
re-executed independently and must satisfy every fairness assumption: a
cycle that starves an enabled decision it is fair to is an internal error,
never a reported violation. Invocations with
identical frames are interchangeable, so a cycle that resumes one of them
stands for a schedule that resumes each in turn. Configurations at the depth
or cut by a scope never form a cycle: when any exist, a claim with no fair
violating cycle is `CHECKED` (the method states how many were excluded),
never `PROVED`.

Return claims. `assert returns X;` claims that on every execution allowed by
the check's scope and assumptions, every admitted invocation of `X`, root or
nested, eventually reaches its own successful completion: an explicit return,
or falling through after its completion contract holds. It is matched by
invocation identity: the return of another invocation of `X`, even with the
same receiver and arguments, never discharges it, and a reported cycle is
validated for the watched invocation itself. A fault keeps its contract
category, and a call waiting at a disabled callee never returns under any
fairness. `fair* X` is the usual assumption. A violation is a
`liveness_violation` whose `pending_invocation` (`invocation`, `system`,
`command`) names the call that is admitted in the stem and never completes;
the text report says `invocation #N of X is admitted and never completes`.
With no admitted invocation the claim holds vacuously, so pair it with a scene
that admits `X`. A call still pending at the depth limit is not evidence: the
result is `CHECKED` (no proof), and `PROVED` needs a closed search. An
interleavable operation can be admitted again before its first step changes
the state its `when` reads, so its live calls usually reach the scope limit and
the search does not close. `returns` stays an ordinary name elsewhere, and a
block with a return claim holds only that claim. A return claim is checked on
the process route, also for atomic operations.

For fairness and return targets, `instance.operation` resolves the instance
binding and `System::operation` resolves the declared system type. Bare fairness targets a bound system. A qualified starred target can also name
an interleavable operation reachable through calls from a bound system. Its
live invocations receive step fairness and the callee gains no independent
root admissions.

A named temporal predicate or proposition carries the same response helper
obligations as its inline definition. The atomic explicit and process monitors
check each such precondition in the state where they evaluate the response.
When a symbolic liveness route cannot establish those obligations it reports
the capability limit. A single assertion with several eventual responses and
a partial helper requires a monitor for each response and is currently unsupported.

A helper called by a claim keeps its `requires`: every call site the claim
reaches is an obligation under its path condition (an `if` branch, the right
side of `and`, `or` or `implies`), checked at every reached state before the
claim. A reached invalid call is reported as unprovable naming the helper,
with a schedule replayed through the process interpreter, which both solver
selections use, so their agreement is not independent evidence. A helper with
a precondition inside `match`, comprehensions, aggregates or lambdas is
reported unsupported. For `if` expressions the interpreter evaluates the
selected branch, including calls in a pending temporal response.
This route is still deliberately narrow. Root command parameters must be
unrefined `bool` (other types are not enumerated), and fairness on a
parameterized operation is unsupported (it would be per argument tuple);
scene events take integer or Boolean constants and named entity references,
with cardinality `one`. A process scene can wire one store per entity type,
activate named slots, and bind the sole member of a singleton store. Every
declared slot must be forced active by its store floor or named bindings.
Active fields require deterministic defaults or an intrinsic identity.
Given predicates that override defaults, ambiguous initial populations, and
scenes exceeding 4,096 declared slots report an unsupported result.

The [two-worker payment scene](../crates/abide/tests/fixtures/payment_workers.ab)
shows two distinct workers debiting one provider account before either marks
the same bill paid. A nested action's `receiver` identifies the entity it
changed. Its `root` links to the admitted payment's worker argument.
Library callers can replay the reported boundaries from the declared scene
state using `execute_process_schedule_in_scene`.

In process `verify` blocks, quantified and `eventually always` liveness
patterns, store ranges, activations and initial constraints remain unsupported, as do
`theorem` blocks and props over such programs. `abide run` still rejects
interleavable bodies. Structural QA and the language server accept them: QA
shows one edge per statement boundary and marks `explain` paths through them
as a structural summary, and hover states whether an operation is atomic (one
transition) or interleavable (separately scheduled admission, boundaries and
completion). The
[process verification acceptance](../crates/abide/tests/process_verification.rs)
covers the four definitions on both solvers, the race, the domain fault,
guard and contract roles, deadlock, fair and unfair progress of state claims,
replay of reported witnesses and these unsupported cases. A liveness claim
observes state, not invocations: `eventually done` can hold while the
invocation that wrote `done` never returns, so it is no evidence of return.
Use `assert returns X;` to check each admitted invocation of `X` at its own return boundary.

For finite record-valued systems, safety assertions can call declared state
helpers inside conditionals. Explicit search handles universally quantified
integer implications with a literal interval of up to 256 values. For an
entity assertion of the form `trigger implies always response`, where both
tests compare a field with a fieldless enum constructor, the search remembers
each receiver whose trigger held. Replay follows the same history. The record
scheduler regression checks all six assertions at its declared depth of 12,
including terminal-state persistence and core ownership.

## VM guarantee coverage

The [owned VM corpus](../crates/abide/tests/fixtures/vm/README.md) pins the source,
observations and reference provenance. Its acceptance comprises three different
forms of evidence:

- All 22 shared run/reset/replay fixtures agree in simulation and scene witnesses.
- General function contracts prove exact final state, output, reset/resume and
  termination for arbitrary inputs satisfying the stated preconditions. Seven
  semantic mutations must produce counterexamples on both solvers.
- Complete reachable graphs cover the TLA+ comparison's 585-program family and
  the Alloy comparison's 22,300-program input scope. Every state/edge matches an
  independent VM. Fair single-run termination holds; unfair execution and
  arbitrary reset have required negative controls. Unlike a fixed lasso horizon,
  graph closure covers all reachable behavior within those finite input scopes.

These match the relevant general-contract and configured temporal guarantees of
the comparison models. They do not constitute a single arbitrary-input theorem
about every reactive execution or an automatic compiler refinement proof.

| Reference VM | Abide evidence for the corresponding guarantee |
| --- | --- |
| Dafny: safety, termination and reset; the supplied `Run` has no full functional postcondition | Exact arbitrary-input run/reset/resume contracts and termination additionally constrain the final stack, cursor, status and output. |
| Viper: exact general run/reset contracts and termination | The immutable snapshot model and imperative run function prove those observable contracts. This does not claim Viper-style heap-permission verification for a generated mutable implementation. |
| Lean: kernel-checked total execution, reset, program preservation and end-of-program laws, plus concrete examples | The shared 22 observations also pass as closed Lean kernel theorems. Abide separately proves its arbitrary-input run/reset/resume contracts and termination with SMT; there is no machine-checked cross-language equivalence theorem. |
| TLA+: exhaustive configured finite-state families | The same 585-program family, complete states/edges, safety and fair termination, plus unfair/reset negative controls. |
| Alloy: finite input scopes and bounded lassos | The corresponding 22,300-program input scope with complete reachable graphs, exact arithmetic and the applicable safety/progress controls. |

Run the executable probes with `cargo nextest run --workspace`. The complete
fixture runner is an additional gate:

```sh
ABIDE=/path/to/abide VM_SOLVER=cvc5 VM_TIMEOUT=15 python3 tools/check_vm.py
```

Both gates reject unexpected verdict changes. Unknown, timeout, unsupported and
admitted results cannot substitute for their required positive or negative evidence.

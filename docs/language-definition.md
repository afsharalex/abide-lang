# Abide language definition

**Edition 0, draft 2 — 16 December 2026.** This is the central definition
index and semantic contract for the current language. It is a draft, not a claim
that every construct has a complete formal semantics or works on every route.
The [grammar](grammar.md) records the audited syntax and its coverage. The
[capability matrix](capabilities.md) records tested implementation coverage.
The [quick reference](syntax-at-a-glance.md) supplies examples.
The [operator reference](operators-by-context.md) distinguishes meanings by context.

Each rule below has a stable identifier. **Contract** means an established
language requirement; implementation deviations are defects. **Snapshot** means
a description of current parsing or implementation, pending semantic review.
**Open** means a decision or specification gap, not permission for a backend to
invent behavior. None of these labels is a solver verdict.

## Semantic foundation

**CORE-1 — Contract: one meaning per operation.** A numeric operation, function
contract or state predicate must retain its meaning across system verification,
function verification and execution. A route that cannot preserve that meaning
must report its limitation. Surface notation may depend on context, as a type
arrow differs from workflow sequencing. The resolved types and operations must
make that distinction explicit before verification; a proof of machine behavior
cannot silently replace its arithmetic with mathematical operations. Parser
acceptance is not evidence of executable or verifiable support.

**CORE-2 — Contract: state and transitions.** A system check reasons about
initial states and allowed transitions under its stated scope and assumptions.
A transition relates old and new state and may carry command arguments,
choices and external observations. Entity populations have declared finite
capacities in the current checking routes. Time-unbounded reasoning does not
remove those population bounds.

**CORE-3 — Contract: observable granularity.** An entity action written with `= { ... }` describes an
atomic next-state relation. Plain operation braces denote an interleavable
process. Its shared effects can be observed between scheduled steps. The bounded
process checker explores admissions and continuations within its reported scope.
A pure helper used to compute a next value does not
add system steps. Imperative local variables and loop iterations inside a
helper are internal to that call. The current bridge from imperative helpers to
system checks requires a separately proved exact result and termination in its
supported fragment; it is not automatic equivalence for arbitrary imperative
implementations. See [the bridge restrictions](capabilities.md#atomic-actions-and-imperative-functions).

**CORE-4 — Open: general composition.** A common system-level transition model
is the integration target for declarative and imperative definitions. General
workflow synchronization, choice, hiding, scheduling and progress laws are not
settled by this document. In particular, the grammar's precedence table does
not establish CSP laws or observational equivalence. No extra abstract system
definition or refinement mapping is introduced here.

## Feature inventory

This inventory names the whole surface by family, including constructs whose
full grammar or semantics still need specification. A row does not claim all
combinations are supported. The parser entry points are listed in the grammar;
coverage evidence is linked below.

| Family | Surface | Meaning or boundary |
| --- | --- | --- |
| Files and names | `module`, `include`, `use`, qualified names | Module membership, loading and name resolution; file extensions are conventions. |
| Values and types | `const`, `type`, `enum`, `struct`, tuples, newtypes | Named values, aliases/refinements, nominal records and variants. |
| Parameterization | Generic enum/type references, function value parameters | Existing forms require a fuller substitution and instantiation specification; this draft adds no general dependent types. |
| Collections and relations | `Seq`, `Set`, `Map`, `Rel`, comprehensions, indexing, `<>`, `!*`, `#` | Typed values and operations; definedness and backend limits remain observable. |
| Functional computation | `fn`, calls, lambdas, `let`, `if`, `match`, patterns | Pure computation and contract verification; higher-order support is route-dependent. |
| Imperative computation | `var`, assignment, blocks, `while`, `invariant`, `decreases` | Sequential local state and loop obligations, distinct from primed system-state assignments. |
| Entity structure | `entity`, fields, `identity`, `derived`, `invariant`, `fsm`, `action` | Persistent state, computed observations and atomic or interleavable actions; a parsed FSM form is not a universal backend promise. |
| System behavior | `system`, `command`, `action`, `query`, `pred`, `prop` | Public behavior/observations, internal implementation and named propositions. |
| Action selection and allocation | `choose`, `for`, `create`, guards, primed assignment | Selection over declared domains and state changes subject to capacity and definedness. |
| External boundaries | `interface`, `implements`, `extern`, `dep`, `may`, `return` | Declared call interfaces and allowed outcomes; declarations do not prove external implementations. |
| Workflow structure | `proc`, `program`, `needs`, `->`, `&`, `\|\|`, `\|`, `^\|` | Processes declare dependencies. Scenes constrain a witness. See [workflow notation](operators-by-context.md#workflow-notation-by-context) for each operator's context. |
| Logic | `all`, `exists`, `some`, `no`, `one`, `lone`, Boolean operators | Typed or collection-restricted quantification; store binders range over active members. |
| Aggregation | `sum`, `product`, `count`, `min`, `max` | Domain/body/filter meaning and supported sorts must be preserved; no silent empty-domain fallback. |
| Temporal observation | `always`, `eventually`, `until`, `historically`, `once`, `previously`, `since`, `saw` | Trace predicates and event observation; syntax, assertion context and fairness are separate concerns. |
| Verification scope | `verify`, `assume`, `store`, `activate`, `fair`, `fair*`, `strong fair`, `strong fair*`, `stutter`, `no stutter`, `under` | Initial conditions, capacity, scheduling/fairness assumptions and shared proof context. |
| Witness scenarios | `scene`, `given`, `when`, `then`, cardinality and ordering | Existential behavior under the stated constraints, not universal correctness. |
| Proof declarations | `axiom`, `lemma`, `theorem`, `show`, `by` | Obligations, dependencies and trust; an external filename currently records admission. |
| Incomplete definitions | `sorry`, `todo` | Stub/admission boundaries, never evidence of a checked proof. |
| Companion queries | QA `ask`, `explain`, `assert`; REPL | Separate structural query language; graph queries do not constitute SMT proofs. |

## Names, types and values

**NAME-1 — Snapshot.** `::` denotes scoped names, `.` denotes value/member
access, and `@` introduces constructor/state atoms. Scope resolution precedes
verification. The current parser has a small set of soft keywords; see the
grammar. Historical visibility descriptions do not establish current `pub`
syntax: the audited top-level parser has no `pub` production.

**NAME-2 — Contract.** Inner binders may shadow enclosing names. A quantifier,
aggregate or comprehension resolves its source in the enclosing scope before
introducing the binder. In a relation comprehension, later sources can refer
to earlier binders. Names within that binding group must be distinct. The
filter and projection see all the binders. Branch-local variables do not escape
into sibling branches or the enclosing scope. A binder's type must survive
lowering, including record and external-return parameters.

**NAME-3 — Contract.** A `const` names one immutable value in its declaring
module. A definition can refer forward to another definition. Its value
cannot depend on caller locals, current state, a cycle through the constant,
an assumption, an admitted body or a nondeterministic choice. For example,
`const third = 1.0 / 3.0;` denotes an exact real and `third * 3.0 == 1.0`.

Verification checks computed initializers independently, including their
transitive prerequisites, call domains and partial operations. A whole-file
run checks unused definitions too. A focused run checks constants reached
from the selected target, its system scope and any required function checks.
Focused lemmas, scenes, propositions and theorems retain their file-wide
function preflight. A missing proof blocks dependent claims. Execution uses
the actual definition within
the evaluator's supported fragment. Widths and structural bounds still require
their existing literal syntax.

**TYPE-1 — Contract.** Records have named, typed fields and nominal record
types. Construction supplies each required field exactly once. Refinement
aliases constrain values of their base type; parameter refinements generate
call-domain obligations. A range restriction alone does not introduce wrapping,
rounding, an encoding or an execution policy. Return contracts use `ensures`.

**TYPE-2 — Contract.** `a[x := v]` constructs an updated value. The receiver type
determines sequence, map, set membership or record update. Set updates use an
element key and a Boolean value: `true` includes it, `false` removes it; other
members are unchanged. Sequence updates require a valid
index; out-of-bounds/unknown bounds cannot be assumed safe. Nested updates do
not mutate aliases implicitly. State changes remain explicit assignments of
the resulting value.

**TYPE-3 — Finite map lookup.** A read `m[k]` requires `k in m` on the path
that evaluates it. Reading a missing key is undefined, including when the
value type has a zero or an empty value. An update `m[k := v]` establishes
membership and stores `v`. A map literal evaluates key/value pairs in source order. A later entry replaces the previous value at the same key. Cardinality counts distinct keys.
Use a guard when absence is expected, for example
`if k in m { m[k] } else { fallback }`. A map frame preserves both membership
of untouched keys and the stored values at untouched keys that exist.

**TYPE-4 — Sequence slices and membership.** For `s: Seq<T>`, a reached
`s[lo..hi]` requires integer endpoints with `0 <= lo and lo <= hi and hi <= #s`.
Omitting `lo` supplies zero. Omitting `hi` supplies `#s`. The result is a
`Seq<T>` of length `hi - lo` with element `s[lo + k]` at each valid index
`k`. Equal endpoints give an empty sequence, including at the end. Invalid
bounds are undefined. Verification must establish the bounds on the path
that uses the slice. Element refinements still apply. A constraint on
the whole input, such as nonemptiness, needs a separate proof for the result.

`x in s` holds exactly when some integer `i` satisfies
`0 <= i and i < #s and s[i] == x`. It is false for an empty sequence.
For a sequence of sequences the comparison is with one entire element.

**NUM-1 — Contract.** `int` denotes mathematical integers and `real` mathematical
reals, including irrationals. Decimal real literals are exact rational values.
`float` is a distinct binary64 domain. There is no implicit real/float conversion.
Fixed-width words use `bv<N>`. Dedicated `nat`, rational, complex and target-size
types remain outside this edition. Nonnegative integers can be expressed with refinements.

**NUM-2 — Contract.** Integer division and remainder use Euclidean semantics.
Real division and remainder are exact where defined. Zero divisors must not be
silently totalized to satisfy an obligation. Concrete real execution is partial:
its checked rational representation and resource limits do not restrict the
symbolic real domain. Exact algebraic witnesses remain symbolic when concrete
execution cannot represent them.

**NUM-3 — Contract.** Float operations model binary64, preserving exceptional
values and signed zero. For finite operands and a nonzero divisor, float `%`
rounds the exact Euclidean remainder once, nearest with ties to even. Its result
is in `[0, |divisor|]`; a rounded endpoint equal to `|divisor|` is retained.
Exact zero becomes `+0`. Either signed-zero divisor is undefined; otherwise any
NaN or infinite operand produces NaN. This typed operation has the same meaning
in systems, imperative bodies and proofs. Source comparisons use IEEE equality.
Replay compares stored binary64 values by representation, with one NaN value
and distinct signed zeros. NaN payloads and signaling are unobservable.

Float aggregates fold left in domain order. Booleans run from false to true,
enum constructors follow declaration order and entities follow slot order.
Inactive or filtered entries contribute no operation. Sum starts at positive
zero and product at one. Each operation rounds to binary64. Minimum and maximum
require at least one entry and propagate NaN. On a tie between signed zeros
minimum selects negative zero and maximum selects positive zero. See
[current solver and replay limits](capabilities.md).

**NUM-4 — Contract.** A [bitvector](bitvectors.md) of literal width N denotes
a residue in [0, 2^N). Addition, subtraction, multiplication and negation reduce
at every operation. Division, remainder and ordering are unsigned. Division
and remainder require a nonzero divisor. Widths do not mix implicitly.

**NUM-5 — Contract.** For mathematical integer x, `bv<N>(x)` preserves x
and requires 0 ≤ x < 2ᴺ at every evaluated call. `truncate<N>(x)` returns x
modulo 2ᴺ for integers and the low N bits of strictly wider words.
`zero_extend<N>(x)` and `sign_extend<N>(x)` widen a word while preserving
its unsigned and two's-complement signed readings respectively.

## Computation and obligations

**EXEC-1 — Contract.** Function preconditions are obligations at executable call
sites. They are not extra guards that silently delete invalid executions.
Postconditions become available to callers only under the proved call domain
and applicable proof dependencies. A failed, skipped, admitted or inconclusive
prerequisite cannot silently become a proved contract.

**EXEC-2 — Contract.** Loop invariants require establishment and preservation;
termination measures require the relevant decrease and well-foundedness
obligations. Recursive calls use branch-local induction hypotheses only after
checking their domain and decrease. A timeout is not termination evidence.

A recursive function can name a recursive enum value as a component of its
`decreases` tuple. Descent follows proper constructor subtrees of the same
enum type, including children reached through record and tuple fields.
A sequence index selects a child only in bounds. A map lookup selects a
child only at a present key. Every guard along a nested path must hold
under the matching constructor. Reconstructing the parent does not
decrease this measure. Both Z3 and CVC5 support recursive sequence elements
and finite map values, with [solver limits](capabilities.md).
Recursion through map keys and set elements is unsupported.
`decreases tree, n` also permits a call on the same tree with a strictly
smaller nonnegative integer. This measure introduces no ordering operator on
enum values. Proof of termination is separate from proof of a postcondition.
Mutually recursive functions each declare a compatible tuple. Every call within
the group must meet the callee's preconditions and strictly decrease from the
caller's entry tuple. A secondary integer phase can decrease on a call with
an unchanged first component. The group publishes its contracts together once
all its members have been checked.

**STATE-1 — Contract.** Initialization preserves defaults, field constraints,
explicit activations, store floors/capacities and initial assumptions. Updates
preserve unchanged state through frame conditions in the supported atomic
fragment. Unsupported assignment shapes must be rejected instead of ignored.
The currently supported action and helper shapes are in the capability matrix.

**STATE-2 — Contract.** External calls retain the permitted alternatives and
actual arguments. A specification allowing approved and declined outcomes
cannot prove approval by dropping the declined branch. `dep` is validation
metadata, not an assumption about outcomes. The current SMT path conservatively
rejects potentially repeated calls to the same extern command in an atomic step.

**TRACE-1 — Contract.** Stuttering, terminal prefixes, active populations and
fairness constrain the behavior being checked. Weak and strong fairness must
remain distinct; a liveness assertion without fairness does not acquire it
implicitly. Every fairness assumption names its target: `fair X` (start an
eligible root `X`) or `fair* X` (that start fairness plus, as a separate
constraint, the next enabled step of each live invocation of `X`, nested ones
included). A proof by finite graph closure needs complete exploration of the
stated model, not a sample or an exploration cutoff.

**TRACE-2 — Snapshot and open boundary.** The parser binds temporal prefixes
more tightly than `and`/`or`; `always P and Q` parses as `(always P) and Q`.
Verify assertion context can impose additional trace-wide checking. Parentheses
make the intended formula explicit, but the overall context/precedence policy
still needs reconciliation. This draft does not silently change it to
`always (P and Q)` or equate those formulas in every context.

**TRACE-3 — Contract.** In bounded atomic safety checks, evaluate an
`always` assertion containing a primed field on each pair of consecutive
states, including stutters. Read unprimed fields in the first state and
primed fields in the second. An entity binder selects current slots and
keeps the same slot across the edge. A prefix with N transitions has N
such pairs. There is no invented successor at the end. A separate state
assertion covers all N + 1 states. In an operation's `ensures`, the pair
instead spans admission and successful completion of that invocation.
See [supported forms](capabilities.md#primed-assertions-over-transitions).

**SCOPE-1 — Contract.** Check every selected system of a scoped proposition,
including on bounded fallback. A system with fields can be the sole state
owner. In induction the declared defaults constrain the base, while
preservation starts from arbitrary states satisfying the hypotheses.
Explicit theorem store bounds constrain the population, including shared
stores. A proof over a finite population covers unbounded time only within
that scope. An independently scoped proposition can have different bounds.

## Evidence and trust

**RESULT-1 — Contract.** `PROVED` establishes the reported obligation under its
reported assumptions and model scope. `CHECKED` covers the stated bound.
`COUNTEREXAMPLE` reports violating evidence for the relevant semantics. A scene
witness establishes existence. Unknown, timeout, unsupported and internal
failure are inconclusive, not proofs or counterexamples. `ADMITTED` records
trust rather than a checked proof.

**RESULT-2 — Contract.** A symbolic counterexample and successful concrete replay
are separate claims. Replay checks the supplied initial state, inputs, guards,
updates, frames, observations and violation in its supported fragment. An
unsupported exact value or evaluation error cannot count as a successful replay.
Supplying rational values for replay does not permit rational-only search over
mathematical reals. A simulation with incomplete parameter search cannot certify
deadlock merely because its samples find no enabled command.

**TRUST-1 — Contract.** Abide's production Rust implementation, SMT encodings,
solver results, independent replay and separate formal models are distinct
parts of the assurance argument. Formal results about a modeled core do not
prove the Rust parser, lowering or solver bridge. External `by "file"` references
currently record provenance and admission; they do not run a proof checker.

## Conformance map

The listed regressions supply executable evidence for the stated slices, not a
proof of every implementation path. Negative controls must preserve the input
scope and require an actual failing verdict or rejected corrupted witness.

| Rules | Implementation and regression evidence |
| --- | --- |
| Grammar and names | [Lexer](../crates/abide-syntax/src/lex.rs), [parser](../crates/abide-syntax/src/parse/mod.rs), [syntax tests](../crates/abide-syntax/src/parse/tests.rs) |
| TYPE-1/2 | [Records](../crates/abide/tests/record_values.rs), [uniform updates](../crates/abide/tests/uniform_updates.rs) |
| TYPE-4 | [Slices and element membership](../crates/abide/tests/collection_type_diagnostics.rs), [concrete evaluation](../crates/abide/src/simulate.rs) |
| NUM-1/2, RESULT-2 | [Integers](../crates/abide/tests/exact_integers.rs), [integer execution](../crates/abide/tests/exact_integer_runtime.rs), [reals](../crates/abide/tests/real_literals.rs), [replay controls](../crates/abide-verify/src/verify/tests/witness_replay.rs) |
| NUM-3 | [Float comparisons, replay and folds](../crates/abide/tests/float_semantics.rs) and [rounded remainder controls](../crates/abide/tests/float_remainder.rs) |
| NUM-4 | [Word operations, bounds, scenes and replay](../crates/abide/tests/bitvectors.rs) |
| NUM-5 | [Conversion and strictness checks](../crates/abide/tests/bitvectors.rs), [wire-format proofs](../examples/bitvectors/wire.ab) |
| CORE-3, EXEC-1/2 | [Imperative helper bridge](../crates/abide/tests/imperative_system_helpers.rs), [recursive contracts](../crates/abide/tests/escrow_contracts.rs), [nested recursion](../crates/abide/tests/nested_recursion.rs) |
| STATE-1/2 | [Sequence transitions](../crates/abide/tests/sequence_state.rs), real/replay tests above; general initialization resolution gaps remain documented in capabilities |
| TRACE-1 | [Terminal prefixes](../crates/abide/tests/terminal_prefix.rs), [temporal checks](../crates/abide/tests/sequence_temporal.rs), [complete finite VM comparisons](../crates/abide/tests/vm_finite.rs) |
| TRACE-3 | [Edge, stutter, zero-depth and postcondition checks](../crates/abide/tests/operation_contracts.rs), [ledger](../examples/ledger.ab) |
| SCOPE-1 | [Symbolic deposits, imported guards, multi-system targets and store populations](../crates/abide/tests/system_induction.rs) |
| RESULT-1, TRUST-1 | [Failure categories](../crates/abide/tests/scene_error_categories.rs), [proof scopes](../crates/abide/tests/proof_scopes.rs), [verifier tests](../crates/abide-verify/src/verify/tests.rs) |
| Experimental execution route | [Finite safety acceptance](../crates/abide/tests/finite_bmc.rs), [core replay](../crates/sequent-core/tests/replay.rs); Bool/fieldless-enum restrictions remain in force |
| VM preservation | [General contracts and mutations](../crates/abide/tests/vm_full_run.rs), [22-fixture gate](../tools/check_vm.py); fixture agreement alone is not a general VM proof |

## Verification pipeline and formalization boundary

The production pipeline has separate stages. Each stage needs its own
correspondence argument; a proof about one stage does not discharge the others.

| Stage | Current source | Required preservation claim |
| --- | --- | --- |
| Source to AST | [Syntax](../crates/abide-syntax/src/parse/mod.rs) | Tokens, binding powers and declaration/expression structure match the grammar. |
| Resolution and checking | [Semantic analysis](../crates/abide-sema/src/elab) | Names, scopes, types and contracts are retained; unsupported constructs cannot acquire a guessed meaning. |
| Lowering | [IR lowering](../crates/abide-ir/src/ir/lower) | State, call domains, updates and obligations survive translation. |
| Obligation inventory | [Obligations](../crates/abide-verify/src/verify/obligation.rs) | Required prerequisites and termination obligations are neither omitted nor assumed proved. |
| Transition encoding | [Transition plans](../crates/abide-verify/src/verify/transition.rs) | Initialization, scope, frames, enabledness, terminal prefixes and requested trace depth match the source model. |
| SMT terms and backend adapters | [SMT layer](../crates/abide-verify/src/verify/smt.rs) | Sorts, operations and definedness retain meaning on the selected backend; unknown/error is not SAT or UNSAT. |
| Inductive and IC3 reasoning | [Theorem verification](../crates/abide-verify/src/verify/theorem), [IC3](../crates/abide-verify/src/verify/ic3.rs) | Initial and inductive obligations justify the reported invariant for the stated model. |
| Finite exploration and replay | [Explicit engine](../crates/abide-verify/src/verify/explicit.rs), [finite route](../crates/abide-verify/src/verify/finite_bmc) | Closure requires completeness; a supplied witness is checked independently against supported source execution. |
| Worker execution and reporting | [CLI worker](../crates/abide/src/solver_worker.rs) | Resource limits, cancellation and process failures preserve completed evidence and inconclusive status. |

Separate Agda artifacts model a binder-safe expression core, typed partial
surface translation, stores, traces, fairness and selected verification
encodings. Their import closure, premises, supported syntax and translation
relation determine what the theorems establish. This draft does not claim that
those artifacts cover every current production construct or certify Rust,
Z3/CVC5, IC3 or the reporting layer. A full formal conformance map must connect
individual rule IDs above to exact theorem statements and executable translation
checks, including their assumptions. Archived grammars and comparison examples
are evidence for their own scopes, not substitutes for that correspondence.

## Completing and evolving the definition

Edition 0 is incomplete: the grammar coverage table identifies productions not
yet transcribed; full static judgments, desugarings and transition/proof rules
remain to be formalized. Open decisions include workflow composition,
shadowing, temporal assertion contexts, numeric value identity, and
parameterized-type substitution. They cannot be resolved by relabeling current
implementation behavior as intended semantics.

An extension should first show why existing types, functions, records, variants,
refinements or library operations cannot express it. Its proposal must identify
syntax and desugaring, binding/type rules, mathematical or operational meaning,
definedness, supported verification/execution routes, trust boundaries and
positive/negative conformance examples. A new backend must preserve those rules
or report unsupported. A new keyword or primitive is not justified merely by a
backend convenience.

Future proof-language work needs explicit judgments, induction principles,
proof terms and a checked kernel/translation boundary. This draft reserves no
new syntax for those features and makes no claim that they already exist.

## Operation syntax migration (29 November 2026)

An operation written with `= { ... }` takes one atomic step. Plain operation
braces introduce an interleavable body. A simple statement ends in `;`.
Compound control statements and final value expressions follow the exceptions
in the grammar. `when` determines whether an operation is enabled. A caller
must establish `requires`; a reached false precondition reports a contract
fault. The runnable examples and tutorial use this syntax.
See the [grammar](grammar.md#statement-termination-and-value-blocks) and
[process verification limits](capabilities.md#system-verification-with-interleavable-operations).

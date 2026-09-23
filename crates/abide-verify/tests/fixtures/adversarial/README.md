# Adversarial verifier fixtures

`manifest.json` pins expected CLI outcomes, verification mode, depth, intended
store scopes, guarded issue IDs and required evidence. The CLI runner lives in
`crates/abide/tests/adversarial.rs` and is part of the default workspace tests:

```sh
cargo nextest run --workspace -E 'test(adversarial_corpus_has_exact)'
```

The seed cases cover a fixed one-order approval workflow and finite initial
values. `approval_faulty.ab` changes the approval assignment to false. The fault
is unreachable at depth one and reachable at depth two. Every counterexample
must have successful replay, the expected transition count and a trace artifact
with one more state than transitions. A failure exit alone is never sufficient.

`nondet_replay.ab` extends the corpus with a legacy-route regression: ordinary
verification finds a newly created high-priority task, and replay must validate
it even when inactive entity placeholders differ between backends. Its fair
command assumption preserves the original reproducer's symbolic route. The
manifest pins that assumption and the one-transition counterexample exactly.
Dynamic creation, integer state and fairness in this regression are outside the
first fixed-store fragment; they do not expand the new route's contract.

`nondet_creation.ab` removes the fairness assumption and pins the same
one-transition, replay-confirmed violation in both default and bounded-only
modes. The relational creation encoder must decline omitted fields without a
concrete default instead of silently removing possible creation steps.
`concrete_creation.ab` supplies the omitted values and keeps the safe twin on
the relational RustSAT route. Unit tests also preserve implicit allocation
identities. These are legacy-route regressions, outside the fixed-store contract.

Replay compares active values, slot identities, membership and field schemas.
Inactive placeholder values are immaterial. Allocation annotations may be
omitted only alongside a matching concrete successor; false annotations and
missing choose bindings remain invalid. Dedicated unit tests also reject
fabricated active slots, missing fields and corrupted transitions.

`choose_replay.ab` forces creation of a ticket, a choose-based close, then
creation of a high-priority task. Both verification modes must produce a
three-transition counterexample that passes strict replay. Symbolic witness
generation recovers omitted choices from operational successors matching the
command, parameters and complete next state. This recovery is limited to the
explicit evaluator's supported fragment; replay still rejects a witness with
missing or incorrect choose bindings. Unit tests pin selection of a nonzero
slot when multiple entities are eligible, metadata preservation, and rejection
of mismatched commands, parameters and successor states.

`extern_replay.ab` requires a replay-confirmed counterexample in default and
bounded-only modes. A caller invokes two extern commands, one with alternative
boolean return values. Extern calls appear as `saw` observations with concrete
arguments, not scheduled atomic steps. Replay executes call-only outcome clauses,
checks their effects and compares observations regardless of declaration order.
Tests require both return alternatives to replay and reject missing, altered,
duplicate or spontaneous observations. This covers finite state assertions and
supported concrete call arguments; it does not certify temporal `saw` properties
or unrestricted extern return expressions. Backend routing is unchanged.

`loop_index_assignment.ab` is exercised by the separate `loop_assignments` CLI
test because it checks function contracts rather than bounded verify blocks.
The indexed write must return `unprovable` with the specific unsupported-target
diagnostic. Removing that write leaves a supported counter loop whose correct
contract proves and whose false contract fails. Direct unit tests independently
check the modified-variable scanner and loop executor: indexed and field targets
must be rejected in plain bodies, blocks, declarations, both branches and nested
loops. These tests guard the existing rejection boundary; they do not add support
for assigning through collections or record fields.

Bounded positive cases require `checked`, the exact depth and the bounded
explicit-search method. A proof, timeout, unsupported result, missing result or
unrelated fallback does not pass. The manifest's scopes describe fixture input;
they are not a claim of structured scope disclosure in current reports.

Keep valid/faulty twins together. Add both directions when fixing semantics;
do not broaden expected outcome sets to make a failing case pass. This is a seed
corpus, with broader numeric, external-call, proof and replay coverage still due.

`extern_parameters.ab` is exercised separately by `extern_observations.rs`.
Its paired assertions require a reachable caller effect and correct `saw`
arguments for distinct extern commands. Variants cover source parameter renaming,
different extern systems, caller parameter names, a selected entity's argument,
and multiple `may` outcomes. These tests pin verdicts and observation semantics;
they do not certify extern counterexample replay. Repeated-call variants now
require exact `UNPROVABLE` results with a specific multiplicity hint in both
bounded-only and default modes: equal/different arguments, forwarding commands,
bound return values, `choose` bodies and `for` repetition. Valid twins retain
alternative `may` outcomes and chosen slots, plus a single-slot `for` call.
The multiplicity check is conservative about guards and store capacity; it does
not implement multiple observations of the same command in one atomic step.

`extern_fire.ab` keeps two externs with formerly colliding names in scope:
`Gateway_mail::send` and `Gateway::mail_send`. The CLI requires a reachable
caller effect, the correct observation, and silence for the blocked call and
initial stuttering. Renaming the first system must preserve both verdicts.
`command_fire.ab` is an ordinary-command reachability control; solver-level
tests additionally pin independent command and clause fire indicators. All
these fixtures run through `extern_observations.rs`.

`exact_real_literals.ab` is exercised by the `real_literals` CLI tests with Z3
and cvc5. Its function contract checks tiny decimals, seventh decimal places,
and values beyond binary64 integer precision. The false-contract twin must fail.
The suite also checks exact JSON IR strings, explicit range diagnostics, and
bounded counterexample replay of real comparisons over Boolean state. Real
state fields and real arithmetic in explicit replay remain unsupported; that
boundary must not be mistaken for successful replay.

`float_state.ab` is exercised by `float_semantics` through the actual CLI. The
bounded Z3 run must return `checked` for binary64 rounding and `counterexample`
for its false twin; `unprovable` cannot pass either assertion. Variants cover
entity/system state, command/action parameters, extern arguments, tiny literals,
NaN storage, signed-zero witnesses and forced-cvc5 rejection. Explicit float
evaluation and replay reject rather than reinterpret values as exact reals.
Default-mode counterexample probes supplement this bounded coverage; they do not
certify the legacy CHC, aggregate or collection paths.

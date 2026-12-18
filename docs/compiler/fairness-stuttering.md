# Fairness And Stuttering Semantics

This note records the implementation contract for fairness and stuttering
across the current verifier surfaces.

## Assumption Defaults

| Construct | Default stutter | Fairness default |
| --- | --- | --- |
| `verify` | on | no fair commands |
| QA semantic temporal query | on | no fair commands |
| `theorem` | on | no fair commands |
| `lemma` | on | no fair commands |
| auto-verified `prop` | on | no fair commands |

`verify`, `theorem`, `lemma`, and auto-verified `prop` declarations use
stuttering by default because obligations are interpreted over TLA-style
behaviors unless the user writes `assume { no stutter }`.

QA semantic temporal queries are lowered to synthetic `verify` blocks, not
synthetic theorems. They therefore inherit the same default stuttering behavior
as `verify`.

## Deadlocks Without Stuttering

With `no stutter`, a deadlock is a reachable state with no legal successor, even
when another branch can continue. At bounded depth `k`, states before the
frontier require a successor; the state at depth `k` does not. A reported deadlock
step is the number of transitions in its witness, not its position in a search
queue. Safety checks include shorter terminal prefixes and the initial state.

The explicit-state backend checks this directly. Z3 bounded checking searches
for a reachable prefix whose endpoint has no extension, quantifying over all
successor-state and transition-choice variables. This symbolic probe currently
supports quantifier-free transition formulas without uninterpreted functions.
Unsupported formulas and inconclusive probes produce `UNPROVABLE`; they do not
establish deadlock freedom. The corresponding general symbolic probe is not yet
supported by cvc5. Finite explicit-state checking and the existing initial-state
deadlock check remain available on that route.

## Reporting Contract

Evidence-bearing verification results and machine-readable reports should expose
the effective assumption set: stutter mode, weak fair commands, strong fair
commands, and whether fairness is per command or per finite command/argument
tuple. Liveness diagnostics should show these assumptions because they determine
whether an infinite behavior is a real counterexample, a stuttering extension,
or excluded by fairness.

## Fairness Strength

`fair System::command` is weak fairness: if the command is continuously enabled
from some point onward, it must eventually fire.

`strong fair System::command` is strong fairness: if the command is enabled
infinitely often, it must eventually fire.

If the same command is listed as both weak and strong fair, normalization keeps
only the strong-fair obligation.

`fair* System::command` is the conjunction of two separate obligations: the
start fairness of `fair System::command`, and fairness for the next enabled step
of each live invocation of the command (nested invocations included). The
start component lowers into `weak_fair`/`strong_fair` exactly as `fair` does;
the step component lowers into `process_fair` with target `step`. For an atomic
command the step component is dropped, so `fair*` and `fair` lower identically.
Normalization keeps the strongest strength separately per component, and the
components are never merged into one obligation over "a start or a step": new
starts must not discharge a live invocation's step, and a reported cycle is
validated per invocation, so a sibling with identical content does not serve a
starving invocation.

A qualified starred target can name a process called transitively by a bound
system. For example, if only `Job` is bound and `Job::run` calls
`Worker::work`, `fair* Worker::work` schedules enabled steps of each live
child. Only `Job` can start a root invocation. A child waiting permanently
on a disabled operation can therefore violate `assert returns Worker::work;`
even under strong fairness. An unreachable target is rejected.

Parameterized fair commands use per-tuple fairness (not yet supported on the
process route, where it is reported as unsupported). The fairness obligation is
checked for each finite `(command, args)` tuple that the backend can enumerate,
not just for the command name as a whole.

## Lemma Reuse

A lemma can be used in a theorem only when the theorem's assumptions imply the
lemma's assumptions:

- A theorem with stutter enabled cannot use a lemma proven with stutter disabled.
- A theorem with stutter disabled can use a lemma proven with stutter enabled.
- A lemma requiring strong fairness requires the theorem to provide strong
  fairness for the same command.
- A lemma requiring weak fairness can be satisfied by either weak or strong
  fairness in the theorem.

## Backend Responsibilities

Backends that support temporal reasoning must preserve the effective
`AssumptionSet` from IR:

- Explicit-state checking uses the IR `stutter`, `weak_fair`, `strong_fair`, and
  `per_tuple` fields directly.
- Lasso BMC enumerates entity slots for entity-only tuples. For commands
  mixing entity, `int`, `bool` or `real` inputs without additional parameter
  restrictions, it can quantify over tuples instead. A tuple counts as
  enabled only while its entity arguments are active. Other symbolic
  argument domains are unsupported on this route. A bounded result alone
  does not establish that any fair cycle exists at the requested depth.
- Relational bounded verification does not currently support fair commands; it
  must decline those obligations so another backend can handle them or report a
  precise unsupported result.
- External TLC oracles must not add stronger fairness than the matching Abide
  `assume { ... }` block. When an Abide check explicitly opts into
  `no stutter`, a TLC model may use an explicit real-transition fairness
  approximation only to rule out infinite synthetic stuttering before the target
  condition is reached.

## Oracle Fixture Contract

Liveness fixtures must distinguish bounded smoke coverage from temporal
fairness oracles. A bounded `CHECKED` result under default stutter and no fair
commands only says that the bounded backend did not find a counterexample in
the explored prefix; it is not an unbounded progress guarantee.

Fixtures that are intended to validate liveness semantics should either:

- include a matching fairness assumption and expect the property to hold, or
- intentionally omit the required fairness and expect a liveness violation.

External parity suites use their manifest expectation only to pin the external
tool's own expected result. Abide results are then compared against the external
tool result, not directly against the manifest answer key. For parameterized
commands, hand-written TLC models should represent per-tuple fairness by
splitting each finite command/argument tuple into a separate action and applying
the corresponding weak or strong fairness obligation to each action.

# Finite verification contract port

Reference: local sequent-py commit `851ae915dc627b8af01943ebbf0ad3c2f465fc58`.

This slice ports the status/verdict and bounded-outcome boundary from
`solve/outcome.py` and `solve/types.py`. The table checks correspond to
`tests/test_outcome.py` and `tests/test_verdict_soundness.py`; compile-fail
examples additionally enforce the bounded constructor boundary in Rust.

The upstream coarse scheduler verdict groups trusted admission with proof.
The fine `Status::Admitted` is preserved and `is_verified_proof()` is false for
admission. Reporting and assurance consumers must retain that distinction.
Checked, incomplete, unsupported/unprovable, unknown, timeout, skipped and
error statuses are never proofs. Evidence, provenance and depth survive
bounded-to-general conversion without reinterpretation.

The outcome slice alone did not implement a validated IR or execution contracts.
Its provenance and evidence parameters are opaque; constructing an outcome
does not validate a witness. The finite input slice below adds structural validation. The execution and
explicit bounded route described below add engine execution and witness replay;
existing routes remain the default.

## Finite input validation

The first typed input slice follows `ir/item_validation.py`, `ir/subject.py`,
`ir/expr_typecheck.py` and `tests/test_item_validation.py` at the same pinned
revision. `finite::Item::new` is the only constructor of immutable validated
inputs. It checks the entire specification before execution: enum domains and
literals, declared variable references, Boolean predicates and connectives,
equality and assignment sorts, and unique simultaneous assignment targets.
Validation is structural; a false invariant or inconsistent initialization is
still well formed and must be handled by the eventual backend.

Deliberate first-fragment restrictions: Boolean and fieldless-enum variables,
state predicates, invariant goals and deterministic guarded updates only.
Updates read the prestate together and unassigned variables retain their value.
The model records whether stuttering is permitted. IDs are declaration indices;
labels are display metadata, so equal labels do not alias distinct IDs. Enum
variants likewise use positional identity. No assumptions, fairness, temporal
goals, parameters, numeric domains or refinement obligations can be represented
here. Lowering must explicitly reject unsupported source constructs.

The generic provenance payload is preserved exactly but is not independently
certified by this crate. Domain declarations determine the finite state space;
source entity capacities and locations belong to adapter provenance.
The public acceptance test rejects an ill-sorted update before a test backend
can be invoked. Inner controls cover invalid domains/references, duplicate
writes, distinct enum sorts and errors hidden under constant connectives.
Empty Boolean connectives and the zero-variable state space remain legal.

## Execution and early bounded route

The narrow execution boundary adapts the pinned upstream engine/backend, budget,
cancellation and bounded-checking responsibilities to Rust's validated `Item`.
This is a first-fragment port, not API or backend-portfolio parity. `Engine`
creates an attempt-local `Session`; `Backend` consumes the immutable item and
returns a typed bounded outcome or an explicit `RunError`. `Budget` separates
per-check and overall deadlines. Shared cancellation consumes callbacks once,
allows registration races and never executes callbacks under its mutex.

`Bmc` checks initialization satisfiability, then every invariant prefix from zero
through the requested depth. With no stuttering it checks deadlocks before each
extension; it makes no deadlock claim beyond the frontier. Updates are
simultaneous, untouched variables are framed, and enum domains constrain every
frame. It cannot construct an unbounded proof. Unknown, errors, inconsistent
initialization, timeout and cancellation never become `Checked`.

Every decoded counterexample/deadlock must pass independent concrete replay of
initialization, domains, guards, updates, frames, step identity and final claim.
Tests include a separate exhaustive Boolean solver, corrupted witnesses, and a
512-model two-state enumeration oracle against the production Z3 adapter.

Abide's opt-in `verify --finite-bmc` uses the existing obligation scheduler and
CLI worker supervisor. The host adapter uses the existing SMT facade, retains
obligation IDs/source spans/store capacities and converts validated traces into
operational evidence. Counterexamples additionally require existing source-level
replay. Declaration validation runs before scope expansion, including capacity
zero. Unsupported source forms are errors with no legacy fallback. The accepted
source fragment and its restrictions are documented in `docs/cli.md`.

The core has no native solver or host dependencies. Z3 cancellation is currently
cooperative around solver checks; native timeout interruption uses the existing
SMT facade. Hard wall/native-fault isolation belongs to the CLI supervisor.
Library/LSP/QA process isolation remains separate work; this port does not claim
that cancellation can forcibly interrupt arbitrary native code. Full upstream
engines, temporal/proof backends and general source lowering remain later port
work. No default route is switched.

# Outcome contract port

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
does not validate a witness. The finite input slice below adds validation only.
No Abide CLI or library route uses it yet. Those contracts and route integration
remain separate prerequisites, including independent witness replay. The
existing worker supervisor and obligation infrastructure are to be reused.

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
source entity capacities and locations will belong to adapter provenance.
The public acceptance test rejects an ill-sorted update before a test backend
can be invoked. Inner controls cover invalid domains/references, duplicate
writes, distinct enum sorts and errors hidden under constant connectives.
Empty Boolean connectives and the zero-variable state space remain legal.

This slice supplies input validation, not an execution engine or evidence
checker. The Backend/Engine, budget/cancellation, scope-reporting and independent
witness-replay contracts remain pending. No CLI route is switched.

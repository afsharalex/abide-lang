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

This dependency-free crate does not yet implement an IR, validated Item,
backend/engine interface, budget or cancellation. Its provenance and evidence
parameters are opaque; constructing an outcome does not validate a witness.
No Abide CLI or library route uses it yet. Those contracts and route integration
remain separate prerequisites, including independent witness replay. The
existing worker supervisor and obligation infrastructure are to be reused.

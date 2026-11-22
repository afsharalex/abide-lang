# Shared stack VM regression corpus

This corpus preserves the mathematical VM contract and shared run/reset/replay
cases from the November 2026 language comparison. `provenance.json` records the
original source hashes. `SPECIFICATION.md` defines observations, integer semantics,
and the distinction between examples, bounded analysis, and general proofs.

From the repository root, run:

```sh
ABIDE=/path/to/abide python3 tools/check_vm.py
```

Reports default to `target/vm-conformance`; `VM_REPORT_DIR` overrides that path.
The runner checks helper contracts, whole-machine checks, and all 22 fixtures.
It exits nonzero on missing or unsuccessful results. Unsupported features,
unknowns, timeouts, and admissions never count as passing fixtures.

The imported model uses a top-first stack; public observations in `cases.json`
are bottom-first. Generation reverses only that representation. Reset/replay
scenes use a system-command adapter for the entity actions. This corrects the
original runner's unsupported direct scene invocation without changing reset
semantics. Large integers are emitted directly, without an arithmetic workaround.

Passing this regression gate alone does not establish general run refinement or
arbitrary-input termination. Those guarantees require separate proofs. The
comparison's Viper model supplies exact general run contracts and termination;
TLA+ supplies exhaustive configured finite-state checks; Alloy supplies bounded
lasso checks and a deliberate unfair-termination counterexample. Evidence must
state which guarantee was established and under which bounds and assumptions.

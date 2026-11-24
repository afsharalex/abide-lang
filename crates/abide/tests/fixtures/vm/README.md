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
`VM_SOLVER` selects a solver (default `z3`); `VM_TIMEOUT` sets each verification
budget in seconds (default `5`). The current full-corpus acceptance run uses
`VM_SOLVER=cvc5 VM_TIMEOUT=15`. The report records the actual commands and verdicts.
The runner checks helper contracts, whole-machine checks, and all 22 fixtures.
It exits nonzero on missing or unsuccessful results. Unsupported features,
unknowns, timeouts, and admissions never count as passing fixtures.

The imported model uses a top-first stack; public observations in `cases.json`
are bottom-first. Generation reverses only that representation. Reset/replay
scenes use a system-command adapter for the entity actions. Generated events
are explicitly ordered, so reset precedes replay and ticks follow program order. This corrects the
original runner's unsupported direct scene invocation without changing reset
semantics. Large integers are emitted directly, without an arithmetic workaround.
`identity id` exposes the machine's owning identity; the imported `id: identity`
declaration denoted an unconstrained reference under the current language rules.

Passing this regression gate alone does not establish general run refinement or
arbitrary-input termination. `full_run.ab` supplies those separate proofs over
immutable snapshots: the imperative loop returns exactly the recursive execution
result, with a decreasing measure, preserved program, and exact reset/resume
contracts. The `vm_full_run` CLI tests check these obligations on Z3 and CVC5 and
require a counterexample for a mutation that discards the final stack/output.
These proofs use the helper definitions in `vm.ab` and no admitted claims.

`vm_finite` checks all 585 programs of length 0–3 over Push(-1), Push(0),
Push(1), Add, Sub, Pop, PrintTop and Halt. It compares every reachable state
and edge with an independent bottom-first VM: 1,611 single-run states and
1,683 interactive states with arbitrary reset/resume. Those counts match the
TLA+ comparison configurations. Four named initializations also match their
reference graphs. The production verifier proves fair single-run termination
and safety by complete graph closure, without a trace-depth cutoff. Negative
controls require liveness counterexamples without fairness and with arbitrary
resets, even when ticks are fair. This scope does not cover Alloy's wider
five-bit Push range; that comparison remains a separate gate.

The comparison's Viper model supplies exact general run contracts and termination;
TLA+ supplies exhaustive configured finite-state checks; Alloy supplies bounded
lasso checks and a deliberate unfair-termination counterexample. Evidence must
state which guarantee was established and under which bounds and assumptions.

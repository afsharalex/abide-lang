# Testing and verification gates

Use two levels of checks to keep the edit loop short without removing the
independent reference comparisons. Keep Outside-In BDD/TDD for repairs: reproduce
the problem with an outer acceptance test, observe a semantic failure, add any
necessary inner regressions, then obtain inner and outer success. A parser or
setup error is not evidence that the intended semantic defect was reproduced.

## Fast iteration

From the language repository:

```sh
just test-fast
# Equivalent:
bash tools/ci_quality.sh --fast
```

The gate runs library tests and the small `cvc5_migration`,
`atomic_computation` and `example_requirements` integration binaries with
`--workspace --lib --test cvc5_migration --test atomic_computation --test example_requirements --locked`, preserving Cargo workspace
feature unification. The native lifecycle regression checks child-process exit
after malformed native calls and cache teardown; exact-computation controls
exercise the same imperative algorithm in proofs and transitions, including
negative outcomes and incomplete-loop rejection. Workflow controls preserve
realistic command chains, mutation sensitivity and their original deadlines. On macOS, native children use
GuardMalloc to expose invalid accesses to freed memory. It includes the facade, core, syntax, semantic
analysis, IR, QA, witness and finite-engine libraries, plus selected verifier
tests for contracts, loops, collections, recursion, scenes, temporal checks,
solver errors, unsupported encodings, counterexample replay and mutations.
It retains a small independent exhaustive comparison over 512 Boolean transition
models. It does not enumerate the complete VM comparison input families.

[The selection manifest](../tools/iteration-tests.json) records the filter and
mandatory controls with their purposes. Before running, the gate reads nextest's
actual inventory. Missing, renamed, ignored or filtered mandatory tests fail the
gate, even if other tests would pass. Discovery and execution use the same filter
and ignore configured default filters. Broad selections include new tests in the
selected areas automatically. Review a manifest edit as a coverage change;
renaming a mandatory test requires updating its entry, not deleting the control.
The gate explicitly selects non-ignored tests and disables retries so an initial
failure cannot be hidden by a later successful retry.

The selected tests retain their existing verdict assertions. A required proof
must prove; a required counterexample must be a counterexample, and the replay
controls require validated traces or rejection of corrupted traces. Unknown,
unsupported, timeout and admission do not substitute for these expected results.
Both native solver families are exercised by the failure controls; this is not a
claim that every test runs through both backends.

The gate writes `iteration-gate.json` in `CARGO_TARGET_DIR` (or `target`). It records
the selected test identities, manifest hash, commands, worker limits, exit status
and elapsed times. A previous success is replaced before discovery. Override the
receipt location with `--fast --report path/to/receipt.json`.

The `build-and-discover` time includes compilation and discovery. The `test-run`
time includes the warm build check, discovery and execution; it is not pure solver
time. The nextest summary reports test execution separately. On one development
machine the initial selection ran 1,496 tests in about 18 seconds of execution
with a warm cache and one worker. Cold builds can take substantially longer.

Defaults are two Cargo build jobs and one fast test worker. Existing `CARGO_HOME`
and `CARGO_TARGET_DIR` settings are preserved. Set positive `CARGO_BUILD_JOBS` and
`ABIDE_TEST_THREADS` values to adjust concurrency to available CPU and RAM. The
macOS native debug-tool setup is retained.

Fast success means this subset passed. It does not cover every integration,
LSP/CLI/process-isolation, numerical, proof-engine or large-example path. Add the
affected integration tests when working on those areas; use workspace-unified
nextest filters rather than changing the package feature graph. Changes to the
gate itself also require `python3 -m unittest discover -s tools -p 'test_*.py'`.
On macOS, prepend `$PWD/tools/macos` to `PATH` for that standalone tooling
command, as the milestone script already does.

## Milestones

```sh
just check-milestone
# Equivalent; no arguments also select this mode:
bash tools/ci_quality.sh --milestone
```

Run this gate before integration or release, and when completing a batch that
changes solver bindings, encoders, proof composition, transitions, execution,
numbers or collections. Run it when changing the exhaustive reference checks
themselves. Do not defer an affected soundness check merely because the fast
subset is green.

The milestone route preserves formatting, workspace compilation, strict Clippy,
Python tooling tests, all default workspace tests, doctests, ignored-test
inventory, static fallback audit and strict induction smoke tests. The full test
selection has no iteration filter: it includes general VM proofs, semantic
mutation controls, all 585 TLA-family programs and all 22,300 Alloy-scope inputs.
It builds a fresh CLI and checks the 22 VM fixture scenes on Z3 and CVC5
with a 15-second solver deadline. Each run checks the named proof, bounded
check and scene verdicts, including the symbolic sequence-tail proof.
The receipts are saved separately under `$CARGO_TARGET_DIR/vm-conformance/`
(or `target/vm-conformance/` by default). The milestone then runs
the scheduler and process example checks. The default test worker limit is two;
the strict proof smokes remain serial. Scheduled CI proof campaigns remain
additional checks with their existing budgets.

Keep the same locked Cargo workspace for the full run, ignored inventory,
fallback audit and induction checks. For a focused rerun, narrow discovery
with a nextest binary filter before selecting individual tests. For example,
to rerun the finite VM comparisons after a full build:

```sh
cargo nextest run --workspace --locked --ignore-default-filter \
    -E 'binary_id(=abide::vm_finite)' --no-tests fail --test-threads 2
```

Cargo still checks source freshness on every invocation. Even a comment in a
shared crate can invalidate dependent test executables. Compare Cargo's
`Finished` build time with nextest's `Summary` execution time separately.
After an edit, rerun the complete milestone before accepting the new tree.

These VM comparison tests execute Rust independent-reference comparisons;
they do not launch Alloy. Agda is not invoked by this language quality script.
Keep existing external proof and oracle artifacts. If a semantic change affects
their correspondence, update that evidence or explicitly mark it stale rather
than claiming that an earlier result covers the new language behavior.

The fast route changes the frequency of checks, not the meaning of verification
results or the bounds, fairness assumptions, expected verdicts and mutation
controls in the full gate. No finite set of regression tests proves the entire
implementation sound.

### Native Z3 inputs

The locked build uses `z3` 0.25.0, `z3-sys` 0.14.2 and `z3-src` 504.1.0
(native Z3 5.4.1), with the `vendored` feature. CMake builds a static solver
library from the source package checked by Cargo's lockfile. No installed Z3
library or executable is required by the resulting CLI. Keep Cargo build jobs
bounded, for example `CARGO_BUILD_JOBS=2`, during the initial native build.

The local binding patch retains native sequence extraction for symbolic tails.
Its provenance is in `vendor/z3-rs/ABIDE-PATCH.md`. The historical `vendor/z3`
tree is not a build input. Do not set `Z3_SRC_SOURCE_DIR` for a normal locked
build: it overrides the pinned source. The old `Z3_SYS_BUNDLED_DIR_OVERRIDE`
setting is no longer used.

Native pop, parameter and datatype errors are propagated through the checked
backend boundary. Static linking does not make solver calls interruptible:
hard CLI deadlines still rely on killing supervised child processes. Embedding,
LSP and QA callers do not yet share that process-isolation guarantee.

### Native CVC5 inputs

Run `python3 tools/prepare_cvc5.py` once before Cargo on macOS or Linux
(arm64 or x86_64). It provisions the pinned CVC5 1.4.2 static archive under
`.native/cvc5`, verifies its upstream SHA-256, and retains its license and a
file manifest. Later invocations hash the installed files and compare them to
both the local manifest and a separately pinned digest of the original file
inventory. For offline builds, pass
`--archive /path/to/cvc5-<platform>-static.zip`; the same checksum is required.
An existing mismatched installation is rejected, not overwritten. Cross builds
must select a matching `--platform` and C/C++ toolchain explicitly.

The Rust bindings are pinned to `cvc5`/`cvc5-sys` 0.6.1. The release archive,
including headers, overrides their source-build default. No installed CVC5
version is needed to run the resulting executable. Platform C/C++ runtimes
still follow the operating system's deployment requirements. Library/LSP
callers do not gain a hard deadline from static linking: the CLI's supervised
worker process enforces its deadline by termination, independently of native
solver cancellation support. In-process CVC5 synthesis remains opt-in.

### Standalone distribution checks

The milestone validates the native inputs before compiling. It rejects solver
source overrides and alternate CVC5 paths. It sets the CMake job limit from
`CARGO_BUILD_JOBS` and uses only the prebuilt CVC5 archive. Missing inputs stop
the gate. Run `python3 tools/prepare_cvc5.py` first.

After building the CLI, the gate checks Cargo's static link directives, the
executable's direct dependencies and the runtime versions. It copies just
the CLI to a temporary directory with an empty search path and a fresh home.
Each solver must prove an increment contract and reject an incorrect one with
the expected witness. Worker deadline and native teardown tests run in the
workspace suite. Only the solver libraries are bundled. The OS loader and
platform runtimes still have to be compatible.

The receipt is `abide-native.json` next to the tested executable. It records
the binary hash, toolchain, locked packages, native archives and headers,
runtime dependencies, solver versions and contract outcomes. It includes the
Mach-O deployment target on macOS (`lipo`, `otool`) or the ELF interpreter
and required symbol versions on Linux (`readelf`). It describes this build on
this host. Test the actual release binary on each target before distribution.
For example, from a Bash shell after provisioning the inputs:

```bash
set -eo pipefail
export CARGO_BUILD_JOBS=2 CMAKE_BUILD_PARALLEL_LEVEL=2
python3 tools/check_native.py --inputs
cargo build --release --workspace --bin abide --locked --message-format=json-render-diagnostics |
  python3 tools/check_native.py --binary "${CARGO_TARGET_DIR:-target}/release/abide"
```

Keep the native notices with the distribution review. The Z3 package includes
`z3/LICENSE.txt` and the patched binding has `vendor/z3-rs/LICENSE.txt`.
Review `.native/cvc5/COPYING`, `AUTHORS` and `licenses/` together with the
linked components. These include CaDiCaL, LibPoly, GMP and MPFR. The upstream
notice also references MiniSat and SymFPU. The receipt inventories the build
inputs. It does not provide a redistribution clearance or a complete notice
bundle.

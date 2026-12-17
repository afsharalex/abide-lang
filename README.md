# Abide

> A specification language for executable, verifiable system behavior.

Abide lets you model system behavior formally — then simulate it, check it against properties, and prove guarantees. Specifications are readable enough to guide engineering decisions and precise enough for automated verification.

**Status:** Active design and implementation. Syntax and semantics are evolving. Early feedback is welcome.

## A Taste of Abide

```abide
module Commerce;

enum OrderStatus = Pending | Paid | Shipped;

entity Order {
  id: identity;
  status: OrderStatus = @Pending;
  total: real = 0;

  action pay()
    when status == @Pending
    when total > 0 = {
    status' = @Paid;
  }

  action ship()
    when status == @Paid = {
    status' = @Shipped;
  }
}

system Commerce(orders: Store<Order>) {
  command create_order(total: real)
    when total > 0 = {
    create Order {
      total = total;
    }
  }

  command pay_order(order: Order)
    when order.status == @Pending
    when order.total > 0 = {
    order.pay();
  }

  command ship_order(order: Order)
    when order.status == @Paid = {
    order.ship();
  }
}

verify paid_orders_can_ship {
  assume {
    store orders: Order[0..4];
    let commerce = Commerce { orders: orders };
  }
  assert always all o: Order | o.status == @Paid implies eventually (o.status == @Shipped);
}
```

The shipping requirement above is universal liveness, not merely a claim that
shipping is possible. Running it currently reports **LIVENESS VIOLATION**: after
an order is paid, the model permits stuttering forever. This is an intentional
counterexample example. Do not interpret a bounded `CHECKED` result as a proof
that every paid order eventually ships.

For a small finite example where weak fairness establishes progress:

```abide
system Delivery {
  shipped: bool = false;
  command ship() when not shipped = { shipped' = true; }
}

verify delivery_eventually_ships {
  assume {
    let delivery = Delivery {};
    fair Delivery::ship;
  }
  assert eventually shipped;
}
```

This example is **PROVED** by exhaustive finite-state checking. Removing the
`fair` assumption produces a **LIVENESS VIOLATION**. Fairness is an explicit model
assumption; this small result does not establish arbitrary parameterized shipping
or implementation conformance. See [tested capabilities](docs/capabilities.md)
for the current verification boundaries.

## What Abide Covers

Abide spans five specification layers under one language:

1. **Structural modeling** — Define domain vocabulary with types, records, and algebraic data types. Model stateful objects as entities with fields and defaults.

2. **Behavioral modeling** — Specify state transitions with guarded actions. Compose entities into systems with public commands, queries, predicates, and reusable orchestration.

3. **Temporal modeling** — Assert safety (`always`) and liveness (`eventually`) properties. Explore system behavior with bounded model checking. Construct scenario witnesses with `scene` blocks. Query specifications interactively with the [REPL](docs/repl.md) and [QA language](docs/qa-language.md).

4. **Algorithm verification** — Check function contracts, loop invariants, termination measures, and refinement types using the implemented SMT verification paths. Supported combinations and limits are listed in the [capability matrix](docs/capabilities.md).

5. **Proof boundaries** — Unbounded SMT proofs and explicitly trusted `by "file"` references are implemented. An external reference is an admission, not a checked proof; automatic external proof export and checking remain future work.

## Start Here

- **New to Abide?** Read the [Getting Started](docs/getting-started.md) guide
- **Want the syntax quickly?** See [Syntax at a Glance](docs/syntax-at-a-glance.md)
- **Wondering what a symbol means here?** Look up [operators by context](docs/operators-by-context.md) or [fixed-width words](docs/bitvectors.md).
- **Running the verifier?** See [CLI Reference](docs/cli.md) for `abide verify`, including compact output, `--verbose`, `--debug-evidence`, and report generation via `--report`
- **Evaluating the direction?** Read [Core Concepts](docs/core-concepts.md) and the [Roadmap](docs/roadmap.md)
- **Looking for examples?** See [Examples](docs/examples.md) and the `examples/` directory

## Design Influences

Abide draws directional inspiration from:

- **Alloy** — Lightweight structural modeling and bounded exploration
- **TLA+** — System-level temporal reasoning and state machine specification
- **Dafny / F\*** — Function and algorithm-level contracts with automated verification
- **Agda / Lean 4 / Rocq** — Dependent type theory for deep proof obligations

These are influences on the design, not compatibility guarantees.

## Repository Structure

```
docs/        User-facing guides and references
examples/    Sample Abide specifications
crates/      Rust workspace crates
  abide/     Compiler library, CLI, and integration tests
vendor/      Patched Z3 bindings and historical solver sources
stdlib/      Standard library (planned)
spec/        Language specification notes
```

## Building

Requires the pinned Rust toolchain, Python 3.11 or newer, curl, and the native
C/C++ build tools. CVC5 comes from a checksummed static release. Cargo builds
Z3 from the locked `z3-src` package.

```sh
python3 tools/prepare_cvc5.py
CARGO_BUILD_JOBS=2 cargo build --release --locked
target/release/abide --version
```

The CLI bundles both solvers and uses platform runtime libraries. See
[native distribution checks](docs/testing.md#standalone-distribution-checks)
for linkage, runtime versions and build receipts.

## Validation

The supported compiler and minimum Rust version are **1.97.0**. Rustup selects
the exact version from `rust-toolchain.toml`, including Clippy and rustfmt;
every workspace package inherits the same `rust-version`. Older versions are
not currently validated. Run checks from this repository so local scripts and
automation use the pin. Toolchain upgrades should update both declarations
and pass the quality gates together.

`make check-toolchain` (also available through Just) verifies the pin, required
components, active compiler and all workspace package minimum versions. It
requires Python 3.11+ and runs as part of `make check` / `just check`.

On macOS, builds pack debug information into `.dSYM` bundles. This retains
debugging support while avoiding accumulation of loose object files beside test
executables, which can substantially delay native startup in a long-lived cache.
The quality script selects Apple's `dsymutil` through `xcrun`. If a cross-toolchain
shadows that tool on your `PATH`, use the same narrow tool selection for direct
Cargo commands:

```sh
PATH="$PWD/tools/macos:$PATH" cargo test --workspace
```

Existing caches may need a one-time `cargo clean` after adopting this setting;
`cargo clean -p <package>` can clean workspace packages while retaining expensive
native dependencies. Inspect with `--dry-run` first and avoid cleaning during a
build. No Gatekeeper/XProtect exemption, signature replacement, or test filtering
is required. The quality gate checks repeated macOS builds for loose objects and
verifies that the executable and its usable debug bundle have matching UUIDs.

Fast local validation uses the ordinary bounded test line:

```sh
make check
```

The unbounded proof-backend tests are an explicit gate because they exercise
heavier Z3/CVC5 proof paths:

```sh
make test-unbounded
```

`just test-unbounded` delegates to the same recipe. It runs the named verifier
tests and CVC5 SyGuS integration tests whether regular or ignored, with both
backend opt-ins enabled. Failed tests and empty selections fail the gate.
The two proof lanes run sequentially with one test worker by default.
`make check-strict` finishes ordinary checks before starting them, even with
parallel Make. Avoid running a separate workspace suite at the same time.
IC3's per-query deadline includes time the process spends waiting for CPU.
The recipe builds with workspace features to match the regular test suite and
honors the caller's `RUSTC_WRAPPER`; use `RUSTC_WRAPPER=` to disable a configured
compiler cache. `CARGO_TIMEOUT_SECS` limits each test command (default: 3600).
Pass diagnostic nextest options with `UNBOUNDED_NEXTEST_ARGS`; a filtered run
does not replace the complete gate.

Use `make check-strict` or `just check-strict` before treating proof-backend
changes as fully validated.

Mutation campaigns have a separate runner: `just mutants` lists the lanes,
`just mutants --dry-run core` previews a campaign, and `just mutants core` runs
it. See [mutation testing](tools/MUTATIONS.md) for standalone usage, shards and
resource settings.

## Notes for Early Adopters

- This is not production-ready.
- Syntax, semantics, and file formats may change without notice.
- Issues and design feedback are welcome while the language is still being shaped.

## License

Released under Apache-2.0 with an added Commons Clause condition. See [LICENSE](LICENSE) for details.

## Automated quality gates

[Quality and soundness](.github/workflows/quality.yml) runs on every pushed commit
and pull request. Its required job runs formatting, compilation, strict Clippy,
all default workspace tests and doctests, the ignored-test inventory, the static fallback
audit, strict induction smoke tests, and the 22-fixture VM acceptance gate.
The default tests include exact example and VM semantic mutation controls.
Run the same full milestone gate locally with `just check-milestone` or
`bash tools/ci_quality.sh --milestone` (also the script's default). It builds
a fresh CLI before VM acceptance and runs the scheduler and process examples.

During development, use `just test-fast` or `bash tools/ci_quality.sh --fast`.
This runs a workspace-unified library subset after checking that every mandatory
control is present, selected and not ignored. It does **not** replace the full
milestone gate or certify the exhaustive VM comparison scope. See
[Testing and verification gates](docs/testing.md) for coverage, receipts and
when to run the full checks.

Scheduled and manually dispatched runs additionally execute the opt-in native
proof tests, full fallback soundness gate, and VM/example/worker controls.
Native proof lanes run serially under their existing solver budgets; a timeout,
unknown result, or admission cannot satisfy a required proof assertion.

Repository policy should require **Required quality and soundness** before
integration. Adding this workflow does not configure GitHub branch protection;
the repository owner must enable that required check after its first hosted run.
Scheduled heavy failures require investigation before integration. The local
workflow has been checked, but a cold hosted native build still needs validation.

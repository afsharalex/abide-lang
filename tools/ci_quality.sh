#!/usr/bin/env bash
# Keep workspace feature unification for every Rust test lane.
set -euo pipefail
cd "$(dirname "$0")/.."
export RUSTC_WRAPPER=""
if [[ "$(uname -s)" == Darwin ]]; then
    export PATH="$PWD/tools/macos:$PATH"
fi
export CARGO_BUILD_JOBS="${CARGO_BUILD_JOBS:-2}"
export RUST_TEST_THREADS="${ABIDE_TEST_THREADS:-2}"
case "${1:---milestone}" in
    --fast) shift; exec python3 tools/iteration_gate.py "$@" ;;
    --milestone) if (( $# )); then shift; fi ;;
    *) echo "Usage: $0 [--fast [--report PATH] | --milestone]" >&2; exit 2 ;;
esac
if (( $# )); then echo "Unexpected milestone arguments: $*" >&2; exit 2; fi
if ! [[ "$CARGO_BUILD_JOBS" =~ ^[1-9][0-9]*$ && "$RUST_TEST_THREADS" =~ ^[1-9][0-9]*$ ]]; then
    echo "CARGO_BUILD_JOBS and ABIDE_TEST_THREADS must be positive integers" >&2; exit 2
fi
cargo fmt --all -- --check
git diff --check
python3 tools/check_native.py --inputs
export CVC5_LIB_DIR="$PWD/.native/cvc5/lib"
export CVC5_INCLUDE_DIR="$PWD/.native/cvc5/include"
export CMAKE_BUILD_PARALLEL_LEVEL="$CARGO_BUILD_JOBS"
cargo check --workspace --all-targets --locked
cargo clippy --workspace --all-targets --locked -- -D warnings
python3 -m unittest discover -s tools -p 'test_*.py' -v
cargo nextest run --workspace --locked --ignore-default-filter --test-threads "$RUST_TEST_THREADS"
cargo test --workspace --doc --locked
python3 tools/ignored_tests_inventory.py check
# Keep Cargo's workspace build unchanged. Filter by binary before nextest
# launches harnesses for discovery, then select the individual controls.
cargo nextest run --workspace --locked --ignore-default-filter \
    -E 'binary_id(=abide-verify::static_fallback_audit) & test(verifier_lowering_code_documents_silent_fallback_patterns)' \
    --no-tests fail --test-threads 1
ABIDE_RUN_UNBOUNDED_PROOF_TESTS=1 cargo nextest run --workspace --locked --ignore-default-filter --run-ignored all \
    -E 'binary_id(=abide-verify) & (test(theorem_proved_by_induction) | test(theorem_unprovable_when_not_inductive))' \
    --no-tests fail --test-threads 1
abide_target="${CARGO_TARGET_DIR:-target}"
if [[ "$abide_target" != /* ]]; then abide_target="$PWD/$abide_target"; fi
abide_binary="$abide_target/debug/abide"
cargo build --workspace --bin abide --locked --message-format=json-render-diagnostics |
    python3 tools/check_native.py --binary "$abide_binary"
for solver in z3 cvc5; do
    ABIDE="$abide_binary" VM_SOLVER="$solver" VM_TIMEOUT=15 \
        VM_REPORT_DIR="$abide_target/vm-conformance/$solver" python3 tools/check_vm.py
done
python3 examples/task-scheduler/check.py --abide "$abide_binary"
python3 examples/task-scheduler/processes/check_processes.py --abide "$abide_binary"

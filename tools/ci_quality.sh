#!/usr/bin/env bash
# Keep workspace feature unification for every Rust test lane.
set -euo pipefail
cd "$(dirname "$0")/.."
export RUSTC_WRAPPER=""
if [[ "$(uname -s)" == Darwin ]]; then
    export PATH="$PWD/tools/macos:$PATH"
fi
cargo fmt --all -- --check
git diff --check
cargo check --workspace --all-targets --locked
cargo clippy --workspace --all-targets --locked -- -D warnings
python3 -m unittest discover -s tools -p test_macos_debug_artifacts.py -v
cargo nextest run --workspace --locked
cargo test --workspace --doc --locked
python3 tools/ignored_tests_inventory.py check
cargo nextest run --workspace --locked -E 'test(verifier_lowering_code_documents_silent_fallback_patterns)' --no-tests fail
ABIDE_RUN_UNBOUNDED_PROOF_TESTS=1 cargo nextest run --workspace --locked --run-ignored all -E 'test(theorem_proved_by_induction) | test(theorem_unprovable_when_not_inductive)' --no-tests fail --test-threads 1
ABIDE="${CARGO_TARGET_DIR:-target}/debug/abide" VM_SOLVER=cvc5 VM_TIMEOUT=15 python3 tools/check_vm.py

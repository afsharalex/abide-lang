set shell := ["zsh", "-cu"]

default:
  @just --list

cargo_timeout := env_var_or_default("ABIDE_CARGO_TIMEOUT_SECS", "3600")
fallback_soundness_verify_tests := "verifier_lowering_code_documents_silent_fallback_patterns pure_encoder_rejects_shared_unsupported_ir_corpus slot_encoder_rejects_shared_unsupported_ir_corpus property_encoder_rejects_shared_unsupported_ir_corpus check_scene_block_rejects_shared_unsupported_ir_corpus scene_precheck_rejects_shared_unsupported_ir_corpus action_precheck_rejects_shared_unsupported_ir_corpus ic3_encoders_reject_shared_unsupported_ir_corpus theorem_and_lemma_reject_shared_unsupported_ir_corpus explicit_state_eval_rejects_shared_unsupported_ir_corpus property_encoder_rejects_future_temporal_fallbacks reachable_division_by_zero_is_flagged verify_all_rejects_bare_expr_stmt_action_body liveness_body_division_is_not_silently_checked transition_update_division_by_zero_is_flagged theorem_reachable_division_by_zero_is_not_proved fn_contract_division_by_zero_is_not_proved"
fallback_soundness_slow_fixture_tests := "fixture_collection_ops_full_smoke fixture_collections_full_smoke fixture_quantifiers_full_smoke fixture_until_full_smoke fixture_lambdas_full_smoke fixture_refinements_full_smoke"
fallback_soundness_example_tests := "public_examples_cover_remaining_audit_constructs public_example_verify_blocks_run_with_bounded_targets public_intentional_failure_examples_report_expected_outcomes"
runner := "python3 tools/run_with_timeout.py"

build:
  {{runner}} --timeout-secs {{cargo_timeout}} --label "workspace build" -- cargo build --workspace

run *args:
  {{runner}} --timeout-secs {{cargo_timeout}} --label "abide run" -- cargo run -p abide -- {{args}}

fmt:
  cargo fmt

fmt-check:
  cargo fmt --check

clippy:
  {{runner}} --timeout-secs {{cargo_timeout}} --label "workspace clippy" -- cargo clippy --workspace --all-targets -- -D warnings

check-toolchain:
  make check-toolchain

test:
  {{runner}} --timeout-secs {{cargo_timeout}} --label "workspace tests" -- cargo test --workspace

test-lib:
  {{runner}} --timeout-secs {{cargo_timeout}} --label "abide lib tests" -- cargo test -p abide --lib

# Fast regression subset with mandatory-control discovery checks.
test-fast:
  bash tools/ci_quality.sh --fast

# Full workspace, exhaustive VM comparisons and example acceptance checks.
check-milestone:
  bash tools/ci_quality.sh --milestone

test-integration:
  {{runner}} --timeout-secs {{cargo_timeout}} --label "abide integration tests" -- cargo test -p abide --test integration

test-unbounded:
  make test-unbounded CARGO_TIMEOUT_SECS={{cargo_timeout}}

test-fallback-soundness:
  {{runner}} --timeout-secs {{cargo_timeout}} --label "abide-verify fallback-soundness corpus" -- env RUSTC_WRAPPER=sccache cargo nextest run -p abide-verify {{fallback_soundness_verify_tests}}
  {{runner}} --timeout-secs {{cargo_timeout}} --label "abide-verify fallback-soundness full gate" -- env RUSTC_WRAPPER=sccache cargo nextest run -p abide-verify --lib fallback_soundness_full_gate --run-ignored only
  {{runner}} --timeout-secs {{cargo_timeout}} --label "abide-verify fallback-soundness slow fixture shards" -- env RUSTC_WRAPPER=sccache cargo nextest run -p abide-verify --lib {{fallback_soundness_slow_fixture_tests}} --run-ignored only
  {{runner}} --timeout-secs {{cargo_timeout}} --label "abide public example fallback-soundness corpus" -- env RUSTC_WRAPPER=sccache cargo nextest run -p abide --test integration {{fallback_soundness_example_tests}}

check-ignored-tests:
  {{runner}} --timeout-secs {{cargo_timeout}} --label "ignored test inventory check" -- env RUSTC_WRAPPER=sccache python3 tools/ignored_tests_inventory.py check

update-ignored-tests:
  {{runner}} --timeout-secs {{cargo_timeout}} --label "ignored test inventory update" -- env RUSTC_WRAPPER=sccache python3 tools/ignored_tests_inventory.py update

# Run mutation campaigns separately; no arguments lists the available lanes.
[positional-arguments]
mutants *args:
  @python3 tools/run_mutations.py "$@"

coverage:
  {{runner}} --timeout-secs {{cargo_timeout}} --label "abide coverage" -- cargo llvm-cov -p abide --lib --tests

coverage-html:
  {{runner}} --timeout-secs {{cargo_timeout}} --label "abide html coverage" -- cargo llvm-cov -p abide --lib --tests --html

check: check-toolchain fmt-check clippy test

check-strict: check test-unbounded

clean:
  cargo clean

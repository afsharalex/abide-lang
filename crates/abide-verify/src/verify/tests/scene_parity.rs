//! Source-to-verdict comparisons that bypass automatic backend selection.
use super::*;

pub(super) fn assert_backends(source: &str, expected_pass: bool) {
    let ir = lower_source_file("scene_parity.ab", source);
    let scene = &ir.scenes[0];
    let vctx = context::VerifyContext::from_ir(&ir);
    let defs = defenv::DefEnv::from_ir(&ir);
    set_active_solver_family(SolverFamily::Z3).expect("Z3 available");
    let results = [
        (
            "relational",
            relational::try_check_scene_block_relational(&ir, scene)
                .expect("comparison must exercise the native relational backend"),
        ),
        (
            "SMT",
            scene::check_scene_block(
                &ir,
                &vctx,
                &defs,
                scene,
                &short_solver_regression_config(),
                None,
            ),
        ),
    ];
    for (backend, result) in results {
        if expected_pass {
            assert!(
                matches!(result, VerificationResult::ScenePass { .. }),
                "{backend}: {result:?}"
            );
        } else {
            assert!(
                matches!(&result, VerificationResult::SceneFail { reason, .. }
                    if reason == "scenario is unsatisfiable — no execution matches given+when+then"),
                "{backend} must establish unsatisfiability: {result:?}"
            );
        }
    }
}

fn xor_scene(card: &str, assertion: &str) -> String {
    format!(
        r"
module Parity;
entity Item {{ identity id; present: bool = true; }}
system Items(items: Store<Item>) {{ command add() = {{ create Item {{}} }} }}
scene choice {{
  given {{ store items: Item[0..2]; let sys = Items {{ items: items }}; }}
  when {{
    let left = sys.add(){{{card}}};
    let right = sys.add(){{{card}}};
    assume left ^| right;
  }}
  then {{ assert {assertion}; }}
}}
"
    )
}

#[test]
fn scene_parity_xor_preserves_required_cardinality() {
    for card in ["one", "1"] {
        assert_backends(&xor_scene(card, "true"), false);
    }
}

#[test]
fn scene_parity_xor_requires_exactly_one_optional_event() {
    assert_backends(
        &xor_scene("lone", "exists i: Item | i.present == true"),
        true,
    );
    assert_backends(
        &xor_scene("lone", "not (exists i: Item | i.present == true)"),
        false,
    );
}

fn same_step_scene(card: &str, logged: bool) -> String {
    format!(
        r"
module Parity;
entity Item {{
  identity id;
  done: bool = false;
  action finish() = {{ done' = true; }}
}}
entity Log {{
  identity id;
  written: bool = false;
  action write() = {{ written' = true; }}
}}
system Work(items: Store<Item>, logs: Store<Log>) {{
  command finish() = {{ choose i: Item where true {{ i.finish(); }} }}
  command write() = {{ choose l: Log where true {{ l.write(); }} }}
}}
scene optional_log {{
  given {{
    store items: Item[0..1];
    store logs: Log[0..1];
    let sys = Work {{ items: items, logs: logs }};
    let i = one Item in items where i.done == false;
    let l = one Log in logs where l.written == false;
  }}
  when {{
    let finish = sys.finish();
    let log = sys.write(){{{card}}};
    assume finish & log;
  }}
  then {{ assert i.done == true; assert l.written == {logged}; }}
}}
"
    )
}

#[test]
fn scene_parity_same_step_allows_zero_occurrences_without_effects() {
    for card in ["no", "0"] {
        assert_backends(&same_step_scene(card, false), true);
        assert_backends(&same_step_scene(card, true), false);
    }
}

#[test]
fn scene_parity_same_step_skipped_optional_event_preserves_state() {
    for logged in [false, true] {
        let source =
            same_step_scene("lone", logged).replace("action write()", "action write() when false");
        assert_backends(&source, !logged);
    }
}

#[test]
fn scene_parity_preserves_enabled_same_step_choices() {
    for logged in [false, true] {
        assert_backends(&same_step_scene("lone", logged), true);
        assert_backends(&same_step_scene("one", logged), logged);
    }
}

#[test]
fn scene_parity_is_unchanged_by_event_renaming_and_unused_declarations() {
    for (card, expected) in [("one", false), ("lone", true)] {
        let source = xor_scene(card, "exists i: Item | i.present == true")
            .replace("left", "first")
            .replace("right", "second")
            .replace(
                "module Parity;",
                r"module Parity;
enum Unused = A | B;",
            );
        assert_backends(&source, expected);
    }
}

#[test]
fn relational_scene_cannot_accept_process_or_caller_contract_ir_as_atomic() {
    let original = lower_source_file("operation_route.ab", &same_step_scene("one", true));
    assert!(matches!(
        relational::try_check_scene_block_relational(&original, &original.scenes[0]),
        Some(VerificationResult::ScenePass { .. })
    ));
    for caller_contract in [false, true] {
        let mut ir = original.clone();
        let action = &mut ir.entities[0].transitions[0];
        if caller_contract {
            action.preconditions.push(action.guard.clone());
        } else {
            action.body_kind = abide_core::operation::OperationBodyKind::Process;
        }
        let result = relational::try_check_scene_block_relational(&ir, &ir.scenes[0]);
        assert!(
            result.is_none(),
            "unsupported operation received a relational verdict: {result:?}"
        );
        assert!(relational::supports_scene_fragment(&ir, &ir.scenes[0]).is_err());
        let vctx = context::VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let result = scene::check_scene_block(
            &ir,
            &vctx,
            &defs,
            &ir.scenes[0],
            &short_solver_regression_config(),
            None,
        );
        assert!(
            matches!(
                result,
                VerificationResult::VerificationError {
                    category: VerificationErrorCategory::Unsupported,
                    ..
                }
            ),
            "{result:?}"
        );
    }
}

use super::*;

const SOURCE: &str = r"
module ScopedProof
entity Cell { ok: bool = true }
entity Tag { ok: bool = true }
system Registry(cells: Store<Cell>[1], tags: Store<Tag>[3]) {}
theorem stable for Registry { show always all c: Cell | c.ok }
verify stable_verify [depth: 1] {
  assume { store cells: Cell[1] store tags: Tag[3]
           let registry = Registry { cells: cells, tags: tags } stutter }
  assert always all c: Cell | c.ok
}
";

fn assert_scopes(result: &VerificationResult, method: &str, cell_slots: usize) {
    let json = serde_json::to_value(result).unwrap();
    let restored: VerificationResult = serde_json::from_value(json.clone()).unwrap();
    assert_eq!(restored.assumptions(), result.assumptions());
    assert!(result.to_string().contains("finite entity scope"));
    assert_eq!(json["kind"], "proved", "{json}");
    assert!(
        json["method"].as_str().unwrap().starts_with(method),
        "{json}"
    );
    let scopes: Vec<_> = json["assumptions"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|a| a["kind"] == "finite_entity_scope")
        .cloned()
        .collect();
    assert_eq!(
        scopes,
        vec![
            serde_json::json!({"kind":"finite_entity_scope", "entity":"Cell", "slots":cell_slots}),
            serde_json::json!({"kind":"finite_entity_scope", "entity":"Tag", "slots":3}),
        ],
        "{json}"
    );
    assert!(
        json["method"]
            .as_str()
            .unwrap()
            .contains(&format!("finite entity scope: Cell={cell_slots}, Tag=3")),
        "{json}"
    );
}

#[test]
fn theorem_scope_discloses_inferred_and_zero_capacities() {
    for (source, cell_slots) in [
        (SOURCE.replace("Store<Cell>[1]", "Store<Cell>"), 2),
        (SOURCE.replace("Store<Cell>[1]", "Store<Cell>[0]"), 0),
    ] {
        let ir = lower_source_file(
            "scoped_proof.ab",
            source.split("verify stable_verify").next().unwrap(),
        );
        let vctx = VerifyContext::from_ir(&ir);
        let defs = defenv::DefEnv::from_ir(&ir);
        let config = VerifyConfig {
            no_ic3: true,
            ..short_solver_regression_config()
        };
        let result =
            theorem::check_theorem_block(&ir, &vctx, &defs, &ir.theorems[0], &config, None);
        assert_scopes(&result, "1-induction", cell_slots);
    }
}

#[test]
fn pool_free_proofs_and_trusted_admissions_do_not_claim_allocated_scopes() {
    let ir = lower_source_file(
        "no_pool.ab",
        "module T\nsystem Plain {}\ntheorem truth for Plain { show always true }\nlemma pure_truth { true }",
    );
    let vctx = VerifyContext::from_ir(&ir);
    let defs = defenv::DefEnv::from_ir(&ir);
    let config = VerifyConfig {
        no_ic3: true,
        ..short_solver_regression_config()
    };
    let proof = theorem::check_lemma_block(&vctx, &defs, &ir.lemmas[0], &config);
    assert!(
        matches!(&proof, VerificationResult::Proved { method, .. } if method == "lemma"),
        "{proof:?}"
    );
    assert!(!proof
        .assumptions()
        .iter()
        .any(|a| matches!(a, TrustedAssumption::FiniteEntityScope { .. })));

    let mut admitted = ir.theorems[0].clone();
    admitted.by_file = Some("external.agda".to_owned());
    let result = theorem::check_theorem_block(&ir, &vctx, &defs, &admitted, &config, None);
    assert!(
        matches!(&result, VerificationResult::Admitted { .. }),
        "{result:?}"
    );
    assert!(!result
        .assumptions()
        .iter()
        .any(|a| matches!(a, TrustedAssumption::FiniteEntityScope { .. })));
}

#[test]
fn theorem_induction_discloses_each_allocated_entity_scope() {
    let ir = lower_source_file("scoped_proof.ab", SOURCE);
    let vctx = VerifyContext::from_ir(&ir);
    let defs = defenv::DefEnv::from_ir(&ir);
    let config = VerifyConfig {
        no_ic3: true,
        ..short_solver_regression_config()
    };
    let result = theorem::check_theorem_block(&ir, &vctx, &defs, &ir.theorems[0], &config, None);
    assert_scopes(&result, "1-induction", 1);
}

#[test]
fn theorem_ic3_discloses_each_allocated_entity_scope() {
    let ir = lower_source_file("scoped_proof.ab", SOURCE);
    let vctx = VerifyContext::from_ir(&ir);
    let defs = defenv::DefEnv::from_ir(&ir);
    let config = proof_search_regression_config();
    let result = theorem::check_theorem_block(&ir, &vctx, &defs, &ir.theorems[0], &config, None);
    assert_scopes(&result, "IC3/PDR", 1);
}

#[test]
fn verify_induction_and_ic3_disclose_widened_entity_scope() {
    let ir = lower_source_file("scoped_proof.ab", SOURCE);
    let vctx = VerifyContext::from_ir(&ir);
    let defs = defenv::DefEnv::from_ir(&ir);
    let config = proof_search_regression_config();
    let verify = &ir.verifies[0];
    let induction =
        try_induction_on_verify(&ir, &vctx, &defs, verify, &config).expect("induction proof");
    assert_scopes(&induction, "1-induction", 3);
    let ic3 = try_ic3_on_verify(&ir, &vctx, &defs, verify, &config).expect("IC3 proof");
    assert_scopes(&ic3, "IC3/PDR", 3);
}

#[test]
fn explicit_exhaustion_discloses_scope_without_relabeling_bounded_checks() {
    let ir = lower_source_file("scoped_proof.ab", SOURCE);
    let vctx = VerifyContext::from_ir(&ir);
    let defs = defenv::DefEnv::from_ir(&ir);
    for bounded_only in [false, true] {
        let config = VerifyConfig {
            bounded_only,
            ..short_solver_regression_config()
        };
        let result = explicit::try_check_verify_block_explicit(
            &ir,
            &vctx,
            &defs,
            &ir.verifies[0],
            &config,
            None,
        )
        .unwrap();
        if bounded_only {
            assert!(
                matches!(result, VerificationResult::Checked { depth: 1, .. }),
                "{result:?}"
            );
        } else {
            assert_scopes(&result, "explicit-state exhaustive search", 3);
        }
    }
}

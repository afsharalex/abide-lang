use super::*;

#[test]
fn relational_creation_declines_nondeterministic_fields() {
    let ir = lower_source_file(
        "nondet_creation.ab",
        include_str!("../../../tests/fixtures/adversarial/nondet_creation.ab"),
    );
    assert!(
        !relational::supports_verify_fragment(&ir, &ir.verifies[0]).expect("valid creation model"),
        "nondeterministic creation must reach a backend that can encode its choices"
    );
}

#[test]
fn relational_creation_keeps_concrete_values_and_implicit_identity() {
    let source = include_str!("../../../tests/fixtures/adversarial/concrete_creation.ab")
        .replace("entity Task {", "entity Task { identity id;");
    let ir = lower_source_file("concrete_creation.ab", &source);
    assert!(
        relational::supports_verify_fragment(&ir, &ir.verifies[0])
            .expect("valid concrete creation model"),
        "explicit values, defaults, and allocation identities remain supported"
    );
    assert!(matches!(
        relational::try_check_verify_block_relational(
            &ir,
            &ir.verifies[0],
            1,
            WitnessSemantics::Operational,
            true,
        ),
        Some(relational::RelationalVerifyOutcome::Checked { .. })
    ));
}

#[test]
fn intrinsic_identity_relational_creation_does_not_allocate_reference_values() {
    let source = include_str!("../../../tests/fixtures/adversarial/concrete_creation.ab")
        .replace("entity Task {", "entity Task { user_id: identity;");
    let ir = lower_source_file("reference_creation.ab", &source);
    assert!(
        !relational::supports_verify_fragment(&ir, &ir.verifies[0]).unwrap(),
        "unconstrained references must reach a backend that preserves their choices"
    );
}

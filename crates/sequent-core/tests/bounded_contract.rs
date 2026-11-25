use sequent_core::{BackendId, BoundedOutcome, BoundedStatus, Outcome, Status, Verdict};

fn fake_bounded_backend(counterexample: bool) -> BoundedOutcome<&'static str, Vec<bool>> {
    BoundedOutcome::new(
        if counterexample {
            BoundedStatus::Counterexample
        } else {
            BoundedStatus::Checked
        },
        BackendId("bmc".to_owned()),
        "verify:safety",
        counterexample.then(|| vec![false, true]),
        Some(7),
    )
}

#[test]
fn bounded_consumer_preserves_refutation_and_never_calls_saturation_a_proof() {
    let checked: Outcome<_, _> = fake_bounded_backend(false).into();
    assert_eq!(checked.status(), Status::Checked);
    assert_eq!(checked.verdict(), Verdict::Unknown);
    assert!(!checked.is_verified_proof());
    assert_eq!(checked.depth(), Some(7));
    assert_eq!(checked.provenance(), &"verify:safety");
    assert_eq!(checked.backend().0, "bmc");
    assert_eq!(checked.evidence(), None);
    let refuted: Outcome<_, _> = fake_bounded_backend(true).into();
    assert_eq!(refuted.status(), Status::Counterexample);
    assert_eq!(refuted.verdict(), Verdict::Disproved);
    assert!(!refuted.is_verified_proof());
    assert_eq!(refuted.evidence(), Some(&vec![false, true]));
    assert_eq!(refuted.depth(), Some(7));
    assert_eq!(refuted.provenance(), &"verify:safety");
}

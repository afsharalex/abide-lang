use sequent_core::execution::{CancelToken, RunError};
use std::sync::{
    atomic::{AtomicUsize, Ordering},
    Arc,
};

#[test]
fn cancelled_attempt_interrupts_work_and_cannot_report_success() {
    let token = CancelToken::default();
    let calls = Arc::new(AtomicUsize::new(0));
    let observed = calls.clone();
    token.register(move || {
        observed.fetch_add(1, Ordering::SeqCst);
    });
    assert_eq!(token.check(), Ok(()));
    token.cancel();
    assert_eq!(
        token.check(),
        Err(RunError::Cancelled),
        "cancelled work was accepted"
    );
    assert_eq!(calls.load(Ordering::SeqCst), 1, "native interrupt was lost");
}

//! Execution boundaries for finite bounded safety. Native solver state belongs
//! to a fresh engine session; the host supervisor enforces hard wall deadlines.
use std::sync::{Arc, Mutex};
use std::time::Duration;

use crate::finite::{Item, Sort, Value, VarId};
use crate::{BackendId, BoundedOutcome};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Budget {
    pub max_depth: usize,
    pub check_timeout: Option<Duration>,
    /// The supervisor must enforce this even if native cancellation fails.
    pub wall_timeout: Option<Duration>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum RunError {
    Unsupported(String),
    Cancelled,
    Timeout,
    SolverUnknown(String),
    Engine(String),
    InvalidWitness(String),
    InconsistentInitial,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Check {
    Sat,
    Unsat,
    Unknown(String),
}

type Interrupt = Box<dyn FnOnce() + Send>;

#[derive(Default)]
struct Cancellation {
    cancelled: bool,
    interrupts: Vec<Interrupt>,
}

#[derive(Clone, Default)]
pub struct CancelToken(Arc<Mutex<Cancellation>>);

impl CancelToken {
    /// # Errors
    /// Returns `Cancelled` after cancellation has been requested.
    pub fn check(&self) -> Result<(), RunError> {
        if self
            .0
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .cancelled
        {
            Err(RunError::Cancelled)
        } else {
            Ok(())
        }
    }

    pub fn cancel(&self) {
        let interrupts = {
            let mut state = self
                .0
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            state.cancelled = true;
            std::mem::take(&mut state.interrupts)
        };
        // User callbacks never execute while the cancellation mutex is held.
        for interrupt in interrupts {
            interrupt();
        }
    }

    pub fn register(&self, interrupt: impl FnOnce() + Send + 'static) {
        let mut state = self
            .0
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        if state.cancelled {
            drop(state);
            interrupt();
        } else {
            state.interrupts.push(Box::new(interrupt));
        }
    }
}

/// The narrow solver substrate. Errors and unknown are explicit; no method
/// converts an unsupported operation into a Boolean constant.
#[allow(clippy::missing_errors_doc)] // Every fallible primitive returns RunError.
pub trait Session {
    type Term: Clone;
    fn literal(&self, value: Value) -> Result<Self::Term, RunError>;
    fn variable(&self, id: VarId, step: usize, sort: Sort) -> Result<Self::Term, RunError>;
    fn not(&self, value: &Self::Term) -> Result<Self::Term, RunError>;
    fn all(&self, values: &[Self::Term]) -> Result<Self::Term, RunError>;
    fn any(&self, values: &[Self::Term]) -> Result<Self::Term, RunError>;
    fn equal(&self, left: &Self::Term, right: &Self::Term) -> Result<Self::Term, RunError>;
    fn assert(&mut self, value: &Self::Term) -> Result<(), RunError>;
    fn push(&mut self) -> Result<(), RunError>;
    fn pop(&mut self) -> Result<(), RunError>;
    fn check(&mut self) -> Result<Check, RunError>;
    /// Read only after SAT and before mutating the solver assertion stack.
    fn read(&self, value: &Self::Term, sort: Sort) -> Result<Value, RunError>;
}

pub trait Engine {
    type Session: Session;
    /// # Errors
    /// Returns an explicit capability, resource, cancellation or engine error.
    fn start<P>(
        &self,
        item: &Item<P>,
        budget: Budget,
        cancel: &CancelToken,
    ) -> Result<Self::Session, RunError>;
}

pub trait Backend<P> {
    type Evidence;
    fn id(&self) -> BackendId;
    /// # Errors
    /// An inconclusive or failed attempt is never a successful bounded check.
    fn solve(
        &self,
        item: &Item<P>,
        budget: Budget,
        cancel: &CancelToken,
    ) -> Result<BoundedOutcome<P, Self::Evidence>, RunError>;
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};

    #[test]
    fn cancellation_is_shared_and_interrupts_are_consumed_once() {
        let token = CancelToken::default();
        let copy = token.clone();
        let calls = Arc::new(AtomicUsize::new(0));
        let observed = calls.clone();
        token.register(move || {
            observed.fetch_add(1, Ordering::SeqCst);
        });
        copy.cancel();
        token.cancel();
        assert_eq!(calls.load(Ordering::SeqCst), 1);
        assert_eq!(token.check(), Err(RunError::Cancelled));
    }

    #[test]
    fn registration_after_cancel_fires_without_holding_the_lock() {
        let token = CancelToken::default();
        token.cancel();
        let nested = token.clone();
        let calls = Arc::new(AtomicUsize::new(0));
        let observed = calls.clone();
        token.register(move || {
            assert_eq!(nested.check(), Err(RunError::Cancelled));
            nested.cancel();
            nested.register(move || {
                observed.fetch_add(1, Ordering::SeqCst);
            });
        });
        assert_eq!(calls.load(Ordering::SeqCst), 1);
    }

    #[test]
    fn concurrent_registration_and_cancellation_lose_no_interrupts() {
        let token = CancelToken::default();
        let calls = Arc::new(AtomicUsize::new(0));
        std::thread::scope(|scope| {
            for _ in 0..8 {
                let token = token.clone();
                let calls = calls.clone();
                scope.spawn(move || {
                    for _ in 0..100 {
                        let observed = calls.clone();
                        token.register(move || {
                            observed.fetch_add(1, Ordering::SeqCst);
                        });
                    }
                });
            }
            token.cancel();
        });
        token.cancel();
        assert_eq!(calls.load(Ordering::SeqCst), 800);
    }
}

//! Backend API failures are not satisfiability verdicts.
use super::SolverFamily;
use std::cell::RefCell;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BackendError {
    pub backend: SolverFamily,
    pub operation: &'static str,
    pub message: String,
}
impl std::fmt::Display for BackendError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "{:?} backend {} failed: {}",
            self.backend, self.operation, self.message
        )
    }
}
impl std::error::Error for BackendError {}
impl From<BackendError> for String {
    fn from(error: BackendError) -> Self {
        error.to_string()
    }
}
pub type BackendResult<T> = Result<T, BackendError>;

thread_local! {
    // Scoped to a verification run, including its prerequisite proofs. The
    // first error is sticky: no later strategy may turn it into evidence.
    static FAILURE: RefCell<Option<Option<BackendError>>> = const { RefCell::new(None) };
}
pub(crate) struct FailureScope(Option<Option<BackendError>>);
impl FailureScope {
    pub(crate) fn enter() -> Self {
        Self(FAILURE.with(|slot| slot.replace(Some(None))))
    }
}
impl Drop for FailureScope {
    fn drop(&mut self) {
        FAILURE.with(|slot| *slot.borrow_mut() = self.0.take());
    }
}
pub(crate) fn pending_error() -> Option<BackendError> {
    FAILURE.with(|slot| slot.borrow().as_ref().and_then(Clone::clone))
}
pub(crate) fn record(error: &BackendError) {
    FAILURE.with(|slot| {
        if let Some(first) = slot.borrow_mut().as_mut() {
            if first.is_none() {
                *first = Some(error.clone());
            }
        }
    });
}
/// A checked boundary for adapters whose native API may fail. Old bindings
/// have infallible native calls; the maintained bindings propagate their Err
/// here. Tests fail before effects, never by inventing a term or a verdict.
pub(crate) fn checked<T>(
    backend: SolverFamily,
    operation: &'static str,
    f: impl FnOnce() -> BackendResult<T>,
) -> BackendResult<T> {
    if let Some(error) = pending_error() {
        return Err(error);
    }
    #[cfg(test)]
    if super::failure_probe::fails(operation) {
        let error = BackendError {
            backend,
            operation,
            message: "injected API failure".into(),
        };
        record(&error);
        return Err(error);
    }
    let _ = (backend, operation);
    f().inspect_err(record)
}

impl From<cvc5::Error> for BackendError {
    fn from(error: cvc5::Error) -> Self {
        super::cvc5_native::error("native_api", error)
    }
}

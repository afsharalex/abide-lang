//! Thread-local test seam simulating a failed native operation before effects.
use std::cell::RefCell;

thread_local! {
    static FAILURE: RefCell<Option<(&'static str, bool)>> = const { RefCell::new(None) };
}

pub(crate) fn fails(operation: &str) -> bool {
    FAILURE.with(|slot| {
        let mut fault = slot.borrow_mut();
        match fault.as_mut() {
            Some((wanted, fired)) if *wanted == operation && !*fired => {
                *fired = true;
                true
            }
            _ => false,
        }
    })
}

pub(crate) fn with_failure<T>(operation: &'static str, f: impl FnOnce() -> T) -> T {
    struct Restore(Option<(&'static str, bool)>);
    impl Drop for Restore {
        fn drop(&mut self) {
            FAILURE.with(|slot| *slot.borrow_mut() = self.0);
        }
    }
    let previous = FAILURE.with(|slot| slot.replace(Some((operation, false))));
    let _restore = Restore(previous);
    let result = f();
    assert!(
        FAILURE.with(|slot| slot.borrow().as_ref().is_some_and(|(_, fired)| *fired)),
        "fault operation {operation} was not reached"
    );
    result
}

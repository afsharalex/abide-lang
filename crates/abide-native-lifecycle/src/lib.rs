//! The small FFI boundary for ordered native thread teardown.
//!
//! Solver/verification crates retain their prohibition on unsafe Rust. This
//! bridge only installs a static function pointer in a C++ thread-local guard;
//! it does not inspect, construct or release solver objects itself.

extern "C" {
    fn abide_register_native_cleanup_once(callback: extern "C" fn());
}

/// Register the thread's native-cache cleanup callback, once.
///
/// Initialize the native library's TLS state before calling this function.
/// The C++ guard then invokes the first registered callback before that native
/// state is destroyed. Subsequent registrations on the same thread are no-ops.
/// The callback must tolerate Rust TLS slots that have already been destroyed,
/// and must not panic. Callers coordinate their caches in a single callback.
pub fn register_once(callback: extern "C" fn()) {
    // SAFETY: a non-null C-ABI function pointer remains valid for the process
    // lifetime. C++ stores it by value and invokes it once on the same thread.
    // No Rust references, ownership or unwinding cross this boundary.
    unsafe { abide_register_native_cleanup_once(callback) }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

    thread_local! {
        static PRIOR_RUST_TLS: String = String::from("still alive");
    }
    static CALLS: AtomicUsize = AtomicUsize::new(0);
    static PRIOR_ALIVE: AtomicBool = AtomicBool::new(false);

    extern "C" fn cleanup() {
        PRIOR_ALIVE.store(
            PRIOR_RUST_TLS
                .try_with(|s| s == "still alive")
                .unwrap_or(false),
            Ordering::SeqCst,
        );
        CALLS.fetch_add(1, Ordering::SeqCst);
    }

    #[test]
    fn native_callback_runs_once_before_earlier_rust_tls_is_destroyed() {
        std::thread::spawn(|| {
            PRIOR_RUST_TLS.with(|s| assert_eq!(s, "still alive"));
            register_once(cleanup);
            register_once(cleanup);
            assert_eq!(CALLS.load(Ordering::SeqCst), 0);
        })
        .join()
        .unwrap();
        assert_eq!(CALLS.load(Ordering::SeqCst), 1);
        assert!(PRIOR_ALIVE.load(Ordering::SeqCst));
    }
}

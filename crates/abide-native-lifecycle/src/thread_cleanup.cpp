// A C++ TLS destructor is ordered before C++ TLS objects initialized earlier.
// Rust may batch its TLS destructors in an older callback, so a Rust Drop alone
// cannot provide this ordering relative to a native library's TLS error state.
namespace {
struct ThreadCleanup {
  void (*callback)();
  ~ThreadCleanup() noexcept { callback(); }
};
} // namespace

extern "C" void abide_register_native_cleanup_once(void (*callback)()) noexcept {
  thread_local ThreadCleanup cleanup{callback};
}

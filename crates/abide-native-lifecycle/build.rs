fn main() {
    println!("cargo:rerun-if-changed=src/thread_cleanup.cpp");
    cc::Build::new()
        .cpp(true)
        .std("c++17")
        .file("src/thread_cleanup.cpp")
        .compile("abide_native_lifecycle");
}

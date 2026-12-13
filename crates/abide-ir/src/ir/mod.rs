//! Core IR: lowering from elaborated AST and JSON emission.

pub mod lower;
pub mod relation;
pub mod types;

use crate::elab::types::ElabResult;
pub use lower::LowerDiagnostics;
use types::IRProgram;

/// Only generated identifiers can contain '$' and literal angle brackets.
pub fn word_constructor_width(name: &str) -> Option<u16> {
    name.strip_prefix("$bv<")?
        .strip_suffix('>')?
        .parse::<u16>()
        .ok()
        .filter(|width| *width > 0)
}

pub fn word_fit_error(width: u16, value: &abide_core::integer::BigInt) -> String {
    format!("bv<{width}> cannot represent value {value} (expected 0 <= value < 2^{width})")
}

/// Lower an elaborated result to the Core IR.
pub fn lower(result: &ElabResult) -> (IRProgram, LowerDiagnostics) {
    lower::lower(result)
}

/// Emit an IR program as pretty-printed JSON.
///
/// # Errors
///
/// Returns an error if serde serialization fails (should not happen with
/// well-formed IR, but handled gracefully rather than panicking).
pub fn emit_json(program: &IRProgram) -> Result<String, serde_json::Error> {
    serde_json::to_string_pretty(program)
}

//! Operation categories shared by syntax, checked interfaces and IR.
use serde::{Deserialize, Serialize};

/// An atomic relation or a resumable process, never inferred from punctuation
/// inside the body. Pure functions and queries do not have this category.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum OperationBodyKind {
    Atomic,
    Process,
}

/// What a compilation is for. Atomic routes reject interleavable bodies when
/// elaborating; verification admits them for the process route, which runs
/// every operation with the exact execution semantics; supplied-schedule
/// execution admits them as well.
/// The scheduling predicate a process fairness assumption constrains.
/// Completion is never scheduled on its own, so it is not a target.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum FairTarget {
    /// `fair admit X`: starting a new root invocation of `X`.
    Admit,
    /// `fair continue X`: the next enabled boundary of each live invocation.
    Continue,
}

impl FairTarget {
    pub fn keyword(self) -> &'static str {
        match self {
            Self::Admit => "admit",
            Self::Continue => "continue",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CompileMode {
    Atomic,
    Verification,
    Execution,
}

impl CompileMode {
    pub fn admits_process_bodies(self) -> bool {
        self != Self::Atomic
    }
}

impl OperationBodyKind {
    /// Admission for consumers that implement atomic relations only and do not
    /// yet check operation caller contracts. Never treat a contract as a guard.
    /// An atomic route that records caller contracts as reached-prefix
    /// obligations (and therefore never filters them into enabledness).
    pub fn require_atomic_body(self) -> Result<(), String> {
        self.require_atomic(false)
    }

    pub fn require_atomic(self, has_caller_contracts: bool) -> Result<(), String> {
        if self == Self::Process {
            return Err(
                "interleavable process bodies are not supported by this atomic route".to_owned(),
            );
        }
        if has_caller_contracts {
            return Err("operation caller contracts are not supported by this route".to_owned());
        }
        Ok(())
    }
}

//! Operation categories shared by syntax, checked interfaces and IR.
use serde::{Deserialize, Serialize};

/// State keys shared by property resolution, symbolic checks and execution.
pub fn qualified_system_field_name(system: &str, field: &str) -> String {
    format!("{system}::{field}")
}

/// Only repeated nominal systems have a private receiver per binding.
pub fn replica_owner(system: &str, instance: &str) -> String {
    format!("{system}[{instance}]")
}

/// Receiver-specific definitions are local to one scene, outside user namespaces.
pub const SCENE_QUERY_PREFIX: &str = "$scene::";

pub fn scene_query_name(instance: &str, query: &str) -> String {
    format!("{SCENE_QUERY_PREFIX}{instance}::{query}")
}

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
/// The scheduling predicate a fairness assumption constrains. Completion is
/// never scheduled on its own, so it is not a target.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum FairTarget {
    /// `fair X`: starting an eligible root invocation of `X` (for an atomic
    /// operation, its single transition).
    Start,
    /// The next enabled step of each live invocation of `X`, including
    /// nested invocations. `fair* X` is the conjunction of this target and
    /// [`Self::Start`]; neither component discharges the other.
    Step,
}

impl FairTarget {
    /// The fairness component in messages, e.g. `strong step fairness`.
    pub fn describe(self, strong: bool) -> &'static str {
        match (self, strong) {
            (Self::Start, false) => "weak start fairness",
            (Self::Start, true) => "strong start fairness",
            (Self::Step, false) => "weak step fairness",
            (Self::Step, true) => "strong step fairness",
        }
    }

    /// The scheduling target in reports: `start` or `step`.
    pub fn noun(self) -> &'static str {
        match self {
            Self::Start => "start",
            Self::Step => "step",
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

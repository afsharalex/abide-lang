//! Solver-free contracts for verification strategies.
//!
//! Validated finite inputs and outcome contracts. No Abide route uses them yet.

pub mod bmc;
pub mod execution;
pub mod finite;
pub mod replay;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Verdict {
    Proved,
    Disproved,
    Unknown,
    Trace,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Status {
    Proved,
    Admitted,
    Counterexample,
    LivenessViolation,
    Deadlock,
    Checked,
    BoundedIncomplete,
    Unprovable,
    SolverUnknown,
    Timeout,
    Skipped,
    Error,
    Trace,
}

impl Status {
    /// Coarse scheduler verdict, retaining the upstream trusted-admission mapping.
    /// Consumers reporting proofs must use the fine status or `is_verified_proof`.
    pub const fn verdict(self) -> Verdict {
        match self {
            Self::Proved | Self::Admitted => Verdict::Proved,
            Self::Counterexample | Self::LivenessViolation | Self::Deadlock => Verdict::Disproved,
            Self::Checked
            | Self::BoundedIncomplete
            | Self::Unprovable
            | Self::SolverUnknown
            | Self::Timeout
            | Self::Skipped
            | Self::Error => Verdict::Unknown,
            Self::Trace => Verdict::Trace,
        }
    }
}

/// Statuses available to bounded backends. There are no proving variants.
///
/// ```compile_fail
/// use sequent_core::BoundedStatus;
/// let _ = BoundedStatus::Proved;
/// ```
/// ```compile_fail
/// use sequent_core::BoundedStatus;
/// let _ = BoundedStatus::Admitted;
/// ```
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BoundedStatus {
    Counterexample,
    LivenessViolation,
    Deadlock,
    Checked,
    BoundedIncomplete,
    Unprovable,
    SolverUnknown,
    Timeout,
    Skipped,
    Error,
    Trace,
}

impl From<BoundedStatus> for Status {
    fn from(status: BoundedStatus) -> Self {
        match status {
            BoundedStatus::Counterexample => Self::Counterexample,
            BoundedStatus::LivenessViolation => Self::LivenessViolation,
            BoundedStatus::Deadlock => Self::Deadlock,
            BoundedStatus::Checked => Self::Checked,
            BoundedStatus::BoundedIncomplete => Self::BoundedIncomplete,
            BoundedStatus::Unprovable => Self::Unprovable,
            BoundedStatus::SolverUnknown => Self::SolverUnknown,
            BoundedStatus::Timeout => Self::Timeout,
            BoundedStatus::Skipped => Self::Skipped,
            BoundedStatus::Error => Self::Error,
            BoundedStatus::Trace => Self::Trace,
        }
    }
}

/// Opaque technique identity, separate from solver identity and source provenance.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BackendId(pub String);

/// An outcome's fine status is authoritative. Admission is never a verified proof.
#[must_use]
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Outcome<P, E> {
    status: Status,
    backend: BackendId,
    provenance: P,
    evidence: Option<E>,
    depth: Option<usize>,
}

impl<P, E> Outcome<P, E> {
    pub fn new(
        status: Status,
        backend: BackendId,
        provenance: P,
        evidence: Option<E>,
        depth: Option<usize>,
    ) -> Self {
        Self {
            status,
            backend,
            provenance,
            evidence,
            depth,
        }
    }
    pub fn status(&self) -> Status {
        self.status
    }
    pub fn verdict(&self) -> Verdict {
        self.status.verdict()
    }
    pub fn is_verified_proof(&self) -> bool {
        self.status == Status::Proved
    }
    pub fn backend(&self) -> &BackendId {
        &self.backend
    }
    pub fn provenance(&self) -> &P {
        &self.provenance
    }
    pub fn evidence(&self) -> Option<&E> {
        self.evidence.as_ref()
    }
    pub fn depth(&self) -> Option<usize> {
        self.depth
    }
}

/// A bounded backend returns this envelope, not the general outcome type.
/// Conversion preserves depth, evidence, provenance and the non-proving status.
///
/// ```compile_fail
/// use sequent_core::{BackendId, BoundedOutcome, Status};
/// let _: BoundedOutcome<(), ()> = BoundedOutcome::new(
///     Status::Proved, BackendId("bmc".into()), (), None, Some(2));
/// ```
#[must_use]
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BoundedOutcome<P, E> {
    status: BoundedStatus,
    backend: BackendId,
    provenance: P,
    evidence: Option<E>,
    depth: Option<usize>,
}

impl<P, E> BoundedOutcome<P, E> {
    pub fn new(
        status: BoundedStatus,
        backend: BackendId,
        provenance: P,
        evidence: Option<E>,
        depth: Option<usize>,
    ) -> Self {
        Self {
            status,
            backend,
            provenance,
            evidence,
            depth,
        }
    }
}

impl<P, E> From<BoundedOutcome<P, E>> for Outcome<P, E> {
    fn from(bounded: BoundedOutcome<P, E>) -> Self {
        Self::new(
            bounded.status.into(),
            bounded.backend,
            bounded.provenance,
            bounded.evidence,
            bounded.depth,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn status_mapping_retains_fine_status_and_admission_boundary() {
        for (status, verdict) in [
            (Status::Proved, Verdict::Proved),
            (Status::Admitted, Verdict::Proved),
            (Status::Counterexample, Verdict::Disproved),
            (Status::LivenessViolation, Verdict::Disproved),
            (Status::Deadlock, Verdict::Disproved),
            (Status::Checked, Verdict::Unknown),
            (Status::BoundedIncomplete, Verdict::Unknown),
            (Status::Unprovable, Verdict::Unknown),
            (Status::SolverUnknown, Verdict::Unknown),
            (Status::Timeout, Verdict::Unknown),
            (Status::Skipped, Verdict::Unknown),
            (Status::Error, Verdict::Unknown),
            (Status::Trace, Verdict::Trace),
        ] {
            let outcome: Outcome<(), ()> =
                Outcome::new(status, BackendId("test".into()), (), None, None);
            assert_eq!(outcome.verdict(), verdict, "{status:?}");
            assert_eq!(outcome.status(), status);
            assert_eq!(outcome.is_verified_proof(), status == Status::Proved);
        }
    }

    #[test]
    fn every_bounded_status_remains_non_proving_after_conversion() {
        for status in [
            BoundedStatus::Counterexample,
            BoundedStatus::LivenessViolation,
            BoundedStatus::Deadlock,
            BoundedStatus::Checked,
            BoundedStatus::BoundedIncomplete,
            BoundedStatus::Unprovable,
            BoundedStatus::SolverUnknown,
            BoundedStatus::Timeout,
            BoundedStatus::Skipped,
            BoundedStatus::Error,
            BoundedStatus::Trace,
        ] {
            let outcome: Outcome<(), ()> =
                BoundedOutcome::new(status, BackendId("bmc".into()), (), None, Some(3)).into();
            assert_ne!(outcome.verdict(), Verdict::Proved);
            assert!(!outcome.is_verified_proof());
            assert_eq!(outcome.status(), Status::from(status));
        }
    }
}

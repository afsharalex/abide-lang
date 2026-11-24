//! Finite candidate search for scene lookup bindings.
use std::ops::Range;
use std::time::Instant;

use super::{scene_solver_result, IRScene, SatResult, VerificationResult};

/// Enumerate the Cartesian product without materializing it. Repeated slots
/// are intentional: names may denote the same member.
pub(super) fn binding_assignments(domains: Vec<Range<usize>>) -> impl Iterator<Item = Vec<usize>> {
    let mut next = if domains.iter().any(Range::is_empty) {
        None
    } else {
        Some(
            domains
                .iter()
                .map(|domain| domain.start)
                .collect::<Vec<_>>(),
        )
    };
    std::iter::from_fn(move || {
        let current = next.take()?;
        let mut successor = current.clone();
        for index in (0..domains.len()).rev() {
            if successor[index] + 1 < domains[index].end {
                successor[index] += 1;
                next = Some(successor);
                break;
            }
            successor[index] = domains[index].start;
        }
        Some(current)
    })
}

pub(super) fn search_bindings(
    scene: &IRScene,
    start: Instant,
    deadline: Option<Instant>,
    assignments: impl Iterator<Item = Vec<usize>>,
    mut check: impl FnMut(&[usize]) -> VerificationResult,
) -> VerificationResult {
    let mut unknown = None;
    for slots in assignments {
        if deadline.is_some_and(|deadline| Instant::now() >= deadline) {
            return scene_solver_result(
                scene,
                SatResult::Unknown("scene binding search deadline exceeded".to_owned()),
                super::elapsed_ms(&start),
                None,
            );
        }
        match check(&slots) {
            VerificationResult::SceneFail { .. } => {}
            result @ VerificationResult::SceneUnknown { .. } => {
                unknown.get_or_insert(result);
            }
            result => return result,
        }
    }
    unknown.unwrap_or_else(|| {
        scene_solver_result(scene, SatResult::Unsat, super::elapsed_ms(&start), None)
    })
}

pub(super) fn check_assignment_solver(
    solver: &super::AbideSolver,
    timeout_ms: u64,
    deadline: Option<Instant>,
) -> SatResult {
    // Encoding has consumed part of the budget since this assignment began.
    let Some(remaining) = super::clamp_timeout_to_deadline(timeout_ms, deadline) else {
        return SatResult::Unknown("scene binding search deadline exceeded".to_owned());
    };
    if remaining > 0 {
        solver.set_timeout(remaining);
    }
    solver.check()
}

pub(super) fn binding_domains(
    scene: &IRScene,
    stores: &super::SceneStores,
    scope: &std::collections::HashMap<String, usize>,
) -> super::SceneCheckResult<Vec<Range<usize>>> {
    scene
        .givens
        .iter()
        .map(|given| {
            let Some(store_name) = &given.store_name else {
                // initial_scene_scope inserts every given entity before this search.
                return Ok(0..scope[&given.entity]);
            };
            let Some((entity, start, count)) = stores.raw.get(store_name) else {
                return Err(super::scene_input_error(
                    scene,
                    format!("unknown store '{}' in given for {}", store_name, given.var),
                    None,
                ));
            };
            if *entity != given.entity {
                return Err(super::scene_input_error(
                    scene,
                    format!(
                "entity type mismatch: `let {} = one {} in {}` but store '{}' holds `{}`, not `{}`",
                given.var, given.entity, store_name, store_name, entity, given.entity),
                    None,
                ));
            }
            Ok(*start..start + count)
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn scene() -> IRScene {
        super::super::tests::empty_scene()
    }

    #[test]
    fn assignments_preserve_aliases_distinct_choices_and_store_offsets() {
        assert_eq!(
            binding_assignments(vec![2..4, 2..4]).collect::<Vec<_>>(),
            vec![vec![2, 2], vec![2, 3], vec![3, 2], vec![3, 3]]
        );
    }

    #[test]
    fn assignments_distinguish_no_bindings_from_an_empty_domain() {
        assert_eq!(
            binding_assignments(vec![]).collect::<Vec<_>>(),
            vec![Vec::<usize>::new()]
        );
        assert!(binding_assignments(vec![0..2, 3..3]).next().is_none());
    }

    #[test]
    fn binding_search_finds_a_later_witness() {
        let scene = scene();
        let mut calls = 0;
        let result = search_bindings(
            &scene,
            Instant::now(),
            None,
            [vec![0], vec![1]].into_iter(),
            |slots| {
                calls += 1;
                scene_solver_result(
                    &scene,
                    if slots[0] == 0 {
                        SatResult::Unsat
                    } else {
                        SatResult::Sat
                    },
                    0,
                    None,
                )
            },
        );
        assert!(matches!(result, VerificationResult::ScenePass { .. }));
        assert_eq!(calls, 2);
    }

    #[test]
    fn binding_search_preserves_unknown_unless_a_witness_is_found() {
        for later_sat in [false, true] {
            let scene = scene();
            let result = search_bindings(
                &scene,
                Instant::now(),
                None,
                [vec![0], vec![1]].into_iter(),
                |slots| {
                    let verdict = if slots[0] == 0 {
                        SatResult::Unknown("incomplete".to_owned())
                    } else if later_sat {
                        SatResult::Sat
                    } else {
                        SatResult::Unsat
                    };
                    scene_solver_result(&scene, verdict, 0, None)
                },
            );
            assert!(if later_sat {
                matches!(result, VerificationResult::ScenePass { .. })
            } else {
                matches!(result, VerificationResult::SceneUnknown { .. })
            });
        }
    }

    #[test]
    fn binding_search_only_reports_unsatisfiable_after_every_candidate() {
        let scene = scene();
        let mut calls = 0;
        let result = search_bindings(
            &scene,
            Instant::now(),
            None,
            binding_assignments(vec![0..2, 0..2]),
            |_| {
                calls += 1;
                scene_solver_result(&scene, SatResult::Unsat, 0, None)
            },
        );
        assert_eq!(calls, 4);
        assert!(
            matches!(result, VerificationResult::SceneFail { reason, .. }
            if reason == crate::messages::SCENE_UNSATISFIABLE)
        );
    }

    #[test]
    fn binding_search_propagates_encoding_errors() {
        let scene = scene();
        let result = search_bindings(
            &scene,
            Instant::now(),
            None,
            binding_assignments(vec![0..2, 0..2]),
            |_| {
                *super::super::scene_encoding_error(
                    &scene,
                    "unsupported expression".to_owned(),
                    None,
                )
            },
        );
        assert!(
            matches!(result, VerificationResult::VerificationError { reason, .. }
            if reason == "unsupported expression")
        );
    }

    #[test]
    fn assignment_enumeration_is_lazy_for_large_products() {
        assert_eq!(
            binding_assignments(vec![0..usize::MAX; 100]).next(),
            Some(vec![0; 100])
        );
    }

    #[test]
    fn assignment_solver_checks_deadline_after_encoding() {
        let solver = super::super::AbideSolver::new();
        assert!(matches!(
            check_assignment_solver(&solver, 1000, Some(Instant::now())),
            SatResult::Unknown(_)
        ));
    }

    #[test]
    fn binding_search_deadline_does_not_report_unsatisfiability() {
        let scene = scene();
        let now = Instant::now();
        let result = search_bindings(&scene, now, Some(now), [vec![0]].into_iter(), |_| {
            panic!("deadline must be checked before encoding another candidate")
        });
        assert!(matches!(result, VerificationResult::SceneUnknown { .. }));
    }
}

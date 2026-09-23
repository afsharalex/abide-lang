//! Deterministic cross-check of automaton acceptance against direct trace semantics.
use super::{Formula, GeneralizedBuchi, LassoWord};

#[test]
fn previous_negation_preserves_trace_start() {
    for initial in [vec![], vec![0]] {
        let word = LassoWord::new(vec![], vec![initial]);
        let strong = Formula::previously(Formula::atom(0));
        let weak = Formula::weak_previously(Formula::atom(0));
        assert!(!word.holds(&strong, 0));
        assert!(word.holds(&weak, 0));
        assert!(word.holds(&Formula::not(strong).nnf(), 0));
        assert!(!word.holds(&Formula::not(weak).nnf(), 0));
    }
}

#[test]
fn previous_uses_actual_predecessor_across_cycle_boundary() {
    let word = LassoWord::new(vec![vec![0]], vec![vec![], vec![0]]);
    let strong = Formula::previously(Formula::atom(0));
    let weak = Formula::weak_previously(Formula::atom(0));
    for (position, expected) in [false, true, false, true, false].into_iter().enumerate() {
        assert_eq!(word.holds(&strong, position), expected);
        assert_eq!(word.holds(&weak, position), position == 0 || expected);
        assert_eq!(
            word.holds(&Formula::not(strong.clone()).nnf(), position),
            !expected
        );
        assert_eq!(
            word.holds(&Formula::not(weak.clone()).nnf(), position),
            position != 0 && !expected
        );
    }
}

#[test]
fn inclusive_past_operators_use_current_value_at_trace_start() {
    for word in small_lassos() {
        let p = Formula::atom(0);
        let q = Formula::atom(1);
        for (operator, expected) in [
            (Formula::once(p.clone()), word.holds(&p, 0)),
            (Formula::historically(p.clone()), word.holds(&p, 0)),
            (Formula::since(p.clone(), q.clone()), word.holds(&q, 0)),
            (Formula::triggered(p, q.clone()), word.holds(&q, 0)),
        ] {
            assert_eq!(word.holds(&operator, 0), expected);
            assert_eq!(word.holds(&Formula::not(operator).nnf(), 0), !expected);
        }
    }
}

fn small_lassos() -> Vec<LassoWord> {
    let mut words = Vec::new();
    // Exhaust all two-atom valuations, including an empty prefix and cycles
    // whose final valuation differs from their first.
    for prefix_len in 0..=1 {
        for cycle_len in 1..=2 {
            for mut encoding in 0..4_usize.pow((prefix_len + cycle_len) as u32) {
                let mut states = Vec::new();
                for _ in 0..prefix_len + cycle_len {
                    let mask = encoding % 4;
                    encoding /= 4;
                    states.push((0..2).filter(|atom| mask & (1 << atom) != 0).collect());
                }
                let cycle = states.split_off(prefix_len);
                words.push(LassoWord::new(states, cycle));
            }
        }
    }
    words
}

#[test]
fn past_time_polarity_matrix_matches_independent_lasso_semantics() {
    let p = Formula::atom(0);
    let q = Formula::atom(1);
    let operators = [
        Formula::previously(p.clone()),
        Formula::weak_previously(p.clone()),
        Formula::once(p.clone()),
        Formula::historically(p.clone()),
        Formula::since(p.clone(), q.clone()),
        Formula::triggered(p, q),
    ];
    let words = small_lassos();
    assert_eq!(words.len(), 100);
    for operator in operators {
        for formula in [operator.clone(), Formula::not(operator)] {
            // Next evaluates past formulas after the prefix/cycle boundary,
            // without moving the trace origin as slicing the word would do.
            let contexts = [
                formula.clone(),
                Formula::next(formula.clone()),
                Formula::next(Formula::next(formula.clone())),
                Formula::next(Formula::next(Formula::next(formula.clone()))),
                Formula::eventually(formula.clone()),
                Formula::always(formula),
            ];
            for contextual in contexts {
                let automaton = GeneralizedBuchi::from_formula(&contextual, 2);
                for word in &words {
                    assert_eq!(
                        automaton.accepts_lasso(word),
                        word.holds(&contextual, 0),
                        "formula {contextual:?} disagreed on {word:?}"
                    );
                }
            }
        }
    }
}

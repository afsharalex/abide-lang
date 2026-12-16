//! Assumption set population and lemma subset containment checking.

use super::super::env::Env;
use super::super::error::{ElabError, ErrorKind};
use std::collections::HashMap;

// ── Assumption set population () ──────────────────────────────

/// Walk every verify/theorem/lemma's parsed `assume_block` and populate
/// its `assumption_set` with normalized fairness/stutter data per Item
/// 51. Runs after all systems are collected so event paths can be
/// resolved.
///
/// Resolution rules:
/// * `Sys::event` (2-segment path) is looked up in `env.systems[Sys]`.
///   The event must be present in that system.
/// * `event` (1-segment path) is searched across the verification
///   site's target systems. Resolved if exactly one match; rejected
///   as ambiguous on multiple matches; rejected as unknown on zero.
/// * Unknown event paths emit fatal `UNKNOWN_FAIR_EVENT` (or
///   `AMBIGUOUS_FAIR_EVENT`) diagnostics. The recovered normalized set
///   contains only resolved items so downstream tooling can still inspect
///   the program, but driver verification rejects the block before any
///   backend runs.
///
/// Construct defaults are already installed by `collect`; this pass
/// only flips `stutter` when the assume block contains an explicit
/// `Stutter` or `NoStutter` item.
pub(super) fn resolve_assumption_sets(env: &mut Env) {
    // Snapshot the system → executable action index. The inner map is action-name →
    // `is_parameterized`. The flag is used to populate `per_tuple` per
    // parameterized fair actions default to per-tuple fairness.
    let mut system_events: HashMap<String, HashMap<String, bool>> = env
        .systems
        .iter()
        .map(|(sys_name, sys)| {
            let actions: HashMap<String, bool> = sys
                .actions
                .iter()
                .map(|c| (c.name.clone(), !c.params.is_empty()))
                .collect();
            (sys_name.clone(), actions)
        })
        .collect();

    // Imported names keep their lexical keys for qualified paths; bound
    // receivers of the same declaration share its canonical type identity.
    for (key, system) in &env.systems {
        if key != &system.name && !system_events.contains_key(&system.name) {
            system_events.insert(system.name.clone(), system_events[key].clone());
        }
    }

    // Lemma fallback scope, computed once outside the mutable lemma
    // iteration. Lemmas have no `for SystemList` header, so they
    // resolve unqualified event names against ALL systems.
    let lemma_default_scope: Vec<String> = env.systems.keys().cloned().collect();

    // Collect all errors first, then push to env at the end (avoids
    // double mutable borrow on env).
    let mut new_errors: Vec<ElabError> = Vec::new();

    // resolve every `under { }` block exactly
    // once with its shared scope. The result is the canonical
    // `resolved_set` that every member theorem/lemma inherits as its
    // floor. Resolving once (instead of re-resolving the raw items
    // per member) is what makes `under` a real shared environment:
    // siblings cannot diverge on what an unqualified `fair tick`
    // means, and downstream checks can compare canonical
    // `EventRef`s instead of fragile path strings.
    // Empty let-bindings map for under blocks (they don't have let bindings).
    let empty_let_bindings: HashMap<String, String> = HashMap::new();

    for ub in &mut env.under_blocks {
        // Empty shared scope (under contains only lemmas) falls back
        // to the full system list, the same scope a standalone lemma
        // would use.
        let effective_scope: &[String] = if ub.scope.is_empty() {
            &lemma_default_scope
        } else {
            &ub.scope
        };
        populate_assumption_set_from_items(
            &mut ub.resolved_set,
            &ub.items,
            effective_scope,
            &system_events,
            &empty_let_bindings,
            &mut new_errors,
        );
    }
    // Snapshot the canonical resolved sets so we can index them while
    // iterating env.theorems / env.lemmas with mutable borrows.
    let under_resolved: Vec<crate::elab::types::AssumptionSet> = env
        .under_blocks
        .iter()
        .map(|ub| ub.resolved_set.clone())
        .collect();

    let all_systems: Vec<String> = env.systems.keys().cloned().collect();
    for verify in &mut env.verifies {
        // derive scope from let bindings.
        let scope: Vec<String> = verify
            .let_bindings
            .iter()
            .map(|lb| lb.system_type.clone())
            .collect();
        // Build instance-name → system-type map for dot-path resolution.
        let lb_map: HashMap<String, String> = verify
            .let_bindings
            .iter()
            .map(|lb| {
                (
                    lb.name.clone(),
                    env.aliases
                        .get(&lb.system_type)
                        .unwrap_or(&lb.system_type)
                        .clone(),
                )
            })
            .collect();
        resolve_return_claims(
            verify,
            &all_systems,
            &system_events,
            &lb_map,
            &mut new_errors,
        );
        if let Some(block) = &verify.assume_block {
            populate_scoped_assumptions(
                &mut verify.assumption_set,
                &block.items,
                (&scope, &all_systems),
                &system_events,
                &lb_map,
                &mut new_errors,
            );
        }
    }
    for theorem in &mut env.theorems {
        let scope: Vec<String> = theorem.targets.clone();
        if let Some(idx) = theorem.enclosing_under_idx {
            // floor = the canonical resolved set
            // from the shared `EUnderBlock`. We DO NOT re-resolve the
            // under's raw items here.
            theorem.assumption_set = under_resolved[idx].clone();

            // Build the inner per-construct assume_block as a delta of
            // RESOLVED items, then run the add-only check against
            // the under's resolved set. The check uses canonical
            // `EventRef`s, so alias / qualification differences (e.g.
            // outer `strong fair S::tick` and inner `fair tick` for
            // `for S`) are correctly recognized as the same event.
            if let Some(inner) = theorem.assume_block.as_ref() {
                let mut delta = build_assume_delta(inner, &scope, &system_events, &mut new_errors);
                // review fix: normalize the delta within itself
                // before checking, so an inner `fair X; strong fair X`
                // is recognized as effectively just `strong fair X` and
                // not flagged as a downgrade against an outer `strong fair X`.
                delta.normalize();
                check_under_add_only_resolved(&under_resolved[idx], &delta, &mut new_errors);
                merge_delta_into(&delta, &mut theorem.assumption_set);
                theorem.assumption_set.normalize();
            }
        } else {
            populate_assumption_set(
                &mut theorem.assumption_set,
                theorem.assume_block.as_ref(),
                &scope,
                &system_events,
                &empty_let_bindings,
                &mut new_errors,
            );
        }
    }
    for lemma in &mut env.lemmas {
        let scope: Vec<String> = lemma_default_scope.clone();
        if let Some(idx) = lemma.enclosing_under_idx {
            lemma.assumption_set = under_resolved[idx].clone();
            if let Some(inner) = lemma.assume_block.as_ref() {
                let mut delta = build_assume_delta(inner, &scope, &system_events, &mut new_errors);
                delta.normalize();
                check_under_add_only_resolved(&under_resolved[idx], &delta, &mut new_errors);
                merge_delta_into(&delta, &mut lemma.assumption_set);
                lemma.assumption_set.normalize();
            }
        } else {
            populate_assumption_set(
                &mut lemma.assumption_set,
                lemma.assume_block.as_ref(),
                &scope,
                &system_events,
                &empty_let_bindings,
                &mut new_errors,
            );
        }
    }

    // Surface aliases must not become distinct or missing fairness events in
    // the executable relation. Preserve the canonical system identity in IR.
    let canonicalize = |set: &mut super::super::types::AssumptionSet| {
        for events in [&mut set.weak_fair, &mut set.strong_fair, &mut set.per_tuple] {
            *events = std::mem::take(events)
                .into_iter()
                .map(|mut event| {
                    if let Some(system) = env.aliases.get(&event.system) {
                        event.system.clone_from(system);
                    }
                    event
                })
                .collect();
        }
        set.process_fair = std::mem::take(&mut set.process_fair)
            .into_iter()
            .map(|mut fair| {
                if let Some(system) = env.aliases.get(&fair.event.system) {
                    fair.event.system.clone_from(system);
                }
                fair
            })
            .collect();
        set.normalize();
    };
    for verify in &mut env.verifies {
        canonicalize(&mut verify.assumption_set);
        for target in &mut verify.returns {
            if let Some(system) = env.aliases.get(&target.system) {
                target.system.clone_from(system);
            }
        }
    }
    for theorem in &mut env.theorems {
        canonicalize(&mut theorem.assumption_set);
    }
    for lemma in &mut env.lemmas {
        canonicalize(&mut lemma.assumption_set);
    }
    for under in &mut env.under_blocks {
        canonicalize(&mut under.resolved_set);
    }

    for err in new_errors {
        env.errors.push(err);
    }
}

/// a normalized "delta" view of an `assume { }`
/// block — its items resolved into canonical `EventRef`s, with the
/// stutter explicit-flag preserved. Used for the add-only check
/// (`check_under_add_only_resolved`) and for merging the inner items
/// into a member's effective assumption set.
pub(super) struct AssumeDelta {
    /// `Some(true)` if the block contains `stutter`, `Some(false)` if
    /// it contains `no stutter`, `None` if neither was specified.
    /// Spans point at the originating item for diagnostics.
    explicit_stutter: Option<(bool, crate::span::Span)>,
    /// Resolved weak-fair events with their item spans.
    weak_fair: Vec<(crate::elab::types::EventRef, crate::span::Span)>,
    /// Resolved strong-fair events with their item spans.
    strong_fair: Vec<(crate::elab::types::EventRef, crate::span::Span)>,
    /// Subset of `weak_fair ∪ strong_fair` whose events are
    /// parameterized. See `AssumptionSet::per_tuple`.
    per_tuple: std::collections::BTreeSet<crate::elab::types::EventRef>,
    /// Resolved process fairness assumptions.
    process_fair: Vec<crate::elab::types::ProcessFairRef>,
}

impl AssumeDelta {
    /// Apply the AssumptionSet normalization rule () within
    /// this delta only: if an event appears in both `weak_fair` and
    /// `strong_fair`, drop the weak entry. Strong fairness implies
    /// weak fairness, so the delta's effective contribution for that
    /// event is "strong" — the user redundantly listed both.
    ///
    /// **Run BEFORE the add-only check.** Without this normalization
    /// step, an inner `assume { fair X; strong fair X }` inside an
    /// `under { strong fair X... }` would be wrongly flagged as a
    /// downgrade attempt — the raw `weak_fair` bucket would still
    /// contain `X`, even though the delta's effective contribution is
    /// just `strong fair X`, which is identical to the outer.
    fn normalize(&mut self) {
        let strong_evs: std::collections::BTreeSet<crate::elab::types::EventRef> =
            self.strong_fair.iter().map(|(e, _)| e.clone()).collect();
        self.weak_fair.retain(|(e, _)| !strong_evs.contains(e));
        let strong_steps: std::collections::BTreeSet<crate::elab::types::EventRef> = self
            .process_fair
            .iter()
            .filter(|fair| fair.strong)
            .map(|fair| fair.event.clone())
            .collect();
        self.process_fair
            .retain(|fair| fair.strong || !strong_steps.contains(&fair.event));
    }
}

/// Resolve `assert returns X;` claims. `X` is `System::operation` (any
/// declared system, so a callee of another system can be named) or
/// `instance.operation` through a `let` binding; the separator decides
/// when a name is both (see `path_owner`). A block with a return
/// claim holds only that one claim.
fn resolve_return_claims(
    verify: &mut crate::elab::types::EVerify,
    systems: &[String],
    system_events: &HashMap<String, HashMap<String, bool>>,
    instances: &HashMap<String, String>,
    errors: &mut Vec<ElabError>,
) {
    if verify.return_claims.is_empty() {
        return;
    }
    if verify.return_claims.len() > 1 || !verify.asserts.is_empty() {
        let span = verify.return_claims[0].span;
        errors.push(ElabError::with_span(
            ErrorKind::InvalidScope,
            crate::messages::RETURN_CLAIM_ALONE.to_owned(),
            "return claim",
            span,
        ));
        return;
    }
    for claim in &verify.return_claims {
        let resolved = match claim.path.segments.as_slice() {
            [_, operation] | [_, _, operation] => super::path_owner(
                &claim.path,
                |name| systems.iter().any(|s| s == name),
                |name| instances.get(name).cloned(),
            )
            .filter(|system| {
                system_events
                    .get(system)
                    .is_some_and(|events| events.contains_key(operation))
            })
            .map(|system| super::bound_event_ref(&claim.path, system, operation, instances)),
            _ => None,
        };
        match resolved {
            Some(event) => verify.returns.push(event),
            None => errors.push(ElabError::with_span(
                ErrorKind::UndefinedRef,
                format!(
                    "{}: `{}`",
                    crate::messages::RETURN_CLAIM_UNKNOWN_OPERATION,
                    claim.path.display()
                ),
                "return claim",
                claim.span,
            )),
        }
    }
}

/// Resolve every item in an `AssumeBlock` into canonical `EventRef`s
/// and return the resulting `AssumeDelta`. Emits diagnostics for
/// unknown / ambiguous event paths via `populate_assumption_set`'s
/// helpers. The returned delta contains only resolved items and must be
/// considered usable only when no fatal diagnostics were emitted.
pub(super) fn build_assume_delta(
    block: &crate::ast::AssumeBlock,
    scope: &[String],
    system_events: &HashMap<String, HashMap<String, bool>>,
    errors: &mut Vec<ElabError>,
) -> AssumeDelta {
    let empty_lb: HashMap<String, String> = HashMap::new();
    build_assume_delta_with_bindings(block, scope, system_events, &empty_lb, errors)
}

pub(super) fn build_assume_delta_with_bindings(
    block: &crate::ast::AssumeBlock,
    scope: &[String],
    system_events: &HashMap<String, HashMap<String, bool>>,
    let_bindings: &HashMap<String, String>,
    errors: &mut Vec<ElabError>,
) -> AssumeDelta {
    use crate::ast::AssumeItem;
    let mut delta = AssumeDelta {
        explicit_stutter: None,
        weak_fair: Vec::new(),
        strong_fair: Vec::new(),
        per_tuple: std::collections::BTreeSet::new(),
        process_fair: Vec::new(),
    };
    for item in &block.items {
        match item {
            AssumeItem::Stutter { span } => {
                delta.explicit_stutter = Some((true, *span));
            }
            AssumeItem::NoStutter { span } => {
                delta.explicit_stutter = Some((false, *span));
            }
            AssumeItem::Fair { path, span } => {
                if let Some((ev_ref, is_param)) = super::resolve_event_path(
                    path,
                    scope,
                    system_events,
                    let_bindings,
                    errors,
                    *span,
                ) {
                    if is_param {
                        delta.per_tuple.insert(ev_ref.clone());
                    }
                    delta.weak_fair.push((ev_ref, *span));
                }
            }
            AssumeItem::StrongFair { path, span } => {
                if let Some((ev_ref, is_param)) = super::resolve_event_path(
                    path,
                    scope,
                    system_events,
                    let_bindings,
                    errors,
                    *span,
                ) {
                    if is_param {
                        delta.per_tuple.insert(ev_ref.clone());
                    }
                    delta.strong_fair.push((ev_ref, *span));
                }
            }
            // `fair* X` is the conjunction of start fairness (recorded as
            // `fair X` is) and step fairness for each live invocation.
            AssumeItem::FairStar { strong, path, span } => {
                if let Some((event, is_param)) = super::resolve_event_path(
                    path,
                    scope,
                    system_events,
                    let_bindings,
                    errors,
                    *span,
                ) {
                    if is_param {
                        delta.per_tuple.insert(event.clone());
                    }
                    if *strong {
                        delta.strong_fair.push((event.clone(), *span));
                    } else {
                        delta.weak_fair.push((event.clone(), *span));
                    }
                    delta.process_fair.push(crate::elab::types::ProcessFairRef {
                        event,
                        target: abide_core::operation::FairTarget::Step,
                        strong: *strong,
                    });
                }
            }
            // Store, Let, Proc, activation, and initial constraints are handled during
            // collection, not during assumption set resolution.
            AssumeItem::Store(_)
            | AssumeItem::Let(_)
            | AssumeItem::Proc(_)
            | AssumeItem::Activate(_)
            | AssumeItem::Constraint { .. } => {}
        }
    }
    delta
}

/// Merge an `AssumeDelta` into an existing `AssumptionSet` (e.g. the
/// floor inherited from an enclosing `under` block). Stutter is
/// overwritten when the delta has an explicit value; fair events are
/// unioned. The caller is expected to call `set.normalize()` after
/// merging.
pub(super) fn merge_delta_into(delta: &AssumeDelta, set: &mut crate::elab::types::AssumptionSet) {
    if let Some((stut, _)) = delta.explicit_stutter {
        set.stutter = stut;
        set.stutter_provenance = if stut {
            crate::elab::types::StutterProvenance::ExplicitStutter
        } else {
            crate::elab::types::StutterProvenance::ExplicitNoStutter
        };
    }
    for (ev, _) in &delta.weak_fair {
        set.weak_fair.insert(ev.clone());
    }
    for (ev, _) in &delta.strong_fair {
        set.strong_fair.insert(ev.clone());
    }
    for ev in &delta.per_tuple {
        set.per_tuple.insert(ev.clone());
    }
    for fair in &delta.process_fair {
        set.process_fair.insert(fair.clone());
    }
}

/// enforce add-only inheritance between an
/// enclosing `under` block (already resolved into a canonical
/// `AssumptionSet`) and a member's per-construct `assume { }` block
/// (resolved into an `AssumeDelta`).
///
/// The inner delta can only **add** to the outer environment. It is
/// forbidden to:
///
/// - Toggle stutter against the outer (silent `under` inherits the
///   construct default `stutter: true` per, so an inner `no stutter`
///   is rejected even when the outer is silent on stutter).
/// - Downgrade strong fairness to weak fairness on the same event,
///   compared on canonical `EventRef`s — so outer `strong fair S::tick`
///   plus inner `fair tick` (in scope `[S]`) is a downgrade, not just
///   when both spellings happen to match syntactically.
///
/// Removing fairness is impossible by construction (the merge takes
/// the union, never the difference), so this check polices only the
/// two cases above.
pub(super) fn check_under_add_only_resolved(
    under_resolved: &crate::elab::types::AssumptionSet,
    delta: &AssumeDelta,
    errors: &mut Vec<ElabError>,
) {
    if let Some((inner_stutter, span)) = delta.explicit_stutter {
        if inner_stutter != under_resolved.stutter {
            let (inner_label, outer_label) = if inner_stutter {
                ("stutter", "no stutter")
            } else {
                ("no stutter", "stutter")
            };
            errors.push(
                ElabError::with_span(
                    ErrorKind::InvalidScope,
                    format!(
                        "{}: inner `{inner_label}` would toggle the enclosing `under` block's `{outer_label}`",
                        crate::messages::UNDER_ADD_ONLY_VIOLATION
                    ),
                    "under block",
                    span,
                )
                .with_help(crate::messages::HINT_UNDER_ADD_ONLY_VIOLATION),
            );
        }
    }
    for (ev, span) in &delta.weak_fair {
        if under_resolved.strong_fair.contains(ev) {
            errors.push(
                ElabError::with_span(
                    ErrorKind::InvalidScope,
                    format!(
                        "{}: inner `fair {ev}` would downgrade the enclosing `under` block's `strong fair {ev}`",
                        crate::messages::UNDER_ADD_ONLY_VIOLATION
                    ),
                    "under block",
                    *span,
                )
                .with_help(crate::messages::HINT_UNDER_ADD_ONLY_VIOLATION),
            );
        }
    }
}

pub(super) fn resolve_by_lemmas_subset_containment(env: &mut Env) {
    use crate::elab::env::DeclKind;
    use crate::elab::types::AssumptionSet;

    // Snapshot lemma assumption sets indexed by bare name so the
    // theorem loop can borrow `env.theorems` mutably (well, immutably
    // here) without conflicting with `env.lemmas` access. The bare
    // key is safe because `env.lemmas` is the post-`build_working_namespace`
    // module-filtered view and bare names are unique within a module.
    let lemma_sets: HashMap<String, AssumptionSet> = env
        .lemmas
        .iter()
        .map(|l| (l.name.clone(), l.assumption_set.clone()))
        .collect();

    let current_module = env.module_name.clone();

    let mut new_errors: Vec<ElabError> = Vec::new();
    for theorem in &env.theorems {
        for by_ref in &theorem.by_lemmas {
            let display = by_ref.segments.join("::");

            // Path-arity validation: a lemma path is `name` or
            // `Mod::name`. Anything else is a parse-time well-formedness
            // failure that the parser cannot enforce on its own.
            if by_ref.segments.is_empty() || by_ref.segments.len() > 2 {
                new_errors.push(
                    ElabError::with_span(
                        ErrorKind::UndefinedRef,
                        format!(
                            "{}: lemma path `{display}` must be `name` or `Mod::name`",
                            crate::messages::LEMMA_ASSUMPTION_NOT_SUBSET
                        ),
                        "by lemma",
                        by_ref.span,
                    )
                    .with_help(crate::messages::HINT_LEMMA_ASSUMPTION_NOT_SUBSET),
                );
                continue;
            }

            // Resolve the path through the canonical decl registry.
            // For bare `name`, default the target module to the
            // current one — same convention as elsewhere in the elab.
            let (target_module, lemma_name): (Option<&str>, &str) = if by_ref.segments.len() == 2 {
                (
                    Some(by_ref.segments[0].as_str()),
                    by_ref.segments[1].as_str(),
                )
            } else {
                (current_module.as_deref(), by_ref.segments[0].as_str())
            };
            let decl_key = crate::elab::env::Env::qualified_key(target_module, lemma_name);
            let Some(decl) = env.decls.get(&decl_key) else {
                new_errors.push(
                    ElabError::with_span(
                        ErrorKind::UndefinedRef,
                        format!(
                            "{}: `{display}` is not a declared lemma",
                            crate::messages::LEMMA_ASSUMPTION_NOT_SUBSET
                        ),
                        "by lemma",
                        by_ref.span,
                    )
                    .with_help(crate::messages::HINT_LEMMA_ASSUMPTION_NOT_SUBSET),
                );
                continue;
            };

            // Kind validation: the canonical decl must actually be a
            // lemma. Reject everything else with a clean diagnostic
            // instead of silently no-op'ing.
            if decl.kind != DeclKind::Lemma {
                new_errors.push(
                    ElabError::with_span(
                        ErrorKind::UndefinedRef,
                        format!(
                            "{}: `{display}` is a {kind:?}, not a lemma",
                            crate::messages::LEMMA_ASSUMPTION_NOT_SUBSET,
                            kind = decl.kind
                        ),
                        "by lemma",
                        by_ref.span,
                    )
                    .with_help(crate::messages::HINT_LEMMA_ASSUMPTION_NOT_SUBSET),
                );
                continue;
            }

            // Cross-module references: the resolved decl must live in
            // the current module. Lemma reuse across module boundaries
            // currently requires explicit support in the working
            // namespace import flow, so reject it clearly here.
            if decl.module.as_deref() != current_module.as_deref() {
                let decl_mod = decl.module.as_deref().unwrap_or("<unmoduled>");
                let cur_mod = current_module.as_deref().unwrap_or("<unmoduled>");
                new_errors.push(
                    ElabError::with_span(
                        ErrorKind::InvalidScope,
                        format!(
                            "{}: lemma `{display}` is declared in module `{decl_mod}` but the theorem is in module `{cur_mod}` — cross-module `by` references are not yet supported",
                            crate::messages::LEMMA_ASSUMPTION_NOT_SUBSET
                        ),
                        "by lemma",
                        by_ref.span,
                    )
                    .with_help(crate::messages::HINT_LEMMA_ASSUMPTION_NOT_SUBSET),
                );
                continue;
            }

            // The decl-system lookup has already disambiguated `(module,
            // name)`, so the bare-name access into the module-filtered
            // `env.lemmas` is safe.
            let Some(lemma_set) = lemma_sets.get(lemma_name) else {
                // Should not happen — if `env.decls` agrees the lemma
                // exists in the current module, `env.lemmas` must have
                // it after `build_working_namespace`. Defensive only.
                continue;
            };

            if !AssumptionSet::lemma_usable(lemma_set, &theorem.assumption_set) {
                let lemma_str = format_assumption_set(lemma_set);
                let theorem_str = format_assumption_set(&theorem.assumption_set);
                let missing = compute_missing(lemma_set, &theorem.assumption_set);
                new_errors.push(
                    ElabError::with_span(
                        ErrorKind::InvalidScope,
                        format!(
                            r"{}: theorem `{}` cannot use lemma `{display}`
	Lemma assumes: {{ {lemma_str} }}
	Theorem provides: {{ {theorem_str} }}
	Missing: {missing}",
                            crate::messages::LEMMA_ASSUMPTION_NOT_SUBSET,
                            theorem.name,
                        ),
                        "by lemma",
                        by_ref.span,
                    )
                    .with_help(crate::messages::HINT_LEMMA_ASSUMPTION_NOT_SUBSET),
                );
            }
        }
    }
    for err in new_errors {
        env.errors.push(err);
    }
}

/// Render an `AssumptionSet` in the canonical diagnostic
/// format: stutter mode first, then weak fair items, then strong fair
/// items, separated by `, `.
pub(super) fn format_assumption_set(set: &crate::elab::types::AssumptionSet) -> String {
    let mut parts: Vec<String> = Vec::new();
    parts.push(match set.stutter_provenance {
        crate::elab::types::StutterProvenance::Default => "default stutter".to_owned(),
        crate::elab::types::StutterProvenance::ExplicitStutter => "stutter".to_owned(),
        crate::elab::types::StutterProvenance::ExplicitNoStutter => "no stutter".to_owned(),
    });
    for ev in &set.weak_fair {
        parts.push(format!("fair {ev}"));
    }
    for ev in &set.strong_fair {
        parts.push(format!("strong fair {ev}"));
    }
    parts.join(", ")
}

/// Compute the comma-separated list of items in `lemma` that are not
/// covered by `theorem`, used as the `Missing:` clause in the /// diagnostic format.
pub(super) fn compute_missing(
    lemma: &crate::elab::types::AssumptionSet,
    theorem: &crate::elab::types::AssumptionSet,
) -> String {
    let mut missing: Vec<String> = Vec::new();
    if !lemma.stutter && theorem.stutter {
        // The lemma was proved without stutter; the theorem admits
        // stuttering traces — the lemma's claim is too narrow.
        missing.push("no stutter".to_owned());
    }
    for ev in &lemma.strong_fair {
        if !theorem.strong_fair.contains(ev) {
            missing.push(format!("strong fair {ev}"));
        }
    }
    for ev in &lemma.weak_fair {
        if !theorem.weak_fair.contains(ev) && !theorem.strong_fair.contains(ev) {
            missing.push(format!("fair {ev}"));
        }
    }
    if missing.is_empty() {
        "<none>".to_owned()
    } else {
        missing.join(", ")
    }
}

/// Populate a single `AssumptionSet` from a parsed `AssumeBlock`.
/// `scope` is the list of system names visible at the verification site
/// (used to resolve unqualified event names and to enforce that
/// qualified `Sys::event` paths reference systems in scope).
pub(super) fn populate_assumption_set(
    set: &mut crate::elab::types::AssumptionSet,
    block: Option<&crate::ast::AssumeBlock>,
    scope: &[String],
    system_events: &HashMap<String, HashMap<String, bool>>,
    let_bindings: &HashMap<String, String>,
    errors: &mut Vec<ElabError>,
) {
    let Some(block) = block else {
        // No assume block — keep the construct default already installed
        // by collect. Nothing to do.
        return;
    };
    populate_assumption_set_from_items(
        set,
        &block.items,
        scope,
        system_events,
        let_bindings,
        errors,
    );
}

/// Same as `populate_assumption_set` but takes an items slice directly.
/// Used by the under-block resolver, which carries items
/// without the surrounding `AssumeBlock` wrapper.
pub(super) fn populate_assumption_set_from_items(
    set: &mut crate::elab::types::AssumptionSet,
    items: &[crate::ast::AssumeItem],
    scope: &[String],
    system_events: &HashMap<String, HashMap<String, bool>>,
    let_bindings: &HashMap<String, String>,
    errors: &mut Vec<ElabError>,
) {
    populate_scoped_assumptions(
        set,
        items,
        (scope, scope),
        system_events,
        let_bindings,
        errors,
    );
}

fn populate_scoped_assumptions(
    set: &mut crate::elab::types::AssumptionSet,
    items: &[crate::ast::AssumeItem],
    (scope, nested_scope): (&[String], &[String]),
    system_events: &HashMap<String, HashMap<String, bool>>,
    let_bindings: &HashMap<String, String>,
    errors: &mut Vec<ElabError>,
) {
    use crate::ast::AssumeItem;
    for item in items {
        match item {
            AssumeItem::Stutter { .. } => {
                set.stutter = true;
                set.stutter_provenance = crate::elab::types::StutterProvenance::ExplicitStutter;
            }
            AssumeItem::NoStutter { .. } => {
                set.stutter = false;
                set.stutter_provenance = crate::elab::types::StutterProvenance::ExplicitNoStutter;
            }
            AssumeItem::Fair { path, span } => {
                if let Some((ev_ref, is_param)) = super::resolve_event_path(
                    path,
                    scope,
                    system_events,
                    let_bindings,
                    errors,
                    *span,
                ) {
                    if is_param {
                        set.per_tuple.insert(ev_ref.clone());
                    }
                    set.weak_fair.insert(ev_ref);
                }
            }
            AssumeItem::StrongFair { path, span } => {
                if let Some((ev_ref, is_param)) = super::resolve_event_path(
                    path,
                    scope,
                    system_events,
                    let_bindings,
                    errors,
                    *span,
                ) {
                    if is_param {
                        set.per_tuple.insert(ev_ref.clone());
                    }
                    set.strong_fair.insert(ev_ref);
                }
            }
            // `fair* X`: start fairness plus step fairness (see above).
            AssumeItem::FairStar { strong, path, span } => {
                if let Some((event, is_param)) = super::resolve_event_path(
                    path,
                    // Lowering checks transitive reachability for a qualified
                    // starred target. Receiver names remain in the root scope.
                    if path.separators == [crate::ast::PathSeparator::Qualified] {
                        nested_scope
                    } else {
                        scope
                    },
                    system_events,
                    let_bindings,
                    errors,
                    *span,
                ) {
                    if is_param {
                        set.per_tuple.insert(event.clone());
                    }
                    if *strong {
                        set.strong_fair.insert(event.clone());
                    } else {
                        set.weak_fair.insert(event.clone());
                    }
                    set.process_fair.insert(crate::elab::types::ProcessFairRef {
                        event,
                        target: abide_core::operation::FairTarget::Step,
                        strong: *strong,
                    });
                }
            }
            // Store, Let, Proc, and initial constraints are handled during collection.
            AssumeItem::Store(_)
            | AssumeItem::Let(_)
            | AssumeItem::Proc(_)
            | AssumeItem::Activate(_)
            | AssumeItem::Constraint { .. } => {}
        }
    }
    set.normalize();
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::{AssumeBlock, AssumeItem, ByLemmaRef, EventPath, Visibility};
    use crate::elab::env::{DeclInfo, DeclKind};
    use crate::elab::types::{
        AssumptionSet, ELemma, ELetBinding, ESystem, ESystemAction, ETheorem, EVerify, EventRef,
        StutterProvenance, Ty,
    };
    use crate::span::Span;
    use std::collections::HashMap;

    fn span(start: usize) -> Span {
        Span {
            start,
            end: start + 1,
        }
    }

    fn event_path(segments: &[&str]) -> EventPath {
        EventPath::qualified(
            segments
                .iter()
                .map(|segment| (*segment).to_owned())
                .collect(),
            span(1),
        )
    }

    fn assume_block(items: Vec<AssumeItem>) -> AssumeBlock {
        AssumeBlock {
            items,
            span: span(0),
        }
    }

    fn system_with_actions() -> ESystem {
        ESystem {
            name: "S".to_owned(),
            implements: None,
            deps: vec![],
            fields: vec![],
            store_params: vec![],
            scopes: vec![],
            commands: vec![],
            actions: vec![
                ESystemAction {
                    body_kind: abide_core::operation::OperationBodyKind::Atomic,
                    preconditions: Vec::new(),
                    name: "tick".to_owned(),
                    params: vec![],
                    ensures: vec![],
                    guards: vec![],
                    body: vec![],
                    return_expr: None,
                    span: None,
                },
                ESystemAction {
                    body_kind: abide_core::operation::OperationBodyKind::Atomic,
                    preconditions: Vec::new(),
                    name: "param_tick".to_owned(),
                    params: vec![(
                        "n".to_owned(),
                        Ty::Builtin(crate::elab::types::BuiltinTy::Int),
                    )],
                    ensures: vec![],
                    guards: vec![],
                    body: vec![],
                    return_expr: None,
                    span: None,
                },
            ],
            queries: vec![],
            fsm_decls: vec![],
            derived_fields: vec![],
            invariants: vec![],
            preds: vec![],
            let_bindings: vec![],
            procs: vec![],
            proc_uses: vec![],
            span: None,
        }
    }

    #[test]
    fn duplicate_instance_bindings_are_rejected_before_resolving_event_targets() {
        let program = abide_syntax::parse::parse_string("system A { command run() = {} } system B { command run() = {} } verify v { assume { let k = A {}; let k = B {}; fair k.run; } assert returns k.run; }").unwrap();
        let (_, errors) = crate::elab::elaborate(&program);
        assert!(
            errors
                .iter()
                .any(|e| e.message.contains("duplicate system instance binding `k`")),
            "{errors:?}"
        );
    }

    fn verify_with_assume(block: AssumeBlock) -> EVerify {
        EVerify {
            name: "v".to_owned(),
            depth: None,
            stores: vec![],
            proc_bounds: vec![],
            let_bindings: vec![ELetBinding {
                name: "s".to_owned(),
                system_type: "S".to_owned(),
                store_bindings: vec![],
            }],
            activations: vec![],
            initial_constraints: vec![],
            assume_block: Some(block),
            assumption_set: AssumptionSet::default_for_verify(),
            asserts: vec![],
            return_claims: vec![],
            returns: vec![],
            span: None,
            file: None,
        }
    }

    /// The same colliding name resolves by its separator: `Worker.run` is
    /// the bound `Fast` instance's operation, `Worker::run` the `Worker`
    /// system's.
    #[test]
    fn return_claim_targets_follow_their_separator() {
        let systems = vec!["Worker".to_owned(), "Fast".to_owned()];
        let system_events = HashMap::from([
            (
                "Worker".to_owned(),
                HashMap::from([("run".to_owned(), false)]),
            ),
            (
                "Fast".to_owned(),
                HashMap::from([("run".to_owned(), false)]),
            ),
        ]);
        let resolve = |separator: crate::ast::PathSeparator| {
            let mut verify = verify_with_assume(assume_block(vec![]));
            verify.let_bindings = vec![ELetBinding {
                name: "Worker".to_owned(),
                system_type: "Fast".to_owned(),
                store_bindings: vec![],
            }];
            verify.return_claims = vec![crate::ast::ReturnClaim {
                path: EventPath {
                    segments: vec!["Worker".to_owned(), "run".to_owned()],
                    separators: vec![separator],
                    span: span(1),
                },
                span: span(1),
            }];
            let mut errors = Vec::new();
            resolve_return_claims(
                &mut verify,
                &systems,
                &system_events,
                &HashMap::from([("Worker".into(), "Fast".into())]),
                &mut errors,
            );
            assert!(errors.is_empty(), "{errors:?}");
            verify.returns
        };
        assert_eq!(
            resolve(crate::ast::PathSeparator::Member),
            vec![EventRef::new("Fast", "run")]
        );
        assert_eq!(
            resolve(crate::ast::PathSeparator::Qualified),
            vec![EventRef::new("Worker", "run")]
        );
    }

    fn lemma(name: &str, set: AssumptionSet) -> ELemma {
        ELemma {
            name: name.to_owned(),
            assume_block: None,
            enclosing_under_idx: None,
            assumption_set: set,
            body: vec![],
            span: None,
            file: None,
        }
    }

    fn theorem(name: &str, set: AssumptionSet, by_lemmas: Vec<ByLemmaRef>) -> ETheorem {
        ETheorem {
            name: name.to_owned(),
            targets: vec!["S".to_owned()],
            assume_block: None,
            enclosing_under_idx: None,
            assumption_set: set,
            invariants: vec![],
            shows: vec![],
            by_file: None,
            by_lemmas,
            span: None,
            file: None,
        }
    }

    fn decl(kind: DeclKind, name: &str, module: Option<&str>) -> DeclInfo {
        DeclInfo {
            kind,
            name: name.to_owned(),
            ty: None,
            visibility: Visibility::Private,
            module: module.map(str::to_owned),
            span: None,
            file: None,
        }
    }

    fn by_ref(segments: &[&str]) -> ByLemmaRef {
        ByLemmaRef {
            segments: segments
                .iter()
                .map(|segment| (*segment).to_owned())
                .collect(),
            span: span(3),
        }
    }

    fn resolved(items: Vec<AssumeItem>) -> AssumptionSet {
        let mut env = Env::new();
        env.systems.insert("S".to_owned(), system_with_actions());
        env.verifies.push(verify_with_assume(assume_block(items)));
        resolve_assumption_sets(&mut env);
        assert!(env.errors.is_empty(), "unexpected errors: {:?}", env.errors);
        env.verifies[0].assumption_set.clone()
    }

    fn fair(strong: bool, star: bool, n: usize) -> AssumeItem {
        let path = event_path(&["S", "tick"]);
        match (strong, star) {
            (false, false) => AssumeItem::Fair {
                path,
                span: span(n),
            },
            (true, false) => AssumeItem::StrongFair {
                path,
                span: span(n),
            },
            (strong, true) => AssumeItem::FairStar {
                strong,
                path,
                span: span(n),
            },
        }
    }

    fn step(strong: bool) -> crate::elab::types::ProcessFairRef {
        crate::elab::types::ProcessFairRef {
            event: EventRef::new("S", "tick"),
            target: abide_core::operation::FairTarget::Step,
            strong,
        }
    }

    /// `fair* X` is the conjunction of start fairness (recorded exactly as
    /// `fair X` is) and step fairness; repeating either component changes
    /// nothing, and each target keeps the strongest strength requested.
    #[test]
    fn starred_fairness_records_start_and_step_components() {
        let tick = EventRef::new("S", "tick");
        let star = resolved(vec![fair(false, true, 1)]);
        assert_eq!(star.weak_fair, [tick.clone()].into());
        assert!(star.strong_fair.is_empty());
        assert_eq!(star.process_fair, [step(false)].into());

        let start_only = resolved(vec![fair(false, false, 1)]);
        assert_eq!(start_only.weak_fair, star.weak_fair);
        assert!(start_only.process_fair.is_empty());

        assert_eq!(
            resolved(vec![fair(false, false, 1), fair(false, true, 2)]),
            star
        );
        assert_eq!(
            resolved(vec![fair(false, true, 1), fair(false, true, 2)]),
            star
        );

        let strong_star = resolved(vec![fair(true, true, 1)]);
        assert!(strong_star.weak_fair.is_empty());
        assert_eq!(strong_star.strong_fair, [tick.clone()].into());
        assert_eq!(strong_star.process_fair, [step(true)].into());
        assert_eq!(
            resolved(vec![fair(false, true, 1), fair(true, true, 2)]),
            strong_star
        );

        // Strong start with weak step, and weak start with strong step.
        let mixed = resolved(vec![fair(false, true, 1), fair(true, false, 2)]);
        assert!(mixed.weak_fair.is_empty());
        assert_eq!(mixed.strong_fair, [tick.clone()].into());
        assert_eq!(mixed.process_fair, [step(false)].into());
        let mixed = resolved(vec![fair(true, true, 1), fair(false, false, 2)]);
        assert_eq!(mixed.strong_fair, [tick].into());
        assert_eq!(mixed.process_fair, [step(true)].into());
    }

    #[test]
    fn assumption_resolve_populates_verify_fairness_and_per_tuple() {
        let mut env = Env::new();
        env.systems.insert("S".to_owned(), system_with_actions());
        env.verifies.push(verify_with_assume(assume_block(vec![
            AssumeItem::NoStutter { span: span(10) },
            AssumeItem::StrongFair {
                path: event_path(&["S", "param_tick"]),
                span: span(11),
            },
        ])));

        resolve_assumption_sets(&mut env);

        let set = &env.verifies[0].assumption_set;
        assert!(!set.stutter);
        assert_eq!(set.stutter_provenance, StutterProvenance::ExplicitNoStutter);
        let param_event = EventRef::new("S", "param_tick");
        assert!(set.strong_fair.contains(&param_event));
        assert!(
            set.per_tuple.contains(&param_event),
            "parameterized fair actions should default to per-tuple fairness"
        );
        assert!(env.errors.is_empty(), "unexpected errors: {:?}", env.errors);
    }

    #[test]
    fn assumption_merge_delta_applies_explicit_stutter_and_fairness_sets() {
        let system_events = HashMap::from([(
            "S".to_owned(),
            HashMap::from([("tick".to_owned(), false), ("param_tick".to_owned(), true)]),
        )]);
        let mut errors = Vec::new();
        let delta = build_assume_delta(
            &assume_block(vec![
                AssumeItem::Stutter { span: span(20) },
                AssumeItem::Fair {
                    path: event_path(&["S", "tick"]),
                    span: span(21),
                },
                AssumeItem::StrongFair {
                    path: event_path(&["S", "param_tick"]),
                    span: span(22),
                },
            ]),
            &["S".to_owned()],
            &system_events,
            &mut errors,
        );
        let mut set = AssumptionSet::default_for_verify();
        set.stutter = false;
        set.stutter_provenance = StutterProvenance::ExplicitNoStutter;

        merge_delta_into(&delta, &mut set);
        set.normalize();

        assert!(errors.is_empty(), "unexpected errors: {:?}", errors);
        assert!(set.stutter);
        assert_eq!(set.stutter_provenance, StutterProvenance::ExplicitStutter);
        assert!(set.weak_fair.contains(&EventRef::new("S", "tick")));
        assert!(set.strong_fair.contains(&EventRef::new("S", "param_tick")));
        assert!(set.per_tuple.contains(&EventRef::new("S", "param_tick")));
    }

    #[test]
    fn assumption_under_add_only_rejects_stutter_toggle_and_strong_to_weak_downgrade() {
        let mut under = AssumptionSet::default_for_theorem_or_lemma();
        under.stutter = true;
        under.strong_fair.insert(EventRef::new("S", "tick"));
        let delta = AssumeDelta {
            explicit_stutter: Some((false, span(30))),
            weak_fair: vec![(EventRef::new("S", "tick"), span(31))],
            strong_fair: vec![],
            per_tuple: Default::default(),
            process_fair: vec![],
        };
        let mut errors = Vec::new();

        check_under_add_only_resolved(&under, &delta, &mut errors);

        assert_eq!(errors.len(), 2);
        assert!(errors.iter().any(|error| error.message.contains("toggle")));
        assert!(errors
            .iter()
            .any(|error| error.message.contains("downgrade")));
    }

    #[test]
    fn assumption_by_lemma_resolution_rejects_bad_paths_and_cross_module_refs() {
        let mut env = Env::new();
        env.module_name = Some("A".to_owned());
        env.systems.insert("S".to_owned(), system_with_actions());
        env.lemmas.push(lemma(
            "local_helper",
            AssumptionSet::default_for_theorem_or_lemma(),
        ));
        env.decls.insert(
            "A::local_helper".to_owned(),
            decl(DeclKind::Lemma, "local_helper", Some("A")),
        );
        env.decls.insert(
            "A::not_a_lemma".to_owned(),
            decl(DeclKind::Theorem, "not_a_lemma", Some("A")),
        );
        env.decls.insert(
            "B::foreign_helper".to_owned(),
            decl(DeclKind::Lemma, "foreign_helper", Some("B")),
        );
        env.theorems.push(theorem(
            "main",
            AssumptionSet::default_for_theorem_or_lemma(),
            vec![
                by_ref(&[]),
                by_ref(&["A", "B", "too_deep"]),
                by_ref(&["missing"]),
                by_ref(&["not_a_lemma"]),
                by_ref(&["B", "foreign_helper"]),
            ],
        ));

        resolve_by_lemmas_subset_containment(&mut env);

        assert_eq!(
            env.errors.len(),
            5,
            "expected one diagnostic per invalid by reference, got {:?}",
            env.errors
        );
        assert!(env
            .errors
            .iter()
            .any(|error| error.message.contains("must be `name` or `Mod::name`")));
        assert!(env
            .errors
            .iter()
            .any(|error| error.message.contains("is not a declared lemma")));
        assert!(env
            .errors
            .iter()
            .any(|error| error.message.contains("not a lemma")));
        assert!(env
            .errors
            .iter()
            .any(|error| error.message.contains("cross-module")));
    }

    #[test]
    fn assumption_by_lemma_resolution_accepts_usable_local_lemma() {
        let mut env = Env::new();
        env.module_name = Some("A".to_owned());
        env.systems.insert("S".to_owned(), system_with_actions());
        let mut lemma_set = AssumptionSet::default_for_theorem_or_lemma();
        lemma_set.weak_fair.insert(EventRef::new("S", "tick"));
        env.lemmas.push(lemma("helper", lemma_set));
        env.decls.insert(
            "A::helper".to_owned(),
            decl(DeclKind::Lemma, "helper", Some("A")),
        );
        let mut theorem_set = AssumptionSet::default_for_theorem_or_lemma();
        theorem_set.strong_fair.insert(EventRef::new("S", "tick"));
        env.theorems
            .push(theorem("main", theorem_set, vec![by_ref(&["helper"])]));

        resolve_by_lemmas_subset_containment(&mut env);

        assert!(
            env.errors.is_empty(),
            "usable local lemma should not produce diagnostics: {:?}",
            env.errors
        );
    }

    #[test]
    fn assumption_format_and_missing_list_are_canonical() {
        let mut lemma_set = AssumptionSet::default_for_theorem_or_lemma();
        lemma_set.stutter = false;
        lemma_set.stutter_provenance = StutterProvenance::ExplicitNoStutter;
        lemma_set.weak_fair.insert(EventRef::new("S", "weak"));
        lemma_set.strong_fair.insert(EventRef::new("S", "strong"));

        let mut theorem_set = AssumptionSet::default_for_theorem_or_lemma();
        theorem_set.weak_fair.insert(EventRef::new("S", "other"));

        assert_eq!(
            format_assumption_set(&lemma_set),
            "no stutter, fair S::weak, strong fair S::strong"
        );
        assert_eq!(
            compute_missing(&lemma_set, &theorem_set),
            "no stutter, strong fair S::strong, fair S::weak"
        );

        theorem_set.stutter = false;
        theorem_set.strong_fair.insert(EventRef::new("S", "strong"));
        theorem_set.strong_fair.insert(EventRef::new("S", "weak"));
        assert_eq!(compute_missing(&lemma_set, &theorem_set), "<none>");
    }
}

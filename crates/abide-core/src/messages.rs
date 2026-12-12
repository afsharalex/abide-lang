//! Centralized user-facing error messages for the Abide compiler.
//!
//! All static message strings are defined here so they can be reviewed and
//! edited in one place. Dynamic messages (format strings with interpolated
//! names/types) remain at their call sites but reference these constants
//! where possible.

// ── Parser hints ─────────────────────────────────────────────────────

/// Hint when `import` is used (not a valid keyword).
pub const HINT_IMPORT_KEYWORD: &str =
    "use 'module' to declare membership and 'include' for file contents";

/// Hint when `proof` is used (not a valid keyword).
pub const HINT_PROOF_KEYWORD: &str =
    "use 'theorem name for System { show ... }' for unbounded proofs";

/// Hint when `field` is used at the top level (not a valid keyword).
pub const HINT_FIELD_KEYWORD_TOP: &str = "declare fields directly inside entity: 'name: Type'";

/// Hint when `field` is used inside an entity body (not a valid keyword).
pub const HINT_FIELD_KEYWORD_ENTITY: &str =
    "write fields directly: 'name: Type' or 'name: Type = default'";

/// `use Entity` removed from system bodies.
pub const USE_ENTITY_REMOVED: &str =
    "`use Entity` has been replaced by `Store<T>` constructor parameters on systems \
     — write `system S(es: Store<E>) { ... }` instead";

/// Migration hint for the retired `fair admit X` selector.
pub const FAIR_ADMIT_RETIRED: &str =
    "`fair admit X` has been replaced by `fair X`: start fairness for the operation X \
     (`strong fair X` for the strong form)";

/// Migration hint for the retired `fair continue X` selector.
pub const FAIR_CONTINUE_RETIRED: &str =
    "`fair continue X` (fairness for started invocations only) has no exact replacement: \
     `fair* X` covers the next enabled step of each live invocation of X and also gives \
     eligible root calls of X start fairness, as `fair X` does \
     (`strong fair* X` for the strong form)";

/// `assert returns X;` names something that is not a system operation.
pub const RETURN_CLAIM_UNKNOWN_OPERATION: &str =
    "`assert returns` must name a system operation as `System::operation` or `instance.operation`";

/// A verify block mixes a return claim with other assertions.
pub const RETURN_CLAIM_ALONE: &str =
    "a verify block with `assert returns X;` holds only that one claim; put other assertions in their own verify block";

/// `for System[0..N]` removed from verify/scene blocks.
pub const FOR_SYSTEM_REMOVED: &str =
    "`for System[0..N]` has been replaced by `store` declarations and `let` bindings \
     in `assume { }` blocks — write `verify v { assume { store es: E[0..3]; \
     let s = S { es: es } } ... }` instead";

/// Hint when `assert` appears inside an executable command/action body.
pub const HINT_ASSERT_IN_EVENT: &str =
    "'assert' belongs in verify blocks, not command/action bodies. Use 'when' for an availability guard.";

/// Hint for valid executable command/action body contents.
pub const HINT_EVENT_BODY: &str =
    "command/action bodies contain: 'choose', 'for', 'create', or expressions like 'entity.action()'";

/// Hint for valid verify body contents.
pub const HINT_VERIFY_BODY: &str = "verify blocks contain 'assert' statements";

/// Hint for valid theorem body contents (when `assert` is used instead of `show`).
pub const HINT_THEOREM_BODY: &str =
    "theorem blocks use 'show' for goals and 'invariant' for assumptions, not 'assert'";

/// Hint for valid theorem body contents (when an unexpected token is found).
pub const HINT_THEOREM_BODY_SHOW: &str = "theorem blocks contain 'show <expression>' statements";

/// Hint for valid scene body contents (when `assert` is used).
pub const HINT_SCENE_BODY: &str = "scene blocks use 'given', 'when', and 'then', not 'assert'";

/// Hint for valid scene body contents (when an unexpected token is found).
pub const HINT_SCENE_BODY_STRUCTURE: &str =
    "scene blocks contain: given { ... }, when { ... }, then { ... }";

/// Diagnostic when an `assume { }` block contains both `stutter` and
/// `no stutter`. The block must choose one or the other, not both.
pub const ASSUME_STUTTER_CONFLICT: &str =
    "`assume { }` block contains both `stutter` and `no stutter`";

/// Hint accompanying `ASSUME_STUTTER_CONFLICT`.
pub const HINT_ASSUME_STUTTER_CONFLICT: &str =
    "remove one — stutter is the default, `no stutter` opts out";

/// Diagnostic when a command path inside `assume { fair PATH }` does not
/// resolve to a known command in scope.
pub const UNKNOWN_FAIR_EVENT: &str = "fairness annotation references an unknown command";

/// Hint accompanying `UNKNOWN_FAIR_EVENT`.
pub const HINT_UNKNOWN_FAIR_EVENT: &str =
    "use `Sys::command` qualified form, and ensure the command is declared in a system in scope";

/// Diagnostic when an unqualified command name in `assume { fair NAME }`
/// matches more than one system in the verification site's scope.
pub const AMBIGUOUS_FAIR_EVENT: &str =
    "fairness annotation is ambiguous — multiple systems define this command";

/// an `under` block may not contain a `verify`
/// declaration. `verify` blocks are bounded model checks; `under` blocks
/// group unbounded theorems and lemmas. The two are independent.
pub const UNDER_VERIFY_NOT_ALLOWED: &str =
    "`under` blocks may only contain theorems and lemmas, not `verify` blocks";

/// Hint accompanying `UNDER_VERIFY_NOT_ALLOWED`.
pub const HINT_UNDER_VERIFY_NOT_ALLOWED: &str =
    "move the verify block out of the `under` block — verify blocks have their own `assume { }` blocks";

/// an inner `assume { }` block on a theorem or
/// lemma cannot weaken the enclosing `under` block. The `under` block
/// is the *floor* of the environment for every construct inside it;
/// per-construct `assume` raises the floor and never lowers it.
pub const UNDER_ADD_ONLY_VIOLATION: &str =
    "inner `assume { }` block weakens the enclosing `under` block";

/// Hint accompanying `UNDER_ADD_ONLY_VIOLATION`.
pub const HINT_UNDER_ADD_ONLY_VIOLATION: &str =
    "to use a weaker environment, move the construct out of the `under` block";

/// a theorem references a lemma via `by L`, but
/// the lemma was proved under stronger assumptions than the theorem
/// provides. The lemma's claim does not cover the theorem's trace set.
pub const LEMMA_ASSUMPTION_NOT_SUBSET: &str =
    "lemma was proved under stronger assumptions than the theorem provides";

/// Hint accompanying `LEMMA_ASSUMPTION_NOT_SUBSET`.
pub const HINT_LEMMA_ASSUMPTION_NOT_SUBSET: &str =
    "either add the missing assumptions to the theorem, or move the lemma to a weaker `under` block";

/// a past-time liveness operator (`previously`,
/// `since`) appears in an invariant body. Invariants are state-only
/// (safety) and cannot reference liveness operators that reason
/// about state transitions or trace shape.
pub const INVARIANT_LIVENESS_NOT_ALLOWED: &str =
    "liveness temporal operators are not allowed in invariant bodies";

/// Hint accompanying `INVARIANT_LIVENESS_NOT_ALLOWED`.
pub const HINT_INVARIANT_LIVENESS_NOT_ALLOWED: &str =
    "invariants are safety properties — for liveness, use a `prop` and verify it explicitly";

/// A primed (next-state) expression appears in an invariant body. Invariants
/// are state-only (single-state) predicates; a prime `'` refers to the next
/// state and is a two-state form, so it is not part of the invariant fragment.
pub const INVARIANT_PRIME_NOT_ALLOWED: &str =
    "primed (next-state) expressions are not allowed in invariant bodies";

/// Hint accompanying `INVARIANT_PRIME_NOT_ALLOWED`.
pub const HINT_INVARIANT_PRIME_NOT_ALLOWED: &str =
    "invariants are single-state — to relate the current and next state, use an action or command postcondition";

/// past-time temporal operators (`historically`,
/// `once`, `previously`, `since`) appear in a theorem show or in a
/// merged entity/system invariant on the theorem path. The 1-induction
/// and IC3 backends instantiate the property at two adjacent symbolic
/// states (step 0 and step 1) without an explicit history state, so
/// past-time semantics — which reference the trace prefix `[0, n]` —
/// cannot be encoded soundly there. Bounded model checking (verify
/// blocks) handles past-time operators correctly because each step in
/// the BMC unrolling is a real trace position.
pub const THEOREM_PAST_TIME_UNSUPPORTED: &str =
    "past-time temporal operators are not yet supported on the unbounded theorem path";

/// Hint accompanying `THEOREM_PAST_TIME_UNSUPPORTED`.
pub const HINT_THEOREM_PAST_TIME_UNSUPPORTED: &str =
    "use a `verify` block with bounded model checking — past-time semantics in induction/IC3 require explicit history variables, which are not yet implemented";

/// a temporal operator (`always`,
/// `eventually`, `until`, `historically`, `once`, `previously`,
/// `since`) appears in a lemma body. Lemmas are state-level proof
/// building blocks: their bodies are encoded by the pure-expression
/// encoder (the same encoder that handles fn pre/postconditions),
/// which has no notion of trace steps or history. Without that, no
/// temporal operator can be encoded soundly inside a lemma body.
pub const LEMMA_TEMPORAL_UNSUPPORTED: &str =
    "temporal operators are not yet supported in lemma bodies";

/// Hint accompanying `LEMMA_TEMPORAL_UNSUPPORTED`. Points the user
/// at the two construct kinds that DO handle temporal:
///
/// - `verify` blocks: bounded model checking handles every temporal
///   operator (past-time, future-time safety, future-time liveness).
/// - `theorem` blocks: 1-induction / IC3 handle future-time safety,
///   and the liveness-to-safety reduction (`try_liveness_reduction`)
///   handles future-time liveness shapes such as
///   `always (P implies eventually Q)`. Past-time is currently
///   rejected on the theorem path (see `THEOREM_PAST_TIME_UNSUPPORTED`).
pub const HINT_LEMMA_TEMPORAL_UNSUPPORTED: &str =
    "lemmas are state-level building blocks — for trace properties use a `verify` block (bounded model checking handles every temporal operator) or a `theorem` block (1-induction/IC3 for future-time safety, liveness-to-safety reduction for future-time liveness)";

// ── Elaboration messages ─────────────────────────────────────────────

/// Help for duplicate declaration errors.
pub const HELP_DUPLICATE_DECL: &str = "rename one of the declarations";

/// Help when an unresolved uppercase name might be a constructor.
pub const HELP_CONSTRUCTOR_PREFIX: &str = "state constructors use the '@' prefix";

/// Help for primed variable outside action body.
pub const HELP_PRIME_FIELDS_ONLY: &str = "only entity fields can be primed";

/// Help for requires clause type.
pub const MSG_REQUIRES_SHOULD_BE_BOOL: &str = "requires expression should be bool";

/// Operation/workflow availability guard type diagnostic.
pub const MSG_WHEN_SHOULD_BE_BOOL: &str = "when expression should be bool";

/// Error when an imperative or higher-order expression appears in a verifier
/// property position (`verify`, `theorem`, `scene`).
pub const VERIFIER_EXPR_NOT_ALLOWED: &str =
    "expression form is not allowed in verify/theorem/scene property positions";

/// Help accompanying `VERIFIER_EXPR_NOT_ALLOWED`.
pub const HINT_VERIFIER_EXPR_NOT_ALLOWED: &str =
    "verifier property expressions must stay pure and first-order — use let, match, if/else, quantifiers, choose, assert/assume wrappers, and pure helper functions instead of lambdas or var/while/block sequencing";

// ── Contract messages ───────────────────────────────────────────────

/// Warning when `decreases *` is used (skips termination checking).
pub const DECREASES_STAR_WARNING: &str =
    "decreases * skips termination checking — ensure termination manually";

/// Error when a decreases measure is not int.
pub const DECREASES_MEASURE_NOT_INT: &str =
    "decreases measure must have type int or a recursive enum with a child of its own type";

/// Error when ensures clause is not bool.
pub const ENSURES_NOT_BOOL: &str = "ensures clause must have type bool";

/// Error when requires clause is not bool.
pub const REQUIRES_NOT_BOOL: &str = "requires clause must have type bool";

/// Help for requires clause type mismatch.
pub const HELP_REQUIRES_BOOL: &str = "requires clauses must evaluate to bool";

/// Help for ensures clause type mismatch.
pub const HELP_ENSURES_BOOL: &str = "ensures clauses must evaluate to bool";

/// Help for decreases measure type mismatch.
pub const HELP_DECREASES_INT: &str = "use an int measure or an enum with a child of its own type";

/// Error when while loop has multiple decreases clauses.
pub const WHILE_MULTIPLE_DECREASES: &str =
    "while loop has multiple decreases clauses; only one is allowed";

/// Error when if/else branches have different types.
pub const IF_ELSE_TYPE_MISMATCH: &str = "if/else branches have different types";

/// Error when refinement predicate is not bool.
pub const REFINEMENT_PREDICATE_NOT_BOOL: &str = "refinement predicate must have type bool";

/// Help for refinement predicate type mismatch.
pub const HELP_REFINEMENT_BOOL: &str = "refinement predicates must evaluate to bool (e.g., $ > 0)";

/// Help for self-recursive functions missing decreases.
pub const HELP_SELF_RECURSION_DECREASES: &str =
    "add a 'decreases' clause to prove termination for recursive functions";

/// Help for mutual fn-fn cycles — all participants need decreases.
pub const HELP_MUTUAL_FN_DECREASES: &str = "add 'decreases' clauses to all functions in the cycle";

/// Help for circular definitions involving preds/props (decreases not applicable).
pub const HELP_CIRCULAR_DEFINITION: &str =
    "preds and props cannot be recursive — break the cycle by inlining or restructuring";

/// Help for ambiguous constructor records.
pub const HELP_AMBIGUOUS_CTOR: &str =
    "use a qualified form like @Enum::Ctor { ... } to disambiguate";

// ── Verification messages ────────────────────────────────────────────

/// Scene check: unsatisfiable scenario.
pub const SCENE_UNSATISFIABLE: &str =
    "scenario is unsatisfiable — no execution matches given+when+then";

/// Scene check: Z3 returned unknown.
pub const SCENE_UNKNOWN: &str = "Solver returned unknown";

/// Scene check: no systems or entities found.
pub const SCENE_EMPTY_SCOPE: &str = "no systems or entities found";

/// Theorem: liveness properties require bounded checking, not unbounded proof.
pub const THEOREM_LIVENESS_UNSUPPORTED: &str = "theorem contains 'eventually' — \
     liveness properties require a verify block with fair command assumptions";

/// Liveness violation diagnostic label.
pub fn label_liveness_violation(name: &str) -> String {
    format!("liveness violation found for '{name}' (infinite counterexample)")
}

/// Deadlock diagnostic label.
pub fn label_deadlock(name: &str, step: usize) -> String {
    format!(
        "deadlock for '{name}' at step {step} (no commands/actions enabled, stutter is opted out)"
    )
}

/// Liveness: the negated property's Büchi automaton could not be constructed
/// (its subformula closure exceeds the 128-bit state width), so the lasso
/// search would check nothing. Report this instead of a vacuous CHECKED.
pub const LTL_AUTOMATON_TOO_LARGE: &str =
    "could not construct a Büchi automaton for this liveness property — its \
     subformula closure reaches the 128-state-bit limit; simplify the temporal property";

/// Theorem/verify: no systems or entities in scope.
pub const VERIFY_EMPTY_SCOPE: &str = "no systems or entities found for theorem";

/// Pre-check: unresolved function call after def expansion.
pub const PRECHECK_UNRESOLVED_FN: &str =
    "unresolved function call (not found in pred/fn definitions)";

/// Tiered dispatch: induction not applicable due to liveness.
pub const TIERED_LIVENESS_SKIP: &str = "induction not applicable (liveness)";

/// Tiered dispatch: induction failed with IC3 skipped.
pub const TIERED_NO_IC3: &str = "induction failed (IC3/PDR not enabled for this verify block)";

/// Tiered dispatch: both induction and IC3 failed.
pub const TIERED_BOTH_FAILED: &str = "induction and IC3 failed";

/// Theorem proving: invariant base case Z3 unknown.
pub const THEOREM_INV_BASE_UNKNOWN: &str = "Z3 returned unknown when checking invariant base case";

/// Theorem proving: invariant step case Z3 unknown.
pub const THEOREM_INV_STEP_UNKNOWN: &str = "Z3 returned unknown when checking invariant step case";

/// Theorem proving: base case failed.
pub const THEOREM_BASE_FAILED: &str = "base case failed — property does not hold at initial state";

/// Theorem proving: base case Z3 unknown.
pub const THEOREM_BASE_UNKNOWN: &str = "Z3 returned unknown when checking base case";

/// Theorem proving: inductive step Z3 unknown.
pub const THEOREM_STEP_UNKNOWN: &str = "Z3 returned unknown when checking inductive step";

/// Theorem proving: trace cannot extend under `assume { no stutter }`,
/// so the inductive step would be vacuously discharged from a
/// contradictory transition relation.
pub const THEOREM_VACUOUS_UNDER_NO_STUTTER: &str =
    "trace cannot extend under `assume { no stutter }` — no command/action is enabled at the \
     current step and stutter is opted out, so the induction step would be vacuously \
     discharged. Remove `no stutter` to allow stutter steps, or fix the \
     precondition that traps the system.";

// ── Derived field messages ──────────────────────────────────────────

/// Derived field declared outside an entity or system body.
pub const DERIVED_INVALID_SCOPE: &str =
    "`derived` declarations can only appear inside entity or system bodies";

/// Two derived fields (or a derived field and a regular field/action)
/// share the same name within a single entity or system.
pub const DERIVED_DUPLICATE_NAME: &str =
    "duplicate `derived` name in this entity or system — names must be \
     unique across fields, derived fields, and actions";

/// Format the cycle path for `DERIVED_CYCLE` diagnostics, reporting the
/// full reference chain, e.g.
/// `derived field cycle: a -> b -> c -> a`.
pub fn derived_cycle(path: &[String]) -> String {
    format!("derived field cycle: {}", path.join(" -> "))
}

// ── Entity/system invariant messages ────────────────────────────────

/// An entity or system invariant declaration includes a parameter
/// list. Invariants are unconditional facts about the
/// system and cannot be parameterized.
pub const INVARIANT_PARAM_REJECTED: &str = "invariants cannot take parameters — define a `pred` \
     for the parameterized form and reference it from the invariant body";

/// Two invariants on the same entity or system share the same name,
/// or an invariant name collides with a field, derived field, action,
/// or executable command/action in the same scope.
pub const INVARIANT_DUPLICATE_NAME: &str =
    "duplicate invariant name in this entity or system — invariant \
     names must be unique within their containing scope and must not \
     collide with fields, derived fields, actions, or commands";

/// Format an invariant violation diagnostic with the failing invariant
/// name. Used by the verifier when a transition boundary fails to preserve
/// a named invariant on an entity in scope.
pub fn invariant_violated(name: &str) -> String {
    format!("invariant `{name}` is not preserved by every command/action")
}

// ── fsm declaration messages ( / ) ─────────────────────

/// `fsm` declaration appears outside an entity body. Per fsm
/// declarations live only on entity fields; there is no system-level
/// or top-level form.
pub const FSM_INVALID_SCOPE: &str = "`fsm` declarations can only appear inside entity bodies";

/// The field name after `fsm` does not match any field on the
/// containing entity.
pub fn fsm_unknown_field(entity: &str, field: &str) -> String {
    format!("`fsm` declaration references unknown field `{field}` on entity `{entity}`")
}

/// The field named in an `fsm` declaration is not enum-typed. Per Item
/// 50.2 fsm declarations only apply to fields whose static type is an
/// enum (so the transition table can be checked against the variant
/// list).
pub fn fsm_field_not_enum(entity: &str, field: &str) -> String {
    format!(
        "`fsm` declaration on `{entity}::{field}` is invalid — fsm \
         requires the field to have an enum type"
    )
}

/// An atom in an fsm transition row is not a variant of the field's
/// enum type. Caught at elab time before any verification runs.
pub fn fsm_unknown_variant(entity: &str, field: &str, atom: &str, enum_name: &str) -> String {
    format!(
        "`fsm` for `{entity}::{field}` references unknown variant \
         `@{atom}` — `{atom}` is not a variant of enum `{enum_name}`"
    )
}

/// Two `fsm` declarations on the same entity name the same field. Per
/// each field has at most one fsm.
pub fn fsm_duplicate(entity: &str, field: &str) -> String {
    format!("duplicate `fsm` declaration for field `{entity}::{field}` — only one fsm per field is allowed")
}

/// A non-terminal state in an fsm cannot reach any terminal state via
/// the declared transitions. emit at *declaration time* as
/// a warning (not an error) — some specs deliberately have looping
/// monitor states.
pub fn fsm_unreachable_state(entity: &str, field: &str, state: &str) -> String {
    format!(
        "fsm state `@{state}` in `{entity}::{field}` is unreachable from \
         the field's initial state — likely a typo or dead state"
    )
}

/// A non-terminal state in an fsm has no path to any terminal state.
/// Per "every non-terminal state must have a path to at
/// least one terminal state in the fsm graph." A trap is reported as
/// a warning because some specs deliberately use sink-loop monitor
/// states; the warning catches accidental dead-ends.
pub fn fsm_trap_state(entity: &str, field: &str, state: &str) -> String {
    format!(
        "fsm state `@{state}` in `{entity}::{field}` is non-terminal but \
         has no path to any terminal state — possible trap or sink loop"
    )
}

/// Format a fsm transition violation diagnostic. Used by the verifier
/// when a transition boundary moves an entity field along an edge that
/// the fsm transition table does not allow.
pub fn fsm_invalid_transition(entity: &str, field: &str, from: &str, to: &str) -> String {
    format!(
        "fsm `{entity}::{field}` does not allow transition `@{from}` \
         -> `@{to}`"
    )
}

/// review: an entity action's body contains a primed
/// assignment (`field' =...`) inside a nested expression (an `if`,
/// `while`, `match`, or block) instead of as a top-level statement.
/// The IR lowering's `extract_updates()` only walks top-level
/// `Assign(Prime, _)` nodes, so nested primes would silently
/// disappear from the verifier and bypass the fsm checks.
/// This is rejected with a clear error so users either flatten the
/// body or split the action into multiple guarded actions.
pub const ACTION_NESTED_PRIME: &str =
    "primed assignments (`field' = ...`) in entity action bodies \
     must appear as top-level statements; nested forms (inside `if`, \
     `while`, `match`, blocks, etc.) are not supported and would be \
     silently dropped by the verifier — split the action into \
     separate guarded actions instead";

/// an entity action body contains a top-level statement that is not a
/// primed field update (`field' = ...`). The IR lowering's
/// `extract_updates` only projects top-level `Assign(Prime(Var), _)`
/// nodes, so any other statement shape — an unprimed assignment
/// (`field = ...`), a primed assignment to a non-field target, or a
/// bare expression — is silently dropped from `IRTransition::updates`.
/// A dropped mutation leaves the field framed as unchanged, silently
/// weakening verification. Detected at elab time so the user gets a
/// clear diagnostic instead.
pub const ACTION_UNSUPPORTED_STMT: &str =
    "entity action bodies may only contain primed field updates \
     (`field' = ...`); this statement is not a supported update and \
     would be silently dropped by the verifier — write it as a \
     top-level primed field update, or move guard conditions into a \
     `requires` clause";

/// an entity action statically prime-assigns the
/// fsm field to a state that is not a legal target from the source
/// state implied by the action's `requires` clause. Detected at elab
/// time so the user gets a clear diagnostic instead of silently having
/// the verifier filter the action out.
pub fn fsm_action_violation(
    entity: &str,
    field: &str,
    action: &str,
    from: &str,
    to: &str,
    valid_targets: &[String],
) -> String {
    let valid_str = if valid_targets.is_empty() {
        "(none — `@{from}` is terminal in the fsm)".to_owned()
    } else {
        valid_targets
            .iter()
            .map(|t| format!("@{t}"))
            .collect::<Vec<_>>()
            .join(", ")
    };
    format!(
        "action `{entity}::{action}` violates fsm `{entity}::{field}`: \
         transition `@{from}` -> `@{to}` is not in the table; valid \
         targets from `@{from}`: {valid_str}"
    )
}

// ── Function contract verification messages ─────────────────────────

/// Loop invariant does not hold on entry.
pub const FN_LOOP_INIT_FAILED: &str = "loop invariant does not hold on entry";

/// Loop invariant is not preserved by iteration.
pub const FN_LOOP_PRESERVATION_FAILED: &str = "loop invariant is not preserved by iteration";

/// Loop termination could not be proved.
pub const FN_LOOP_TERMINATION_FAILED: &str =
    "loop termination could not be proved: decreases measure may \
     not strictly decrease or may be negative";

/// While loop requires at least one invariant.
pub const FN_LOOP_NO_INVARIANT: &str =
    "while loop in function with ensures requires at least one loop invariant — \
     add 'invariant <expr>' to the while loop";

/// A function-contract proof called an imperative function whose loop cannot
/// be executed exactly at this call site and which has no reusable checked
/// contract. Formatted with the callee name.
/// An operation postcondition evaluated false on a transition that fires.
/// Formatted with `Entity::action`. Never used to discard the transition.
pub const OPERATION_POSTCONDITION_FAILED: &str = "operation postcondition failed";

/// A route that cannot check operation postconditions must not ignore them or
/// use them as transition constraints.
pub const OPERATION_POSTCONDITION_UNCHECKED: &str =
    "operation postconditions (`ensures`) are not supported by this route; it neither \
     checks nor assumes them";

pub const FN_CALL_IMPERATIVE_WITHOUT_SUMMARY: &str =
    "has a loop that cannot be executed exactly at this call site and no reusable \
     checked contract — reuse requires its ensures to be proved without admissions, \
     a non-wildcard decreases measure on every loop, and no assignment to parameters";

/// Function call precondition not satisfied at call site.
pub const FN_CALL_PRECONDITION_FAILED: &str =
    "precondition of called function may not hold at this call site";

/// Recursive function termination could not be proved.
pub const FN_TERMINATION_FAILED: &str =
    "recursive call does not provably decrease the termination measure";

/// Assertion in fn body failed — could not prove it holds at that point.
pub const FN_ASSERT_FAILED: &str = "assertion may not hold at this point in the function body";

pub const FN_LOCAL_DOMAIN_PREFIX: &str = "cannot prove that the value stored in ";

pub fn assertion_failure(local: Option<&crate::diagnostic::LocalDomain>) -> String {
    match local {
        Some(local) => format!(
            "{FN_LOCAL_DOMAIN_PREFIX}`{}` satisfies its declared type `{}`",
            local.name, local.declared_type
        ),
        None => FN_ASSERT_FAILED.to_owned(),
    }
}

/// Assume warning — condition not verified, user takes responsibility.
pub const FN_ASSUME_WARNING: &str =
    "assume: condition not verified — user asserts this holds without proof";

/// Constructor field destructuring not supported.
pub const FN_CTOR_FIELDS_UNSUPPORTED: &str =
    "constructor field destructuring is not yet supported in fn contract verification — \
     enums with data fields require algebraic datatype encoding";

// ── Loader messages ─────────────────────────────────────────────────

/// Help for circular include errors.
pub const HELP_CIRCULAR_INCLUDE: &str =
    "break the cycle by removing one of the include directives or restructuring into separate modules";

/// Help for circular use dependency errors.
pub const HELP_CIRCULAR_USE: &str =
    "break the cycle by removing one of the use declarations or merging the modules";

// ── CLI diagnostic labels ──────────────────────────────────────────

/// Diagnostic label for counterexample results.
pub fn label_counterexample(name: &str) -> String {
    format!("counterexample found for '{name}'")
}

/// Diagnostic label for scene failure results.
pub fn label_scene_fail(name: &str, reason: &str) -> String {
    format!("scene '{name}' failed: {reason}")
}

/// Diagnostic label for unprovable results.
pub fn label_unprovable(name: &str, hint: &str) -> String {
    format!("could not prove '{name}': {hint}")
}

/// Diagnostic label for fn contract violation results.
pub fn label_fn_contract_failed(name: &str) -> String {
    format!("fn contract violated for '{name}'")
}

// ── Match exhaustiveness ────────────────────────────────────────────

/// Error for non-exhaustive match expression.
pub fn non_exhaustive_match(missing: &[&str]) -> String {
    match missing.len() {
        1 => format!("non-exhaustive match: missing constructor {}", missing[0]),
        _ => format!(
            "non-exhaustive match: missing constructors {}",
            missing.join(", ")
        ),
    }
}

/// Help text for non-exhaustive match.
pub const HELP_NON_EXHAUSTIVE_MATCH: &str =
    "add the missing patterns or use a wildcard `_` to cover all remaining cases";

// ── Scene cardinality and composition ───────────────────────────────

/// Error: ^| used with a multi-instance scene command.
pub fn scene_xor_multi_instance(scene: &str, var: &str, n: usize) -> String {
    format!(
        "scene '{scene}': command '{var}' in `^|` has {n} instances; \
         exclusive choice requires single-instance cardinality ({{one}} or {{lone}})"
    )
}

/// Error: ^| command lacks fire tracking.
pub fn scene_xor_no_fire_tracking(scene: &str, var: &str) -> String {
    format!(
        "scene '{scene}': command '{var}' in `^|` requires \
         {{lone}} cardinality (has no fire tracking)"
    )
}

/// Error: same-step & with multi-instance command.
pub fn scene_same_step_multi_instance(
    scene: &str,
    var_a: &str,
    n_a: usize,
    var_b: &str,
    n_b: usize,
) -> String {
    format!(
        "scene '{scene}': same-step composition `&` supports at most one instance per command; \
         command '{var_a}' has {n_a} instances, command '{var_b}' has {n_b} instances"
    )
}

/// Error: same-step & commands touch the same entity type.
pub fn scene_same_step_entity_conflict(scene: &str, entity: &str) -> String {
    format!(
        "scene '{scene}': same-step composition `&` is not supported for commands that touch \
         the same entity type '{entity}'. Use commands on different entity types or separate transitions."
    )
}

// ── Liveness-to-safety reduction ─────────────────────────────────────

/// Method name for liveness proofs via reduction.
pub const LIVENESS_REDUCTION_METHOD: &str = "liveness-to-safety (1-induction)";

/// Method name for quantified liveness proofs via symmetry reduction.
pub const SYMMETRY_REDUCTION_METHOD: &str = "symmetry reduction + IC3";

/// Hint when liveness reduction fails.
pub const LIVENESS_REDUCTION_FAILED: &str =
    "liveness-to-safety reduction could not prove the property; \
     try a verify block with bounded lasso BMC for counterexample search";

/// Diagnostic when an IC3 liveness-to-safety `Proved` result is withheld
/// because the weak-fairness monitor encoding is incomplete. The coarse
/// justice bits require a fair event to actually fire before an accepting
/// loop is recognized, so a reachable loop where a fair event is disabled
/// forever (weak fairness vacuously satisfied) or a stutter-only accepting
/// loop can be missed — which would make a genuine liveness counterexample
/// look `PROVED`. Until per-event enabledness tracking or a k-liveness
/// engine lands, the unbounded IC3 liveness proof is downgraded
/// conservatively to bounded checking.
pub const LIVENESS_IC3_PROOF_WITHHELD: &str =
    "unbounded liveness proof via IC3 liveness-to-safety is withheld: its \
     weak-fairness monitor is incomplete (a reachable loop where a fair \
     event is disabled forever, or a stutter-only accepting loop, can be \
     missed), so a PROVED verdict would be unsound — reporting bounded \
     lasso BMC results instead";

/// Hint when symmetry reduction fails (asymmetric system or IC3 timeout).
pub const SYMMETRY_REDUCTION_FAILED: &str =
    "symmetry reduction could not prove quantified liveness \
     (asymmetric entity interactions or IC3 timeout); \
     lasso BMC provides bounded checking";

/// Error: unknown command variable in scene ordering.
pub fn scene_ordering_unknown_var(scene: &str, var: &str, declared: &str) -> String {
    format!(
        "scene '{scene}': ordering references unknown command variable '{var}'; \
         declared command variables: {declared}"
    )
}

// ── Nondeterministic field default validation ───────────────────────

pub fn where_predicate_not_bool(ty_name: &str) -> String {
    format!("`where` predicate must be a boolean expression, got type {ty_name}")
}

pub fn in_value_not_constructor(enum_name: &str) -> String {
    format!("`in` values for {enum_name} field must be constructors (@Name), not expressions")
}

pub fn enum_default_not_constructor(enum_name: &str, ctors: &str) -> String {
    format!(
        "{enum_name} field default must be a constructor (@Name), not an expression; \
         valid constructors: {ctors}"
    )
}

// ── Collection operations ───────────────────────────────────────────

/// A built-in collection namespace has no operation of this name.
/// `available` lists the operations it does provide, already formatted.
pub fn unknown_collection_operation(type_name: &str, func_name: &str, available: &str) -> String {
    format!("`{type_name}::{func_name}` is not a collection operation; `{type_name}` provides {available}")
}

/// A built-in collection operation is called with the wrong number of arguments.
pub fn collection_operation_arity(
    type_name: &str,
    func_name: &str,
    expected: usize,
    actual: usize,
) -> String {
    let plural = if expected == 1 { "" } else { "s" };
    format!("`{type_name}::{func_name}` takes {expected} argument{plural}, got {actual}")
}

pub fn collection_op_unsupported_arity(type_name: &str, func_name: &str, n: usize) -> String {
    format!("{type_name}::{func_name} takes {n} arguments, which is not supported")
}

/// The membership operator `in` is applied to a sequence. Sequences are
/// ordered and positional, not membership-tested, and there is no sound
/// element-of encoding for them, so `e in seq` is rejected.
pub const IN_NOT_SUPPORTED_FOR_SEQ: &str =
    "`in` is not supported for sequences — sequences are ordered, not membership-tested; \
     quantify over the sequence instead (e.g. `some i: int in 0..#s | s[i] == e`)";

/// The membership operator `in` is applied to something that is not a
/// membership-testable collection (set/store/relation/map).
pub const IN_REQUIRES_MEMBERSHIP_COLLECTION: &str = "`in` requires a collection on the right — \
     set/store/relation membership (`e in S`) and map key membership (`k in Map`) \
     are the only supported forms";

/// The membership operator `in` is applied with a left operand whose type is
/// incompatible with the collection's element type (set/store/relation) or key
/// type (map), e.g. `"x" in Set<int>` or `true in Map<int, V>`.
pub fn membership_type_mismatch(elem_ty: &str, collection_kind: &str, expected_ty: &str) -> String {
    format!(
        "`in` left operand has type `{elem_ty}`, but {collection_kind} membership expects `{expected_ty}`"
    )
}

// ── Operator operand types ──────────────────────────────────────────

/// A value operator is applied to an operand whose type gives it no
/// specified meaning, e.g. `"a" + "b"`, `"a" < "b"`, `@Red < @Green` or
/// `#"abc"`. `ty` is the operand's source type name; `underlying` is the
/// type it stands for when that differs (alias, refinement or wrapper).
pub fn operator_undefined_for_type(operator: &str, ty: &str, underlying: Option<&str>) -> String {
    match underlying {
        Some(underlying) if underlying != ty => format!(
            "operator `{operator}` is not defined for an operand of type `{ty}` (`{underlying}`)"
        ),
        _ => format!("operator `{operator}` is not defined for an operand of type `{ty}`"),
    }
}

/// A step-composition operator (`&`, `|`, `||`, `^|`, `->`) is applied to a
/// plain value in a pure definition, e.g. `a & b` on integers.
pub fn composition_operator_on_value(operator: &str, ty: &str) -> String {
    format!(
        "operator `{operator}` composes steps and conditions; it is not defined for an operand of type `{ty}`"
    )
}

pub const HELP_COMPOSITION_OPERANDS: &str = "use `and`, `or` and `implies` for boolean logic; \
     `&`, `|`, `||`, `^|` and `->` are not bitwise or arithmetic operators";

pub const HELP_ARITHMETIC_OPERANDS: &str = "arithmetic and ordering operators take `int`, `real` \
     or `float` operands; `+`, `-`, `*` and the comparison operators also apply to two sets or relations";

pub const HELP_STRING_OPERATORS: &str = "`string` values support only `==` and `!=`; \
     concatenation, ordering, length and indexing have no specified meaning yet. \
     Model text as a `Seq<int>` of code units when its content matters";

pub const HELP_DIAMOND_OPERANDS: &str = "`<>` combines two sets, sequences or maps";

pub const HELP_COLLECTION_OPERAND: &str =
    "`#` and indexing take a set, sequence, map or relation operand";

/// A single expression nests deeper than the parser's structural-depth budget.
/// Emitted as a diagnostic instead of overflowing the stack on a pathologically
/// deep (usually machine-generated) expression. `limit` is the configured cap.
pub fn expression_too_deeply_nested(limit: usize) -> String {
    format!("expression is too deeply nested (exceeds the {limit}-level limit)")
}

/// Help line paired with [`expression_too_deeply_nested`].
pub const HELP_EXPRESSION_TOO_DEEP: &str =
    "split it into smaller named definitions (`fn`/`pred`/`let`) or simplify it";

/// A verify block reaches a state where a checked division/modulo is evaluated
/// with a zero divisor. The concrete evaluators reject this as undefined, so the
/// SMT path surfaces it rather than absorbing it into the solver's total div/mod.
pub const REACHABLE_DIVISION_BY_ZERO: &str =
    "reachable division/modulo by zero: the spec evaluates `/` or `%` \
     with a zero divisor in a reachable state — guard the divisor (`d != 0 implies …`) \
     or maintain an invariant that keeps it non-zero";

/// The div/mod well-definedness obligation is present but could not be
/// discharged (encoding error, or the solver returned `unknown`). The proof must
/// not fall through to PROVED/CHECKED while well-definedness is undischarged.
pub const DIVISION_WELL_DEFINEDNESS_INCONCLUSIVE: &str =
    "could not prove division/modulo well-definedness: a `/` or `%` operation is \
     present but the solver could not establish that the divisor is non-zero in \
     every reachable state";

/// A target was not checked because function contracts it may rely on were
/// not proved. `functions` lists them, already formatted.
pub fn blocked_by_unproved_functions(functions: &str) -> String {
    format!(
        "not checked: this target may rely on {functions}, whose contract was not proved — \
         fix the function contract first"
    )
}

/// A refinement predicate binds a name that is also the name of the value
/// the refinement is applied to, in a binder form that is not renamed
/// automatically.
pub fn refinement_binder_captures_value(binder: &str) -> String {
    format!(
        "a refinement predicate binds `{binder}`, which is also the name of the value it restricts here — \
         rename the predicate's binder or the value"
    )
}

/// A constructor field is given a value that is not provably inside the
/// field's declared domain at that point.
pub fn constructor_field_outside_domain(type_name: &str, field: &str) -> String {
    format!(
        "field `{field}` of `{type_name}` may be given a value outside its declared type here — \
         establish the field's refinement before constructing the value"
    )
}

/// A function body/contract evaluates a checked division/modulo whose divisor
/// is not provably non-zero under the function's preconditions.
pub const FN_DIVISION_BY_ZERO: &str =
    "division/modulo by zero: a `/` or `%` divisor is not provably non-zero \
     under the function's preconditions — add a `requires d != 0` (or guard the division \
     with `d != 0 implies …`)";

// ── `saw` operator messages ─────────────────────────────────────────

/// Parser-level rejection: `saw E::f(args) ->...` or `saw E::f(args) =>...`.
/// `saw` matches the call only; return-value matching is forbidden.
pub const SAW_RETURN_VALUE_FORBIDDEN: &str =
    "`saw` matches the command call, not the return value — \
     arrow forms (`->`, `=>`) after `saw` are not allowed";

/// Hint accompanying `SAW_RETURN_VALUE_FORBIDDEN`.
pub const HINT_SAW_RETURN_VALUE_FORBIDDEN: &str =
    "pattern-match the return value at the call site if needed; \
     `saw` only observes which command was called with which arguments";

/// `saw` is not valid in invariant bodies. Invariants
/// are pure state predicates; `saw` reasons about trace history.
pub const SAW_NOT_ALLOWED_IN_INVARIANT: &str =
    "`saw` is not allowed in invariant bodies — invariants are state-only \
     predicates; use a `verify` or `theorem` block for trace-history properties";

/// `saw` is not valid in fn bodies or contracts. Pure
/// functions have no trace context.
pub const SAW_NOT_ALLOWED_IN_FN_BODY: &str =
    "`saw` is not allowed in function bodies or contracts — pure functions \
     have no trace context; use a `verify` block for trace-history properties";

/// `saw` on the unbounded theorem path. Like past-time operators, `saw`
/// reasons over the trace prefix `[0, n]`, which cannot be encoded in
/// 1-induction or IC3 (two adjacent symbolic states, no history).
pub const THEOREM_SAW_UNSUPPORTED: &str =
    "`saw` is not yet supported on the unbounded theorem path";

/// Hint accompanying `THEOREM_SAW_UNSUPPORTED`.
pub const HINT_THEOREM_SAW_UNSUPPORTED: &str =
    "use a `verify` block with bounded model checking — \
     `saw` semantics in induction/IC3 require command-history \
     variables, which are not yet implemented";

/// `saw` is currently restricted to explicit extern-boundary commands.
pub const SAW_EXTERN_QUALIFIED_ONLY: &str =
    "use `Extern::command(...)` for extern boundary commands or `instance.command(...)` for a bound system in a verify assertion";

/// `saw` command path does not resolve to a known extern command.
pub const SAW_UNKNOWN_EVENT: &str =
    "`saw` references an unknown extern command — use `Extern::command(...)`";

/// `saw` argument count does not match the command's parameter count.
pub fn saw_arity_mismatch(sys: &str, evt: &str, expected: usize, got: usize) -> String {
    format!("`saw {sys}::{evt}` expects {expected} arguments but got {got}")
}

// ── command / action / query ───────────────────────────────

/// System operation postconditions need a dedicated checking route.
pub const ACTION_ENSURES_NOT_ALLOWED: &str = "`ensures` is not yet supported on system \
     command or action declarations; use `when` for enabledness guards";

// ── Generic enum diagnostics ──────────────────────────────

/// Wrong number of type arguments for a generic enum.
pub fn generic_arity_mismatch(name: &str, expected: usize, got: usize) -> String {
    format!("`{name}` expects {expected} type argument(s), but {got} were provided")
}

/// A non-generic type used with type arguments.
pub fn not_a_generic_type(name: &str) -> String {
    format!("`{name}` is not a generic type and cannot take type arguments")
}

/// Constructor is ambiguous across multiple monomorphized instances.
pub fn ambiguous_generic_constructor(ctor_name: &str, candidates: &[String]) -> String {
    format!(
        "constructor `{ctor_name}` is ambiguous — found in {}; qualify with the enum type",
        candidates.join(", ")
    )
}

pub fn recursive_enum_through_container(name: &str) -> String {
    format!(
        "enum `{name}` refers to itself inside an unsupported container; \
         recursion through set elements or map keys is unsupported"
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    fn assert_contains_all(message: &str, parts: &[&str]) {
        for part in parts {
            assert!(
                message.contains(part),
                "expected {message:?} to contain {part:?}"
            );
        }
    }

    #[test]
    fn parser_guidance_messages_name_current_constructs() {
        assert!(HINT_IMPORT_KEYWORD.contains("'module'"));
        assert!(HINT_IMPORT_KEYWORD.contains("'include'"));
        assert!(HINT_PROOF_KEYWORD.contains("theorem name for System"));
        assert!(HINT_FIELD_KEYWORD_ENTITY.contains("name: Type"));
        assert!(FOR_SYSTEM_REMOVED.contains("store"));
        assert!(FOR_SYSTEM_REMOVED.contains("let s = S"));
    }

    #[test]
    fn assumption_and_theorem_messages_keep_user_actionable_hints() {
        assert!(ASSUME_STUTTER_CONFLICT.contains("stutter"));
        assert!(HINT_ASSUME_STUTTER_CONFLICT.contains("remove one"));
        assert!(UNDER_VERIFY_NOT_ALLOWED.contains("not `verify`"));
        assert!(HINT_UNDER_VERIFY_NOT_ALLOWED.contains("move the verify block out"));
        assert!(THEOREM_PAST_TIME_UNSUPPORTED.contains("past-time temporal operators"));
        assert!(HINT_THEOREM_PAST_TIME_UNSUPPORTED.contains("bounded model checking"));
    }

    #[test]
    fn contract_and_verifier_messages_preserve_keywords_and_expected_types() {
        assert_eq!(
            DECREASES_MEASURE_NOT_INT,
            "decreases measure must have type int or a recursive enum with a child of its own type"
        );
        assert_eq!(ENSURES_NOT_BOOL, "ensures clause must have type bool");
        assert_eq!(REQUIRES_NOT_BOOL, "requires clause must have type bool");
        assert!(HELP_REQUIRES_BOOL.contains("bool"));
        assert!(HELP_DECREASES_INT.contains("int"));
        assert!(VERIFIER_EXPR_NOT_ALLOWED.contains("verify/theorem/scene"));
        assert!(HINT_VERIFIER_EXPR_NOT_ALLOWED.contains("pure and first-order"));
    }

    #[test]
    fn verification_and_scene_helpers_include_identifiers_and_counts() {
        assert_eq!(
            label_liveness_violation("eventually_done"),
            "liveness violation found for 'eventually_done' (infinite counterexample)"
        );
        assert_eq!(
            label_deadlock("no_deadlock", 3),
            "deadlock for 'no_deadlock' at step 3 (no commands/actions enabled, stutter is opted out)"
        );
        assert_eq!(
            scene_ordering_unknown_var("happy_path", "ship", "create, pay"),
            "scene 'happy_path': ordering references unknown command variable 'ship'; \
         declared command variables: create, pay"
        );
        assert_eq!(
            collection_op_unsupported_arity("Seq", "slice", 3),
            "Seq::slice takes 3 arguments, which is not supported"
        );
        assert_eq!(
            membership_type_mismatch("bool", "map key", "int"),
            "`in` left operand has type `bool`, but map key membership expects `int`"
        );
        assert_eq!(
            operator_undefined_for_type("+", "string", None),
            "operator `+` is not defined for an operand of type `string`"
        );
        assert_eq!(
            operator_undefined_for_type("<", "Name", Some("string")),
            "operator `<` is not defined for an operand of type `Name` (`string`)"
        );
        assert_eq!(
            operator_undefined_for_type("<", "string", Some("string")),
            "operator `<` is not defined for an operand of type `string`"
        );
        assert!(HELP_STRING_OPERATORS.contains("`==` and `!=`"));
        assert_eq!(
            expression_too_deeply_nested(512),
            "expression is too deeply nested (exceeds the 512-level limit)"
        );
        assert!(HELP_EXPRESSION_TOO_DEEP.contains("smaller named definitions"));
    }

    #[test]
    fn derived_invariant_and_fsm_helpers_include_relevant_names() {
        assert_eq!(
            derived_cycle(&["a".to_owned(), "b".to_owned(), "a".to_owned()]),
            "derived field cycle: a -> b -> a"
        );
        assert_eq!(
            invariant_violated("positive_balance"),
            "invariant `positive_balance` is not preserved by every command/action"
        );

        assert_contains_all(
            &fsm_unknown_field("Order", "status"),
            &["`fsm`", "unknown field", "`status`", "`Order`"],
        );
        assert_contains_all(
            &fsm_field_not_enum("Order", "status"),
            &["Order::status", "enum type"],
        );
        assert_contains_all(
            &fsm_unknown_variant("Order", "status", "Packed", "OrderStatus"),
            &["Order::status", "@Packed", "OrderStatus"],
        );
        assert_contains_all(
            &fsm_duplicate("Order", "status"),
            &["duplicate", "Order::status", "only one"],
        );
        assert_contains_all(
            &fsm_unreachable_state("Order", "status", "Packed"),
            &["@Packed", "Order::status", "unreachable"],
        );
        assert_contains_all(
            &fsm_trap_state("Order", "status", "Packed"),
            &["@Packed", "Order::status", "no path"],
        );
        assert_contains_all(
            &fsm_invalid_transition("Order", "status", "Pending", "Shipped"),
            &["Order::status", "@Pending", "@Shipped", "does not allow"],
        );
        assert_contains_all(
            &fsm_action_violation(
                "Order",
                "status",
                "ship",
                "Pending",
                "Cancelled",
                &["Paid".to_owned(), "Packed".to_owned()],
            ),
            &[
                "Order::ship",
                "Order::status",
                "@Pending",
                "@Cancelled",
                "@Paid",
                "@Packed",
            ],
        );
        assert_contains_all(
            &fsm_action_violation("Order", "status", "ship", "Done", "Packed", &[]),
            &["Order::ship", "@Done", "@Packed", "terminal"],
        );
    }

    #[test]
    fn cli_match_scene_and_default_helpers_include_relevant_names() {
        assert_eq!(
            label_counterexample("no_overdraft"),
            "counterexample found for 'no_overdraft'"
        );
        assert_eq!(
            label_scene_fail("happy_path", "unsat"),
            "scene 'happy_path' failed: unsat"
        );
        assert_eq!(
            label_unprovable("safety", "timeout"),
            "could not prove 'safety': timeout"
        );
        assert_eq!(
            label_fn_contract_failed("bounded_discount"),
            "fn contract violated for 'bounded_discount'"
        );
        assert_eq!(
            non_exhaustive_match(&["@Some"]),
            "non-exhaustive match: missing constructor @Some"
        );
        assert_eq!(
            non_exhaustive_match(&["@Some", "@None"]),
            "non-exhaustive match: missing constructors @Some, @None"
        );

        assert_contains_all(
            &scene_xor_multi_instance("checkout", "pay", 2),
            &["checkout", "pay", "^|", "2", "single-instance"],
        );
        assert_contains_all(
            &scene_xor_no_fire_tracking("checkout", "pay"),
            &["checkout", "pay", "^|", "{lone}"],
        );
        assert_contains_all(
            &scene_same_step_multi_instance("checkout", "pay", 2, "ship", 3),
            &["checkout", "pay", "2", "ship", "3", "same-step"],
        );
        assert_contains_all(
            &scene_same_step_entity_conflict("checkout", "Order"),
            &["checkout", "Order", "same entity type"],
        );
        assert_eq!(
            where_predicate_not_bool("Money"),
            "`where` predicate must be a boolean expression, got type Money"
        );
        assert_eq!(
            in_value_not_constructor("Status"),
            "`in` values for Status field must be constructors (@Name), not expressions"
        );
        assert_contains_all(
            &enum_default_not_constructor("Status", "@Open, @Closed"),
            &["Status", "constructor", "@Open, @Closed"],
        );
    }

    #[test]
    fn saw_and_generic_helpers_preserve_paths_and_counts() {
        assert!(SAW_RETURN_VALUE_FORBIDDEN.contains("return value"));
        assert!(HINT_SAW_RETURN_VALUE_FORBIDDEN.contains("call site"));
        assert!(SAW_EXTERN_QUALIFIED_ONLY.contains("Extern::command"));
        assert_eq!(
            saw_arity_mismatch("Payment", "capture", 2, 1),
            "`saw Payment::capture` expects 2 arguments but got 1"
        );
        assert_eq!(
            generic_arity_mismatch("Option", 1, 2),
            "`Option` expects 1 type argument(s), but 2 were provided"
        );
        assert_eq!(
            not_a_generic_type("Money"),
            "`Money` is not a generic type and cannot take type arguments"
        );
        assert_eq!(
            ambiguous_generic_constructor(
                "Some",
                &["Option<int>".to_owned(), "Option<bool>".to_owned()],
            ),
            "constructor `Some` is ambiguous — found in Option<int>, Option<bool>; qualify with the enum type"
        );
    }
}

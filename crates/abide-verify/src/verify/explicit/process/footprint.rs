//! Inferred write footprints (DDR-004, 2026-12-01 amendment).
//!
//! Each operation's footprint conservatively covers its own and transitive
//! writes: primed assignments, nested calls, applied entity actions (at entity
//! type granularity, which covers every receiver and alias) and allocations.
//! A footprint frames the invocation's own effects only; other invocations
//! remain free to write the same fields whenever the schedule allows. It can
//! justify frame reasoning, but it cannot show that the author intended a
//! smaller footprint (that needs the deferred `modifies` surface).

use super::*;
use std::collections::BTreeSet;

/// A shared field: `(system, field)` or `(entity, field)`.
pub type FieldRef = (String, String);

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Footprint {
    pub system_fields: BTreeSet<FieldRef>,
    pub entity_fields: BTreeSet<FieldRef>,
}

impl Footprint {
    fn extend(&mut self, other: &Footprint) -> bool {
        let before = self.system_fields.len() + self.entity_fields.len();
        self.system_fields
            .extend(other.system_fields.iter().cloned());
        self.entity_fields
            .extend(other.entity_fields.iter().cloned());
        before != self.system_fields.len() + self.entity_fields.len()
    }
}

/// Footprint of every operation in the model, indexed like `model.steps`.
pub(super) fn infer(model: &ExplicitModel<'_>) -> Vec<Footprint> {
    let mut direct = Vec::with_capacity(model.steps.len());
    let mut calls = Vec::with_capacity(model.steps.len());
    for step in &model.steps {
        let mut footprint = Footprint::default();
        let mut edges = BTreeSet::new();
        let owner = Owner::of(model, &step.system);
        for action in &step.step.body {
            walk_action(model, &owner, action, &mut footprint, &mut edges);
        }
        direct.push(footprint);
        calls.push(edges);
    }
    // Transitive closure over call edges.
    let mut result = direct;
    loop {
        let mut changed = false;
        for index in 0..result.len() {
            for callee in calls[index].clone() {
                let callee_footprint = result[callee].clone();
                changed |= result[index].extend(&callee_footprint);
            }
        }
        if !changed {
            return result;
        }
    }
}

/// The fields the executing invocation changed between two states, if any
/// lies outside `footprint`.
pub(super) fn outside(
    model: &ExplicitModel<'_>,
    footprint: &Footprint,
    before: &ExplicitState,
    after: &ExplicitState,
) -> Option<String> {
    for (index, field) in model.system_fields.iter().enumerate() {
        if before.system_values[index] != after.system_values[index]
            && !footprint
                .system_fields
                .contains(&(field.system.clone(), field.field.clone()))
        {
            return Some(format!("{}.{}", field.system, field.field));
        }
    }
    for (entity_index, spec) in model.entity_specs.iter().enumerate() {
        for (slot, (old, new)) in before.entity_slots[entity_index]
            .iter()
            .zip(&after.entity_slots[entity_index])
            .enumerate()
        {
            for (field_index, field) in spec.fields.iter().enumerate() {
                let changed = old.active != new.active
                    || old.values.get(field_index) != new.values.get(field_index);
                if changed
                    && !footprint
                        .entity_fields
                        .contains(&(spec.name.clone(), field.name.clone()))
                {
                    return Some(format!("{}[{slot}].{}", spec.name, field.name));
                }
            }
        }
    }
    None
}

enum Owner {
    System(String),
    Entity(String),
}

impl Owner {
    fn of(_model: &ExplicitModel<'_>, system: &str) -> Self {
        match system.strip_prefix("$entity::") {
            Some(entity) => Self::Entity(entity.to_owned()),
            None => Self::System(system.to_owned()),
        }
    }
}

fn walk_action(
    model: &ExplicitModel<'_>,
    owner: &Owner,
    action: &IRAction,
    footprint: &mut Footprint,
    edges: &mut BTreeSet<usize>,
) {
    match action {
        IRAction::ExprStmt { expr } => walk_expr(model, owner, expr, footprint),
        IRAction::UpdateGroup { ops }
        | IRAction::Choose { ops, .. }
        | IRAction::ForAll { ops, .. } => {
            for op in ops {
                walk_action(model, owner, op, footprint, edges);
            }
        }
        IRAction::CrossCall {
            system, command, ..
        }
        | IRAction::LetCrossCall {
            system, command, ..
        } => edges.extend(callees(model, system, command)),
        IRAction::Match { scrutinee, arms } => {
            if let IRActionMatchScrutinee::CrossCall {
                system, command, ..
            } = scrutinee
            {
                edges.extend(callees(model, system, command));
            }
            for arm in arms {
                for op in &arm.body {
                    walk_action(model, owner, op, footprint, edges);
                }
            }
        }
        IRAction::Apply { transition, .. } => {
            // Receivers and aliases are covered at entity-type granularity.
            for spec in &model.entity_specs {
                let system = format!("$entity::{}", spec.name);
                edges.extend(callees(model, &system, transition));
                if let Some(trans) = spec.transitions.get(transition) {
                    for update in &trans.updates {
                        footprint
                            .entity_fields
                            .insert((spec.name.clone(), update.field.clone()));
                    }
                }
            }
        }
        IRAction::Create { entity, .. } => {
            if let Some(spec) = model.entity_specs.iter().find(|s| s.name == *entity) {
                for field in &spec.fields {
                    footprint
                        .entity_fields
                        .insert((spec.name.clone(), field.name.clone()));
                }
            }
        }
    }
}

fn callees(model: &ExplicitModel<'_>, system: &str, command: &str) -> Vec<usize> {
    model
        .steps
        .iter()
        .enumerate()
        .filter(|(_, step)| step.system == system && step.step.name == command)
        .map(|(index, _)| index)
        .collect()
}

fn walk_expr(model: &ExplicitModel<'_>, owner: &Owner, expr: &IRExpr, footprint: &mut Footprint) {
    if let IRExpr::BinOp { op, left, .. } = expr {
        if op == "OpEq" {
            if let IRExpr::Prime { expr: target, .. } = left.as_ref() {
                record_target(model, owner, target, footprint);
            }
        }
    }
    crate::verify::summaries::for_each_child(expr, &mut |child| {
        walk_expr(model, owner, child, footprint);
    });
}

fn record_target(
    model: &ExplicitModel<'_>,
    owner: &Owner,
    target: &IRExpr,
    footprint: &mut Footprint,
) {
    let root = match target {
        IRExpr::Var { name, .. } => Some(name.as_str()),
        _ => target.record_root(),
    };
    if let Some(root) = root {
        match owner {
            Owner::System(system) => {
                footprint
                    .system_fields
                    .insert((system.clone(), root.to_owned()));
            }
            Owner::Entity(entity) => {
                footprint
                    .entity_fields
                    .insert((entity.clone(), root.to_owned()));
            }
        }
        return;
    }
    if let IRExpr::Field { field, .. } = target {
        // A receiver-qualified write: every entity type with that field.
        for spec in &model.entity_specs {
            if spec.field_indices.contains_key(field) {
                footprint
                    .entity_fields
                    .insert((spec.name.clone(), field.clone()));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn execution_ir(source: &str) -> IRProgram {
        let ast = abide_syntax::parse::parse_string(source).unwrap();
        let env = abide_sema::elab::collect::collect(&ast);
        let (elaborated, errors) = abide_sema::elab::elaborate_env_for_execution(env);
        assert!(errors.is_empty(), "{errors:?}");
        let (ir, diagnostics) = abide_ir::ir::lower::lower_for_execution(&elaborated);
        assert!(!diagnostics.has_errors(), "{diagnostics:?}");
        ir
    }

    const NESTED: &str = "system S { a: int = 0; b: int = 0; \
        command inner() = { a' = a + 1; } \
        command outer() { S::inner(); } \
        command poke() = { a' = 9; b' = 9; } }";

    fn run(
        ir: &IRProgram,
        footprints: &[Footprint],
        schedule: &[ProcessScheduleStep],
    ) -> Result<(), String> {
        let config = ProcessExecutionConfig::default();
        let (model, state) = process_model_with_capacity(ir, config.slots_per_entity)?;
        let mut configuration = Configuration::initial(&model, state, &config);
        for (index, decision) in schedule.iter().enumerate() {
            apply_decision(
                &model,
                footprints,
                &mut configuration,
                index,
                decision,
                &config,
            )
            .map_err(|error| error.message)?;
        }
        Ok(())
    }

    fn start(command: &str) -> ProcessScheduleStep {
        ProcessScheduleStep::Start {
            system: "S".into(),
            command: command.into(),
            args: vec![],
            alternative: 0,
        }
    }

    fn resume(invocation: usize) -> ProcessScheduleStep {
        ProcessScheduleStep::Resume {
            invocation,
            alternative: 0,
        }
    }

    #[test]
    fn footprints_are_transitive_and_omitting_a_nested_write_is_detected() {
        let ir = execution_ir(NESTED);
        let config = ProcessExecutionConfig::default();
        let (model, _) = process_model_with_capacity(&ir, config.slots_per_entity).unwrap();
        let footprints = infer(&model);
        let outer = model.step_indices[&("S".to_owned(), "outer".to_owned())];
        let a = ("S".to_owned(), "a".to_owned());
        assert!(
            footprints[outer].system_fields.contains(&a),
            "nested write is transitive"
        );
        assert!(!footprints[outer]
            .system_fields
            .contains(&("S".to_owned(), "b".to_owned())));
        let schedule = [start("outer"), resume(0), resume(0)];
        run(&ir, &footprints, &schedule).unwrap();
        // Mutation: drop the real nested write from the caller's footprint.
        let mut mutated = footprints.clone();
        mutated[outer].system_fields.remove(&a);
        let error = run(&ir, &mutated, &schedule).unwrap_err();
        assert!(
            error.contains("outside the inferred footprint of S::outer"),
            "{error}"
        );
    }

    #[test]
    fn environment_writes_during_suspension_are_not_attributed_or_locked() {
        let ir = execution_ir(NESTED);
        let config = ProcessExecutionConfig::default();
        let (model, _) = process_model_with_capacity(&ir, config.slots_per_entity).unwrap();
        let footprints = infer(&model);
        // `poke` writes `a` (in outer's footprint) and `b` (outside it) while
        // `outer` is suspended: not outer's effect, and not a lock.
        run(
            &ir,
            &footprints,
            &[start("outer"), start("poke"), resume(0), resume(0)],
        )
        .unwrap();
    }
}

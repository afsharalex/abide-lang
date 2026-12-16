//! Extract a `FlowModel` from IR.
//!
//! Walks the `IRProgram` to build state graphs for each finite graph-backed
//! entity or system field,
//! extracts system/event structure for cross-system queries, and lifts declared
//! fsm metadata from both entities and systems.

use std::collections::HashMap;

use crate::ir::types::{
    IRAction, IREntity, IRExpr, IRField, IRInterface, IRInterfaceImplementorKind, IRProgram,
    IRSystem, IRType, IRVariant,
};

use super::model::{
    ActionContract, ApplyInfo, CrossCall, EventInfo, FieldGraphMeta, FlowModel, FsmInfo,
    InterfaceImplementorInfo, InterfaceImplementorKind, InterfaceInfo, InvariantInfo, OwnerKind,
    StateGraph, SystemInfo, TransitionEdge,
};

/// Extract a `FlowModel` from an `IRProgram`.
pub fn extract(ir: &IRProgram) -> FlowModel {
    let mut state_graphs = HashMap::new();
    let mut field_graph_meta = HashMap::new();

    for entity in &ir.entities {
        record_entity_field_meta(entity, &mut field_graph_meta);
        let graphs = extract_entity_graphs(entity);
        for sg in graphs {
            state_graphs.insert((sg.owner.clone(), sg.field.clone()), sg);
        }
    }

    let mut systems = HashMap::new();
    for system in &ir.systems {
        record_system_field_meta(system, &mut field_graph_meta);
        for sg in extract_system_graphs(system) {
            state_graphs.insert((sg.owner.clone(), sg.field.clone()), sg);
        }
        systems.insert(system.name.clone(), extract_system_info(system));
    }

    let entity_names = ir.entities.iter().map(|e| e.name.clone()).collect();
    let system_names = ir.systems.iter().map(|s| s.name.clone()).collect();
    let type_names = ir.types.iter().map(|t| t.name.clone()).collect();
    let interfaces = extract_interfaces(&ir.interfaces);

    let invariants = ir
        .entities
        .iter()
        .map(|e| (&e.name, &e.invariants))
        .chain(ir.systems.iter().map(|s| (&s.name, &s.invariants)))
        .map(|(owner, declarations)| {
            (
                owner.clone(),
                declarations
                    .iter()
                    .map(|i| InvariantInfo {
                        name: i.name.clone(),
                        body: display_ir_expr(&i.body),
                    })
                    .collect(),
            )
        })
        .collect();

    let mut action_contracts = HashMap::new();
    for entity in &ir.entities {
        for transition in &entity.transitions {
            let contract = ActionContract {
                entity: entity.name.clone(),
                action: transition.name.clone(),
                guard: display_ir_expr(&transition.guard),
                preconditions: transition
                    .preconditions
                    .iter()
                    .map(display_ir_expr)
                    .collect(),
                postcondition: transition.postcondition.as_ref().map(display_ir_expr),
                updates: transition
                    .updates
                    .iter()
                    .map(|u| format!("{}' = {}", u.field, display_ir_expr(&u.value)))
                    .collect(),
            };
            action_contracts.insert((entity.name.clone(), transition.name.clone()), contract);
        }
    }

    // extract fsm metadata for `ask fsms on Owner`,
    // `ask transitions of Owner::field`, `ask terminal states of Owner::field`.
    //
    // The terminal set is computed against the field's FULL enum
    // variant list (not just the variants mentioned in the table) to
    // match the compiler's synthesized `is_terminal` semantics in
    // `synthesize_fsm_is_terminal`. A variant the user omitted from
    // the fsm table entirely is terminal-by-omission: it has no
    // outgoing transitions, so it must show up in `ask terminal
    // states of E::field`. The earlier "mentioned-only" extraction
    // would silently drop such variants and diverge from elaboration.
    let mut fsm_decls = HashMap::new();
    for entity in &ir.entities {
        for fsm in &entity.fsm_decls {
            let pairs: Vec<(String, String)> = fsm
                .transitions
                .iter()
                .map(|t| (t.from.clone(), t.to.clone()))
                .collect();
            // Resolve the field's enum variant list from the entity's
            // own field list. We rely on `IREntity::fields` (rather
            // than the global type registry) so this works for any
            // qualified-name or aliased enum that already lowered
            // through the entity's `IRField::ty`.
            let variants: Vec<String> = entity
                .fields
                .iter()
                .find(|f| f.name == fsm.field)
                .and_then(|f| match &f.ty {
                    IRType::Enum { variants: vs, .. } => {
                        Some(vs.iter().map(|v| v.name.clone()).collect())
                    }
                    _ => None,
                })
                .unwrap_or_default();
            let terminal_states: Vec<String> = variants
                .into_iter()
                .filter(|v| !pairs.iter().any(|(from, _)| from == v))
                .collect();
            fsm_decls.insert(
                (entity.name.clone(), fsm.field.clone()),
                FsmInfo {
                    owner: entity.name.clone(),
                    field: fsm.field.clone(),
                    enum_name: fsm.enum_name.clone(),
                    transitions: pairs,
                    terminal_states,
                },
            );
        }
    }
    for system in &ir.systems {
        for fsm in &system.fsm_decls {
            let pairs: Vec<(String, String)> = fsm
                .transitions
                .iter()
                .map(|t| (t.from.clone(), t.to.clone()))
                .collect();
            let variants: Vec<String> = system
                .fields
                .iter()
                .find(|f| f.name == fsm.field)
                .and_then(|f| match &f.ty {
                    IRType::Enum { variants: vs, .. } => {
                        Some(vs.iter().map(|v| v.name.clone()).collect())
                    }
                    _ => None,
                })
                .unwrap_or_default();
            let terminal_states: Vec<String> = variants
                .into_iter()
                .filter(|v| !pairs.iter().any(|(from, _)| from == v))
                .collect();
            fsm_decls.insert(
                (system.name.clone(), fsm.field.clone()),
                FsmInfo {
                    owner: system.name.clone(),
                    field: fsm.field.clone(),
                    enum_name: fsm.enum_name.clone(),
                    transitions: pairs,
                    terminal_states,
                },
            );
        }
    }

    FlowModel {
        state_graphs,
        field_graph_meta,
        systems,
        entity_names,
        system_names,
        type_names,
        interfaces,
        action_contracts,
        invariants,
        fsm_decls,
    }
}

fn extract_interfaces(interfaces: &[IRInterface]) -> HashMap<String, InterfaceInfo> {
    interfaces
        .iter()
        .map(|interface| {
            let info = InterfaceInfo {
                name: interface.name.clone(),
                commands: interface
                    .commands
                    .iter()
                    .map(|cmd| cmd.name.clone())
                    .collect(),
                queries: interface
                    .queries
                    .iter()
                    .map(|query| query.name.clone())
                    .collect(),
                implementors: interface
                    .implementors
                    .iter()
                    .map(|implementor| InterfaceImplementorInfo {
                        name: implementor.name.clone(),
                        kind: match &implementor.kind {
                            IRInterfaceImplementorKind::System => InterfaceImplementorKind::System,
                            IRInterfaceImplementorKind::Extern => InterfaceImplementorKind::Extern,
                        },
                    })
                    .collect(),
            };
            (info.name.clone(), info)
        })
        .collect()
}

fn record_entity_field_meta(
    entity: &IREntity,
    field_graph_meta: &mut HashMap<(String, String), FieldGraphMeta>,
) {
    for field in &entity.fields {
        field_graph_meta.insert(
            (entity.name.clone(), field.name.clone()),
            FieldGraphMeta {
                owner: entity.name.clone(),
                field: field.name.clone(),
                owner_kind: OwnerKind::Entity,
                graphable: is_graphable_field_type(&field.ty),
                type_name: display_ir_type(&field.ty),
            },
        );
    }
}

fn record_system_field_meta(
    system: &IRSystem,
    field_graph_meta: &mut HashMap<(String, String), FieldGraphMeta>,
) {
    for field in &system.fields {
        field_graph_meta.insert(
            (system.name.clone(), field.name.clone()),
            FieldGraphMeta {
                owner: system.name.clone(),
                field: field.name.clone(),
                owner_kind: OwnerKind::System,
                graphable: is_graphable_field_type(&field.ty),
                type_name: display_ir_type(&field.ty),
            },
        );
    }
}

/// Extract state graphs for all finite scalar fields of an entity.
fn extract_entity_graphs(entity: &IREntity) -> Vec<StateGraph> {
    let mut graphs = Vec::new();

    for field in &entity.fields {
        let Some(states) = finite_field_states(&field.ty) else {
            continue;
        };

        let initial = field
            .default
            .as_ref()
            .and_then(|expr| extract_finite_state_name(expr, &field.ty));

        let mut transitions = Vec::new();
        for transition in &entity.transitions {
            if let Some(statements) = &transition.process_body {
                process_entity_edges(
                    statements,
                    &transition.guard,
                    field,
                    &transition.name,
                    &mut transitions,
                );
                continue;
            }
            // Check if this transition updates this field
            for update in &transition.updates {
                if update.field == field.name {
                    let write = match written_states(&update.value, &field.ty) {
                        Some(states) => Write::States(states),
                        None => Write::Unanalyzed,
                    };
                    let from = extract_guard_state(&transition.guard, &field.name, &field.ty);
                    push_write(&mut transitions, &transition.name, from, write, field);
                }
            }
        }

        graphs.push(StateGraph {
            owner: entity.name.clone(),
            owner_kind: OwnerKind::Entity,
            field: field.name.clone(),
            states,
            initial,
            transitions,
        });
    }

    graphs
}

/// Extract state graphs for all finite scalar fields of a system.
fn extract_system_graphs(system: &IRSystem) -> Vec<StateGraph> {
    let mut graphs = Vec::new();

    for field in &system.fields {
        let Some(states) = finite_field_states(&field.ty) else {
            continue;
        };

        let initial = field
            .default
            .as_ref()
            .and_then(|expr| extract_finite_state_name(expr, &field.ty));

        let mut transitions = Vec::new();
        for step in &system.actions {
            if step.body_kind == abide_ir::ir::types::OperationBodyKind::Process {
                let total = step.body.len();
                let mut previous = extract_guard_state(&step.guard, &field.name, &field.ty);
                for (index, statement) in step.body.iter().enumerate() {
                    let mut edges = Vec::new();
                    collect_system_field_transitions(
                        std::slice::from_ref(statement),
                        &step.guard,
                        field,
                        &boundary_label(&step.name, index + 1, total),
                        &mut edges,
                    );
                    if edges.is_empty() {
                        continue;
                    }
                    // Alternatives of this boundary all start where the
                    // previous boundary left the field.
                    for edge in &mut edges {
                        if !edge.action.ends_with(UNANALYZED) {
                            edge.from.clone_from(&previous);
                        }
                    }
                    previous = match edges.as_slice() {
                        [only] if !only.action.ends_with(UNANALYZED) => Some(only.to.clone()),
                        _ => None,
                    };
                    transitions.extend(edges);
                }
                continue;
            }
            collect_system_field_transitions(
                &step.body,
                &step.guard,
                field,
                &step.name,
                &mut transitions,
            );
        }

        graphs.push(StateGraph {
            owner: system.name.clone(),
            owner_kind: OwnerKind::System,
            field: field.name.clone(),
            states,
            initial,
            transitions,
        });
    }

    graphs
}

/// Label of the edge a process boundary contributes. An interleavable
/// operation is never one edge: each statement boundary is its own step,
/// and other invocations may interleave between them.
fn boundary_label(action: &str, boundary: usize, total: usize) -> String {
    format!("{action} (interleavable, boundary {boundary}/{total})")
}

/// Edges of an interleavable entity action: one per statement writing the
/// field. The first starts from the guard state; a later write starts from
/// the operation's own previous write (the structural summary does not model
/// interference between boundaries). A write QA cannot read is recorded as
/// an edge to every state, never dropped.
fn process_entity_edges(
    statements: &[IRExpr],
    guard: &IRExpr,
    field: &IRField,
    action: &str,
    out: &mut Vec<TransitionEdge>,
) {
    let total = statements.len();
    let mut previous = extract_guard_state(guard, &field.name, &field.ty);
    for (index, statement) in statements.iter().enumerate() {
        let label = boundary_label(action, index + 1, total);
        let write = field_write(statement, field);
        if !matches!(write, Write::Absent) {
            previous = push_write(out, &label, previous, write, field);
        }
    }
}

/// Suffix of the edges of a write QA cannot analyze.
const UNANALYZED: &str = "[unanalyzed write]";

/// What a statement does to one finite field.
enum Write {
    /// It does not write the field.
    Absent,
    /// It stores one of these states (alternatives of a conditional).
    States(Vec<String>),
    /// It writes the field in a form QA cannot read.
    Unanalyzed,
}

fn field_write(statement: &IRExpr, field: &IRField) -> Write {
    if let IRExpr::BinOp {
        op, left, right, ..
    } = statement
    {
        if op == "OpEq"
            && matches!(left.as_ref(), IRExpr::Prime { expr, .. }
                if matches!(expr.as_ref(), IRExpr::Var { name, .. } if *name == field.name))
        {
            return match written_states(right, &field.ty) {
                Some(states) => Write::States(states),
                None => Write::Unanalyzed,
            };
        }
    }
    if writes_field(statement, &field.name) {
        Write::Unanalyzed
    } else {
        Write::Absent
    }
}

/// The states a written value may take: a finite literal, or each arm of a
/// conditional or `match` whose arms are all analyzable. `None` when QA
/// cannot tell.
fn written_states(value: &IRExpr, field_ty: &IRType) -> Option<Vec<String>> {
    if let Some(state) = extract_finite_state_name(value, field_ty) {
        return Some(vec![state]);
    }
    let arms: Vec<&IRExpr> = match value {
        IRExpr::IfElse {
            then_body,
            else_body: Some(else_body),
            ..
        } => vec![then_body, else_body],
        IRExpr::Match { arms, .. } => arms.iter().map(|arm| &arm.body).collect(),
        _ => return None,
    };
    let mut states = Vec::new();
    for arm in arms {
        for state in written_states(arm, field_ty)? {
            if !states.contains(&state) {
                states.push(state);
            }
        }
    }
    Some(states)
}

/// Record a write as edges and return the field's state after it, when it
/// is known: one edge per alternative from `from`, or an edge to every state
/// from any state when the write is unanalyzed (never dropped).
fn push_write(
    out: &mut Vec<TransitionEdge>,
    action: &str,
    from: Option<String>,
    write: Write,
    field: &IRField,
) -> Option<String> {
    match write {
        Write::Absent => from,
        Write::States(states) => {
            for to in &states {
                out.push(TransitionEdge {
                    action: action.to_owned(),
                    from: from.clone(),
                    to: to.clone(),
                });
            }
            match states.as_slice() {
                [only] => Some(only.clone()),
                _ => None,
            }
        }
        Write::Unanalyzed => {
            for state in finite_field_states(&field.ty).unwrap_or_default() {
                out.push(TransitionEdge {
                    action: format!("{action} {UNANALYZED}"),
                    from: None,
                    to: state,
                });
            }
            None
        }
    }
}

/// Whether `expr` contains a primed read of `field` (a write QA may not parse).
fn writes_field(expr: &IRExpr, field: &str) -> bool {
    if let IRExpr::Prime { expr: target, .. } = expr {
        if matches!(target.as_ref(), IRExpr::Var { name, .. } if name == field) {
            return true;
        }
    }
    let mut found = false;
    expr.for_each_child(&mut |child| found = found || writes_field(child, field));
    found
}

fn collect_system_field_transitions(
    body: &[IRAction],
    guard: &IRExpr,
    field: &IRField,
    action_name: &str,
    out: &mut Vec<TransitionEdge>,
) {
    for action in body {
        match action {
            IRAction::ExprStmt { expr } => {
                let from = extract_guard_state(guard, &field.name, &field.ty);
                push_write(out, action_name, from, field_write(expr, field), field);
            }
            IRAction::Choose { ops, .. }
            | IRAction::ForAll { ops, .. }
            | IRAction::UpdateGroup { ops } => {
                collect_system_field_transitions(ops, guard, field, action_name, out);
            }
            IRAction::Match { arms, .. } => {
                for arm in arms {
                    collect_system_field_transitions(&arm.body, guard, field, action_name, out);
                }
            }
            IRAction::Create { .. }
            | IRAction::LetCrossCall { .. }
            | IRAction::Apply { .. }
            | IRAction::CrossCall { .. } => {}
        }
    }
}

/// Try to extract the source state from a guard expression.
/// Looks for patterns like `status == @Pending` or `ready == true`.
fn extract_guard_state(guard: &IRExpr, field_name: &str, field_ty: &IRType) -> Option<String> {
    match guard {
        // Direct: field == State
        IRExpr::BinOp {
            op, left, right, ..
        } if op == "OpEq" => {
            if is_field_ref(left, field_name) {
                return extract_finite_state_name(right, field_ty);
            }
            if is_field_ref(right, field_name) {
                return extract_finite_state_name(left, field_ty);
            }
            None
        }
        // Conjunction:... and field == @State
        IRExpr::BinOp {
            op, left, right, ..
        } if op == "OpAnd" => extract_guard_state(left, field_name, field_ty)
            .or_else(|| extract_guard_state(right, field_name, field_ty)),
        _ => None,
    }
}

fn finite_field_states(ty: &IRType) -> Option<Vec<String>> {
    finite_field_states_inner(ty, &mut Vec::new())
}

fn finite_field_states_inner(ty: &IRType, visiting_enums: &mut Vec<String>) -> Option<Vec<String>> {
    match ty {
        IRType::Bool => Some(vec!["false".to_owned(), "true".to_owned()]),
        IRType::Enum { name, variants } => {
            if visiting_enums.iter().any(|seen| seen == name) {
                return None;
            }
            visiting_enums.push(name.clone());
            let mut states = Vec::new();
            for variant in variants {
                states.extend(finite_variant_states(variant, visiting_enums)?);
            }
            visiting_enums.pop();
            Some(states)
        }
        _ => None,
    }
}

fn finite_variant_states(
    variant: &IRVariant,
    visiting_enums: &mut Vec<String>,
) -> Option<Vec<String>> {
    if variant.fields.is_empty() {
        return Some(vec![variant.name.clone()]);
    }

    let mut field_domains = Vec::with_capacity(variant.fields.len());
    for field in &variant.fields {
        field_domains.push((
            field.name.clone(),
            finite_field_states_inner(&field.ty, visiting_enums)?,
        ));
    }

    let mut labels = Vec::new();
    enumerate_variant_states(variant, &field_domains, 0, &mut Vec::new(), &mut labels);
    Some(labels)
}

fn enumerate_variant_states(
    variant: &IRVariant,
    field_domains: &[(String, Vec<String>)],
    index: usize,
    current: &mut Vec<(String, String)>,
    labels: &mut Vec<String>,
) {
    if index == field_domains.len() {
        labels.push(render_variant_state(&variant.name, current));
        return;
    }

    let (field_name, states) = &field_domains[index];
    for state in states {
        current.push((field_name.clone(), state.clone()));
        enumerate_variant_states(variant, field_domains, index + 1, current, labels);
        current.pop();
    }
}

fn render_variant_state(variant_name: &str, fields: &[(String, String)]) -> String {
    if fields.is_empty() {
        return variant_name.to_owned();
    }

    let parts: Vec<String> = fields
        .iter()
        .map(|(name, value)| format!("{name}={value}"))
        .collect();
    format!("{variant_name}{{{}}}", parts.join(","))
}

fn is_graphable_field_type(ty: &IRType) -> bool {
    finite_field_states(ty).is_some()
}

fn extract_finite_state_name(expr: &IRExpr, field_ty: &IRType) -> Option<String> {
    match (field_ty, expr) {
        (IRType::Enum { variants, .. }, IRExpr::Ctor { ctor, args, .. }) => {
            let variant = variants.iter().find(|variant| variant.name == *ctor)?;
            if variant.fields.is_empty() {
                return args.is_empty().then(|| ctor.clone());
            }
            if args.len() != variant.fields.len() {
                return None;
            }

            let mut rendered_fields = Vec::with_capacity(variant.fields.len());
            for field in &variant.fields {
                let (_, value) = args.iter().find(|(name, _)| name == &field.name)?;
                rendered_fields.push((
                    field.name.clone(),
                    extract_finite_state_name(value, &field.ty)?,
                ));
            }
            Some(render_variant_state(ctor, &rendered_fields))
        }
        (
            IRType::Bool,
            IRExpr::Lit {
                value: crate::ir::types::LitVal::Bool { value },
                ..
            },
        ) => Some(value.to_string()),
        _ => None,
    }
}

/// Check if an expression is a reference to a field (`Var` with `field_name`).
fn is_field_ref(expr: &IRExpr, field_name: &str) -> bool {
    match expr {
        IRExpr::Var { name, .. } => name == field_name,
        _ => false,
    }
}

/// Extract system information from an `IRSystem`.
fn extract_system_info(system: &IRSystem) -> SystemInfo {
    let events = system
        .actions
        .iter()
        .map(|ev| {
            let mut cross_calls = Vec::new();
            let mut applies = Vec::new();
            collect_event_actions(&ev.body, &mut cross_calls, &mut applies);
            EventInfo {
                name: ev.name.clone(),
                cross_calls,
                applies,
            }
        })
        .collect();

    SystemInfo {
        name: system.name.clone(),
        entities: system.entities.clone(),
        events,
    }
}

/// Recursively collect cross-calls and applies from event actions.
fn collect_event_actions(
    actions: &[IRAction],
    cross_calls: &mut Vec<CrossCall>,
    applies: &mut Vec<ApplyInfo>,
) {
    for action in actions {
        match action {
            IRAction::Apply {
                target, transition, ..
            } => {
                // target is a variable name bound to an entity
                applies.push(ApplyInfo {
                    entity: target.clone(),
                    action: transition.clone(),
                });
            }
            IRAction::CrossCall {
                system, command, ..
            } => {
                cross_calls.push(CrossCall {
                    target_system: system.clone(),
                    target_event: command.clone(),
                });
            }
            IRAction::LetCrossCall {
                system, command, ..
            } => {
                cross_calls.push(CrossCall {
                    target_system: system.clone(),
                    target_event: command.clone(),
                });
            }
            IRAction::Match { arms, .. } => {
                for arm in arms {
                    collect_event_actions(&arm.body, cross_calls, applies);
                }
            }
            IRAction::Choose { ops, .. }
            | IRAction::ForAll { ops, .. }
            | IRAction::UpdateGroup { ops } => {
                collect_event_actions(ops, cross_calls, applies);
            }
            IRAction::Create { .. } | IRAction::ExprStmt { .. } => {}
        }
    }
}

// Relative precedence of the binary operators rendered below. Keep explicit
// grouping at equal precedence, including subtraction and implication.
fn binary_precedence(op: &str) -> u8 {
    match op {
        "OpImplies" => 1,
        "OpOr" => 2,
        "OpAnd" => 3,
        "OpEq" | "OpNEq" | "OpMapHas" | "OpSeqContains" => 4,
        "OpLt" | "OpGt" | "OpLe" | "OpGe" => 5,
        "OpAdd" | "OpSub" => 6,
        "OpMul" | "OpDiv" | "OpMod" => 7,
        _ => 0,
    }
}

fn operand_text(expr: &IRExpr, parent: u8) -> String {
    let text = display_ir_expr(expr);
    let group = match expr {
        IRExpr::BinOp { op, .. } => binary_precedence(op) <= parent,
        IRExpr::Let { .. } | IRExpr::Forall { .. } | IRExpr::Exists { .. } => true,
        IRExpr::UnOp { op, .. } => op == "OpNot" && parent >= 4,
        _ => false,
    };
    if group {
        format!("({text})")
    } else {
        text
    }
}

/// Recover only the compiler's single-evaluation record update. All other
/// fields must project their own value from the same temporary.
fn display_record_update(
    bindings: &[crate::ir::types::LetBinding],
    body: &IRExpr,
) -> Option<String> {
    let [binding] = bindings else { return None };
    let IRExpr::Tuple {
        ty: ty @ IRType::Record { fields, .. },
        elements,
        ..
    } = body
    else {
        return None;
    };
    if binding.name != "$record_update" || binding.ty != *ty || fields.len() != elements.len() {
        return None;
    }
    let mut changed = fields.iter().zip(elements).filter(|(decl, value)| {
        !matches!(value, IRExpr::Field { expr, field, .. }
            if *field == decl.name && matches!(expr.as_ref(), IRExpr::Var { name, .. } if *name == binding.name))
    });
    let (field, value) = changed.next()?;
    if changed.next().is_some() {
        return None;
    }
    Some(format!(
        "{}[{} := {}]",
        display_ir_expr(&binding.expr),
        field.name,
        display_ir_expr(value)
    ))
}

/// Render an IR expression as a human-readable string for QA output.
fn display_ir_expr(expr: &IRExpr) -> String {
    match expr {
        IRExpr::Lit { value, .. } => match value {
            crate::ir::types::LitVal::Int { value } => value.to_string(),
            crate::ir::types::LitVal::BigInt { value } => value.to_string(),
            crate::ir::types::LitVal::Bool { value } => value.to_string(),
            crate::ir::types::LitVal::Real { value } => value.to_string(),
            crate::ir::types::LitVal::Float { value } => value.to_string(),
            crate::ir::types::LitVal::Str { value } => format!("{value:?}"),
        },
        IRExpr::Var { name, .. } => name.clone(),
        IRExpr::Ctor { ctor, args, .. } => {
            if args.is_empty() {
                format!("@{ctor}")
            } else {
                let fields: Vec<String> = args
                    .iter()
                    .map(|(name, val)| format!("{name}: {}", display_ir_expr(val)))
                    .collect();
                format!("@{ctor} {{ {} }}", fields.join(", "))
            }
        }
        IRExpr::Field { expr, field, .. } => {
            format!("{}.{field}", display_ir_expr(expr))
        }
        IRExpr::Prime { expr, .. } => format!("{}'", display_ir_expr(expr)),
        IRExpr::BinOp {
            op, left, right, ..
        } => {
            let level = binary_precedence(op);
            // The lowered membership test takes the collection first.
            if matches!(op.as_str(), "OpMapHas" | "OpSeqContains") {
                return format!(
                    "{} in {}",
                    operand_text(right, level),
                    operand_text(left, level)
                );
            }
            let op_str = match op.as_str() {
                "OpEq" => "==",
                "OpNEq" => "!=",
                "OpLt" => "<",
                "OpGt" => ">",
                "OpLe" => "<=",
                "OpGe" => ">=",
                "OpAnd" => "and",
                "OpOr" => "or",
                "OpAdd" => "+",
                "OpSub" => "-",
                "OpMul" => "*",
                "OpDiv" => "/",
                "OpMod" => "%",
                "OpImplies" => "implies",
                other => other,
            };
            format!(
                "{} {} {}",
                operand_text(left, level),
                op_str,
                operand_text(right, level)
            )
        }
        IRExpr::UnOp { op, operand, .. } => {
            let op_str = match op.as_str() {
                "OpNot" => "not",
                "OpNeg" => "-",
                other => other,
            };
            format!("{op_str} {}", operand_text(operand, u8::MAX))
        }
        IRExpr::Always { body, .. } => format!("always {}", display_ir_expr(body)),
        IRExpr::Eventually { body, .. } => format!("eventually {}", display_ir_expr(body)),
        IRExpr::Until { left, right, .. } => {
            format!("{} until {}", display_ir_expr(left), display_ir_expr(right))
        }
        // / — past-time temporal operators.
        IRExpr::Historically { body, .. } => format!("historically {}", display_ir_expr(body)),
        IRExpr::Once { body, .. } => format!("once {}", display_ir_expr(body)),
        IRExpr::Previously { body, .. } => format!("previously {}", display_ir_expr(body)),
        IRExpr::Since { left, right, .. } => {
            format!("{} since {}", display_ir_expr(left), display_ir_expr(right))
        }
        IRExpr::Match {
            scrutinee, arms, ..
        } => {
            let arms_str: Vec<String> = arms
                .iter()
                .map(|arm| {
                    let pat = display_ir_pattern(&arm.pattern);
                    let guard = arm
                        .guard
                        .as_ref()
                        .map(|g| format!(" if {}", display_ir_expr(g)))
                        .unwrap_or_default();
                    format!("{pat}{guard} => {}", display_ir_expr(&arm.body))
                })
                .collect();
            format!(
                "match {} {{ {} }}",
                display_ir_expr(scrutinee),
                arms_str.join(", ")
            )
        }
        IRExpr::Forall {
            var, domain, body, ..
        } => format!(
            "all {var}: {} | {}",
            display_ir_type(domain),
            display_ir_expr(body)
        ),
        IRExpr::Exists {
            var, domain, body, ..
        } => format!(
            "exists {var}: {} | {}",
            display_ir_type(domain),
            display_ir_expr(body)
        ),
        IRExpr::One {
            var, domain, body, ..
        } => format!(
            "one {var}: {} | {}",
            display_ir_type(domain),
            display_ir_expr(body)
        ),
        IRExpr::Lone {
            var, domain, body, ..
        } => format!(
            "lone {var}: {} | {}",
            display_ir_type(domain),
            display_ir_expr(body)
        ),
        IRExpr::App { func, arg, .. } => {
            format!(
                "{}({})",
                display_ir_expr(func),
                arg.as_deref().map(display_ir_expr).unwrap_or_default()
            )
        }
        IRExpr::Lam { param, body, .. } => format!("fn({param}) => {}", display_ir_expr(body)),
        IRExpr::Let { bindings, body, .. } => {
            if let Some(update) = display_record_update(bindings, body) {
                return update;
            }
            let binds: Vec<String> = bindings
                .iter()
                .map(|b| format!("{} = {}", b.name, display_ir_expr(&b.expr)))
                .collect();
            format!("let {} in {}", binds.join(", "), display_ir_expr(body))
        }
        IRExpr::IfElse {
            cond,
            then_body,
            else_body,
            ..
        } => {
            let else_str = else_body
                .as_ref()
                .map(|e| format!(" else {}", display_ir_expr(e)))
                .unwrap_or_default();
            format!(
                "if {} then {}{}",
                display_ir_expr(cond),
                display_ir_expr(then_body),
                else_str
            )
        }
        IRExpr::Card { expr, .. } => format!("#{}", display_ir_expr(expr)),
        IRExpr::SetLit { elements, .. } => {
            let elems: Vec<String> = elements.iter().map(display_ir_expr).collect();
            format!("Set({})", elems.join(", "))
        }
        IRExpr::SeqLit { elements, .. } => {
            let elems: Vec<String> = elements.iter().map(display_ir_expr).collect();
            format!("Seq({})", elems.join(", "))
        }
        IRExpr::Tuple {
            elements,
            ty: IRType::Record { name, fields },
            ..
        } => {
            if fields.len() != elements.len() {
                return format!("<invalid {name} record>");
            }
            let values: Vec<_> = fields
                .iter()
                .zip(elements)
                .map(|(field, value)| format!("{}: {}", field.name, display_ir_expr(value)))
                .collect();
            format!("{name} {{ {} }}", values.join(", "))
        }
        IRExpr::Tuple { elements, .. } => {
            let values: Vec<_> = elements.iter().map(display_ir_expr).collect();
            format!("({})", values.join(", "))
        }
        IRExpr::MapLit { entries, .. } => {
            let pairs: Vec<String> = entries
                .iter()
                .map(|(k, v)| format!("({}, {})", display_ir_expr(k), display_ir_expr(v)))
                .collect();
            format!("Map({})", pairs.join(", "))
        }
        IRExpr::Index { map, key, .. } => {
            format!("{}[{}]", display_ir_expr(map), display_ir_expr(key))
        }
        IRExpr::MapUpdate {
            map, key, value, ..
        } => format!(
            "{}[{} := {}]",
            display_ir_expr(map),
            display_ir_expr(key),
            display_ir_expr(value)
        ),
        IRExpr::Assert { expr, .. } => format!("assert {}", display_ir_expr(expr)),
        IRExpr::Assume { expr, .. } => format!("assume {}", display_ir_expr(expr)),
        IRExpr::Sorry { .. } => "sorry".to_string(),
        IRExpr::Todo { .. } => "todo".to_string(),
        IRExpr::Block { exprs, .. } => {
            let stmts: Vec<String> = exprs.iter().map(display_ir_expr).collect();
            format!("{{ {} }}", stmts.join("; "))
        }
        // / — saw operator.
        IRExpr::Saw {
            instance,
            system_name,
            event_name,
            args,
            ..
        } => {
            let args_str: Vec<String> = args
                .iter()
                .map(|a| match a {
                    Some(e) => display_ir_expr(e),
                    None => "_".to_string(),
                })
                .collect();
            if let Some(alias) = instance {
                return format!("saw {alias}.{event_name}({})", args_str.join(", "));
            }
            if args_str.is_empty() {
                format!("saw {system_name}::{event_name}")
            } else {
                format!("saw {system_name}::{event_name}({})", args_str.join(", "))
            }
        }
        _ => format!("{expr:?}"),
    }
}

/// Render an IR pattern as a human-readable string.
fn display_ir_pattern(pat: &crate::ir::types::IRPattern) -> String {
    use crate::ir::types::IRPattern;
    match pat {
        IRPattern::PWild => "_".to_string(),
        IRPattern::PVar { name } => name.clone(),
        IRPattern::PCtor { name, fields } => {
            if fields.is_empty() {
                name.clone()
            } else {
                let fs: Vec<String> = fields
                    .iter()
                    .map(|fp| format!("{}: {}", fp.name, display_ir_pattern(&fp.pattern)))
                    .collect();
                format!("{name} {{ {} }}", fs.join(", "))
            }
        }
        IRPattern::POr { left, right } => {
            format!(
                "{} | {}",
                display_ir_pattern(left),
                display_ir_pattern(right)
            )
        }
    }
}

/// Render an IR type as a human-readable string.
fn display_ir_type(ty: &IRType) -> String {
    match ty {
        IRType::Bool => "bool".to_string(),
        IRType::Int => "int".to_string(),
        IRType::Real => "real".to_string(),
        IRType::Float => "float".to_string(),
        IRType::String => "string".to_string(),
        IRType::Identity => "identity".to_string(),
        IRType::Enum { name, .. } => name.clone(),
        IRType::Entity { name } => name.clone(),
        IRType::Set { element } => format!("Set<{}>", display_ir_type(element)),
        IRType::Seq { element } => format!("Seq<{}>", display_ir_type(element)),
        IRType::Map { key, value } => {
            format!("Map<{}, {}>", display_ir_type(key), display_ir_type(value))
        }
        _ => format!("{ty:?}"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::types::*;

    fn make_enum_field(name: &str, variants: &[&str], default: Option<&str>) -> IRField {
        IRField {
            is_identity: false,
            name: name.to_owned(),
            ty: IRType::Enum {
                name: format!("{name}Status"),
                variants: variants
                    .iter()
                    .map(|s| crate::ir::types::IRVariant::simple(*s))
                    .collect(),
            },
            default: default.map(|d| IRExpr::Ctor {
                enum_name: format!("{name}Status"),
                ctor: d.to_owned(),
                args: vec![],
                span: None,
            }),
            initial_constraint: None,
        }
    }

    fn make_bool_field(name: &str, default: bool) -> IRField {
        IRField {
            is_identity: false,
            name: name.to_owned(),
            ty: IRType::Bool,
            default: Some(IRExpr::Lit {
                ty: IRType::Bool,
                value: LitVal::Bool { value: default },
                span: None,
            }),
            initial_constraint: None,
        }
    }

    fn make_payload_enum_field(name: &str, default_ready: bool) -> IRField {
        IRField {
            is_identity: false,
            name: name.to_owned(),
            ty: IRType::Enum {
                name: "WorkflowMode".to_owned(),
                variants: vec![
                    crate::ir::types::IRVariant::simple("Idle"),
                    crate::ir::types::IRVariant {
                        name: "Ready".to_owned(),
                        fields: vec![crate::ir::types::IRVariantField {
                            name: "armed".to_owned(),
                            ty: IRType::Bool,
                        }],
                    },
                ],
            },
            default: Some(IRExpr::Ctor {
                enum_name: "WorkflowMode".to_owned(),
                ctor: "Ready".to_owned(),
                args: vec![(
                    "armed".to_owned(),
                    IRExpr::Lit {
                        ty: IRType::Bool,
                        value: LitVal::Bool {
                            value: default_ready,
                        },
                        span: None,
                    },
                )],
                span: None,
            }),
            initial_constraint: None,
        }
    }

    fn make_transition(
        name: &str,
        field: &str,
        guard_state: Option<&str>,
        to: &str,
    ) -> IRTransition {
        let guard = match guard_state {
            Some(from) => IRExpr::BinOp {
                op: "OpEq".to_owned(),
                left: Box::new(IRExpr::Var {
                    name: field.to_owned(),
                    ty: IRType::String,
                    span: None,
                }),
                right: Box::new(IRExpr::Ctor {
                    enum_name: "Status".to_owned(),
                    ctor: from.to_owned(),
                    args: vec![],
                    span: None,
                }),
                ty: IRType::Bool,
                span: None,
            },
            None => IRExpr::Lit {
                ty: IRType::Bool,
                value: LitVal::Bool { value: true },
                span: None,
            },
        };
        IRTransition {
            process_body: None,
            body_kind: abide_ir::ir::types::OperationBodyKind::Atomic,
            preconditions: Vec::new(),
            param_domains: Vec::new(),
            name: name.to_owned(),
            refs: vec![],
            params: vec![],
            guard,
            updates: vec![IRUpdate {
                field: field.to_owned(),
                value: IRExpr::Ctor {
                    enum_name: "Status".to_owned(),
                    ctor: to.to_owned(),
                    args: vec![],
                    span: None,
                },
            }],
            postcondition: None,
        }
    }

    #[test]
    fn extract_simple_entity() {
        let entity = IREntity {
            name: "Order".to_owned(),
            fields: vec![make_enum_field(
                "status",
                &["Pending", "Confirmed", "Shipped"],
                Some("Pending"),
            )],
            transitions: vec![
                make_transition("submit", "status", Some("Pending"), "Confirmed"),
                make_transition("ship", "status", Some("Confirmed"), "Shipped"),
            ],
            derived_fields: vec![],
            invariants: vec![],
            fsm_decls: vec![],
        };
        let ir = IRProgram {
            interfaces: vec![],
            types: vec![],
            constants: vec![],
            functions: vec![],
            entities: vec![entity],
            systems: vec![],
            verifies: vec![],
            theorems: vec![],
            axioms: vec![],
            lemmas: vec![],
            scenes: vec![],
        };
        let model = extract(&ir);
        let sg = model
            .state_graphs
            .get(&("Order".to_owned(), "status".to_owned()))
            .expect("state graph for Order.status");
        assert_eq!(sg.states.len(), 3);
        assert_eq!(sg.owner, "Order");
        assert_eq!(sg.owner_kind, OwnerKind::Entity);
        assert_eq!(sg.initial, Some("Pending".to_owned()));
        assert_eq!(sg.transitions.len(), 2);
        assert_eq!(sg.transitions[0].action, "submit");
        assert_eq!(sg.transitions[0].from, Some("Pending".to_owned()));
        assert_eq!(sg.transitions[0].to, "Confirmed");
        assert_eq!(sg.transitions[1].action, "ship");
        assert_eq!(sg.transitions[1].to, "Shipped");
    }

    #[test]
    fn extract_multi_field_entity() {
        let entity = IREntity {
            name: "Ticket".to_owned(),
            fields: vec![
                make_enum_field("status", &["Open", "Closed"], Some("Open")),
                make_enum_field("priority", &["Low", "High"], Some("Low")),
                IRField {
                    is_identity: false,
                    name: "title".to_owned(),
                    ty: IRType::String,
                    default: None,
                    initial_constraint: None,
                },
            ],
            transitions: vec![make_transition("close", "status", Some("Open"), "Closed")],
            derived_fields: vec![],
            invariants: vec![],
            fsm_decls: vec![],
        };
        let ir = IRProgram {
            interfaces: vec![],
            types: vec![],
            constants: vec![],
            functions: vec![],
            entities: vec![entity],
            systems: vec![],
            verifies: vec![],
            theorems: vec![],
            axioms: vec![],
            lemmas: vec![],
            scenes: vec![],
        };
        let model = extract(&ir);
        // Should have graphs for status and priority, but not title (String, not Enum)
        assert!(model
            .state_graphs
            .contains_key(&("Ticket".to_owned(), "status".to_owned())));
        assert!(model
            .state_graphs
            .contains_key(&("Ticket".to_owned(), "priority".to_owned())));
        assert!(!model
            .state_graphs
            .contains_key(&("Ticket".to_owned(), "title".to_owned())));
        let title_meta = model
            .field_graph_meta
            .get(&("Ticket".to_owned(), "title".to_owned()))
            .expect("title field metadata");
        assert!(!title_meta.graphable);
        assert_eq!(title_meta.type_name, "string");
        let status_meta = model
            .field_graph_meta
            .get(&("Ticket".to_owned(), "status".to_owned()))
            .expect("status field metadata");
        assert_eq!(status_meta.owner, "Ticket");
        assert_eq!(status_meta.field, "status");
        assert_eq!(status_meta.owner_kind, OwnerKind::Entity);
        assert!(status_meta.graphable);
        assert_eq!(status_meta.type_name, "statusStatus");
    }

    #[test]
    fn extract_system_info() {
        let system = IRSystem {
            name: "Commerce".to_owned(),
            fields: vec![],
            store_params: vec![],
            entities: vec!["Order".to_owned()],
            commands: vec![],
            actions: vec![IRSystemAction {
                body_kind: abide_ir::ir::types::OperationBodyKind::Atomic,
                preconditions: Vec::new(),
                param_domains: Vec::new(),
                postcondition: None,
                name: "submit_order".to_owned(),
                params: vec![],
                guard: IRExpr::Lit {
                    ty: IRType::Bool,
                    value: LitVal::Bool { value: true },
                    span: None,
                },
                body: vec![IRAction::Choose {
                    var: "o".to_owned(),
                    entity: "Order".to_owned(),
                    filter: Box::new(IRExpr::Lit {
                        ty: IRType::Bool,
                        value: LitVal::Bool { value: true },
                        span: None,
                    }),
                    ops: vec![IRAction::Apply {
                        target: "o".to_owned(),
                        transition: "submit".to_owned(),
                        refs: vec![],
                        args: vec![],
                    }],
                }],
                return_expr: None,
            }],
            fsm_decls: vec![],
            derived_fields: vec![],
            invariants: vec![],
            queries: vec![],
            preds: vec![],
            let_bindings: vec![],
            procs: vec![],
        };
        let info = super::extract_system_info(&system);
        assert_eq!(info.name, "Commerce");
        assert_eq!(info.entities, vec!["Order"]);
        assert_eq!(info.events.len(), 1);
        assert_eq!(info.events[0].name, "submit_order");
        assert_eq!(info.events[0].applies.len(), 1);
        assert_eq!(info.events[0].applies[0].action, "submit");
    }

    #[test]
    fn extract_interface_metadata_and_implementors() {
        let ir = IRProgram {
            interfaces: vec![crate::ir::types::IRInterface {
                name: "PaymentProcessor".to_owned(),
                commands: vec![crate::ir::types::IRInterfaceCommand {
                    body_kind: abide_ir::ir::types::OperationBodyKind::Atomic,
                    guards: Vec::new(),
                    preconditions: Vec::new(),
                    name: "authorize".to_owned(),
                    params: vec![],
                    return_type: Some(IRType::String),
                }],
                queries: vec![crate::ir::types::IRInterfaceQuery {
                    name: "status".to_owned(),
                    params: vec![],
                    return_type: IRType::String,
                }],
                implementors: vec![
                    crate::ir::types::IRInterfaceImplementor {
                        name: "LocalGateway".to_owned(),
                        kind: IRInterfaceImplementorKind::System,
                    },
                    crate::ir::types::IRInterfaceImplementor {
                        name: "StripeGateway".to_owned(),
                        kind: IRInterfaceImplementorKind::Extern,
                    },
                ],
            }],
            types: vec![],
            constants: vec![],
            functions: vec![],
            entities: vec![],
            systems: vec![],
            verifies: vec![],
            theorems: vec![],
            axioms: vec![],
            lemmas: vec![],
            scenes: vec![],
        };

        let model = extract(&ir);
        let interface = model
            .interfaces
            .get("PaymentProcessor")
            .expect("interface metadata");

        assert_eq!(interface.commands, vec!["authorize"]);
        assert_eq!(interface.queries, vec!["status"]);
        assert_eq!(
            interface.implementors,
            vec![
                InterfaceImplementorInfo {
                    name: "LocalGateway".to_owned(),
                    kind: InterfaceImplementorKind::System,
                },
                InterfaceImplementorInfo {
                    name: "StripeGateway".to_owned(),
                    kind: InterfaceImplementorKind::Extern,
                },
            ]
        );
    }

    #[test]
    fn extract_bool_graphs_for_entity_and_system_fields() {
        let entity = IREntity {
            name: "Ticket".to_owned(),
            fields: vec![make_bool_field("ready", false)],
            transitions: vec![IRTransition {
                process_body: None,
                body_kind: abide_ir::ir::types::OperationBodyKind::Atomic,
                preconditions: Vec::new(),
                param_domains: Vec::new(),
                name: "activate".to_owned(),
                refs: vec![],
                params: vec![],
                guard: IRExpr::BinOp {
                    op: "OpEq".to_owned(),
                    left: Box::new(IRExpr::Var {
                        name: "ready".to_owned(),
                        ty: IRType::Bool,
                        span: None,
                    }),
                    right: Box::new(IRExpr::Lit {
                        ty: IRType::Bool,
                        value: LitVal::Bool { value: false },
                        span: None,
                    }),
                    ty: IRType::Bool,
                    span: None,
                },
                updates: vec![IRUpdate {
                    field: "ready".to_owned(),
                    value: IRExpr::Lit {
                        ty: IRType::Bool,
                        value: LitVal::Bool { value: true },
                        span: None,
                    },
                }],
                postcondition: None,
            }],
            derived_fields: vec![],
            invariants: vec![],
            fsm_decls: vec![],
        };
        let system = IRSystem {
            name: "Workflow".to_owned(),
            fields: vec![make_bool_field("running", false)],
            store_params: vec![],
            entities: vec![],
            commands: vec![IRCommand {
                body_kind: abide_ir::ir::types::OperationBodyKind::Atomic,
                guards: Vec::new(),
                preconditions: Vec::new(),
                name: "start".to_owned(),
                params: vec![],
                return_type: None,
            }],
            actions: vec![IRSystemAction {
                body_kind: abide_ir::ir::types::OperationBodyKind::Atomic,
                preconditions: Vec::new(),
                param_domains: Vec::new(),
                postcondition: None,
                name: "start".to_owned(),
                params: vec![],
                guard: IRExpr::BinOp {
                    op: "OpEq".to_owned(),
                    left: Box::new(IRExpr::Var {
                        name: "running".to_owned(),
                        ty: IRType::Bool,
                        span: None,
                    }),
                    right: Box::new(IRExpr::Lit {
                        ty: IRType::Bool,
                        value: LitVal::Bool { value: false },
                        span: None,
                    }),
                    ty: IRType::Bool,
                    span: None,
                },
                body: vec![IRAction::ExprStmt {
                    expr: IRExpr::BinOp {
                        op: "OpEq".to_owned(),
                        left: Box::new(IRExpr::Prime {
                            expr: Box::new(IRExpr::Var {
                                name: "running".to_owned(),
                                ty: IRType::Bool,
                                span: None,
                            }),
                            span: None,
                        }),
                        right: Box::new(IRExpr::Lit {
                            ty: IRType::Bool,
                            value: LitVal::Bool { value: true },
                            span: None,
                        }),
                        ty: IRType::Bool,
                        span: None,
                    },
                }],
                return_expr: None,
            }],
            fsm_decls: vec![],
            derived_fields: vec![],
            invariants: vec![],
            queries: vec![],
            preds: vec![],
            let_bindings: vec![],
            procs: vec![],
        };
        let ir = IRProgram {
            interfaces: vec![],
            types: vec![],
            constants: vec![],
            functions: vec![],
            entities: vec![entity],
            systems: vec![system],
            verifies: vec![],
            theorems: vec![],
            axioms: vec![],
            lemmas: vec![],
            scenes: vec![],
        };

        let model = extract(&ir);
        let entity_graph = model
            .state_graphs
            .get(&("Ticket".to_owned(), "ready".to_owned()))
            .expect("entity bool graph");
        assert_eq!(
            entity_graph.states,
            vec!["false".to_owned(), "true".to_owned()]
        );
        assert_eq!(entity_graph.initial, Some("false".to_owned()));
        assert_eq!(entity_graph.transitions[0].to, "true");
        let entity_meta = model
            .field_graph_meta
            .get(&("Ticket".to_owned(), "ready".to_owned()))
            .expect("entity bool metadata");
        assert_eq!(entity_meta.owner_kind, OwnerKind::Entity);
        assert!(entity_meta.graphable);
        assert_eq!(entity_meta.type_name, "bool");

        let system_graph = model
            .state_graphs
            .get(&("Workflow".to_owned(), "running".to_owned()))
            .expect("system bool graph");
        assert_eq!(system_graph.owner_kind, OwnerKind::System);
        assert_eq!(system_graph.initial, Some("false".to_owned()));
        assert_eq!(system_graph.transitions[0].action, "start");
        assert_eq!(system_graph.transitions[0].from, Some("false".to_owned()));
        assert_eq!(system_graph.transitions[0].to, "true");
        let system_meta = model
            .field_graph_meta
            .get(&("Workflow".to_owned(), "running".to_owned()))
            .expect("system bool metadata");
        assert_eq!(system_meta.owner, "Workflow");
        assert_eq!(system_meta.field, "running");
        assert_eq!(system_meta.owner_kind, OwnerKind::System);
        assert!(system_meta.graphable);
        assert_eq!(system_meta.type_name, "bool");
    }

    #[test]
    fn field_write_requires_equality_to_the_target_field() {
        let assignment = IRExpr::BinOp {
            op: "OpEq".to_owned(),
            left: Box::new(IRExpr::Prime {
                expr: Box::new(IRExpr::Var {
                    name: "running".to_owned(),
                    ty: IRType::Bool,
                    span: None,
                }),
                span: None,
            }),
            right: Box::new(IRExpr::Lit {
                ty: IRType::Bool,
                value: LitVal::Bool { value: true },
                span: None,
            }),
            ty: IRType::Bool,
            span: None,
        };
        let running = make_bool_field("running", false);
        let paused = make_bool_field("paused", false);
        assert!(matches!(
            field_write(&assignment, &running),
            Write::States(states) if states == ["true"]
        ));
        assert!(matches!(field_write(&assignment, &paused), Write::Absent));

        let wrong_op = match assignment.clone() {
            IRExpr::BinOp {
                left,
                right,
                ty,
                span,
                ..
            } => IRExpr::BinOp {
                op: "OpNe".to_owned(),
                left,
                right,
                ty,
                span,
            },
            _ => unreachable!("assignment fixture is a binary expression"),
        };
        // Not an assignment QA can read, but it constrains the next value of
        // `running`: visible as an unanalyzed write, never dropped.
        assert!(matches!(
            field_write(&wrong_op, &running),
            Write::Unanalyzed
        ));
        assert!(matches!(field_write(&wrong_op, &paused), Write::Absent));
    }

    #[test]
    fn extract_guard_state_requires_equality_and_recurses_through_conjunctions() {
        let ready_var = IRExpr::Var {
            name: "ready".to_owned(),
            ty: IRType::Bool,
            span: None,
        };
        let true_lit = IRExpr::Lit {
            ty: IRType::Bool,
            value: LitVal::Bool { value: true },
            span: None,
        };
        let false_lit = IRExpr::Lit {
            ty: IRType::Bool,
            value: LitVal::Bool { value: false },
            span: None,
        };
        let eq_ready_true = IRExpr::BinOp {
            op: "OpEq".to_owned(),
            left: Box::new(ready_var.clone()),
            right: Box::new(true_lit.clone()),
            ty: IRType::Bool,
            span: None,
        };
        let reversed_eq = IRExpr::BinOp {
            op: "OpEq".to_owned(),
            left: Box::new(false_lit.clone()),
            right: Box::new(ready_var.clone()),
            ty: IRType::Bool,
            span: None,
        };
        let conjunct = IRExpr::BinOp {
            op: "OpAnd".to_owned(),
            left: Box::new(IRExpr::Lit {
                ty: IRType::Bool,
                value: LitVal::Bool { value: true },
                span: None,
            }),
            right: Box::new(eq_ready_true.clone()),
            ty: IRType::Bool,
            span: None,
        };
        let disjunct = IRExpr::BinOp {
            op: "OpOr".to_owned(),
            left: Box::new(IRExpr::Lit {
                ty: IRType::Bool,
                value: LitVal::Bool { value: true },
                span: None,
            }),
            right: Box::new(eq_ready_true.clone()),
            ty: IRType::Bool,
            span: None,
        };
        let not_equal = IRExpr::BinOp {
            op: "OpNe".to_owned(),
            left: Box::new(ready_var),
            right: Box::new(true_lit),
            ty: IRType::Bool,
            span: None,
        };

        assert_eq!(
            extract_guard_state(&eq_ready_true, "ready", &IRType::Bool),
            Some("true".to_owned())
        );
        assert_eq!(
            extract_guard_state(&reversed_eq, "ready", &IRType::Bool),
            Some("false".to_owned())
        );
        assert_eq!(
            extract_guard_state(&conjunct, "ready", &IRType::Bool),
            Some("true".to_owned())
        );
        assert_eq!(extract_guard_state(&disjunct, "ready", &IRType::Bool), None);
        assert_eq!(
            extract_guard_state(&not_equal, "ready", &IRType::Bool),
            None
        );
    }

    #[test]
    fn finite_field_states_rejects_recursive_enum_payloads() {
        let recursive = IRType::Enum {
            name: "Node".to_owned(),
            variants: vec![IRVariant {
                name: "Wrap".to_owned(),
                fields: vec![IRVariantField {
                    name: "next".to_owned(),
                    ty: IRType::Enum {
                        name: "Node".to_owned(),
                        variants: vec![IRVariant::simple("Leaf")],
                    },
                }],
            }],
        };

        assert_eq!(finite_field_states(&recursive), None);
    }

    #[test]
    fn display_ir_expr_renders_literals_and_variables() {
        assert_eq!(
            display_ir_expr(&IRExpr::Lit {
                ty: IRType::Int,
                value: LitVal::Int { value: 7 },
                span: None,
            }),
            "7"
        );
        assert_eq!(
            display_ir_expr(&IRExpr::Lit {
                ty: IRType::Bool,
                value: LitVal::Bool { value: true },
                span: None,
            }),
            "true"
        );
        assert_eq!(
            display_ir_expr(&IRExpr::Lit {
                ty: IRType::String,
                value: LitVal::Str {
                    value: "ticket".to_owned(),
                },
                span: None,
            }),
            "\"ticket\""
        );
        assert_eq!(
            display_ir_expr(&IRExpr::Var {
                name: "status".to_owned(),
                ty: IRType::Bool,
                span: None,
            }),
            "status"
        );
    }

    #[test]
    fn display_ir_expr_renders_structural_and_temporal_forms() {
        let var = |name: &str| IRExpr::Var {
            name: name.to_owned(),
            ty: IRType::Bool,
            span: None,
        };
        let bool_lit = |value| IRExpr::Lit {
            ty: IRType::Bool,
            value: LitVal::Bool { value },
            span: None,
        };

        assert_eq!(
            display_ir_expr(&IRExpr::Ctor {
                enum_name: "Status".to_owned(),
                ctor: "Ready".to_owned(),
                args: vec![("armed".to_owned(), bool_lit(true))],
                span: None,
            }),
            "@Ready { armed: true }"
        );
        assert_eq!(
            display_ir_expr(&IRExpr::Field {
                expr: Box::new(var("order")),
                field: "status".to_owned(),
                ty: IRType::Bool,
                span: None,
            }),
            "order.status"
        );
        assert_eq!(
            display_ir_expr(&IRExpr::Prime {
                expr: Box::new(var("status")),
                span: None,
            }),
            "status'"
        );
        assert_eq!(
            display_ir_expr(&IRExpr::BinOp {
                op: "OpEq".to_owned(),
                left: Box::new(var("ready")),
                right: Box::new(bool_lit(true)),
                ty: IRType::Bool,
                span: None,
            }),
            "ready == true"
        );
        assert_eq!(
            display_ir_expr(&IRExpr::UnOp {
                op: "OpNot".to_owned(),
                operand: Box::new(var("ready")),
                ty: IRType::Bool,
                span: None,
            }),
            "not ready"
        );
        assert_eq!(
            display_ir_expr(&IRExpr::Always {
                body: Box::new(var("safe")),
                span: None,
            }),
            "always safe"
        );
        assert_eq!(
            display_ir_expr(&IRExpr::Eventually {
                body: Box::new(var("done")),
                span: None,
            }),
            "eventually done"
        );
        assert_eq!(
            display_ir_expr(&IRExpr::Until {
                left: Box::new(var("pending")),
                right: Box::new(var("done")),
                span: None,
            }),
            "pending until done"
        );
        assert_eq!(
            display_ir_expr(&IRExpr::Historically {
                body: Box::new(var("safe")),
                span: None,
            }),
            "historically safe"
        );
        assert_eq!(
            display_ir_expr(&IRExpr::Once {
                body: Box::new(var("ready")),
                span: None,
            }),
            "once ready"
        );
        assert_eq!(
            display_ir_expr(&IRExpr::Previously {
                body: Box::new(var("ready")),
                span: None,
            }),
            "previously ready"
        );
        assert_eq!(
            display_ir_expr(&IRExpr::Since {
                left: Box::new(var("open")),
                right: Box::new(var("created")),
                span: None,
            }),
            "open since created"
        );
        assert_eq!(
            display_ir_expr(&IRExpr::Match {
                scrutinee: Box::new(var("status")),
                arms: vec![IRMatchArm {
                    pattern: IRPattern::PVar {
                        name: "s".to_owned(),
                    },
                    guard: Some(bool_lit(true)),
                    body: var("s"),
                }],
                span: None,
            }),
            "match status { s if true => s }"
        );
        assert_eq!(
            display_ir_expr(&IRExpr::Forall {
                var: "x".to_owned(),
                domain: IRType::Bool,
                body: Box::new(var("x")),
                span: None,
            }),
            "all x: bool | x"
        );
        assert_eq!(
            display_ir_expr(&IRExpr::Exists {
                var: "x".to_owned(),
                domain: IRType::Bool,
                body: Box::new(var("x")),
                span: None,
            }),
            "exists x: bool | x"
        );
        assert_eq!(
            display_ir_expr(&IRExpr::One {
                var: "x".to_owned(),
                domain: IRType::Bool,
                body: Box::new(var("x")),
                span: None,
            }),
            "one x: bool | x"
        );
    }

    #[test]
    fn display_ir_expr_renders_call_collection_control_and_stub_forms() {
        let var = |name: &str| IRExpr::Var {
            name: name.to_owned(),
            ty: IRType::Bool,
            span: None,
        };
        let bool_lit = |value| IRExpr::Lit {
            ty: IRType::Bool,
            value: LitVal::Bool { value },
            span: None,
        };

        assert_eq!(
            display_ir_expr(&IRExpr::Lone {
                var: "x".to_owned(),
                domain: IRType::Bool,
                body: Box::new(var("x")),
                span: None,
            }),
            "lone x: bool | x"
        );
        assert_eq!(
            display_ir_expr(&IRExpr::App {
                func: Box::new(var("valid")),
                arg: Some(Box::new(var("x"))),
                ty: IRType::Bool,
                span: None,
            }),
            "valid(x)"
        );
        assert_eq!(
            display_ir_expr(&IRExpr::Lam {
                param: "x".to_owned(),
                param_type: IRType::Bool,
                body: Box::new(var("x")),
                span: None,
            }),
            "fn(x) => x"
        );
        assert_eq!(
            display_ir_expr(&IRExpr::Let {
                bindings: vec![LetBinding {
                    name: "x".to_owned(),
                    ty: IRType::Bool,
                    expr: bool_lit(true),
                }],
                body: Box::new(var("x")),
                span: None,
            }),
            "let x = true in x"
        );
        assert_eq!(
            display_ir_expr(&IRExpr::IfElse {
                cond: Box::new(var("ready")),
                then_body: Box::new(var("go")),
                else_body: Some(Box::new(var("stop"))),
                span: None,
            }),
            "if ready then go else stop"
        );
        assert_eq!(
            display_ir_expr(&IRExpr::Card {
                expr: Box::new(var("items")),
                span: None,
            }),
            "#items"
        );
        assert_eq!(
            display_ir_expr(&IRExpr::SetLit {
                elements: vec![bool_lit(true), bool_lit(false)],
                ty: IRType::Set {
                    element: Box::new(IRType::Bool),
                },
                span: None,
            }),
            "Set(true, false)"
        );
        assert_eq!(
            display_ir_expr(&IRExpr::SeqLit {
                elements: vec![bool_lit(true)],
                ty: IRType::Seq {
                    element: Box::new(IRType::Bool),
                },
                span: None,
            }),
            "Seq(true)"
        );
        assert_eq!(
            display_ir_expr(&IRExpr::MapLit {
                entries: vec![(var("k"), bool_lit(true))],
                ty: IRType::Map {
                    key: Box::new(IRType::Bool),
                    value: Box::new(IRType::Bool),
                },
                span: None,
            }),
            "Map((k, true))"
        );
        assert_eq!(
            display_ir_expr(&IRExpr::Index {
                map: Box::new(var("m")),
                key: Box::new(var("k")),
                ty: IRType::Bool,
                span: None,
            }),
            "m[k]"
        );
        assert_eq!(
            display_ir_expr(&IRExpr::MapUpdate {
                map: Box::new(var("m")),
                key: Box::new(var("k")),
                value: Box::new(bool_lit(true)),
                ty: IRType::Map {
                    key: Box::new(IRType::Bool),
                    value: Box::new(IRType::Bool),
                },
                span: None,
            }),
            "m[k := true]"
        );
        assert_eq!(
            display_ir_expr(&IRExpr::Assert {
                local_domain: None,
                expr: Box::new(var("ok")),
                span: None,
            }),
            "assert ok"
        );
        assert_eq!(
            display_ir_expr(&IRExpr::Assume {
                expr: Box::new(var("ok")),
                span: None,
            }),
            "assume ok"
        );
        assert_eq!(display_ir_expr(&IRExpr::Sorry { span: None }), "sorry");
        assert_eq!(display_ir_expr(&IRExpr::Todo { span: None }), "todo");
        assert_eq!(
            display_ir_expr(&IRExpr::Block {
                exprs: vec![var("a"), var("b")],
                span: None,
            }),
            "{ a; b }"
        );
        assert_eq!(
            display_ir_expr(&IRExpr::Saw {
                instance: None,
                system_name: "Commerce".to_owned(),
                event_name: "ship".to_owned(),
                args: vec![Some(Box::new(var("order"))), None],
                span: None,
            }),
            "saw Commerce::ship(order, _)"
        );
    }

    fn model_of(source: &str) -> FlowModel {
        let program = crate::parse::parse_string(source).expect("parse");
        let env = crate::elab::collect::collect(&program);
        let (result, errors) = crate::elab::elaborate_env_for_verification(env);
        assert!(
            errors
                .iter()
                .all(|e| matches!(e.severity, crate::elab::error::Severity::Warning)),
            "{errors:?}"
        );
        let (ir, _) = crate::ir::lower::lower_for_verification(&result);
        extract(&ir)
    }

    #[test]
    fn qa_contracts_render_chained_updates_without_confusing_record_construction() {
        let model = model_of(
            r"
            struct Index { entries: Map<int, int>, revision: int }
            entity Repo {
                data: Index;
                action store(k: int, v: int) = {
                    data' = data[entries := data.entries[k := v]][revision := data.revision + 1];
                }
                action reset() = { data' = Index { entries: data.entries, revision: 0 }; }
            }
        ",
        );
        let update = |name: &str| &model.action_contracts[&("Repo".into(), name.into())].updates;
        assert_eq!(
            update("store"),
            &["data' = data[entries := data.entries[k := v]][revision := data.revision + 1]"]
        );
        assert_eq!(
            update("reset"),
            &["data' = Index { entries: data.entries, revision: 0 }"]
        );
    }

    fn edges(model: &FlowModel, owner: &str) -> Vec<(String, Option<String>, String)> {
        model.state_graphs[&(owner.to_owned(), "status".to_owned())]
            .transitions
            .iter()
            .map(|e| (e.action.clone(), e.from.clone(), e.to.clone()))
            .collect()
    }

    #[test]
    fn interleavable_operations_contribute_one_edge_per_boundary() {
        let model = model_of(
            "enum Status = Queued | Started | Done;
system Job {
    status: Status = @Queued;
    command run() when status == @Queued { status' = @Started; status' = @Done; }
    command skip() when status == @Queued = { status' = @Done; }
}
entity Cell {
    status: Status = @Queued;
    action advance() when status == @Queued { status' = @Started; status' = @Done; }
}",
        );
        let some = |s: &str| Some(s.to_owned());
        for (owner, name) in [("Job", "run"), ("Cell", "advance")] {
            let found = edges(&model, owner);
            assert!(
                found.contains(&(
                    format!("{name} (interleavable, boundary 1/2)"),
                    some("Queued"),
                    "Started".into()
                )),
                "{found:?}"
            );
            assert!(
                found.contains(&(
                    format!("{name} (interleavable, boundary 2/2)"),
                    some("Started"),
                    "Done".into()
                )),
                "{found:?}"
            );
            assert!(!found.iter().any(|(a, _, _)| a == name), "{found:?}");
        }
        // The atomic command stays one edge.
        assert!(edges(&model, "Job").contains(&("skip".into(), some("Queued"), "Done".into())));
    }

    #[test]
    fn a_conditional_write_contributes_each_alternative() {
        for body in ["{", "= {"] {
            let model = model_of(&format!(
                "enum Status = Queued | Started | Done;
system Job {{
    status: Status = @Queued;
    flag: bool = true;
    command run() when status == @Queued {body} status' = if flag {{ @Started }} else {{ @Done }}; }}
}}
entity Cell {{
    status: Status = @Queued;
    flag: bool = true;
    action advance() when status == @Queued {body} status' = if flag {{ @Started }} else {{ @Done }}; }}
}}"
            ));
            for owner in ["Job", "Cell"] {
                let found = edges(&model, owner);
                let targets: Vec<_> = found
                    .iter()
                    .filter(|(_, from, _)| from.as_deref() == Some("Queued"))
                    .map(|(_, _, to)| to.as_str())
                    .collect();
                assert!(
                    targets.contains(&"Started") && targets.contains(&"Done"),
                    "{body} {owner}: {found:?}"
                );
                // Alternatives, not an unanalyzed write.
                assert!(
                    found.iter().all(|(a, _, _)| !a.contains("unanalyzed")),
                    "{body} {owner}: {found:?}"
                );
            }
        }
    }

    #[test]
    fn an_unanalyzed_atomic_system_write_reaches_every_state() {
        let model = model_of(
            "enum Status = Queued | Started | Done;
system Job {
    status: Status = @Queued;
    other: Status = @Done;
    command run() when status == @Queued = { status' = other; }
}",
        );
        let found = edges(&model, "Job");
        for state in ["Queued", "Started", "Done"] {
            assert!(
                found
                    .iter()
                    .any(|(a, _, to)| a.contains("unanalyzed") && to == state),
                "{found:?}"
            );
        }
    }

    #[test]
    fn an_unanalyzed_process_write_reaches_every_state() {
        let model = model_of(
            "enum Status = Queued | Started | Done;
entity Cell {
    status: Status = @Queued;
    other: Status = @Done;
    action advance() when status == @Queued { status' = other; }
}",
        );
        let found = edges(&model, "Cell");
        for state in ["Queued", "Started", "Done"] {
            assert!(
                found.contains(&(
                    "advance (interleavable, boundary 1/1) [unanalyzed write]".into(),
                    None,
                    state.into()
                )),
                "{found:?}"
            );
        }
    }

    #[test]
    fn display_ir_type_renders_common_type_forms() {
        assert_eq!(display_ir_type(&IRType::Int), "int");
        assert_eq!(display_ir_type(&IRType::Real), "real");
        assert_eq!(display_ir_type(&IRType::Float), "float");
        assert_eq!(display_ir_type(&IRType::Identity), "identity");
        assert_eq!(
            display_ir_type(&IRType::Entity {
                name: "Order".to_owned()
            }),
            "Order"
        );
        assert_eq!(
            display_ir_type(&IRType::Set {
                element: Box::new(IRType::Int)
            }),
            "Set<int>"
        );
        assert_eq!(
            display_ir_type(&IRType::Seq {
                element: Box::new(IRType::Bool)
            }),
            "Seq<bool>"
        );
        assert_eq!(
            display_ir_type(&IRType::Map {
                key: Box::new(IRType::Identity),
                value: Box::new(IRType::Entity {
                    name: "Order".to_owned()
                }),
            }),
            "Map<identity, Order>"
        );
    }

    #[test]
    fn extract_payload_enum_graphs_for_entity_fields() {
        let mode_ty = IRType::Enum {
            name: "WorkflowMode".to_owned(),
            variants: vec![
                crate::ir::types::IRVariant::simple("Idle"),
                crate::ir::types::IRVariant {
                    name: "Ready".to_owned(),
                    fields: vec![crate::ir::types::IRVariantField {
                        name: "armed".to_owned(),
                        ty: IRType::Bool,
                    }],
                },
            ],
        };
        let entity = IREntity {
            name: "Workflow".to_owned(),
            fields: vec![make_payload_enum_field("mode", false)],
            transitions: vec![IRTransition {
                process_body: None,
                body_kind: abide_ir::ir::types::OperationBodyKind::Atomic,
                preconditions: Vec::new(),
                param_domains: Vec::new(),
                name: "arm".to_owned(),
                refs: vec![],
                params: vec![],
                guard: IRExpr::BinOp {
                    op: "OpEq".to_owned(),
                    left: Box::new(IRExpr::Var {
                        name: "mode".to_owned(),
                        ty: mode_ty.clone(),
                        span: None,
                    }),
                    right: Box::new(IRExpr::Ctor {
                        enum_name: "WorkflowMode".to_owned(),
                        ctor: "Ready".to_owned(),
                        args: vec![(
                            "armed".to_owned(),
                            IRExpr::Lit {
                                ty: IRType::Bool,
                                value: LitVal::Bool { value: false },
                                span: None,
                            },
                        )],
                        span: None,
                    }),
                    ty: IRType::Bool,
                    span: None,
                },
                updates: vec![IRUpdate {
                    field: "mode".to_owned(),
                    value: IRExpr::Ctor {
                        enum_name: "WorkflowMode".to_owned(),
                        ctor: "Ready".to_owned(),
                        args: vec![(
                            "armed".to_owned(),
                            IRExpr::Lit {
                                ty: IRType::Bool,
                                value: LitVal::Bool { value: true },
                                span: None,
                            },
                        )],
                        span: None,
                    },
                }],
                postcondition: None,
            }],
            derived_fields: vec![],
            invariants: vec![],
            fsm_decls: vec![],
        };
        let ir = IRProgram {
            interfaces: vec![],
            types: vec![],
            constants: vec![],
            functions: vec![],
            entities: vec![entity],
            systems: vec![],
            verifies: vec![],
            theorems: vec![],
            axioms: vec![],
            lemmas: vec![],
            scenes: vec![],
        };

        let model = extract(&ir);
        let graph = model
            .state_graphs
            .get(&("Workflow".to_owned(), "mode".to_owned()))
            .expect("state graph for Workflow.mode");
        assert_eq!(
            graph.states,
            vec![
                "Idle".to_owned(),
                "Ready{armed=false}".to_owned(),
                "Ready{armed=true}".to_owned(),
            ]
        );
        assert_eq!(graph.initial, Some("Ready{armed=false}".to_owned()));
        assert_eq!(graph.transitions.len(), 1);
        assert_eq!(
            graph.transitions[0].from,
            Some("Ready{armed=false}".to_owned())
        );
        assert_eq!(graph.transitions[0].to, "Ready{armed=true}");
    }

    #[test]
    fn extract_fsm_terminal_states_from_entity_and_system_field_variants() {
        let fsm = IRFsm {
            field: "status".to_owned(),
            enum_name: "Lifecycle".to_owned(),
            transitions: vec![IRFsmTransition {
                from: "Open".to_owned(),
                to: "Closed".to_owned(),
            }],
        };
        let entity = IREntity {
            name: "Ticket".to_owned(),
            fields: vec![make_enum_field(
                "status",
                &["Open", "Closed", "Archived"],
                Some("Open"),
            )],
            transitions: vec![],
            derived_fields: vec![],
            invariants: vec![],
            fsm_decls: vec![fsm.clone()],
        };
        let system = IRSystem {
            name: "Workflow".to_owned(),
            fields: vec![make_enum_field(
                "status",
                &["Open", "Closed", "Archived"],
                Some("Open"),
            )],
            store_params: vec![],
            entities: vec![],
            commands: vec![],
            actions: vec![],
            fsm_decls: vec![fsm],
            derived_fields: vec![],
            invariants: vec![],
            queries: vec![],
            preds: vec![],
            let_bindings: vec![],
            procs: vec![],
        };
        let ir = IRProgram {
            interfaces: vec![],
            types: vec![],
            constants: vec![],
            functions: vec![],
            entities: vec![entity],
            systems: vec![system],
            verifies: vec![],
            theorems: vec![],
            axioms: vec![],
            lemmas: vec![],
            scenes: vec![],
        };

        let model = extract(&ir);
        let entity_fsm = model
            .fsm_decls
            .get(&("Ticket".to_owned(), "status".to_owned()))
            .expect("entity fsm");
        assert_eq!(
            entity_fsm.terminal_states,
            vec!["Closed".to_owned(), "Archived".to_owned()]
        );
        let system_fsm = model
            .fsm_decls
            .get(&("Workflow".to_owned(), "status".to_owned()))
            .expect("system fsm");
        assert_eq!(
            system_fsm.terminal_states,
            vec!["Closed".to_owned(), "Archived".to_owned()]
        );
    }
}

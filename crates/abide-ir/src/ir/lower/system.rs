//! System lowering — systems, actions, queries, procs.

use std::collections::{HashMap, HashSet};

use super::super::types::{
    IRAction, IRActionMatchArm, IRActionMatchScrutinee, IRCommand, IRCreateField, IREntity, IRExpr,
    IRField, IRFunction, IRPattern, IRStoreParam, IRSystem, IRSystemAction, IRTransParam,
    IRTransRef, IRTransition, IRType, IRUpdate, LitVal,
};
use super::expr::{lower_pattern, lower_pattern_for_scrutinee};
use super::qualify::{qualify_action_query_vars, qualify_query_vars_scoped};
use super::{
    canonical, extract_param_refinements, lower_derived_field, lower_expr, lower_field,
    lower_guard_refs, lower_invariant, lower_pred, lower_ty, unwrap_alias, LowerCtx,
};
use crate::elab::types as E;

pub(super) fn lower_system(
    es: &E::ESystem,
    all_systems: &[E::ESystem],
    aliases: &HashMap<String, String>,
    ctx: &LowerCtx<'_>,
) -> IRSystem {
    // Start with entities from the system's own store params.
    let mut entities: Vec<String> = es
        .store_params
        .iter()
        .map(|store| canonical(aliases, &store.entity_type).to_owned())
        .collect();
    // For programs with let bindings, include composed systems' entities
    // so the verifier can see all pooled entity types.
    for lb in &es.let_bindings {
        let sys_name = canonical(aliases, &lb.system_type);
        if let Some(composed) = all_systems.iter().find(|s| s.name == sys_name) {
            for store in &composed.store_params {
                let canonical_ent = canonical(aliases, &store.entity_type).to_owned();
                if !entities.contains(&canonical_ent) {
                    entities.push(canonical_ent);
                }
            }
        }
    }
    for proc in &es.procs {
        let hidden = proc_instance_entity_name(&es.name, &proc.name);
        if !entities.contains(&hidden) {
            entities.push(hidden);
        }
    }
    let mut let_binding_system_types: HashMap<&str, String> = es
        .let_bindings
        .iter()
        .map(|lb| {
            (
                lb.name.as_str(),
                canonical(aliases, &lb.system_type).to_owned(),
            )
        })
        .collect();
    let_binding_system_types
        .entry("self")
        .or_insert_with(|| canonical(aliases, &es.name).to_owned());

    let mut ir_system = IRSystem {
        name: es.name.clone(),
        store_params: es
            .store_params
            .iter()
            .map(|store| IRStoreParam {
                name: store.name.clone(),
                entity_type: canonical(aliases, &store.entity_type).to_owned(),
                lo: store.lo,
                hi: store.hi,
            })
            .collect(),
        fields: es
            .fields
            .iter()
            .map(|field| lower_field(field, ctx))
            .collect(),
        entities,
        commands: es
            .commands
            .iter()
            .map(|c| crate::ir::types::IRCommand {
                guards: c.guards.iter().map(|e| lower_expr(e, ctx)).collect(),
                body_kind: c.body_kind,
                preconditions: c.preconditions.iter().map(|e| lower_expr(e, ctx)).collect(),
                name: c.name.clone(),
                params: c
                    .params
                    .iter()
                    .map(|(pn, pt)| {
                        let base_ty = match unwrap_alias(pt) {
                            E::Ty::Refinement(base, _) => base.as_ref(),
                            _ => pt,
                        };
                        IRTransParam {
                            name: pn.clone(),
                            ty: lower_ty(base_ty, ctx),
                        }
                    })
                    .collect(),
                return_type: c.return_type.as_ref().map(|t| lower_ty(t, ctx)),
            })
            .collect(),
        actions: {
            // Build bare→qualified name map for queries AND system-local preds.
            // All system-scoped names (queries + preds) need rewriting so
            // DefEnv resolves them under qualified names at verification time.
            let scoped_renames: HashMap<String, String> = es
                .queries
                .iter()
                .map(|q| (q.name.clone(), format!("{}::{}", es.name, q.name)))
                .chain(
                    es.preds
                        .iter()
                        .map(|p| (p.name.clone(), format!("{}::{}", es.name, p.name))),
                )
                .collect();
            es.actions
                .iter()
                .map(|action| {
                    let mut s = lower_system_action(action, aliases, ctx);
                    if !scoped_renames.is_empty() {
                        let param_bound: std::collections::HashSet<String> =
                            s.params.iter().map(|p| p.name.clone()).collect();
                        s.guard =
                            qualify_query_vars_scoped(&s.guard, &scoped_renames, &param_bound);
                        s.body = s
                            .body
                            .iter()
                            .map(|a| qualify_action_query_vars(a, &scoped_renames, &param_bound))
                            .collect();
                        if let Some(ref re) = s.return_expr {
                            s.return_expr =
                                Some(qualify_query_vars_scoped(re, &scoped_renames, &param_bound));
                        }
                    }
                    s
                })
                .collect()
        },
        fsm_decls: es.fsm_decls.iter().map(super::lower_fsm).collect(),
        derived_fields: {
            // Build the same scoped rename map for derived/invariant/pred/query bodies.
            let scoped_renames: HashMap<String, String> = es
                .queries
                .iter()
                .map(|q| (q.name.clone(), format!("{}::{}", es.name, q.name)))
                .chain(
                    es.preds
                        .iter()
                        .map(|p| (p.name.clone(), format!("{}::{}", es.name, p.name))),
                )
                .collect();
            let empty_bound = std::collections::HashSet::new();
            es.derived_fields
                .iter()
                .map(|d| {
                    let mut df = lower_derived_field(d, ctx);
                    if !scoped_renames.is_empty() {
                        df.body =
                            qualify_query_vars_scoped(&df.body, &scoped_renames, &empty_bound);
                    }
                    df
                })
                .collect()
        },
        invariants: {
            let scoped_renames: HashMap<String, String> = es
                .queries
                .iter()
                .map(|q| (q.name.clone(), format!("{}::{}", es.name, q.name)))
                .chain(
                    es.preds
                        .iter()
                        .map(|p| (p.name.clone(), format!("{}::{}", es.name, p.name))),
                )
                .collect();
            let empty_bound = std::collections::HashSet::new();
            es.invariants
                .iter()
                .map(|inv| lower_invariant(inv, ctx))
                .chain(
                    es.fields
                        .iter()
                        // abide-audit: allow-silent-fallback -- only fields with nested refinement predicates generate additional invariants
                        .filter_map(|field| super::nested_field_invariant(field, ctx)),
                )
                .map(|mut ii| {
                    if !scoped_renames.is_empty() {
                        ii.body =
                            qualify_query_vars_scoped(&ii.body, &scoped_renames, &empty_bound);
                    }
                    ii
                })
                .collect()
        },
        preds: {
            let scoped_renames: HashMap<String, String> = es
                .queries
                .iter()
                .map(|q| (q.name.clone(), format!("{}::{}", es.name, q.name)))
                .chain(
                    es.preds
                        .iter()
                        .map(|p| (p.name.clone(), format!("{}::{}", es.name, p.name))),
                )
                .collect();
            es.preds
                .iter()
                .map(|p| {
                    let mut ip = lower_pred(p, ctx);
                    if !scoped_renames.is_empty() {
                        let param_bound: std::collections::HashSet<String> =
                            p.params.iter().map(|(n, _)| n.clone()).collect();
                        ip.body =
                            qualify_query_vars_scoped(&ip.body, &scoped_renames, &param_bound);
                    }
                    ip
                })
                .collect()
        },
        queries: {
            let scoped_renames: HashMap<String, String> = es
                .queries
                .iter()
                .map(|q| (q.name.clone(), format!("{}::{}", es.name, q.name)))
                .chain(
                    es.preds
                        .iter()
                        .map(|p| (p.name.clone(), format!("{}::{}", es.name, p.name))),
                )
                .collect();
            es.queries
                .iter()
                .map(|q| {
                    let mut iq = lower_query(q, ctx);
                    if !scoped_renames.is_empty() {
                        let param_bound: std::collections::HashSet<String> =
                            iq.params.iter().map(|p| p.name.clone()).collect();
                        iq.body =
                            qualify_query_vars_scoped(&iq.body, &scoped_renames, &param_bound);
                    }
                    iq
                })
                .collect()
        },
        let_bindings: es
            .let_bindings
            .iter()
            .map(|lb| crate::ir::types::IRLetBinding {
                name: lb.name.clone(),
                system_type: canonical(aliases, &lb.system_type).to_owned(),
                store_bindings: lb.store_bindings.clone(),
            })
            .collect(),
        procs: es.procs.iter().map(|p| lower_proc(p, ctx)).collect(),
    };

    if !es.procs.is_empty() {
        for proc in &es.procs {
            synthesize_proc_workflow(
                &mut ir_system,
                &es.name,
                proc,
                &let_binding_system_types,
                all_systems,
                aliases,
                ctx,
            );
        }
    }

    super::derived::expand_reads(&mut ir_system, ctx);
    // Query expansion occurs under the caller's parameters. Resolve free
    // stored fields now so those parameters cannot capture the reads.
    let fields: HashMap<_, _> = ir_system
        .fields
        .iter()
        .map(|f| {
            (
                f.name.clone(),
                abide_core::operation::qualified_system_field_name(&es.name, &f.name),
            )
        })
        .collect();
    if !fields.is_empty() {
        for query in &mut ir_system.queries {
            let bound = query.params.iter().map(|p| p.name.clone()).collect();
            for value in query
                .requires
                .iter_mut()
                .chain(std::iter::once(&mut query.body))
            {
                *value = qualify_query_vars_scoped(value, &fields, &bound);
            }
        }
        for pred in &mut ir_system.preds {
            pred.body = qualify_query_vars_scoped(&pred.body, &fields, &HashSet::new());
        }
    }
    ir_system
}

pub(super) fn lower_extern(ext: &E::EExtern, ctx: &LowerCtx<'_>) -> IRSystem {
    let commands: Vec<crate::ir::types::IRCommand> = ext
        .commands
        .iter()
        .map(|c| crate::ir::types::IRCommand {
            guards: c.guards.iter().map(|e| lower_expr(e, ctx)).collect(),
            body_kind: c.body_kind,
            preconditions: c.preconditions.iter().map(|e| lower_expr(e, ctx)).collect(),
            name: c.name.clone(),
            params: c
                .params
                .iter()
                .map(|(pn, pt)| IRTransParam {
                    name: pn.clone(),
                    ty: lower_ty(pt, ctx),
                })
                .collect(),
            return_type: c.return_type.as_ref().map(|t| lower_ty(t, ctx)),
        })
        .collect();

    let mut actions = Vec::new();
    for may in &ext.mays {
        let command = ext.commands.iter().find(|c| c.name == may.command);
        let params: Vec<IRTransParam> = command
            .map(|c| {
                c.params
                    .iter()
                    .map(|(pn, pt)| IRTransParam {
                        name: pn.clone(),
                        ty: lower_ty(pt, ctx),
                    })
                    .collect()
            })
            // abide-audit: allow-silent-fallback -- unresolved extern may command is validated upstream; keep lowering total
            .unwrap_or_default();

        for ret in &may.returns {
            actions.push(IRSystemAction {
                body_kind: abide_core::operation::OperationBodyKind::Atomic,
                preconditions: Vec::new(),
                param_domains: Vec::new(),
                postcondition: None,
                name: may.command.clone(),
                params: params.clone(),
                guard: crate::ir::types::IRExpr::Lit {
                    ty: crate::ir::types::IRType::Bool,
                    value: crate::ir::types::LitVal::Bool { value: true },
                    span: may.span,
                },
                body: Vec::new(),
                return_expr: Some(lower_expr(ret, ctx)),
            });
        }
        if may.returns.is_empty() {
            actions.push(IRSystemAction {
                body_kind: abide_core::operation::OperationBodyKind::Atomic,
                preconditions: Vec::new(),
                param_domains: Vec::new(),
                postcondition: None,
                name: may.command.clone(),
                params,
                guard: crate::ir::types::IRExpr::Lit {
                    ty: crate::ir::types::IRType::Bool,
                    value: crate::ir::types::LitVal::Bool { value: true },
                    span: may.span,
                },
                body: Vec::new(),
                return_expr: None,
            });
        }
    }

    let mut preds = vec![hidden_extern_pred("__abide_extern__marker")];
    for (idx, assume) in ext.assumes.iter().enumerate() {
        match assume {
            E::EExternAssume::Fair(path, _) if path.len() == 1 => {
                preds.push(hidden_extern_pred(&format!(
                    "__abide_extern_assume_wf__{}",
                    path[0]
                )));
            }
            E::EExternAssume::StrongFair(path, _) if path.len() == 1 => {
                preds.push(hidden_extern_pred(&format!(
                    "__abide_extern_assume_sf__{}",
                    path[0]
                )));
            }
            E::EExternAssume::Expr(expr, _) => {
                preds.push(hidden_extern_pred_with_body(
                    &format!("__abide_extern_assume_expr__{}", idx + 1),
                    lower_expr(expr, ctx),
                ));
            }
            E::EExternAssume::Fair(path, span) | E::EExternAssume::StrongFair(path, span) => {
                ctx.push_error(
                    format!(
                        "extern `{}` fairness assumptions must reference a local command name; \
                         got `{}`",
                        ext.name,
                        path.join("::")
                    ),
                    *span,
                );
            }
        }
    }

    IRSystem {
        name: ext.name.clone(),
        store_params: Vec::new(),
        fields: Vec::new(),
        entities: Vec::new(),
        commands,
        actions,
        fsm_decls: Vec::new(),
        derived_fields: Vec::new(),
        invariants: Vec::new(),
        queries: Vec::new(),
        preds,
        let_bindings: Vec::new(),
        procs: Vec::new(),
    }
}

fn hidden_extern_pred(name: &str) -> IRFunction {
    hidden_extern_pred_with_body(
        name,
        IRExpr::Lit {
            ty: IRType::Bool,
            value: LitVal::Bool { value: true },
            span: None,
        },
    )
}

fn hidden_extern_pred_with_body(name: &str, body: IRExpr) -> IRFunction {
    IRFunction {
        name: name.to_owned(),
        ty: IRType::Bool,
        body,
        is_nullary_fn: false,
        is_atomic_computation: false,
        prop_target: None,
        requires: Vec::new(),
        ensures: Vec::new(),
        decreases: None,
        span: None,
        file: None,
    }
}

/// lower an elaborated proc to its IR form.
pub(super) fn lower_proc(p: &E::EProc, ctx: &LowerCtx<'_>) -> crate::ir::types::IRProc {
    let requires = proc_requires_guard(p, ctx);
    crate::ir::types::IRProc {
        name: p.name.clone(),
        params: p
            .params
            .iter()
            .map(|(pn, pt)| {
                let base_ty = match unwrap_alias(pt) {
                    E::Ty::Refinement(base, _) => base.as_ref(),
                    _ => pt,
                };
                IRTransParam {
                    name: pn.clone(),
                    ty: lower_ty(base_ty, ctx),
                }
            })
            .collect(),
        requires,
        nodes: p
            .nodes
            .iter()
            .map(|n| crate::ir::types::IRProcNode {
                name: n.name.clone(),
                instance: n.instance.clone(),
                command: n.command.clone(),
                args: n.args.iter().map(|a| lower_expr(a, ctx)).collect(),
            })
            .collect(),
        edges: p
            .edges
            .iter()
            .map(|e| crate::ir::types::IRProcEdge {
                target: e.target.clone(),
                condition: lower_proc_dep_cond(&e.condition),
            })
            .collect(),
    }
}

pub(super) fn synthesize_proc_entities(
    es: &E::ESystem,
    _aliases: &HashMap<String, String>,
    ctx: &LowerCtx<'_>,
) -> Vec<IREntity> {
    es.procs
        .iter()
        .map(|proc| {
            let mut outcome_ports: HashMap<String, HashSet<String>> = HashMap::new();
            for edge in &proc.edges {
                collect_proc_condition_ports(&edge.condition, &mut outcome_ports);
            }
            let mut fields = Vec::new();
            for (name, ty) in &proc.params {
                let base_ty = match unwrap_alias(ty) {
                    E::Ty::Refinement(base, _) => base.as_ref(),
                    _ => ty,
                };
                fields.push(IRField {
                    is_identity: false,
                    name: proc_param_field_name(name),
                    ty: lower_ty(base_ty, ctx),
                    default: None,
                    initial_constraint: None,
                });
            }
            for node in &proc.nodes {
                fields.push(IRField {
                    is_identity: false,
                    name: node_done_field_name(node),
                    ty: IRType::Bool,
                    default: Some(bool_lit_expr(false, proc.span)),
                    initial_constraint: None,
                });
                if let Some(ports) = outcome_ports.get(&node.name) {
                    for port in ports {
                        fields.push(IRField {
                            is_identity: false,
                            name: node_outcome_field_name(node, port),
                            ty: IRType::Bool,
                            default: Some(bool_lit_expr(false, proc.span)),
                            initial_constraint: None,
                        });
                    }
                }
            }
            let mut transitions = Vec::new();
            for node in &proc.nodes {
                transitions.push(IRTransition {
                    process_body: None,
                    body_kind: abide_core::operation::OperationBodyKind::Atomic,
                    preconditions: Vec::new(),
                    param_domains: Vec::new(),
                    name: proc_node_mark_transition_name(node),
                    refs: Vec::<IRTransRef>::new(),
                    params: Vec::new(),
                    guard: bool_lit_expr(true, proc.span),
                    updates: vec![IRUpdate {
                        field: node_done_field_name(node),
                        value: bool_lit_expr(true, proc.span),
                    }],
                    postcondition: None,
                });
                if let Some(ports) = outcome_ports.get(&node.name) {
                    for port in ports {
                        transitions.push(IRTransition {
                            process_body: None,
                            body_kind: abide_core::operation::OperationBodyKind::Atomic,
                            preconditions: Vec::new(),
                            param_domains: Vec::new(),
                            name: proc_node_outcome_transition_name(node, port),
                            refs: Vec::<IRTransRef>::new(),
                            params: Vec::new(),
                            guard: bool_lit_expr(true, proc.span),
                            updates: vec![
                                IRUpdate {
                                    field: node_done_field_name(node),
                                    value: bool_lit_expr(true, proc.span),
                                },
                                IRUpdate {
                                    field: node_outcome_field_name(node, port),
                                    value: bool_lit_expr(true, proc.span),
                                },
                            ],
                            postcondition: None,
                        });
                    }
                }
            }
            IREntity {
                name: proc_instance_entity_name(&es.name, &proc.name),
                fields,
                transitions,
                derived_fields: Vec::new(),
                invariants: Vec::new(),
                fsm_decls: Vec::new(),
            }
        })
        .collect()
}

struct ProcNodeLowerInfo {
    outcome_ports: Vec<String>,
    system: String,
    return_variants: Vec<String>,
}

fn synthesize_proc_workflow(
    ir_system: &mut IRSystem,
    owner_system: &str,
    proc: &E::EProc,
    let_binding_system_types: &HashMap<&str, String>,
    all_systems: &[E::ESystem],
    aliases: &HashMap<String, String>,
    ctx: &LowerCtx<'_>,
) {
    let proc_params = lower_proc_params(proc, ctx);
    let mut incoming: HashMap<&str, Vec<&E::EProcEdge>> = HashMap::new();
    let mut outcome_ports: HashMap<String, HashSet<String>> = HashMap::new();
    for edge in &proc.edges {
        incoming.entry(edge.target.as_str()).or_default().push(edge);
        collect_proc_condition_ports(&edge.condition, &mut outcome_ports);
    }
    let hidden_entity = proc_instance_entity_name(owner_system, &proc.name);
    let return_variants_by_node: HashMap<String, Vec<String>> = proc
        .nodes
        .iter()
        .map(|node| {
            (
                node.name.clone(),
                proc_node_return_variants(node, let_binding_system_types, all_systems, aliases),
            )
        })
        .collect();

    ir_system.commands.push(IRCommand {
        guards: Vec::new(),
        body_kind: abide_core::operation::OperationBodyKind::Atomic,
        preconditions: Vec::new(),
        name: proc.name.clone(),
        params: proc_params.clone(),
        return_type: None,
    });
    ir_system.actions.push(IRSystemAction {
        body_kind: abide_core::operation::OperationBodyKind::Atomic,
        preconditions: Vec::new(),
        param_domains: Vec::new(),
        postcondition: None,
        name: proc.name.clone(),
        params: proc_params.clone(),
        guard: proc_start_guard(proc, ctx),
        body: vec![IRAction::Create {
            store: None,
            entity: hidden_entity.clone(),
            fields: proc
                .params
                .iter()
                .map(|(name, ty)| IRCreateField {
                    name: proc_param_field_name(name),
                    value: IRExpr::Var {
                        name: name.clone(),
                        ty: lower_ty(
                            match unwrap_alias(ty) {
                                E::Ty::Refinement(base, _) => base.as_ref(),
                                _ => ty,
                            },
                            ctx,
                        ),
                        span: proc.span,
                    },
                })
                .collect(),
        }],
        return_expr: None,
    });

    for node in &proc.nodes {
        let step_name = proc_node_action_name(proc, &node.name);
        ir_system.commands.push(IRCommand {
            guards: Vec::new(),
            body_kind: abide_core::operation::OperationBodyKind::Atomic,
            preconditions: Vec::new(),
            name: step_name.clone(),
            params: proc_params.clone(),
            return_type: None,
        });
        let predecessors = incoming
            .get(node.name.as_str())
            .map(Vec::as_slice)
            // abide-audit: allow-silent-fallback -- a node with no incoming edges has no predecessor requirement
            .unwrap_or(&[]);
        let filter = proc_instance_filter(proc, node, predecessors, &hidden_entity, ctx);
        // A result-bearing call precedes the match that records its outcome.
        // An eligible invocation must exist before the callee's contracts apply.
        let guard = if outcome_ports.contains_key(&node.name) {
            IRExpr::Exists {
                var: proc_instance_var(proc),
                domain: IRType::Entity {
                    name: hidden_entity.clone(),
                },
                body: Box::new(filter.clone()),
                span: proc.span,
            }
        } else {
            bool_lit_expr(true, proc.span)
        };
        ir_system.actions.push(IRSystemAction {
            body_kind: abide_core::operation::OperationBodyKind::Atomic,
            preconditions: Vec::new(),
            param_domains: Vec::new(),
            postcondition: None,
            name: step_name,
            params: proc_params.clone(),
            guard,
            body: lower_proc_node_actions(
                proc,
                node,
                ProcNodeLowerInfo {
                    outcome_ports: outcome_ports
                        .get(&node.name)
                        .map(|ports| {
                            let mut ports: Vec<String> = ports.iter().cloned().collect();
                            ports.sort();
                            ports
                        })
                        // abide-audit: allow-silent-fallback -- empty collection/string is the documented neutral value for this path
                        .unwrap_or_default(),
                    system: let_binding_system_types
                        .get(node.instance.as_str())
                        .cloned()
                        .unwrap_or_else(|| canonical(aliases, &node.instance).to_owned()),
                    return_variants: return_variants_by_node
                        .get(&node.name)
                        .cloned()
                        // abide-audit: allow-silent-fallback -- empty collection/string is the documented neutral value for this path
                        .unwrap_or_default(),
                },
                &hidden_entity,
                filter,
                ctx,
            ),
            return_expr: None,
        });
    }
}

fn lower_proc_params(proc: &E::EProc, ctx: &LowerCtx<'_>) -> Vec<IRTransParam> {
    proc.params
        .iter()
        .map(|(pn, pt)| {
            let base_ty = match unwrap_alias(pt) {
                E::Ty::Refinement(base, _) => base.as_ref(),
                _ => pt,
            };
            IRTransParam {
                name: pn.clone(),
                ty: lower_ty(base_ty, ctx),
            }
        })
        .collect()
}

fn lower_proc_node_actions(
    proc: &E::EProc,
    node: &E::EProcNode,
    node_info: ProcNodeLowerInfo,
    hidden_entity: &str,
    filter: IRExpr,
    ctx: &LowerCtx<'_>,
) -> Vec<IRAction> {
    let args: Vec<IRExpr> = node.args.iter().map(|arg| lower_expr(arg, ctx)).collect();

    if !node_info.outcome_ports.is_empty() {
        let mut actions = vec![IRAction::LetCrossCall {
            name: node.name.clone(),
            system: node_info.system.clone(),
            command: node.command.clone(),
            args,
        }];
        let mut arms = Vec::new();
        for port in &node_info.return_variants {
            let transition = if node_info
                .outcome_ports
                .iter()
                .any(|used_port| used_port == port)
            {
                proc_node_outcome_transition_name(node, port)
            } else {
                proc_node_mark_transition_name(node)
            };
            arms.push(IRActionMatchArm {
                pattern: IRPattern::PCtor {
                    name: port.clone(),
                    fields: Vec::new(),
                },
                guard: None,
                body: vec![IRAction::Choose {
                    var: proc_instance_var(proc),
                    entity: hidden_entity.to_owned(),
                    filter: Box::new(filter.clone()),
                    ops: vec![IRAction::Apply {
                        target: proc_instance_var(proc),
                        transition,
                        refs: Vec::new(),
                        args: Vec::new(),
                    }],
                }],
            });
        }
        // Operational matches allow every matching arm. The constructors
        // already cover even the outcomes without outgoing edges. A wildcard
        // here would let a matching result lose its port nondeterministically.
        if arms.is_empty() {
            ctx.push_error(
                format!("cannot determine enum outcomes for proc node {}", node.name),
                proc.span,
            );
        }
        actions.push(IRAction::Match {
            scrutinee: IRActionMatchScrutinee::Var {
                name: node.name.clone(),
            },
            arms,
        });
        actions
    } else {
        vec![IRAction::Choose {
            var: proc_instance_var(proc),
            entity: hidden_entity.to_owned(),
            filter: Box::new(filter),
            ops: vec![
                IRAction::CrossCall {
                    system: node_info.system,
                    command: node.command.clone(),
                    args,
                },
                IRAction::Apply {
                    target: proc_instance_var(proc),
                    transition: proc_node_mark_transition_name(node),
                    refs: Vec::new(),
                    args: Vec::new(),
                },
            ],
        }]
    }
}

pub fn proc_instance_entity_name(system: &str, proc: &str) -> String {
    format!("__abide_procinst__{system}__{proc}")
}

fn proc_instance_var(proc: &E::EProc) -> String {
    format!("__abide_procinst__{}", proc.name)
}

fn proc_param_field_name(param: &str) -> String {
    format!("param__{param}")
}

fn node_done_field_name(node: &E::EProcNode) -> String {
    format!("done__{}", node.name)
}

fn node_outcome_field_name(node: &E::EProcNode, port: &str) -> String {
    proc_outcome_name(&node.name, port)
}

pub fn proc_outcome_name(node: &str, port: &str) -> String {
    format!("outcome__{node}__{port}")
}

fn proc_node_action_name(proc: &E::EProc, node: &str) -> String {
    proc_step_name(&proc.name, node)
}

pub fn proc_step_name(proc: &str, node: &str) -> String {
    format!("__abide_proc_{proc}__node__{node}")
}

fn proc_node_mark_transition_name(node: &E::EProcNode) -> String {
    format!("__abide_mark__{}", node.name)
}

fn proc_node_outcome_transition_name(node: &E::EProcNode, port: &str) -> String {
    format!("__abide_mark__{}__{port}", node.name)
}

fn bool_lit(value: bool, span: Option<crate::span::Span>) -> IRExpr {
    IRExpr::Lit {
        ty: IRType::Bool,
        value: LitVal::Bool { value },
        span,
    }
}

fn bool_lit_expr(value: bool, span: Option<crate::span::Span>) -> IRExpr {
    bool_lit(value, span)
}

fn bool_not(expr: IRExpr) -> IRExpr {
    IRExpr::UnOp {
        op: "OpNot".to_owned(),
        operand: Box::new(expr),
        ty: IRType::Bool,
        span: None,
    }
}

fn bool_and(left: IRExpr, right: IRExpr) -> IRExpr {
    IRExpr::BinOp {
        op: "OpAnd".to_owned(),
        left: Box::new(left),
        right: Box::new(right),
        ty: IRType::Bool,
        span: None,
    }
}

fn bool_or(left: IRExpr, right: IRExpr) -> IRExpr {
    IRExpr::BinOp {
        op: "OpOr".to_owned(),
        left: Box::new(left),
        right: Box::new(right),
        ty: IRType::Bool,
        span: None,
    }
}

fn proc_requires_guard(proc: &E::EProc, ctx: &LowerCtx<'_>) -> Option<IRExpr> {
    let refinement_reqs = extract_param_refinements(&proc.params, ctx);
    let mut all_requires: Vec<&E::EExpr> = refinement_reqs.iter().collect();
    if let Some(req) = &proc.requires {
        all_requires.push(req);
    }
    if all_requires.is_empty() {
        None
    } else {
        Some(lower_guard_refs(&all_requires, ctx))
    }
}

fn proc_start_guard(proc: &E::EProc, ctx: &LowerCtx<'_>) -> IRExpr {
    proc_requires_guard(proc, ctx).unwrap_or_else(|| bool_lit_expr(true, proc.span))
}

fn entity_field_expr(
    proc: &E::EProc,
    entity: &str,
    field_name: &str,
    ty: IRType,
    span: Option<crate::span::Span>,
) -> IRExpr {
    IRExpr::Field {
        expr: Box::new(IRExpr::Var {
            name: proc_instance_var(proc),
            ty: IRType::Entity {
                name: entity.to_owned(),
            },
            span,
        }),
        field: field_name.to_owned(),
        ty,
        span,
    }
}

fn proc_instance_filter(
    proc: &E::EProc,
    node: &E::EProcNode,
    incoming: &[&E::EProcEdge],
    hidden_entity: &str,
    ctx: &LowerCtx<'_>,
) -> IRExpr {
    let mut filter = bool_not(entity_field_expr(
        proc,
        hidden_entity,
        &node_done_field_name(node),
        IRType::Bool,
        proc.span,
    ));
    for (name, ty) in &proc.params {
        let base_ty = match unwrap_alias(ty) {
            E::Ty::Refinement(base, _) => base.as_ref(),
            _ => ty,
        };
        let lhs = entity_field_expr(
            proc,
            hidden_entity,
            &proc_param_field_name(name),
            lower_ty(base_ty, ctx),
            proc.span,
        );
        let rhs = IRExpr::Var {
            name: name.clone(),
            ty: lower_ty(base_ty, ctx),
            span: proc.span,
        };
        filter = bool_and(
            filter,
            IRExpr::BinOp {
                op: "OpEq".to_owned(),
                left: Box::new(lhs),
                right: Box::new(rhs),
                ty: IRType::Bool,
                span: proc.span,
            },
        );
    }
    for edge in incoming {
        filter = bool_and(
            filter,
            encode_proc_dep_cond(proc, hidden_entity, &edge.condition, proc.span),
        );
    }
    filter
}

fn proc_node_return_variants(
    node: &E::EProcNode,
    let_binding_system_types: &HashMap<&str, String>,
    all_systems: &[E::ESystem],
    aliases: &HashMap<String, String>,
) -> Vec<String> {
    let Some(sys_type) = let_binding_system_types.get(node.instance.as_str()) else {
        return Vec::new();
    };
    let sys_name = canonical(aliases, sys_type).to_owned();
    let Some(system) = all_systems.iter().find(|system| system.name == sys_name) else {
        return Vec::new();
    };
    let Some(command) = system
        .commands
        .iter()
        .find(|command| command.name == node.command)
    else {
        return Vec::new();
    };
    match &command.return_type {
        Some(E::Ty::Enum(_, variants)) => variants.clone(),
        _ => Vec::new(),
    }
}

fn lower_proc_dep_cond(cond: &E::EProcDepCond) -> crate::ir::types::IRProcDepCond {
    match cond {
        E::EProcDepCond::Fact { node, qualifier } => crate::ir::types::IRProcDepCond::Fact {
            node: node.clone(),
            qualifier: qualifier.clone(),
        },
        E::EProcDepCond::Not(inner) => crate::ir::types::IRProcDepCond::Not {
            condition: Box::new(lower_proc_dep_cond(inner)),
        },
        E::EProcDepCond::And(left, right) => crate::ir::types::IRProcDepCond::And {
            left: Box::new(lower_proc_dep_cond(left)),
            right: Box::new(lower_proc_dep_cond(right)),
        },
        E::EProcDepCond::Or(left, right) => crate::ir::types::IRProcDepCond::Or {
            left: Box::new(lower_proc_dep_cond(left)),
            right: Box::new(lower_proc_dep_cond(right)),
        },
    }
}

fn collect_proc_condition_ports(
    cond: &E::EProcDepCond,
    outcome_ports: &mut HashMap<String, HashSet<String>>,
) {
    match cond {
        E::EProcDepCond::Fact { node, qualifier } => {
            if let Some(qualifier) = qualifier {
                if qualifier != "done" {
                    outcome_ports
                        .entry(node.clone())
                        .or_default()
                        .insert(qualifier.clone());
                }
            }
        }
        E::EProcDepCond::Not(inner) => collect_proc_condition_ports(inner, outcome_ports),
        E::EProcDepCond::And(left, right) | E::EProcDepCond::Or(left, right) => {
            collect_proc_condition_ports(left, outcome_ports);
            collect_proc_condition_ports(right, outcome_ports);
        }
    }
}

fn encode_proc_dep_cond(
    proc: &E::EProc,
    entity: &str,
    cond: &E::EProcDepCond,
    span: Option<crate::span::Span>,
) -> IRExpr {
    match cond {
        E::EProcDepCond::Fact { node, qualifier } => match qualifier.as_deref() {
            None | Some("done") => {
                entity_field_expr(proc, entity, &format!("done__{node}"), IRType::Bool, span)
            }
            Some(port) => entity_field_expr(
                proc,
                entity,
                &proc_outcome_name(node, port),
                IRType::Bool,
                span,
            ),
        },
        E::EProcDepCond::Not(inner) => bool_not(encode_proc_dep_cond(proc, entity, inner, span)),
        E::EProcDepCond::And(left, right) => bool_and(
            encode_proc_dep_cond(proc, entity, left, span),
            encode_proc_dep_cond(proc, entity, right, span),
        ),
        E::EProcDepCond::Or(left, right) => bool_or(
            encode_proc_dep_cond(proc, entity, left, span),
            encode_proc_dep_cond(proc, entity, right, span),
        ),
    }
}

/// lower an elaborated query to its IR form.
pub(super) fn lower_query(q: &E::EQuery, ctx: &LowerCtx<'_>) -> super::super::types::IRQuery {
    super::super::types::IRQuery {
        name: q.name.clone(),
        params: q
            .params
            .iter()
            .map(|(pn, pt)| {
                let base_ty = match unwrap_alias(pt) {
                    E::Ty::Refinement(base, _) => base.as_ref(),
                    _ => pt,
                };
                IRTransParam {
                    name: pn.clone(),
                    ty: lower_ty(base_ty, ctx),
                }
            })
            .collect(),
        requires: extract_param_refinements(&q.params, ctx)
            .iter()
            .map(|req| lower_expr(req, ctx))
            .collect(),
        body: lower_expr(&q.body, ctx),
    }
}

/// Lower an ESystemAction into an IRSystemAction.
pub(super) fn lower_system_action(
    action: &E::ESystemAction,
    aliases: &HashMap<String, String>,
    ctx: &LowerCtx<'_>,
) -> IRSystemAction {
    super::check_operation_capability(action.body_kind, false, action.span, ctx);
    // Extract refinement predicates from params and add to guard
    let refinement_reqs = extract_param_refinements(&action.params, ctx);
    let mut all_requires: Vec<&E::EExpr> = refinement_reqs.iter().collect();
    all_requires.extend(action.guards.iter());
    IRSystemAction {
        body_kind: action.body_kind,
        preconditions: action
            .preconditions
            .iter()
            .map(|e| lower_expr(e, ctx))
            .collect(),
        param_domains: refinement_reqs.iter().map(|e| lower_expr(e, ctx)).collect(),
        name: action.name.clone(),
        params: action
            .params
            .iter()
            .map(|(pn, pt)| {
                let base_ty = match unwrap_alias(pt) {
                    E::Ty::Refinement(base, _) => base.as_ref(),
                    _ => pt,
                };
                IRTransParam {
                    name: pn.clone(),
                    ty: lower_ty(if ctx.refined_params { pt } else { base_ty }, ctx),
                }
            })
            .collect(),
        guard: lower_guard_refs(&all_requires, ctx),
        postcondition: if action.ensures.is_empty() {
            None
        } else {
            let refs: Vec<&E::EExpr> = action.ensures.iter().collect();
            Some(lower_guard_refs(&refs, ctx))
        },
        body: lower_event_action_seq(&action.body, aliases, ctx, &mut HashMap::new()),
        return_expr: action.return_expr.as_ref().map(|e| lower_expr(e, ctx)),
    }
}

pub(super) fn lower_event_action<'a>(
    ea: &E::EEventAction,
    aliases: &HashMap<String, String>,
    ctx: &LowerCtx<'a>,
    local_returns: &mut HashMap<String, E::Ty>,
) -> IRAction {
    match ea {
        E::EEventAction::Choose(v, ty, guard, body) => IRAction::Choose {
            var: v.clone(),
            entity: ty.name().to_owned(),
            filter: Box::new(lower_expr(guard, ctx)),
            // A nested block is its own scope: outer `let` bindings are visible,
            // bindings made inside it do not leak back out.
            ops: lower_event_action_seq(body, aliases, ctx, &mut local_returns.clone()),
        },
        E::EEventAction::ForAll(v, ty, body) => IRAction::ForAll {
            var: v.clone(),
            entity: ty.name().to_owned(),
            ops: lower_event_action_seq(body, aliases, ctx, &mut local_returns.clone()),
        },
        E::EEventAction::Create(entity, store, fields) => IRAction::Create {
            store: store.clone(),
            entity: canonical(aliases, entity).to_owned(),
            fields: fields
                .iter()
                .map(|(fn_, fe)| IRCreateField {
                    name: fn_.clone(),
                    value: lower_expr(fe, ctx),
                })
                .collect(),
        },
        E::EEventAction::LetCrossCall(name, sys, ev, args, _) => {
            // Record the result type so a later `match` over this binding can be
            // lowered type-directed.
            if let Some(ty) = command_return_ty(ctx, aliases, sys, ev) {
                local_returns.insert(name.clone(), ty.clone());
            }
            IRAction::LetCrossCall {
                name: name.clone(),
                system: canonical(aliases, sys).to_owned(),
                command: ev.clone(),
                args: args.iter().map(|a| lower_expr(a, ctx)).collect(),
            }
        }
        E::EEventAction::CrossCall(sys, ev, args) => IRAction::CrossCall {
            system: canonical(aliases, sys).to_owned(),
            command: ev.clone(),
            args: args.iter().map(|a| lower_expr(a, ctx)).collect(),
        },
        E::EEventAction::Match(scrutinee, arms) => {
            // Resolve the scrutinee's command-result type so nested constructor
            // patterns lower to `PCtor` rather than a match-anything `PVar`.
            let scrutinee_ty: Option<&E::Ty> = match scrutinee {
                E::EMatchScrutinee::Var(name) => local_returns.get(name),
                E::EMatchScrutinee::CrossCall(system, command, _) => {
                    command_return_ty(ctx, aliases, system, command)
                }
            };
            IRAction::Match {
                scrutinee: match scrutinee {
                    E::EMatchScrutinee::Var(name) => {
                        IRActionMatchScrutinee::Var { name: name.clone() }
                    }
                    E::EMatchScrutinee::CrossCall(system, command, args) => {
                        IRActionMatchScrutinee::CrossCall {
                            system: canonical(aliases, system).to_owned(),
                            command: command.clone(),
                            args: args.iter().map(|a| lower_expr(a, ctx)).collect(),
                        }
                    }
                },
                arms: arms
                    .iter()
                    .map(|arm| IRActionMatchArm {
                        pattern: match scrutinee_ty {
                            Some(ty) => lower_pattern_for_scrutinee(&arm.pattern, ty, ctx),
                            None => lower_pattern(&arm.pattern),
                        },
                        guard: arm.guard.as_ref().map(|g| lower_expr(g, ctx)),
                        body: lower_event_action_seq(
                            &arm.body,
                            aliases,
                            ctx,
                            &mut local_returns.clone(),
                        ),
                    })
                    .collect(),
            }
        }
        E::EEventAction::Apply(target, act, refs, args) => IRAction::Apply {
            target: extract_target_name(target),
            transition: act.clone(),
            refs: refs.iter().map(extract_target_name).collect(),
            args: args.iter().map(|a| lower_expr(a, ctx)).collect(),
        },
        E::EEventAction::Expr(e) => {
            match e {
                E::EExpr::VarDecl(name, Some(ty), ..) => {
                    local_returns.insert(name.clone(), ty.clone());
                }
                E::EExpr::Let(bindings, ..) => {
                    for (name, ty, value) in bindings {
                        local_returns
                            .insert(name.clone(), ty.clone().unwrap_or_else(|| value.ty()));
                    }
                }
                _ => {}
            }
            IRAction::ExprStmt {
                expr: lower_expr(e, ctx),
            }
        }
    }
}

/// Lower a sequence of event actions, threading `local_returns` so a
/// `let r = Sys::cmd(...)` binding is visible to a later `match r { ... }` in
/// the same block.
fn lower_event_action_seq<'a>(
    body: &[E::EEventAction],
    aliases: &HashMap<String, String>,
    ctx: &LowerCtx<'a>,
    local_returns: &mut HashMap<String, E::Ty>,
) -> Vec<IRAction> {
    let mut out = Vec::with_capacity(body.len());
    for action in body {
        out.push(lower_event_action(action, aliases, ctx, local_returns));
    }
    if actions_have_locals(&out) {
        explicit_update_groups(out)
    } else {
        out
    }
}

fn actions_have_locals(actions: &[IRAction]) -> bool {
    actions.iter().any(|action| match action {
        IRAction::ExprStmt {
            expr: IRExpr::VarDecl { .. } | IRExpr::Let { .. },
        } => true,
        IRAction::Choose { ops, .. }
        | IRAction::ForAll { ops, .. }
        | IRAction::UpdateGroup { ops } => actions_have_locals(ops),
        IRAction::Match { arms, .. } => arms.iter().any(|arm| actions_have_locals(&arm.body)),
        _ => false,
    })
}

fn explicit_update_groups(mut actions: Vec<IRAction>) -> Vec<IRAction> {
    for action in &mut actions {
        match action {
            IRAction::Choose { ops, .. } | IRAction::ForAll { ops, .. } => {
                *ops = explicit_update_groups(std::mem::take(ops));
            }
            IRAction::Match { arms, .. } => {
                for arm in arms {
                    arm.body = explicit_update_groups(std::mem::take(&mut arm.body));
                }
            }
            _ => {}
        }
    }
    let mut grouped = Vec::new();
    let mut remaining = actions.as_slice();
    while let Some(first) = remaining.first() {
        if let Some(receiver) = first.atomic_update_receiver() {
            let count = remaining
                .iter()
                .take_while(|a| a.atomic_update_receiver() == Some(receiver))
                .count();
            grouped.push(IRAction::UpdateGroup {
                ops: remaining[..count].to_vec(),
            });
            remaining = &remaining[count..];
        } else {
            grouped.push(first.clone());
            remaining = &remaining[1..];
        }
    }
    grouped
}

/// The declared result type of `system::command`, resolving the (possibly
/// aliased) system name to its canonical form. `None` when the command has no
/// declared result type or is not a known system command.
fn command_return_ty<'a>(
    ctx: &LowerCtx<'a>,
    aliases: &HashMap<String, String>,
    system: &str,
    command: &str,
) -> Option<&'a E::Ty> {
    let canonical_system = canonical(aliases, system).to_owned();
    ctx.command_returns
        .get(&(canonical_system, command.to_owned()))
        .copied()
}

pub(super) fn extract_target_name(e: &E::EExpr) -> String {
    match e {
        E::EExpr::Var(_, n, _) => n.clone(),
        _ => "_".to_owned(),
    }
}

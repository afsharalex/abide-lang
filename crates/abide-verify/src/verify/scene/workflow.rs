//! A scene proc occurrence covers admission through a terminal node. Use
//! the actual generated actions so every intermediate step has its own frame,
//! call obligations and witness. A blocked command is never a terminal port.
use super::{
    bindings, bool_or_values, scene_encoding_error, smt, IRExpr, IRProgram, IRScene,
    SceneCheckResult, SceneFiringPlan, SceneTransitionCtx, SmtValue,
};
use crate::ir::lower::{proc_instance_entity_name, proc_outcome_name, proc_step_name};
use crate::ir::types::{Cardinality, IRProc, IRProcDepCond, IRType};
use std::collections::{HashMap, HashSet};

struct Chain {
    event: usize,
    nodes: Vec<(String, Option<String>)>,
    exits: Vec<usize>,
}

pub(super) struct Workflows(Vec<Chain>);

pub(super) struct Port {
    event: usize,
    entity: String,
    field: String,
    taken: bool,
}

impl Chain {
    fn new(event: usize, proc: &IRProc) -> Result<Self, String> {
        let unsupported = || {
            format!(
                "scene completion of {} needs a single chain of proc nodes",
                proc.name
            )
        };
        let mut next = HashMap::new();
        let mut targets = HashSet::new();
        for edge in &proc.edges {
            let IRProcDepCond::Fact { node, qualifier } = &edge.condition else {
                return Err(unsupported());
            };
            let port = qualifier.clone().filter(|q| q != "done");
            if !targets.insert(&edge.target) || next.insert(node, (&edge.target, port)).is_some() {
                return Err(unsupported());
            }
        }
        let mut current = &proc
            .nodes
            .iter()
            .find(|n| !targets.contains(&n.name))
            .ok_or_else(unsupported)?
            .name;
        let mut nodes = vec![];
        let mut exits = vec![];
        while let Some((target, port)) = next.remove(current) {
            if port.is_some() {
                exits.push(nodes.len() + 1);
            }
            nodes.push((current.clone(), port));
            current = target;
        }
        nodes.push((current.clone(), None));
        if !next.is_empty() || nodes.len() != proc.nodes.len() {
            return Err(unsupported());
        }
        // Try the whole chain first. Other routes stop only at a mismatched outcome.
        exits.insert(0, nodes.len());
        Ok(Self {
            event,
            nodes,
            exits,
        })
    }
}

impl Workflows {
    pub(super) fn collect(ir: &IRProgram, scene: &IRScene) -> Result<Option<Self>, String> {
        let mut chains = vec![];
        let mut seen = HashSet::new();
        for (index, event) in scene.events.iter().enumerate() {
            let Some(proc) = ir
                .systems
                .iter()
                .find(|s| s.name == event.system)
                .and_then(|s| s.procs.iter().find(|p| p.name == event.event))
            else {
                continue;
            };
            if !matches!(&event.cardinality,Cardinality::Named(n) if n=="one")
                || !seen.insert((&event.system, &event.event))
            {
                return Err(format!(
                    "scene completion requires one invocation of {}::{}",
                    event.system, event.event
                ));
            }
            // Generated node actions match the arguments stored by admission.
            // Only time-independent actuals may be repeated at subsequent steps.
            if event.args.iter().any(|arg| !matches!(arg,IRExpr::Lit{..})
                && !matches!(arg,IRExpr::Var{name,..} if scene.givens.iter().any(|g|g.var==*name))) {
                return Err("scene proc arguments must be literals or given handles".into());
            }
            chains.push(Chain::new(index, proc)?);
        }
        if chains.is_empty() {
            return Ok(None);
        }
        if scene.ordering.iter().any(|e| !sequential(e)) {
            return Err("scene proc completion requires sequential ordering".into());
        }
        if scene
            .events
            .iter()
            .any(|e| e.event.starts_with("__abide_proc_"))
        {
            return Err("a scene cannot also schedule internal proc nodes".into());
        }
        Ok(Some(Self(chains)))
    }

    pub(super) fn routes(&self) -> impl Iterator<Item = Vec<usize>> {
        bindings::binding_assignments(self.0.iter().map(|c| 0..c.exits.len()).collect())
    }

    pub(super) fn expand(&self, scene: &IRScene, choices: &[usize]) -> (IRScene, Vec<Port>) {
        let mut route = scene.clone();
        let mut ports = vec![];
        for (chain, choice) in self.0.iter().zip(choices) {
            let event = &scene.events[chain.event];
            let end = chain.exits[*choice];
            let var = |name: String| IRExpr::Var {
                name,
                ty: IRType::Bool,
                span: None,
            };
            let mut order = var(event.var.clone());
            for (i, (node, port)) in chain.nodes[..end].iter().enumerate() {
                let mut step = event.clone();
                step.event = proc_step_name(&event.event, node);
                step.var = format!("$proc_{}_{}", chain.event, i);
                order = IRExpr::BinOp {
                    op: "OpSeq".into(),
                    left: Box::new(order),
                    right: Box::new(var(step.var.clone())),
                    ty: IRType::Bool,
                    span: None,
                };
                if let Some(port) = port {
                    ports.push(Port {
                        event: route.events.len(),
                        entity: proc_instance_entity_name(&event.system, &event.event),
                        field: proc_outcome_name(node, port),
                        taken: i + 1 < end,
                    });
                }
                route.events.push(step);
            }
            // Preserve both incoming and outgoing ordering edges. An event after
            // this occurrence must follow its last executed node.
            let mut found = false;
            for expr in &mut route.ordering {
                replace_occurrence(expr, &event.var, &order, &mut found);
            }
            if !found {
                route.ordering.push(order);
            }
        }
        (route, ports)
    }
}

fn sequential(expr: &IRExpr) -> bool {
    match expr {
        IRExpr::Var { .. } => true,
        IRExpr::BinOp {
            op, left, right, ..
        } if op == "OpSeq" => sequential(left) && sequential(right),
        _ => false,
    }
}

fn replace_occurrence(expr: &mut IRExpr, name: &str, order: &IRExpr, found: &mut bool) {
    match expr {
        IRExpr::Var { name: var, .. } if var == name => {
            *expr = order.clone();
            *found = true;
        }
        IRExpr::BinOp { left, right, .. } => {
            replace_occurrence(left, name, order, found);
            replace_occurrence(right, name, order, found);
        }
        _ => {}
    }
}

impl Port {
    pub(super) fn constrain(
        &self,
        ctx: &SceneTransitionCtx<'_>,
        plan: &SceneFiringPlan<'_>,
        step: usize,
    ) -> SceneCheckResult<()> {
        let inst = &plan.instances[plan.event_instance_ranges[self.event].start];
        let at_step = smt::int_eq(&inst.step_var, &smt::int_lit(step as i64));
        let mut matches = vec![];
        // Only one invocation of this proc is allowed, initially none. Require
        // a live slot even on the refusal path, never an inactive default.
        for slot in 0..ctx.pool.slots_for(&self.entity) {
            let (Some(SmtValue::Bool(active)), Some(SmtValue::Bool(outcome))) = (
                ctx.pool.active_at(&self.entity, slot, step + 1),
                ctx.pool.field_at(&self.entity, slot, &self.field, step + 1),
            ) else {
                return Err(scene_encoding_error(
                    ctx.scene,
                    format!("missing proc outcome {}", self.field),
                    ctx.scene.span,
                ));
            };
            let expected = if self.taken {
                outcome.clone()
            } else {
                smt::bool_not(outcome)
            };
            matches.push(smt::bool_and(&[active, &expected]));
        }
        if matches.is_empty() {
            return Err(scene_encoding_error(
                ctx.scene,
                "missing proc instance pool".into(),
                ctx.scene.span,
            ));
        }
        ctx.solver
            .assert(smt::bool_implies(&at_step, &bool_or_values(matches)));
        Ok(())
    }
}

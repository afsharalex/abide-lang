//! Roots of the function proof preflight for a selected transition system.
//! Include predicates, inputs, guards, initialization and every reachable
//! operation. Function bodies and contracts are followed by the group planner.
use crate::ir::types::{
    IRAction, IRActionMatchScrutinee, IRExpr, IRField, IRProgram, IRType, IRVerify,
};
use std::collections::HashSet;

#[derive(Default)]
struct Roots(HashSet<String>);

impl Roots {
    fn expr(&mut self, expr: &IRExpr) {
        self.0.extend(super::defenv::free_vars(expr));
        self.annotations(expr);
    }

    // Bound variables are scoped by free_vars. The types that introduce
    // them can carry additional calls, including in anonymous refinements.
    fn annotations(&mut self, expr: &IRExpr) {
        match expr {
            IRExpr::Forall { domain, .. }
            | IRExpr::Exists { domain, .. }
            | IRExpr::One { domain, .. }
            | IRExpr::Lone { domain, .. }
            | IRExpr::Choose { domain, .. }
            | IRExpr::SetComp { domain, .. }
            | IRExpr::Aggregate { domain, .. } => self.ty(domain),
            IRExpr::Lam { param_type, .. } | IRExpr::VarDecl { ty: param_type, .. } => {
                self.ty(param_type)
            }
            IRExpr::RelComp { bindings, .. } => {
                for binding in bindings {
                    self.ty(&binding.domain);
                }
            }
            IRExpr::Let { bindings, .. } => {
                for binding in bindings {
                    self.ty(&binding.ty);
                }
            }
            _ => {}
        }
        expr.for_each_child(&mut |child| self.annotations(child));
    }

    fn exprs<'a>(&mut self, exprs: impl IntoIterator<Item = &'a IRExpr>) {
        for expr in exprs {
            self.expr(expr);
        }
    }

    fn ty(&mut self, ty: &IRType) {
        match ty {
            IRType::Refinement { base, predicate } => {
                self.ty(base);
                self.expr(predicate);
            }
            IRType::Record { fields, .. } => {
                for field in fields {
                    self.ty(&field.ty);
                }
            }
            IRType::Enum { variants, .. } => {
                for field in variants.iter().flat_map(|v| &v.fields) {
                    self.ty(&field.ty);
                }
            }
            IRType::Fn { param, result } => {
                self.ty(param);
                self.ty(result);
            }
            IRType::Map { key, value } => {
                self.ty(key);
                self.ty(value);
            }
            IRType::Seq { element } | IRType::Set { element } => self.ty(element),
            IRType::Tuple { elements } => {
                for item in elements {
                    self.ty(item);
                }
            }
            IRType::Int
            | IRType::Real
            | IRType::Float
            | IRType::Bool
            | IRType::Identity
            | IRType::String
            | IRType::Entity { .. } => {}
        }
    }

    fn fields(&mut self, fields: &[IRField]) {
        for field in fields {
            self.ty(&field.ty);
            self.exprs(field.default.iter().chain(&field.initial_constraint));
        }
    }

    fn actions(&mut self, actions: &[IRAction]) {
        for action in actions {
            match action {
                IRAction::Choose { filter, ops, .. } => {
                    self.expr(filter);
                    self.actions(ops);
                }
                IRAction::ForAll { ops, .. } | IRAction::UpdateGroup { ops } => self.actions(ops),
                IRAction::Create { fields, .. } => self.exprs(fields.iter().map(|f| &f.value)),
                IRAction::ExprStmt { expr } => self.expr(expr),
                IRAction::CrossCall { args, .. }
                | IRAction::LetCrossCall { args, .. }
                | IRAction::Apply { args, .. } => self.exprs(args),
                IRAction::Match { scrutinee, arms } => {
                    if let IRActionMatchScrutinee::CrossCall { args, .. } = scrutinee {
                        self.exprs(args);
                    }
                    for arm in arms {
                        self.exprs(&arm.guard);
                        self.actions(&arm.body);
                    }
                }
            }
        }
    }
}

pub(super) fn verify_roots(ir: &IRProgram, block: &IRVerify) -> HashSet<String> {
    let mut roots = Roots::default();
    roots.exprs(block.initial_constraints.iter().chain(&block.asserts));
    let (slots, systems, _, _) = super::scope::compute_verify_scope(ir, block);
    system_dependencies(ir, roots, &slots, &systems)
}

pub(super) fn scene_roots(ir: &IRProgram, scene: &crate::ir::types::IRScene) -> HashSet<String> {
    let mut roots = Roots::default();
    roots.exprs(scene.givens.iter().map(|g| &g.constraint));
    roots.exprs(scene.events.iter().flat_map(|e| &e.args));
    roots.exprs(
        scene
            .given_constraints
            .iter()
            .chain(&scene.ordering)
            .chain(&scene.assertions),
    );
    let (slots, systems) = super::scene::scene_scope_names(ir, scene);
    system_dependencies(ir, roots, &slots, &systems)
}

pub(super) fn theorem_roots(
    ir: &IRProgram,
    theorem: &crate::ir::types::IRTheorem,
) -> HashSet<String> {
    let mut roots = Roots::default();
    roots.exprs(theorem.shows.iter().chain(&theorem.invariants));
    roots.0.extend(theorem.by_lemmas.iter().cloned());
    let defs = super::defenv::DefEnv::from_ir(ir);
    let scope = super::scope::compute_theorem_scope(ir, theorem, &[], &defs);
    system_dependencies(ir, roots, &scope.slots_per_entity, &scope.system_names)
}

fn system_dependencies(
    ir: &IRProgram,
    mut roots: Roots,
    slots: &std::collections::HashMap<String, usize>,
    systems: &[String],
) -> HashSet<String> {
    // These definitions are installed in the shared proof environment. Include
    // their prerequisites even when the selected block refers to one by name.
    // Computed constants are followed from references like any other definition.
    for item in &ir.types {
        roots.ty(&item.ty);
    }
    for axiom in &ir.axioms {
        roots.expr(&axiom.body);
    }
    let process = ir.has_process_bodies();
    for entity in ir
        .entities
        .iter()
        .filter(|e| process || slots.contains_key(&e.name))
    {
        roots.fields(&entity.fields);
        roots.exprs(entity.derived_fields.iter().map(|d| &d.body));
        roots.exprs(entity.invariants.iter().map(|i| &i.body));
        for t in &entity.transitions {
            for p in &t.params {
                roots.ty(&p.ty);
            }
            roots.expr(&t.guard);
            roots.exprs(
                t.preconditions
                    .iter()
                    .chain(&t.param_domains)
                    .chain(&t.postcondition),
            );
            roots.exprs(t.updates.iter().map(|u| &u.value));
            if let Some(body) = &t.process_body {
                roots.exprs(body);
            }
        }
    }
    for sys in ir
        .systems
        .iter()
        .filter(|s| process || systems.contains(&s.name))
    {
        roots.fields(&sys.fields);
        roots.exprs(sys.derived_fields.iter().map(|d| &d.body));
        roots.exprs(sys.invariants.iter().map(|i| &i.body));
        for cmd in &sys.commands {
            roots.exprs(cmd.guards.iter().chain(&cmd.preconditions));
            for p in &cmd.params {
                roots.ty(&p.ty);
            }
            if let Some(ty) = &cmd.return_type {
                roots.ty(ty);
            }
        }
        for action in &sys.actions {
            roots.expr(&action.guard);
            roots.exprs(
                action
                    .preconditions
                    .iter()
                    .chain(&action.param_domains)
                    .chain(&action.postcondition)
                    .chain(&action.return_expr),
            );
            for p in &action.params {
                roots.ty(&p.ty);
            }
            roots.actions(&action.body);
        }
        for q in &sys.queries {
            roots.expr(&q.body);
            roots.exprs(&q.requires);
            for p in &q.params {
                roots.ty(&p.ty);
            }
        }
        for pred in &sys.preds {
            roots
                .0
                .extend(super::recursive::function_dependencies(pred));
        }
        for proc in &sys.procs {
            roots.exprs(&proc.requires);
            for p in &proc.params {
                roots.ty(&p.ty);
            }
            for node in &proc.nodes {
                roots.exprs(&node.args);
            }
        }
    }
    // A lemma contributes a named definition only after its prerequisites
    // prove. Follow references from both the transition system and helpers.
    let mut pending: Vec<_> = roots.0.iter().cloned().collect();
    while let Some(name) = pending.pop() {
        let references = if let Some(f) = ir.functions.iter().find(|f| f.name == name) {
            let mut found = Roots(super::recursive::function_dependencies(f));
            found.ty(&f.ty);
            for expr in std::iter::once(&f.body)
                .chain(&f.requires)
                .chain(&f.ensures)
                .chain(f.decreases.iter().flat_map(|d| &d.measures))
            {
                found.annotations(expr);
            }
            found.0
        } else if let Some(lemma) = ir.lemmas.iter().find(|l| l.name == name) {
            let mut found = Roots::default();
            found.exprs(&lemma.body);
            found.0
        } else {
            continue;
        };
        for reference in references {
            if roots.0.insert(reference.clone()) {
                pending.push(reference);
            }
        }
    }
    roots.0
}

pub(super) fn selected_verify_dependencies(
    ir: &IRProgram,
    config: &super::VerifyConfig,
) -> Option<HashSet<String>> {
    let selector = config.target.as_ref()?;
    if super::obligation::selected_target_kind(ir, config) != Some(super::VerifyTargetKind::Verify)
    {
        return None;
    }
    Some(verify_roots(
        ir,
        ir.verifies.iter().find(|v| v.name == selector.name)?,
    ))
}

//! Bind nominal system definitions to receiver identities for one process check.
//! The explicit machine already keys fields, operations, footprints and traces by
//! owner. Specialize that owner once, before either exploration or replay.
use super::*;
use crate::ir::types::{IRScene, IRVerify};

pub(super) fn replica_owner(system: &str, instance: &str) -> String {
    format!("{system}[{instance}]")
}

#[derive(Default)]
pub struct ProcessInstances {
    // Only replicated types need alternate machine owners; singleton owners
    // keep their established names, including shared cross-call targets.
    replicas: BTreeMap<String, BTreeMap<String, String>>,
}

impl ProcessInstances {
    /// The symbolic routes allocate flat fields per nominal declaration.
    /// Repeated stateful receivers need the instance-aware machine.
    pub(crate) fn requires_private_state<'a>(
        ir: &IRProgram,
        types: impl Iterator<Item = &'a str>,
    ) -> bool {
        let mut seen = HashSet::new();
        for ty in types {
            if !seen.insert(ty)
                && ir
                    .systems
                    .iter()
                    .any(|s| s.name == ty && !s.fields.is_empty())
            {
                return true;
            }
        }
        false
    }

    /// Operation identity is observable even on stateless replicas.
    pub(crate) fn needs_verify_machine(ir: &IRProgram, block: &IRVerify) -> bool {
        fn observes_bound(expr: &IRExpr) -> bool {
            if matches!(
                expr,
                IRExpr::Saw {
                    instance: Some(_),
                    ..
                }
            ) {
                return true;
            }
            let mut found = false;
            expr.for_each_child(&mut |child| found |= observes_bound(child));
            found
        }
        if !block.returns.is_empty() || block.asserts.iter().any(observes_bound) {
            return true;
        }
        let mut seen = HashSet::new();
        block.systems.iter().any(|s| {
            !seen.insert(&s.name)
                && (block
                    .assumption_set
                    .weak_fair
                    .iter()
                    .chain(&block.assumption_set.strong_fair)
                    .any(|target| target.system == s.name)
                    || ir
                        .systems
                        .iter()
                        .any(|owner| owner.name == s.name && !owner.fields.is_empty()))
        })
    }

    fn from_bindings<'a>(
        bindings: impl Iterator<Item = (&'a str, Option<&'a str>)>,
    ) -> Result<Self, String> {
        let mut by_type: BTreeMap<&str, Vec<Option<&str>>> = BTreeMap::new();
        for (ty, alias) in bindings {
            by_type.entry(ty).or_default().push(alias);
        }
        let mut layout = Self::default();
        for (ty, aliases) in by_type {
            if aliases.len() > 1 {
                let names = layout.replicas.entry(ty.to_owned()).or_default();
                for alias in aliases {
                    let alias = alias.ok_or_else(|| {
                        format!("missing process instance binding for replicated system {ty}")
                    })?;
                    if names
                        .insert(alias.to_owned(), replica_owner(ty, alias))
                        .is_some()
                    {
                        return Err(format!(
                            "duplicate process instance binding {alias} for {ty}"
                        ));
                    }
                }
            }
        }
        Ok(layout)
    }

    pub fn for_verify(block: &IRVerify) -> Result<Self, String> {
        Self::from_bindings(
            block
                .systems
                .iter()
                .map(|s| (s.name.as_str(), s.instance.as_deref())),
        )
    }

    pub fn for_scene(scene: &IRScene) -> Result<Self, String> {
        let layout = Self::from_bindings(
            scene
                .system_aliases
                .iter()
                .map(|(a, t)| (t.as_str(), Some(a.as_str()))),
        )?;
        let mut declared = BTreeMap::new();
        for ty in &scene.systems {
            *declared.entry(ty).or_insert(0) += 1;
        }
        for (ty, count) in declared {
            if count > 1 && layout.replicas.get(ty).map(BTreeMap::len) != Some(count) {
                return Err(format!(
                    "missing process instance bindings for replicated system {ty}"
                ));
            }
        }
        Ok(layout)
    }

    pub(super) fn is_empty(&self) -> bool {
        self.replicas.is_empty()
    }
    pub(super) fn replicated(&self, ty: &str) -> bool {
        self.replicas.contains_key(ty)
    }

    pub(super) fn owner(&self, ty: &str, alias: Option<&str>) -> Result<String, String> {
        match self.replicas.get(ty) {
            None => Ok(ty.to_owned()),
            Some(names) => alias.and_then(|a| names.get(a)).cloned().ok_or_else(|| {
                format!("process call to replicated system {ty} needs a specific receiver")
            }),
        }
    }

    /// Use this same scoped IR when replaying a reported schedule. In particular,
    /// it includes bound replicas that did not take a step in that schedule.
    pub fn execution_ir<'a>(&self, ir: &'a IRProgram) -> Result<Cow<'a, IRProgram>, String> {
        if self.is_empty() {
            return Ok(Cow::Borrowed(ir));
        }
        for ty in self.replicas.keys() {
            if !ir.systems.iter().any(|s| &s.name == ty) {
                return Err(format!("unknown replicated process system {ty}"));
            }
        }
        let mut scoped = ir.clone();
        let systems = std::mem::take(&mut scoped.systems);
        for system in systems {
            if let Some(receivers) = self.replicas.get(&system.name) {
                for owner in receivers.values() {
                    let mut replica = system.clone();
                    replica.name.clone_from(owner);
                    for action in &mut replica.actions {
                        bind_self_calls(&mut action.body, &system.name, owner);
                    }
                    scoped.systems.push(replica);
                }
            } else {
                scoped.systems.push(system);
            }
        }
        Ok(Cow::Owned(scoped))
    }
}

// Within the replica, calls to its own operation resolve to its receiver.
// Cross-type calls still require an unambiguous target in the resulting model.
fn bind_self_calls(actions: &mut [IRAction], ty: &str, owner: &str) {
    for action in actions {
        match action {
            IRAction::CrossCall { system, .. } | IRAction::LetCrossCall { system, .. } => {
                if system == ty {
                    *system = owner.to_owned();
                }
            }
            IRAction::Match { scrutinee, arms } => {
                if let IRActionMatchScrutinee::CrossCall { system, .. } = scrutinee {
                    if system == ty {
                        *system = owner.to_owned();
                    }
                }
                for arm in arms {
                    bind_self_calls(&mut arm.body, ty, owner);
                }
            }
            IRAction::UpdateGroup { ops }
            | IRAction::Choose { ops, .. }
            | IRAction::ForAll { ops, .. } => bind_self_calls(ops, ty, owner),
            IRAction::Apply { .. } | IRAction::Create { .. } | IRAction::ExprStmt { .. } => {}
        }
    }
}

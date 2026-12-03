//! Concrete initial stores for a process scene. Accept bindings only when
//! their slots and initial contents are determined by the scene.
use super::*;
use crate::ir::types::{IRScene, IRSceneEvent};

#[derive(Default)]
pub(super) struct SceneStores {
    capacities: HashMap<String, usize>,
    ranges: HashMap<String, VerifyStoreRange>,
    bindings: HashMap<String, (String, usize)>,
}

impl SceneStores {
    pub(super) fn new(ir: &IRProgram, scene: &IRScene) -> Result<Self, String> {
        if !scene.given_constraints.is_empty() {
            return Err(
                "process scenes do not yet support given constraints overriding initial fields"
                    .into(),
            );
        }
        let mut stores = Self::default();
        // Resource cutoff before allocation. Never truncate a declared store.
        const MAX_SCENE_SLOTS: usize = 4096;
        let mut remaining = MAX_SCENE_SLOTS;
        for store in &scene.stores {
            let slots = usize::try_from(store.hi).map_err(|_| "negative scene store capacity")?;
            remaining = remaining.checked_sub(slots).ok_or_else(|| {
                format!(
                    "process scene exceeds the execution limit of {MAX_SCENE_SLOTS} declared slots"
                )
            })?;
            let floor = usize::try_from(store.lo).map_err(|_| "negative scene store floor")?;
            if floor > slots || !ir.entities.iter().any(|e| e.name == store.entity_type) {
                return Err(format!("invalid scene store {}", store.name));
            }
            if stores
                .capacities
                .insert(store.entity_type.clone(), slots)
                .is_some()
            {
                return Err("process scenes require one store per entity type".into());
            }
            let range = VerifyStoreRange {
                entity_type: store.entity_type.clone(),
                start_slot: 0,
                min_active: floor,
                slot_count: slots,
            };
            if stores.ranges.insert(store.name.clone(), range).is_some() {
                return Err(format!("duplicate scene store {}", store.name));
            }
        }
        let activated = allocate_initial_activations(&stores.ranges, &scene.activations)?;
        stores.bindings = activated.bindings;
        let mut required = activated.active_slots;
        for given in &scene.givens {
            let range = given
                .store_name
                .as_ref()
                .and_then(|s| stores.ranges.get(s))
                .ok_or_else(|| format!("scene binding {} needs a declared store", given.var))?;
            if range.entity_type != given.entity
                || range.slot_count != 1
                || !matches!(
                    given.constraint,
                    IRExpr::Lit {
                        value: LitVal::Bool { value: true },
                        ..
                    }
                )
            {
                return Err("process scene one-bindings require an unconstrained member of a singleton store".into());
            }
            let slot = (given.entity.clone(), 0);
            required.insert(slot.clone());
            if stores.bindings.insert(given.var.clone(), slot).is_some() {
                return Err(format!("duplicate scene binding {}", given.var));
            }
        }
        if stores
            .bindings
            .keys()
            .any(|b| scene.system_aliases.contains_key(b))
        {
            return Err("ambiguous scene entity and system binding".into());
        }
        // All represented slots must be forced active. An unbound optional
        // member could enable another schedule, so picking it inactive would
        // make an existential scene failure unsound.
        for range in stores.ranges.values() {
            if range.min_active != range.slot_count
                && required
                    .iter()
                    .filter(|(ty, _)| ty == &range.entity_type)
                    .count()
                    != range.slot_count
            {
                return Err("process scene store occupancy is not uniquely determined".into());
            }
        }
        for event in &scene.events {
            stores.check_wiring(ir, &event.system, event)?;
        }
        Ok(stores)
    }

    pub(super) fn argument(&self, expr: &IRExpr) -> Option<op::WitnessValue> {
        if let IRExpr::Var { name, .. } = expr {
            let (entity, slot) = self.bindings.get(name)?;
            return Some(op::WitnessValue::SlotRef(op::EntitySlotRef::new(
                entity, *slot,
            )));
        }
        None
    }

    fn check_wiring(
        &self,
        ir: &IRProgram,
        owner: &str,
        event: &IRSceneEvent,
    ) -> Result<(), String> {
        if self.ranges.is_empty() && event.store_bindings.is_empty() {
            return Ok(());
        }
        let system = ir
            .systems
            .iter()
            .find(|s| s.name == owner)
            .ok_or("unknown scene system")?;
        for (formal, actual) in &event.store_bindings {
            let param = system
                .store_params
                .iter()
                .find(|p| &p.name == formal)
                .ok_or("unknown scene store parameter")?;
            let range = self
                .ranges
                .get(actual)
                .ok_or("unknown scene store argument")?;
            if param.entity_type != range.entity_type {
                return Err(format!(
                    "scene store {actual} cannot supply parameter {formal}"
                ));
            }
        }
        for param in &system.store_params {
            if event
                .store_bindings
                .iter()
                .filter(|(name, _)| name == &param.name)
                .count()
                != 1
            {
                return Err(format!(
                    "process scene needs explicit wiring for store parameter {}",
                    param.name
                ));
            }
        }
        Ok(())
    }

    pub(super) fn model<'a>(
        &self,
        ir: &'a IRProgram,
        fallback_slots: usize,
    ) -> Result<(ExplicitModel<'a>, ExplicitState), String> {
        let (mut model, mut state) =
            process_model_with_store_capacities(ir, fallback_slots, &self.capacities)?;
        for (ty, &capacity) in &self.capacities {
            let index = model.entity_indices[ty];
            let spec = &model.entity_specs[index];
            for slot in 0..capacity {
                let values = spec
                    .fields
                    .iter()
                    .map(|field| {
                        if field.initial_constraint.is_some()
                            || (field.default.is_none() && !field.is_identity)
                            || matches!(field.ty, IRType::Refinement { .. })
                        {
                            return Err(format!(
                                "process scenes require a concrete initial value for {ty}.{}",
                                field.name
                            ));
                        }
                        entity_field_default_value(field, ty, slot)
                    })
                    .collect::<Result<Vec<_>, String>>()?;
                state.entity_slots[index][slot] = ExplicitEntitySlotState {
                    active: true,
                    values,
                };
            }
        }
        for (name, (ty, slot)) in &self.bindings {
            model.initial_slot_locals.insert(
                name.clone(),
                ExplicitSlotBinding {
                    entity_index: model.entity_indices[ty],
                    slot: *slot,
                },
            );
        }
        model.store_ranges.clone_from(&self.ranges);
        Ok((model, state))
    }
}

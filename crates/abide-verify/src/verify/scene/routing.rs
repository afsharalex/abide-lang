//! Scene activation support checks shared by backend entry points.
use super::{IRProgram, IRScene, VerificationResult};

/// Until target-store and scene-instance wiring survive lowering, activation
/// of an entity with several declared stores cannot be encoded faithfully.
/// Inspect potentially firing events only; this is a structural support check,
/// not a claim that any particular branch or guard is reachable.
pub(in crate::verify) fn unsupported_activation_routing(
    ir: &IRProgram,
    scene: &IRScene,
) -> Option<VerificationResult> {
    use crate::ir::types::Cardinality;
    for event in &scene.events {
        if matches!(&event.cardinality, Cardinality::Named(name) if name == "no")
            || matches!(event.cardinality, Cardinality::Exact { exactly: 0 })
        {
            continue;
        }
        let Some(system) = ir.systems.iter().find(|system| system.name == event.system) else {
            // Existing event validation reports missing systems and commands.
            continue;
        };
        for step in system
            .actions
            .iter()
            .filter(|step| step.name == event.event)
        {
            for entity in super::scan_event_creates(&step.body, &ir.systems) {
                let stores = scene
                    .stores
                    .iter()
                    .filter(|store| store.entity_type == entity)
                    .map(|store| store.name.as_str())
                    .collect::<Vec<_>>();
                if stores.len() > 1 {
                    return Some(VerificationResult::SceneUnknown {
                        name: scene.name.clone(),
                        reason: format!("unsupported scene activation routing: `{}::{}` may create `{entity}`, which has multiple stores ({}); target-store activation is not yet supported for this scene",
                            event.system, event.event, stores.join(", ")),
                        span: scene.span,
                        file: scene.file.clone(),
                    });
                }
            }
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn activation_routing_precheck_reports_ambiguous_entity_and_stores() {
        let ir = crate::verify::tests::lower_source_file(
            "routing.ab",
            r"
module T
entity Item { present: bool = true }
system Items(left: Store<Item>, right: Store<Item>) {
  command add() { create Item in left {} }
}
scene blocked {
  given { store left: Item[0] store right: Item[0..1]
    let sys = Items { left: left, right: right } }
  when { sys.add() }
  then { assert true }
}
",
        );
        let scene = &ir.scenes[0];
        let result = unsupported_activation_routing(&ir, scene);
        assert!(
            matches!(result, Some(VerificationResult::SceneUnknown { reason, span, file, .. })
            if reason.contains("Item") && reason.contains("left") && reason.contains("right")
                && span == scene.span && file == scene.file)
        );
    }
}

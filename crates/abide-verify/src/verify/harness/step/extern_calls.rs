use super::*;
use std::collections::BTreeSet;

type Calls = BTreeSet<(String, String)>;

/// The SMT observation model has one argument tuple per extern command/step.
/// Check source occurrences before encoding: legacy observation vectors also
/// contain alternative outcomes and chosen slots, so their length is not a
/// call count. This deliberately ignores guard feasibility and conservatively
/// rejects a potential repeat, even when both calls have equal arguments.
pub(super) fn validate_extern_calls(
    actions: &[IRAction],
    systems: &[IRSystem],
    extern_systems: &HashSet<String>,
    slots: impl Fn(&str) -> usize,
) -> Result<(), String> {
    if extern_systems.is_empty() {
        return Ok(());
    }
    Validator {
        systems,
        extern_systems,
        slots: &slots,
        stack: Calls::new(),
    }
    .sequence(actions)
    .map(|_| ())
}

struct Validator<'a> {
    systems: &'a [IRSystem],
    extern_systems: &'a HashSet<String>,
    slots: &'a dyn Fn(&str) -> usize,
    stack: Calls,
}

fn repeated((system, command): &(String, String)) -> String {
    format!("repeated extern call to {system}::{command} in one atomic step is unsupported")
}

fn append_calls(seen: &mut Calls, next: Calls) -> Result<(), String> {
    for call in next {
        if !seen.insert(call.clone()) {
            return Err(repeated(&call));
        }
    }
    Ok(())
}

impl Validator<'_> {
    fn sequence(&mut self, actions: &[IRAction]) -> Result<Calls, String> {
        let mut seen = Calls::new();
        for action in actions {
            let calls = match action {
                IRAction::UpdateGroup { ops } => self.sequence(ops)?,
                IRAction::CrossCall {
                    system, command, ..
                }
                | IRAction::LetCrossCall {
                    system, command, ..
                } => self.call(system, command)?,
                IRAction::Choose { entity, ops, .. } | IRAction::ForAll { entity, ops, .. } => {
                    let slots = (self.slots)(entity);
                    if slots == 0 {
                        continue;
                    }
                    let calls = self.sequence(ops)?;
                    if matches!(action, IRAction::ForAll { .. }) && slots > 1 {
                        if let Some(call) = calls.first() {
                            return Err(repeated(call));
                        }
                    }
                    calls
                }
                IRAction::Match { scrutinee, arms } => {
                    let mut calls = match scrutinee {
                        crate::ir::types::IRActionMatchScrutinee::CrossCall {
                            system,
                            command,
                            ..
                        } => self.call(system, command)?,
                        crate::ir::types::IRActionMatchScrutinee::Var { .. } => Calls::new(),
                    };
                    let mut alternatives = Calls::new();
                    for arm in arms {
                        alternatives.extend(self.sequence(&arm.body)?);
                    }
                    append_calls(&mut calls, alternatives)?;
                    calls
                }
                IRAction::Create { .. } | IRAction::Apply { .. } | IRAction::ExprStmt { .. } => {
                    Calls::new()
                }
            };
            append_calls(&mut seen, calls)?;
        }
        Ok(seen)
    }

    fn call(&mut self, system: &str, command: &str) -> Result<Calls, String> {
        let key = (system.to_owned(), command.to_owned());
        if self.extern_systems.contains(system) {
            // May clauses describe alternatives for this single invocation.
            return Ok(Calls::from([key]));
        }
        if !self.stack.insert(key.clone()) {
            return Err(format!("cannot determine extern call multiplicity through recursive command {system}::{command}"));
        }
        let mut alternatives = Calls::new();
        if let Some(target) = self.systems.iter().find(|target| target.name == system) {
            for outcome in target
                .actions
                .iter()
                .filter(|outcome| outcome.name == command)
            {
                alternatives.extend(self.sequence(&outcome.body)?);
            }
        }
        self.stack.remove(&key);
        Ok(alternatives)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn call(value: i64) -> IRAction {
        IRAction::CrossCall {
            system: "Gateway".to_owned(),
            command: "first".to_owned(),
            args: vec![IRExpr::Lit {
                ty: IRType::Int,
                value: LitVal::Int { value },
                span: None,
            }],
        }
    }

    fn check(actions: &[IRAction], slots: usize) -> Result<(), String> {
        validate_extern_calls(actions, &[], &HashSet::from(["Gateway".to_owned()]), |_| {
            slots
        })
    }

    #[test]
    fn repeated_extern_calls_reject_equal_and_different_arguments() {
        for second in [1, 2] {
            let error = check(&[call(1), call(second)], 1).unwrap_err();
            assert!(
                error.contains("repeated extern call to Gateway::first"),
                "{error}"
            );
        }
    }

    #[test]
    fn forall_rejects_potential_repetition_but_allows_one_slot() {
        let actions = [IRAction::ForAll {
            var: "r".to_owned(),
            entity: "Request".to_owned(),
            ops: vec![call(1)],
        }];
        assert!(check(&actions, 0).is_ok());
        assert!(check(&actions, 1).is_ok());
        assert!(check(&actions, 2)
            .unwrap_err()
            .contains("repeated extern call"));
    }

    #[test]
    fn choose_alternatives_do_not_multiply_calls_but_body_repetition_does() {
        let choose = |ops| IRAction::Choose {
            var: "r".to_owned(),
            entity: "Request".to_owned(),
            filter: Box::new(IRExpr::Lit {
                ty: IRType::Bool,
                value: LitVal::Bool { value: true },
                span: None,
            }),
            ops,
        };
        assert!(check(&[choose(vec![call(1)])], 2).is_ok());
        assert!(check(&[choose(vec![call(1), call(2)])], 2)
            .unwrap_err()
            .contains("repeated extern call"));
    }

    #[test]
    fn ordinary_command_alternatives_count_once_but_two_invocations_repeat() {
        let outcome = IRSystemAction {
            body_kind: abide_core::operation::OperationBodyKind::Atomic,
            preconditions: Vec::new(),
            param_domains: Vec::new(),
            postcondition: None,
            name: "forward".to_owned(),
            params: vec![],
            guard: IRExpr::Lit {
                ty: IRType::Bool,
                value: LitVal::Bool { value: true },
                span: None,
            },
            body: vec![call(1)],
            return_expr: None,
        };
        let systems = [IRSystem {
            name: "Relay".to_owned(),
            store_params: vec![],
            fields: vec![],
            entities: vec![],
            commands: vec![],
            actions: vec![outcome.clone(), outcome],
            fsm_decls: vec![],
            derived_fields: vec![],
            invariants: vec![],
            queries: vec![],
            preds: vec![],
            let_bindings: vec![],
            procs: vec![],
        }];
        let forward = IRAction::CrossCall {
            system: "Relay".to_owned(),
            command: "forward".to_owned(),
            args: vec![],
        };
        let externs = HashSet::from(["Gateway".to_owned()]);
        assert!(
            validate_extern_calls(std::slice::from_ref(&forward), &systems, &externs, |_| 1)
                .is_ok()
        );
        assert!(
            validate_extern_calls(&[forward.clone(), forward], &systems, &externs, |_| 1)
                .unwrap_err()
                .contains("repeated extern call")
        );
    }

    #[test]
    fn match_arms_are_alternatives_but_scrutinee_call_is_sequential() {
        use crate::ir::types::{IRActionMatchArm, IRActionMatchScrutinee, IRPattern};
        let arms = vec![
            IRActionMatchArm {
                pattern: IRPattern::PWild,
                guard: None,
                body: vec![call(1)]
            };
            2
        ];
        let actions = [IRAction::Match {
            scrutinee: IRActionMatchScrutinee::Var {
                name: "value".to_owned(),
            },
            arms: arms.clone(),
        }];
        assert!(check(&actions, 1).is_ok());
        let actions = [IRAction::Match {
            scrutinee: IRActionMatchScrutinee::CrossCall {
                system: "Gateway".to_owned(),
                command: "first".to_owned(),
                args: vec![],
            },
            arms,
        }];
        assert!(check(&actions, 1)
            .unwrap_err()
            .contains("repeated extern call"));
    }
}

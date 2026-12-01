//! Two-state operation postconditions (DDR-064, 2026-12-01).
//!
//! In a command or entity action `ensures`, a bare shared field reads its value
//! at admission and a primed field its value at actual completion, uniformly.
//! A postcondition is an obligation over the behavior the body generates; no
//! route may conjoin it to the transition relation.

use crate::ir::types::{IRExpr, IRProgram};
use std::collections::HashSet;

/// Reject primed forms whose meaning is not the decided one: only `field'`
/// for a shared field of the operation's own owner is supported.
pub(super) fn validate(ir: &IRProgram) -> Result<(), String> {
    for entity in &ir.entities {
        let fields: HashSet<&str> = entity.fields.iter().map(|f| f.name.as_str()).collect();
        for action in &entity.transitions {
            if let Some(post) = &action.postcondition {
                check(post, &fields, &entity.name, &action.name)?;
            }
        }
    }
    for system in &ir.systems {
        let fields: HashSet<&str> = system.fields.iter().map(|f| f.name.as_str()).collect();
        for action in &system.actions {
            if let Some(post) = &action.postcondition {
                check(post, &fields, &system.name, &action.name)?;
            }
        }
    }
    Ok(())
}

fn check(expr: &IRExpr, fields: &HashSet<&str>, owner: &str, op: &str) -> Result<(), String> {
    if let IRExpr::Prime { expr: inner, .. } = expr {
        return match inner.as_ref() {
            IRExpr::Var { name, .. } if fields.contains(name.as_str()) => Ok(()),
            _ => Err(format!(
                "operation postcondition of '{owner}::{op}' uses an unsupported primed form; \
                 only `field'` for a field of '{owner}' denotes its completion value"
            )),
        };
    }
    let mut result = Ok(());
    super::summaries::for_each_child(expr, &mut |child| {
        if result.is_ok() {
            result = check(child, fields, owner, op);
        }
    });
    result
}

/// Local name carrying `field`'s completion value during evaluation.
pub(super) fn post_local(field: &str) -> String {
    format!("{field}'")
}

/// Rewrite every validated `field'` into the local [`post_local`]`(field)`.
///
/// An evaluator that binds admission values for bare names and completion
/// values for these locals then evaluates the two-state meaning. The rewrite
/// works on the serialized tagged form, so it covers every expression variant
/// by construction; only `Prime(Var)` nodes change. Returns the primed fields.
pub(super) fn split_states(expr: &IRExpr) -> Result<(IRExpr, Vec<String>), String> {
    fn rewrite(value: &mut serde_json::Value, fields: &mut Vec<String>) {
        let primed_var = value
            .get("tag")
            .filter(|tag| tag.as_str() == Some("Prime"))
            .and_then(|_| value.get("expr"))
            .filter(|inner| inner.get("tag").and_then(|t| t.as_str()) == Some("Var"))
            .cloned();
        if let Some(mut var) = primed_var {
            if let Some(name) = var.get("name").and_then(|n| n.as_str()).map(str::to_owned) {
                var["name"] = serde_json::Value::String(post_local(&name));
                fields.push(name);
                *value = var;
                return;
            }
        }
        match value {
            serde_json::Value::Object(map) => map.values_mut().for_each(|v| rewrite(v, fields)),
            serde_json::Value::Array(items) => items.iter_mut().for_each(|v| rewrite(v, fields)),
            _ => {}
        }
    }
    let mut value = serde_json::to_value(expr).map_err(|error| error.to_string())?;
    let mut fields = Vec::new();
    rewrite(&mut value, &mut fields);
    let expr = serde_json::from_value(value).map_err(|error| error.to_string())?;
    fields.sort();
    fields.dedup();
    Ok((expr, fields))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn split_states_separates_completion_from_admission_reads() {
        let ir = crate::verify::tests::lower_source_file(
            "split.ab",
            "entity A { b: int = 0; action w(n: int) ensures b' + n == b = { b' = b - n; } }",
        );
        let post = ir.entities[0].transitions[0]
            .postcondition
            .as_ref()
            .unwrap();
        let (split, primed) = split_states(post).unwrap();
        assert_eq!(primed, vec!["b".to_owned()]);
        let rendered = format!("{split:?}");
        assert!(rendered.contains("\"b'\""), "{rendered}");
        assert!(!rendered.contains("Prime"), "{rendered}");
        // The bare `b` (admission) is untouched.
        assert!(rendered.contains("name: \"b\""), "{rendered}");
        validate(&ir).unwrap();
    }

    #[test]
    fn unsupported_primed_forms_are_diagnosed() {
        let ir = crate::verify::tests::lower_source_file(
            "bad.ab",
            "entity A { b: int = 0; action w(n: int) ensures n' == n = { b' = b - n; } }",
        );
        let reason = validate(&ir).unwrap_err();
        assert!(reason.contains("unsupported primed form"), "{reason}");
    }
}

//! Constructor record well-formedness validation.

use std::collections::HashSet;

use super::super::error::{ElabError, ErrorKind};
use super::super::types::{EExpr, Ty, VariantFieldsMap};

/// Validate constructor fields and collection update types at one expression.
/// The caller owns traversal so every expression is checked exactly once.
pub(super) fn check_ctor_record_node(
    expr: &EExpr,
    variant_fields: &VariantFieldsMap,
    errors: &mut Vec<ElabError>,
) {
    match expr {
        EExpr::CtorRecord(ty, qual, ctor_name, fields, span) => {
            // Find the declared fields for this constructor.
            // Type-directed resolution priority:
            // 1. Qualifier (@Enum::Ctor) — most specific
            // 2. Resolved type (Ty::Enum) — set during resolution
            // 3. Global search — fallback for unresolved types
            let mut declared: Option<&[(String, Ty)]> = None;
            let mut enum_name_found: Option<&str> = None;

            // Determine which enum to search
            let target_enum: Option<&str> = if let Some(q) = qual {
                Some(q.as_str())
            } else if let Ty::Enum(en, _) = ty {
                Some(en.as_str())
            } else {
                None
            };

            if let Some(target) = target_enum {
                // Scoped search: only check the target enum
                if let Some(variants) = variant_fields.get(target) {
                    for (vname, vfields) in variants {
                        if vname == ctor_name {
                            declared = Some(vfields);
                            enum_name_found = Some(target);
                            break;
                        }
                    }
                }
            } else {
                // Global search fallback — find all enums with this constructor,
                // then disambiguate by field names to avoid nondeterministic
                // HashMap iteration order.
                let user_field_names: Vec<&str> = fields.iter().map(|(n, _)| n.as_str()).collect();

                // Collect ALL enums that have a constructor with this name
                let mut all_matches: Vec<(&str, &[(String, Ty)])> = Vec::new();
                for (ename, variants) in variant_fields {
                    for (vname, vfields) in variants {
                        if vname == ctor_name {
                            all_matches.push((ename.as_str(), vfields.as_slice()));
                        }
                    }
                }

                match all_matches.as_slice() {
                    // Unique constructor name — use it (validates unknown fields)
                    [single] => {
                        declared = Some(single.1);
                        enum_name_found = Some(single.0);
                    }
                    // Ambiguous: disambiguate by field names
                    [_, ..] => {
                        let field_matched: Vec<_> = all_matches
                            .iter()
                            .filter(|(_, vfields)| {
                                let decl_names: Vec<&str> =
                                    vfields.iter().map(|(n, _)| n.as_str()).collect();
                                user_field_names.iter().all(|f| decl_names.contains(f))
                            })
                            .collect();
                        if field_matched.len() == 1 {
                            declared = Some(field_matched[0].1);
                            enum_name_found = Some(field_matched[0].0);
                        } else {
                            // Genuinely ambiguous — reject and require qualification
                            let mut enum_names: Vec<&str> =
                                all_matches.iter().map(|(n, _)| *n).collect();
                            enum_names.sort_unstable();
                            let mut err = ElabError::new(
                                ErrorKind::AmbiguousRef,
                                format!(
                                    "ambiguous constructor '{ctor_name}' — found in enums: {}",
                                    enum_names.join(", "),
                                ),
                                ctor_name.clone(),
                            );
                            err.span = *span;
                            err.help = Some(crate::messages::HELP_AMBIGUOUS_CTOR.into());
                            errors.push(err);
                            return;
                        }
                    }
                    [] => {}
                }
            }
            let Some(declared_fields) = declared else {
                // Constructor not found in any known variant_fields — could be
                // a fieldless enum (not in variant_fields map) or genuinely unknown.
                // Skip — the verifier will catch this if verification runs.
                return;
            };
            let enum_name = enum_name_found.unwrap_or("?");
            let decl_names: Vec<&str> = declared_fields.iter().map(|(n, _)| n.as_str()).collect();

            // Check for unknown fields
            for (field_name, _) in fields {
                if !decl_names.contains(&field_name.as_str()) {
                    let mut err = ElabError::new(
                        ErrorKind::TypeMismatch,
                        format!(
                            "unknown field '{field_name}' in constructor '{ctor_name}' \
                             of '{enum_name}' — declared fields: {}",
                            decl_names.join(", ")
                        ),
                        ctor_name.clone(),
                    );
                    err.span = *span;
                    errors.push(err);
                }
            }

            // Check for duplicates
            let mut seen = HashSet::new();
            for (field_name, _) in fields {
                if !seen.insert(field_name.as_str()) {
                    let mut err = ElabError::new(
                        ErrorKind::DuplicateDecl,
                        format!("duplicate field '{field_name}' in constructor '{ctor_name}'"),
                        ctor_name.clone(),
                    );
                    err.span = *span;
                    errors.push(err);
                }
            }

            // Check arity
            let user_names: Vec<&str> = fields.iter().map(|(n, _)| n.as_str()).collect();
            let missing: Vec<&str> = decl_names
                .iter()
                .filter(|d| !user_names.contains(d))
                .copied()
                .collect();
            if !missing.is_empty() {
                let mut err = ElabError::new(
                    ErrorKind::TypeMismatch,
                    format!(
                        "constructor '{ctor_name}' of '{enum_name}' requires {} \
                         field(s) but got {} — missing: {}",
                        decl_names.len(),
                        fields.len(),
                        missing.join(", ")
                    ),
                    ctor_name.clone(),
                );
                err.span = *span;
                errors.push(err);
            }
        }
        EExpr::MapUpdate(_, m, k, v, span) => {
            let base = m.ty();
            let mut base = &base;
            while let Ty::Alias(_, inner) | Ty::Refinement(inner, _) = base {
                base = inner;
            }
            let mut report = |message| {
                let mut error =
                    ElabError::new(ErrorKind::TypeMismatch, message, "collection update");
                error.span = *span;
                errors.push(error);
            };
            let membership = Ty::Builtin(super::super::types::BuiltinTy::Bool);
            let types = match base {
                Ty::Seq(element) => Some((
                    Ty::Builtin(super::super::types::BuiltinTy::Int),
                    element.as_ref(),
                )),
                Ty::Map(key, value) => Some((key.as_ref().clone(), value.as_ref())),
                Ty::Set(element) => Some((element.as_ref().clone(), &membership)),
                Ty::Record(..) => {
                    report("record update selector must be a field name".to_owned());
                    None
                }
                _ => {
                    report("bracket update requires a map, sequence, set, or record".to_owned());
                    None
                }
            };
            if let Some((key, value)) = types {
                for (label, expected, expr) in [("index", &key, k), ("value", value, v)] {
                    if !super::types_compatible(expected, &expr.ty()) {
                        report(format!(
                            "update {label} expects {}, found {}",
                            expected.name(),
                            expr.ty().name()
                        ));
                    }
                }
            }
        }
        EExpr::StructCtor(ty, name, fields, span) => {
            check_struct_fields(ty, name, fields, *span, errors);
        }
        _ => {}
    }
}

fn check_struct_fields(
    ty: &Ty,
    name: &str,
    fields: &[(String, EExpr)],
    span: Option<crate::span::Span>,
    errors: &mut Vec<ElabError>,
) {
    let mut report = |message| {
        let mut error = ElabError::new(ErrorKind::TypeMismatch, message, name);
        error.span = span;
        errors.push(error);
    };
    let Ty::Record(_, declared) = ty else {
        report(format!("unknown struct constructor `{name}`"));
        return;
    };
    let mut seen = HashSet::new();
    for (field, value) in fields {
        if !seen.insert(field) {
            report(format!(
                "duplicate field `{field}` in struct constructor `{name}`"
            ));
        }
        if let Some((_, expected)) = declared.iter().find(|(key, _)| key == field) {
            if !super::types_compatible(expected, &value.ty()) {
                report(format!(
                    "field `{field}` in struct constructor `{name}` expects {}, found {}",
                    expected.name(),
                    value.ty().name()
                ));
            }
        } else {
            report(format!(
                "unknown field `{field}` in struct constructor `{name}`"
            ));
        }
    }
    for (field, _) in declared {
        if !seen.contains(field) {
            report(format!(
                "missing field `{field}` in struct constructor `{name}`"
            ));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::elab::types::{
        BuiltinTy, EEventAction, EMatchArm, EMatchScrutinee, EPattern, Literal,
    };

    fn int_lit(value: i64) -> EExpr {
        EExpr::Lit(Ty::Builtin(BuiltinTy::Int), Literal::Int(value), None)
    }

    fn bool_lit(value: bool) -> EExpr {
        EExpr::Lit(Ty::Builtin(BuiltinTy::Bool), Literal::Bool(value), None)
    }

    fn variant_fields() -> VariantFieldsMap {
        VariantFieldsMap::from([
            (
                "Result".to_string(),
                vec![
                    (
                        "Ok".to_string(),
                        vec![
                            ("value".to_string(), Ty::Builtin(BuiltinTy::Int)),
                            ("code".to_string(), Ty::Builtin(BuiltinTy::Int)),
                        ],
                    ),
                    (
                        "Err".to_string(),
                        vec![("message".to_string(), Ty::Builtin(BuiltinTy::String))],
                    ),
                ],
            ),
            (
                "Other".to_string(),
                vec![(
                    "Ok".to_string(),
                    vec![("reason".to_string(), Ty::Builtin(BuiltinTy::String))],
                )],
            ),
            (
                "Left".to_string(),
                vec![(
                    "Shared".to_string(),
                    vec![("a".to_string(), Ty::Builtin(BuiltinTy::Int))],
                )],
            ),
            (
                "Right".to_string(),
                vec![(
                    "Shared".to_string(),
                    vec![("b".to_string(), Ty::Builtin(BuiltinTy::Bool))],
                )],
            ),
        ])
    }

    fn ctor(ty: Ty, qual: Option<&str>, name: &str, fields: Vec<(&str, EExpr)>) -> EExpr {
        EExpr::CtorRecord(
            ty,
            qual.map(str::to_string),
            name.to_string(),
            fields
                .into_iter()
                .map(|(field, expr)| (field.to_string(), expr))
                .collect(),
            Some(crate::span::Span { start: 1, end: 2 }),
        )
    }

    fn check_ctor_records_in_expr(
        expr: &EExpr,
        variants: &VariantFieldsMap,
        errors: &mut Vec<ElabError>,
    ) {
        crate::elab::resolve::validate::walk_expr(expr, &mut |node| {
            check_ctor_record_node(node, variants, errors);
        });
    }

    fn collect_ctor_errors(expr: &EExpr) -> Vec<ElabError> {
        let mut errors = Vec::new();
        check_ctor_records_in_expr(expr, &variant_fields(), &mut errors);
        errors
    }

    #[test]
    fn uniform_update_rejects_wrong_index_and_element_types_before_encoding() {
        let ty = Ty::Seq(Box::new(Ty::Builtin(BuiltinTy::Int)));
        let update = EExpr::MapUpdate(
            ty.clone(),
            Box::new(EExpr::Var(ty, "xs".to_owned(), None)),
            Box::new(bool_lit(true)),
            Box::new(bool_lit(false)),
            None,
        );
        let errors = collect_ctor_errors(&update);
        assert_eq!(
            errors.len(),
            2,
            "index and value must both be checked: {errors:?}"
        );
    }

    #[test]
    fn set_update_checks_element_key_and_boolean_membership_value() {
        let ty = Ty::Set(Box::new(Ty::Builtin(BuiltinTy::Int)));
        let update = |key, value| {
            EExpr::MapUpdate(
                ty.clone(),
                Box::new(EExpr::Var(ty.clone(), "members".to_owned(), None)),
                Box::new(key),
                Box::new(value),
                None,
            )
        };
        for present in [true, false] {
            let errors = collect_ctor_errors(&update(int_lit(3), bool_lit(present)));
            assert!(errors.is_empty(), "{errors:?}");
        }
        let errors = collect_ctor_errors(&update(bool_lit(true), int_lit(3)));
        assert_eq!(errors.len(), 2, "{errors:?}");
        assert!(errors
            .iter()
            .any(|e| e.message.contains("update index expects int")));
        assert!(errors
            .iter()
            .any(|e| e.message.contains("update value expects bool")));
    }

    #[test]
    fn immutable_struct_constructor_validates_named_field_values() {
        let ty = Ty::Record(
            "Point".to_owned(),
            vec![("x".to_owned(), Ty::Builtin(BuiltinTy::Int))],
        );
        let valid = EExpr::StructCtor(
            ty.clone(),
            "Point".to_owned(),
            vec![("x".to_owned(), int_lit(7))],
            None,
        );
        assert!(collect_ctor_errors(&valid).is_empty());
        for fields in [
            vec![],
            vec![("x".to_owned(), bool_lit(true))],
            vec![("y".to_owned(), int_lit(7))],
            vec![("x".to_owned(), int_lit(7)), ("x".to_owned(), int_lit(8))],
        ] {
            assert!(!collect_ctor_errors(&EExpr::StructCtor(
                ty.clone(),
                "Point".to_owned(),
                fields,
                None
            ))
            .is_empty());
        }
    }

    #[test]
    fn ctor_record_checker_validates_scoped_typed_global_and_ambiguous_records() {
        let typed_ok = ctor(
            Ty::Enum(
                "Result".to_string(),
                vec!["Ok".to_string(), "Err".to_string()],
            ),
            None,
            "Ok",
            vec![("value", int_lit(1)), ("code", int_lit(200))],
        );
        assert!(collect_ctor_errors(&typed_ok).is_empty());

        let scoped_ok = ctor(
            Ty::Error,
            Some("Other"),
            "Ok",
            vec![(
                "reason",
                EExpr::Lit(
                    Ty::Builtin(BuiltinTy::String),
                    Literal::Str("x".to_string()),
                    None,
                ),
            )],
        );
        assert!(collect_ctor_errors(&scoped_ok).is_empty());

        let disambiguated = ctor(Ty::Error, None, "Shared", vec![("b", bool_lit(true))]);
        assert!(collect_ctor_errors(&disambiguated).is_empty());

        let ambiguous = ctor(Ty::Error, None, "Shared", vec![]);
        let ambiguous_errors = collect_ctor_errors(&ambiguous);
        assert_eq!(ambiguous_errors.len(), 1);
        assert_eq!(ambiguous_errors[0].kind, ErrorKind::AmbiguousRef);

        let unknown = ctor(
            Ty::Enum(
                "Result".to_string(),
                vec!["Ok".to_string(), "Err".to_string()],
            ),
            None,
            "Ok",
            vec![("extra", int_lit(1))],
        );
        let unknown_errors = collect_ctor_errors(&unknown);
        assert!(unknown_errors
            .iter()
            .any(|error| error.message.contains("unknown field 'extra'")));
        assert!(unknown_errors
            .iter()
            .any(|error| error.message.contains("missing")));

        let duplicate = ctor(
            Ty::Enum(
                "Result".to_string(),
                vec!["Ok".to_string(), "Err".to_string()],
            ),
            None,
            "Ok",
            vec![
                ("value", int_lit(1)),
                ("value", int_lit(2)),
                ("code", int_lit(3)),
            ],
        );
        let duplicate_errors = collect_ctor_errors(&duplicate);
        assert_eq!(duplicate_errors.len(), 1);
        assert_eq!(duplicate_errors[0].kind, ErrorKind::DuplicateDecl);

        let missing = ctor(
            Ty::Enum(
                "Result".to_string(),
                vec!["Ok".to_string(), "Err".to_string()],
            ),
            None,
            "Ok",
            vec![("value", int_lit(1))],
        );
        let missing_errors = collect_ctor_errors(&missing);
        assert_eq!(missing_errors.len(), 1);
        assert!(missing_errors[0].message.contains("missing: code"));

        let unknown_ctor = ctor(Ty::Error, None, "NotKnown", vec![("field", int_lit(1))]);
        assert!(collect_ctor_errors(&unknown_ctor).is_empty());
    }

    #[test]
    fn ctor_record_checker_recurses_into_struct_constructors_and_event_actions() {
        let nested_bad = ctor(
            Ty::Enum(
                "Result".to_string(),
                vec!["Ok".to_string(), "Err".to_string()],
            ),
            None,
            "Ok",
            vec![("extra", int_lit(1))],
        );
        let struct_expr = EExpr::StructCtor(
            Ty::Error,
            "Payload".to_string(),
            vec![("inner".to_string(), nested_bad.clone())],
            Some(crate::span::Span { start: 3, end: 4 }),
        );
        let struct_errors = collect_ctor_errors(&struct_expr);
        assert!(struct_errors
            .iter()
            .any(|error| error.message.contains("struct constructor")));
        assert!(struct_errors
            .iter()
            .any(|error| error.message.contains("unknown field 'extra'")));

        let event_action = EEventAction::Choose(
            "x".to_string(),
            Ty::Builtin(BuiltinTy::Int),
            nested_bad.clone(),
            vec![
                EEventAction::Create(
                    "Ticket".to_string(),
                    None,
                    vec![("status".to_string(), nested_bad.clone())],
                ),
                EEventAction::Match(
                    EMatchScrutinee::CrossCall(
                        "Sys".to_string(),
                        "cmd".to_string(),
                        vec![nested_bad.clone()],
                    ),
                    vec![EMatchArm {
                        pattern: EPattern::Wild,
                        guard: Some(nested_bad.clone()),
                        body: vec![EEventAction::Apply(
                            nested_bad.clone(),
                            "advance".to_string(),
                            vec![nested_bad.clone()],
                            vec![nested_bad],
                        )],
                    }],
                ),
            ],
        );
        let mut action_errors = Vec::new();
        crate::elab::resolve::validate::walk_event_action(&event_action, &mut |node| {
            check_ctor_record_node(node, &variant_fields(), &mut action_errors);
        });
        assert!(
            action_errors.len() >= 6,
            "expected constructor errors from guard, create, match arg, arm guard, target, refs, and args: {action_errors:?}"
        );
    }
}

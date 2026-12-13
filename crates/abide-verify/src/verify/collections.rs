//! Shared finite collection encoding helpers for verifier backends.

use std::collections::HashSet;

use crate::ir::types::{IRExpr, IRType};
use crate::verify::smt::{self, SmtValue};

/// Compare optional cells on a finite source key domain, or constrain raw
/// array support when a map domain must be a subset of a finite literal.
pub(super) fn finite_map_predicate(
    variants: &super::context::VariantMap,
    expr: &IRExpr,
    mut encode: impl FnMut(&IRExpr) -> Result<SmtValue, String>,
) -> Result<Option<smt::Bool>, String> {
    let IRExpr::BinOp {
        op, left, right, ..
    } = expr
    else {
        return Ok(None);
    };
    if matches!(op.as_str(), "OpEq" | "OpNEq") {
        let Some(IRType::Map { key, .. }) = super::property::expr_type(left) else {
            return Ok(None);
        };
        let Some(keys) = super::harness::enum_map_keys(variants, key)? else {
            return Ok(None);
        };
        let lhs = encode(left)?;
        let rhs = encode(right)?;
        let (a, b) = (lhs.as_array()?, rhs.as_array()?);
        let cells: Vec<_> = keys
            .iter()
            .map(|k| {
                let index = k.to_dynamic();
                smt::dynamic_eq(&a.select(&index), &b.select(&index))
            })
            .collect();
        let equal = smt::bool_and(&cells.iter().collect::<Vec<_>>());
        return Ok(Some(if op == "OpEq" {
            equal
        } else {
            smt::bool_not(&equal)
        }));
    }
    if op != "OpSetSubset" {
        return Ok(None);
    }
    let (IRExpr::UnOp { op, operand, .. }, IRExpr::SetLit { elements, .. }) = (&**left, &**right)
    else {
        return Ok(None);
    };
    if op != "OpMapDomain" {
        return Ok(None);
    }
    let Some(IRType::Map { key, value }) = super::property::expr_type(operand) else {
        return Ok(None);
    };
    let map = encode(operand)?;
    let keys = elements.iter().map(encode).collect::<Result<Vec<_>, _>>()?;
    smt::map_supported_at(&map, key, value, &keys).map(Some)
}

pub(super) fn encode_transition_sequence(
    op: &str,
    seq: &SmtValue,
    arg: &SmtValue,
    source: &IRExpr,
) -> Result<SmtValue, String> {
    encode_sequence_operation(op, seq, arg, super::property::expr_type(source), |valid| {
        super::call_domains::record(valid, super::call_domains::SLICE_DOMAIN.to_owned());
        Ok(())
    })
}

pub(super) fn encode_sequence_operation(
    op: &str,
    seq: &SmtValue,
    arg: &SmtValue,
    ty: Option<&IRType>,
    check: impl FnOnce(smt::Bool) -> Result<(), String>,
) -> Result<SmtValue, String> {
    let Some(IRType::Seq { element }) = ty else {
        return Err("sequence operation requires a sequence".to_owned());
    };
    match op {
        "OpSeqContains" => smt::seq_contains(seq, arg, element),
        "OpSeqPrefix" | "OpSeqSuffix" => smt::seq_cut(seq, arg, op == "OpSeqPrefix", check),
        _ => Err(format!("unknown sequence operation {op}")),
    }
}

pub(super) fn is_partial_collection_read(expr: &IRExpr) -> bool {
    matches!(expr, IRExpr::Index { map, .. } if matches!(super::property::expr_type(map), Some(IRType::Map { .. })))
        || matches!(expr, IRExpr::BinOp { op, .. } if matches!(op.as_str(), "OpSeqPrefix" | "OpSeqSuffix"))
}

pub(super) fn contains_partial_collection_read(expr: &IRExpr) -> bool {
    if is_partial_collection_read(expr) {
        return true;
    }
    let mut found = false;
    expr.for_each_child(&mut |child| found = found || contains_partial_collection_read(child));
    found
}

pub(super) fn record_slot_map_read(
    map: &SmtValue,
    key: &SmtValue,
    map_ty: Option<&IRType>,
) -> Result<(), String> {
    if let Some(IRType::Map { value, .. }) = map_ty {
        let present = smt::map_has(map, key, value)?.to_bool()?;
        super::call_domains::record(present, super::call_domains::MAP_KEY_DOMAIN.to_owned());
    }
    Ok(())
}

pub(super) fn encode_set_literal<F>(
    elements: &[IRExpr],
    ty: &IRType,
    mut encode_expr: F,
) -> Result<SmtValue, String>
where
    F: FnMut(&IRExpr) -> Result<SmtValue, String>,
{
    let IRType::Set { element } = ty else {
        return Err(format!("SetLit with non-Set type: {ty:?}"));
    };
    let elem_sort = smt::ir_type_to_sort(element)?;
    let false_val = smt::bool_val(false).to_dynamic();
    let true_val = smt::bool_val(true).to_dynamic();
    let mut arr = smt::const_array(&elem_sort, &false_val);
    for elem in elements {
        let encoded = encode_expr(elem)?;
        arr = arr.store(&encoded.to_dynamic(), &true_val);
    }
    Ok(SmtValue::Array(arr))
}

pub(super) fn encode_seq_literal<F>(
    elements: &[IRExpr],
    ty: &IRType,
    mut encode_expr: F,
) -> Result<SmtValue, String>
where
    F: FnMut(&IRExpr) -> Result<SmtValue, String>,
{
    let IRType::Seq { element } = ty else {
        return Err(format!("SeqLit with non-Seq type: {ty:?}"));
    };
    let encoded = elements
        .iter()
        .map(&mut encode_expr)
        .collect::<Result<Vec<_>, _>>()?;
    smt::seq_literal(element, &encoded)
}

pub(super) fn encode_map_literal<F>(
    entries: &[(IRExpr, IRExpr)],
    ty: &IRType,
    mut encode_expr: F,
) -> Result<SmtValue, String>
where
    F: FnMut(&IRExpr) -> Result<SmtValue, String>,
{
    let IRType::Map { key, value } = ty else {
        return Err(format!("MapLit with non-Map type: {ty:?}"));
    };
    let key_sort = smt::ir_type_to_sort(key)?;
    let default_val = smt::map_none_dynamic(value)?;
    let mut arr = smt::const_array(&key_sort, &default_val);
    for (key_expr, value_expr) in entries {
        let key_val = encode_expr(key_expr)?;
        let value_val = encode_expr(value_expr)?;
        arr = arr.store(
            &key_val.to_dynamic(),
            &smt::map_some_dynamic(value, &value_val)?,
        );
    }
    Ok(SmtValue::Array(arr))
}

pub(super) fn encode_collection_index(
    collection: &SmtValue,
    key: &SmtValue,
    collection_ty: Option<&IRType>,
    result_ty: &IRType,
) -> Result<SmtValue, String> {
    match collection_ty {
        Some(IRType::Map { value, .. }) => smt::map_lookup(collection, key, value),
        Some(IRType::Seq { element }) => smt::seq_index(collection, key, element),
        _ => Ok(smt::dynamic_to_typed_value(
            collection.as_array()?.select(&key.to_dynamic()),
            result_ty,
        )),
    }
}

#[cfg(test)]
pub(super) fn encode_collection_update(
    collection: &SmtValue,
    key: &SmtValue,
    value: &SmtValue,
    collection_ty: Option<&IRType>,
) -> Result<SmtValue, String> {
    encode_collection_update_guarded(collection, key, value, collection_ty, &[])
}

pub(super) fn sequence_update_domain(
    collection: &SmtValue,
    key: &SmtValue,
    element: &IRType,
) -> Result<smt::Bool, String> {
    let length = smt::seq_length(collection, element)?;
    let index = key.as_int()?;
    Ok(smt::bool_and(&[
        &smt::int_ge(index, &smt::int_lit(0)),
        &smt::int_lt(index, length.as_int()?),
    ]))
}

pub(super) fn encode_collection_update_guarded(
    collection: &SmtValue,
    key: &SmtValue,
    value: &SmtValue,
    collection_ty: Option<&IRType>,
    assumptions: &[smt::Bool],
) -> Result<SmtValue, String> {
    if let Some(IRType::Seq { element }) = collection_ty {
        let valid = sequence_update_domain(collection, key, element)?;
        let solver = smt::AbideSolver::new();
        solver.set_timeout(5_000);
        for assumption in assumptions {
            solver.assert(assumption);
        }
        solver.assert(smt::bool_not(&valid));
        if solver.check() != smt::SatResult::Unsat {
            return Err(super::call_domains::SEQUENCE_WRITE.to_owned());
        }
        return smt::seq_update(collection, key, value);
    }
    if let Some(IRType::Map {
        value: value_ty, ..
    }) = collection_ty
    {
        return smt::map_store(collection, key, value, value_ty);
    }
    Ok(SmtValue::Array(
        collection
            .as_array()?
            .store(&key.to_dynamic(), &value.to_dynamic()),
    ))
}

/// Fold only known values. Source locations and the spelling of expressions
/// carry no information about whether two runtime keys are equal.
pub(super) fn finite_literal_cardinality(expr: &IRExpr) -> Option<usize> {
    match expr {
        IRExpr::SeqLit { elements, .. } if elements.iter().all(is_constant) => Some(elements.len()),
        IRExpr::MapLit { entries, .. } if entries.iter().all(|(_, value)| is_constant(value)) => {
            entries
                .iter()
                .map(|(key, _)| literal_key(key))
                .collect::<Option<HashSet<_>>>()
                .map(|keys| keys.len())
        }
        _ => finite_set_algebra_keys(expr).map(|keys| keys.len()),
    }
}

fn is_constant(expr: &IRExpr) -> bool {
    matches!(expr, IRExpr::Lit { .. })
        || matches!(expr, IRExpr::Ctor { args, .. } if args.is_empty())
}

fn literal_key(expr: &IRExpr) -> Option<String> {
    use crate::ir::types::LitVal;
    match expr {
        IRExpr::Lit { value, .. } => Some(match value {
            LitVal::Int { value } => format!("int:{value}"),
            LitVal::BigInt { value } => format!("int:{value}"),
            LitVal::Real { value } => format!("real:{value}"),
            LitVal::Bool { value } => format!("bool:{value}"),
            LitVal::Str { value } => format!("str:{value}"),
            LitVal::Float { .. } => return None,
        }),
        IRExpr::Ctor {
            enum_name,
            ctor,
            args,
            ..
        } if args.is_empty() => {
            let name = ctor.rsplit("::").next()?;
            Some(format!("ctor:{enum_name}::{name}"))
        }
        _ => None,
    }
}

pub(super) fn count_value(count: usize) -> Result<SmtValue, String> {
    i64::try_from(count)
        .map(smt::int_val)
        .map_err(|error| error.to_string())
}

pub(super) fn encode_literal_count(
    expr: &IRExpr,
    mut encode: impl FnMut(&IRExpr) -> Result<SmtValue, String>,
) -> Result<SmtValue, String> {
    if let Some(count) = finite_literal_cardinality(expr) {
        return count_value(count);
    }
    match expr {
        IRExpr::MapLit { entries, .. } => {
            encode_unique_projected_cardinality(entries, |(key, value)| {
                let key = encode(key)?;
                encode(value)?;
                Ok((smt::bool_const(true), key))
            })
        }
        IRExpr::SetLit { elements, .. } => {
            encode_unique_projected_cardinality(elements, |element| {
                Ok((smt::bool_const(true), encode(element)?))
            })
        }
        IRExpr::SeqLit { elements, .. } => {
            for element in elements {
                encode(element)?;
            }
            count_value(elements.len())
        }
        _ => Err("expected a collection literal".to_owned()),
    }
}

pub(super) fn encode_unique_projected_cardinality<I, T, F>(
    candidates: I,
    mut encode_candidate: F,
) -> Result<SmtValue, String>
where
    I: IntoIterator<Item = T>,
    F: FnMut(T) -> Result<(smt::Bool, SmtValue), String>,
{
    let one = smt::int_lit(1);
    let zero = smt::int_lit(0);
    let mut terms = Vec::new();
    let mut prior_counted_keys: Vec<(SmtValue, smt::Bool)> = Vec::new();

    for candidate in candidates {
        let (include_raw, key) = encode_candidate(candidate)?;
        let mut include_once = include_raw.clone();
        for (prior_key, prior_counted) in &prior_counted_keys {
            let same_key = smt::smt_eq(&key, prior_key)?;
            let prior_counted_same_key = smt::bool_and(&[prior_counted, &same_key]);
            include_once = smt::bool_and(&[&include_once, &smt::bool_not(&prior_counted_same_key)]);
        }
        terms.push(smt::int_ite(&include_once, &one, &zero));
        prior_counted_keys.push((key, include_once));
    }

    Ok(int_sum_or_zero(terms))
}

pub(super) fn int_sum_or_zero(terms: Vec<smt::Int>) -> SmtValue {
    if terms.is_empty() {
        smt::int_val(0)
    } else {
        let refs: Vec<&smt::Int> = terms.iter().collect();
        SmtValue::Int(smt::int_add(&refs))
    }
}

fn finite_set_algebra_keys(expr: &IRExpr) -> Option<HashSet<String>> {
    match expr {
        IRExpr::SetLit { elements, .. } => elements.iter().map(literal_key).collect(),
        IRExpr::BinOp {
            op, left, right, ..
        } if matches!(
            op.as_str(),
            "OpDiamond" | "OpSetUnion" | "OpSetIntersect" | "OpSetDiff"
        ) =>
        {
            let left_keys = finite_set_algebra_keys(left)?;
            let right_keys = finite_set_algebra_keys(right)?;
            match op.as_str() {
                "OpDiamond" | "OpSetUnion" => Some(left_keys.union(&right_keys).cloned().collect()),
                "OpSetIntersect" => Some(left_keys.intersection(&right_keys).cloned().collect()),
                "OpSetDiff" => Some(left_keys.difference(&right_keys).cloned().collect()),
                _ => None,
            }
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::types::{IRExpr, IRType, LitVal};
    use crate::verify::smt::{self, AbideSolver, SatResult, SmtValue};

    #[test]
    fn uniform_sequence_update_replaces_one_element_without_changing_length() {
        let ty = IRType::Seq {
            element: Box::new(IRType::Int),
        };
        let original = smt::seq_literal(&IRType::Int, &[smt::int_val(4), smt::int_val(5)])
            .expect("valid test encoding");
        let updated =
            encode_collection_update(&original, &smt::int_val(1), &smt::int_val(9), Some(&ty))
                .unwrap();
        let expected = smt::seq_literal(&IRType::Int, &[smt::int_val(4), smt::int_val(9)])
            .expect("valid test encoding");
        let solver = AbideSolver::new();
        solver.assert(smt::bool_not(&smt::smt_eq(&updated, &expected).unwrap()));
        assert_eq!(solver.check(), SatResult::Unsat);
    }

    fn int_lit(value: i64) -> IRExpr {
        IRExpr::Lit {
            ty: IRType::Int,
            value: LitVal::Int { value },
            span: None,
        }
    }

    fn assert_bool_value(value: SmtValue, expected: bool) {
        let actual = value.to_bool().expect("boolean value");
        let solver = AbideSolver::new();
        solver.assert(smt::bool_not(
            &smt::smt_eq(&SmtValue::Bool(actual), &smt::bool_val(expected)).expect("bool equality"),
        ));
        assert_eq!(solver.check(), SatResult::Unsat);
    }

    fn assert_value_eq(actual: &SmtValue, expected: &SmtValue) {
        let solver = AbideSolver::new();
        solver.assert(smt::bool_not(
            &smt::smt_eq(actual, expected).expect("value equality"),
        ));
        assert_eq!(solver.check(), SatResult::Unsat);
    }

    #[test]
    fn finite_collection_helpers_cover_literals_lookup_update_and_cardinality() {
        let set_ty = IRType::Set {
            element: Box::new(IRType::Int),
        };
        let set = encode_set_literal(&[int_lit(1), int_lit(2)], &set_ty, |expr| match expr {
            IRExpr::Lit {
                value: LitVal::Int { value },
                ..
            } => Ok(smt::int_val(*value)),
            other => Err(format!("unexpected test expression: {other:?}")),
        })
        .expect("set literal");
        assert_bool_value(
            smt::binop("OpSetMember", &smt::int_val(2), &set).expect("set membership"),
            true,
        );

        let map_ty = IRType::Map {
            key: Box::new(IRType::Int),
            value: Box::new(IRType::Bool),
        };
        let map = encode_map_literal(
            &[(
                int_lit(1),
                IRExpr::Lit {
                    ty: IRType::Bool,
                    value: LitVal::Bool { value: true },
                    span: None,
                },
            )],
            &map_ty,
            |expr| match expr {
                IRExpr::Lit {
                    value: LitVal::Int { value },
                    ..
                } => Ok(smt::int_val(*value)),
                IRExpr::Lit {
                    value: LitVal::Bool { value },
                    ..
                } => Ok(smt::bool_val(*value)),
                other => Err(format!("unexpected test expression: {other:?}")),
            },
        )
        .expect("map literal");
        assert_bool_value(
            encode_collection_index(&map, &smt::int_val(1), Some(&map_ty), &IRType::Bool)
                .expect("map lookup"),
            true,
        );

        let updated =
            encode_collection_update(&map, &smt::int_val(2), &smt::bool_val(true), Some(&map_ty))
                .expect("map update");
        assert_bool_value(
            encode_collection_index(&updated, &smt::int_val(2), Some(&map_ty), &IRType::Bool)
                .expect("updated map lookup"),
            true,
        );

        let seq_ty = IRType::Seq {
            element: Box::new(IRType::Int),
        };
        let seq = encode_seq_literal(&[int_lit(3), int_lit(4)], &seq_ty, |expr| match expr {
            IRExpr::Lit {
                value: LitVal::Int { value },
                ..
            } => Ok(smt::int_val(*value)),
            other => Err(format!("unexpected test expression: {other:?}")),
        })
        .expect("seq literal");
        assert_value_eq(
            &encode_collection_index(&seq, &smt::int_val(1), Some(&seq_ty), &IRType::Int)
                .expect("seq index"),
            &smt::int_val(4),
        );

        assert_eq!(
            finite_literal_cardinality(&IRExpr::SetLit {
                elements: vec![int_lit(1), int_lit(1), int_lit(2)],
                ty: set_ty,
                span: None,
            }),
            Some(2)
        );
    }

    #[test]
    fn literal_cardinality_cannot_assume_unknown_keys_are_distinct() {
        let key = IRExpr::Var {
            name: "k".to_owned(),
            ty: IRType::Int,
            span: None,
        };
        let map = IRExpr::MapLit {
            entries: vec![(key, int_lit(3)), (int_lit(1), int_lit(8))],
            ty: IRType::Map {
                key: Box::new(IRType::Int),
                value: Box::new(IRType::Int),
            },
            span: None,
        };
        assert_eq!(finite_literal_cardinality(&map), None);
    }

    #[test]
    fn finite_collection_helpers_count_unique_projected_candidates() {
        let candidates = vec![
            (smt::bool_val(true).to_bool().unwrap(), smt::int_val(1)),
            (smt::bool_val(true).to_bool().unwrap(), smt::int_val(1)),
            (smt::bool_val(false).to_bool().unwrap(), smt::int_val(2)),
            (smt::bool_val(true).to_bool().unwrap(), smt::int_val(3)),
        ];
        assert_value_eq(
            &encode_unique_projected_cardinality(candidates, Ok).expect("unique cardinality"),
            &smt::int_val(2),
        );
    }
}

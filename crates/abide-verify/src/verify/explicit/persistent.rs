use super::*;

/// A universally quantified response that must remain true after the first
/// trigger. Each store slot gets its own history bit in the search product.
#[derive(Clone)]
pub(super) struct PersistentResponse {
    var: String,
    slot: ExplicitSlotBinding,
    trigger: IRExpr,
    response: IRExpr,
}

impl PersistentResponse {
    pub(super) fn for_property(
        property: &IRExpr,
        entities: &[ExplicitEntitySpec<'_>],
    ) -> Option<Vec<Self>> {
        let IRExpr::Forall {
            var,
            domain: IRType::Entity { name },
            body,
            ..
        } = property
        else {
            return None;
        };
        let IRExpr::BinOp {
            op, left, right, ..
        } = body.as_ref()
        else {
            return None;
        };
        let IRExpr::Always { body: response, .. } = right.as_ref() else {
            return None;
        };
        if op != "OpImplies" || !field_test(left, var) || !field_test(response, var) {
            return None;
        }
        let entity_index = entities.iter().position(|e| &e.name == name)?;
        Some(
            (0..entities[entity_index].slot_count)
                .map(|slot| Self {
                    var: var.clone(),
                    slot: ExplicitSlotBinding { entity_index, slot },
                    trigger: left.as_ref().clone(),
                    response: response.as_ref().clone(),
                })
                .collect(),
        )
    }

    pub(super) fn check(
        &self,
        model: &ExplicitModel<'_>,
        state: &ExplicitState,
        armed: &mut bool,
    ) -> Result<bool, String> {
        let active = state.entity_slots[self.slot.entity_index][self.slot.slot].active;
        if !active {
            if *armed {
                return Err(
                    "cannot evaluate a persistent assertion on an inactive receiver".into(),
                );
            }
            return Ok(true);
        }
        let slots = HashMap::from([(self.var.clone(), self.slot)]);
        let ctx = ExplicitEvalCtx {
            state,
            successor: None,
            current_system: None,
            system_fields: &model.system_field_indices,
            entity_specs: &model.entity_specs,
            store_ranges: &model.store_ranges,
            value_locals: &HashMap::new(),
            slot_locals: &slots,
        };
        *armed |= eval_bool_with_store_ranges(ctx, &self.trigger)?;
        Ok(!*armed || eval_bool_with_store_ranges(ctx, &self.response)?)
    }
}

fn field_test(expr: &IRExpr, var: &str) -> bool {
    let IRExpr::BinOp {
        op, left, right, ..
    } = expr
    else {
        return false;
    };
    if op != "OpEq" || !matches!(right.as_ref(), IRExpr::Ctor{args,..} if args.is_empty()) {
        return false;
    }
    let mut path = left.as_ref();
    if !matches!(path, IRExpr::Field { .. }) {
        return false;
    }
    while let IRExpr::Field { expr, .. } = path {
        path = expr;
    }
    matches!(path,IRExpr::Var{name,..} if name==var)
}

/// Return exactly the finite interval admitted by the implication's guard.
/// Larger or unbounded intervals stay on the symbolic route.
pub(in crate::verify) fn guarded_integer_forall<'a>(
    var: &str,
    body: &'a IRExpr,
) -> Option<(std::ops::RangeInclusive<i64>, &'a IRExpr)> {
    let IRExpr::BinOp {
        op, left, right, ..
    } = body
    else {
        return None;
    };
    if op != "OpImplies" {
        return None;
    }
    let mut bounds = ExplicitIntBounds::default();
    collect_int_domain_bounds(left, &mut bounds, var).ok()?;
    let (lower, upper) = (bounds.lower?, bounds.upper?);
    let lo = if lower.inclusive {
        lower.value
    } else {
        lower.value.checked_add(1)?
    };
    let hi = if upper.inclusive {
        upper.value
    } else {
        upper.value.checked_sub(1)?
    };
    if bounds.unsat {
        return Some((lo..=lo.checked_sub(1)?, right));
    }
    (i128::from(hi) - i128::from(lo) < 256).then_some((lo..=hi, right))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn finite_integer_guards_keep_endpoints_and_reject_other_domains() {
        for (guard, expected) in [
            ("3 <= i and i < 5", Some(vec![3, 4])),
            ("i > 3 and i <= 5", Some(vec![4, 5])),
            ("i > 5 and i < 4", Some(vec![])),
            ("i >= 3", None),
            ("j >= 3 and i < 5", None),
            ("i >= 0 and i < 50000", None),
        ] {
            let ir = crate::verify::tests::lower_source_file(
                "bounds.ab",
                &format!("fn p(j:int):bool = all i:int | {guard} implies i != 4;"),
            );
            let IRExpr::Lam { body, .. } = &ir.functions[0].body else {
                panic!("expected function")
            };
            let IRExpr::Forall { var, body, .. } = body.as_ref() else {
                panic!("expected quantifier")
            };
            assert_eq!(
                guarded_integer_forall(var, body).map(|(range, _)| range.collect::<Vec<_>>()),
                expected,
                "{guard}"
            );
        }
    }
}

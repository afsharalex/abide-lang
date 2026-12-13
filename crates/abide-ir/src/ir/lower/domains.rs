//! Declared value domains.
//!
//! A refinement restricts every value of its type, wherever the type occurs:
//! directly, as a record field, as an enum payload, or as the element, key or
//! value type of a collection. [`domain_predicate`] builds the predicate a
//! value of a given type must satisfy, as an ordinary elaborated expression,
//! so the existing obligation machinery (function `requires`/`ensures`,
//! call-site checks, body assertions) enforces it on every route.

use std::cell::Cell;
use std::collections::HashSet;

use super::{subst_dollar_value, VariantInfo};
use crate::elab::types as E;

/// State for one predicate construction: fresh binder names and the enums
/// currently being expanded (a recursive occurrence is not expanded again).
pub(super) struct DomainCtx<'a> {
    variants: &'a VariantInfo<'a>,
    next: Cell<usize>,
    closed_sets: bool,
    helpers: std::cell::RefCell<std::collections::BTreeSet<String>>,
    /// A predicate binder that would capture the refined value.
    captured: std::cell::RefCell<Option<String>>,
}

impl<'a> DomainCtx<'a> {
    pub(super) fn new(variants: &'a VariantInfo<'a>) -> Self {
        Self {
            variants,
            next: Cell::new(0),
            helpers: Default::default(),
            closed_sets: false,
            captured: std::cell::RefCell::new(None),
        }
    }

    /// The first predicate binder (other than a quantifier, which is
    /// renamed) that shares its name with the value a refinement was applied
    /// to. The predicate built for it must not be used.
    pub(super) fn take_captured_binder(&self) -> Option<String> {
        self.captured.borrow_mut().take()
    }

    pub(super) fn take_helpers(&self) -> std::collections::BTreeSet<String> {
        self.helpers.take()
    }

    fn fresh(&self, role: &str) -> String {
        let id = self.next.get();
        self.next.set(id + 1);
        // `$` cannot start a source identifier, so the name cannot collide
        // with or be captured by a user binder.
        format!("$domain_{role}{id}")
    }
}

fn bool_ty() -> E::Ty {
    E::Ty::Builtin(E::BuiltinTy::Bool)
}

fn int_ty() -> E::Ty {
    E::Ty::Builtin(E::BuiltinTy::Int)
}

fn binop(op: E::BinOp, left: E::EExpr, right: E::EExpr) -> E::EExpr {
    E::EExpr::BinOp(bool_ty(), op, Box::new(left), Box::new(right), None)
}

fn conjoin(left: Option<E::EExpr>, right: Option<E::EExpr>) -> Option<E::EExpr> {
    match (left, right) {
        (Some(left), Some(right)) => Some(binop(E::BinOp::And, left, right)),
        (left, right) => left.or(right),
    }
}

fn for_all(var: String, domain: E::Ty, guard: E::EExpr, body: E::EExpr) -> E::EExpr {
    E::EExpr::Quant(
        bool_ty(),
        E::Quantifier::All,
        var,
        domain,
        Box::new(binop(E::BinOp::Implies, guard, body)),
        None,
    )
}

fn exists(var: String, ty: E::Ty, body: E::EExpr) -> E::EExpr {
    E::EExpr::Quant(
        bool_ty(),
        E::Quantifier::Exists,
        var,
        ty,
        Box::new(body),
        None,
    )
}

fn fieldless_constructors(name: &str, ctx: &DomainCtx<'_>) -> Option<Vec<String>> {
    let variants = ctx.variants.get(name)?;
    if variants.is_empty() {
        return None;
    }
    variants
        .iter()
        .map(|v| match v {
            E::EVariant::Simple(n) => Some(n.clone()),
            E::EVariant::Record(n, fields) if fields.is_empty() => Some(n.clone()),
            E::EVariant::Param(n, fields) if fields.is_empty() => Some(n.clone()),
            _ => None,
        })
        .collect()
}

/// SMT arrays can have infinitely many present cells. A source map cannot.
/// Enum keys must be declared constructors. Integer support is finite exactly
/// when bounded. Other carriers use a finite sequence covering the keys.
fn finite_map_support(key: &E::Ty, map: &E::EExpr, ctx: &DomainCtx<'_>) -> Option<E::EExpr> {
    let key = unrefined(key);
    let carrier = super::unwrap_alias(&key);
    if matches!(carrier, E::Ty::Builtin(E::BuiltinTy::Bool)) {
        return None;
    }
    // Each present key must be one of the declared constructors. Merely
    // quantifying over Color cannot see other tags in the backing array.
    if let E::Ty::Enum(name, _) | E::Ty::Named(name) = carrier {
        if let Some(constructors) = fieldless_constructors(name, ctx) {
            let enum_ty = E::Ty::Enum(name.clone(), constructors.clone());
            let set_ty = E::Ty::Set(Box::new(key.clone()));
            let domain = E::EExpr::QualCall(
                set_ty.clone(),
                "Map".into(),
                "domain".into(),
                vec![map.clone()],
                None,
            );
            let keys = constructors
                .into_iter()
                .map(|ctor| E::EExpr::Qual(enum_ty.clone(), name.clone(), ctor, None))
                .collect();
            return Some(binop(
                E::BinOp::Le,
                domain,
                E::EExpr::SetLit(set_ty, keys, None),
            ));
        }
    }
    let name = ctx.fresh("key");
    let k = E::EExpr::Var(key.clone(), name.clone(), None);
    let present = E::EExpr::In(bool_ty(), Box::new(k.clone()), Box::new(map.clone()), None);
    if matches!(carrier, E::Ty::Builtin(E::BuiltinTy::Int)) {
        let lo = ctx.fresh("lo");
        let hi = ctx.fresh("hi");
        let bounds = binop(
            E::BinOp::And,
            binop(
                E::BinOp::Le,
                E::EExpr::Var(int_ty(), lo.clone(), None),
                k.clone(),
            ),
            binop(E::BinOp::Le, k, E::EExpr::Var(int_ty(), hi.clone(), None)),
        );
        return Some(exists(
            lo,
            int_ty(),
            exists(hi, int_ty(), for_all(name, key, present, bounds)),
        ));
    }
    let keys_name = ctx.fresh("keys");
    let keys_ty = E::Ty::Seq(Box::new(key.clone()));
    let keys = E::EExpr::Var(keys_ty.clone(), keys_name.clone(), None);
    let index_name = ctx.fresh("index");
    let index = E::EExpr::Var(int_ty(), index_name.clone(), None);
    let bound = binop(
        E::BinOp::And,
        binop(
            E::BinOp::Ge,
            index.clone(),
            E::EExpr::Lit(int_ty(), E::Literal::Int(0), None),
        ),
        binop(
            E::BinOp::Lt,
            index.clone(),
            E::EExpr::Card(int_ty(), Box::new(keys.clone()), None),
        ),
    );
    let item = E::EExpr::Index(key.clone(), Box::new(keys), Box::new(index), None);
    let found = exists(
        index_name,
        int_ty(),
        binop(E::BinOp::And, bound, binop(E::BinOp::Eq, item, k)),
    );
    Some(exists(
        keys_name,
        keys_ty,
        for_all(name, key, present, found),
    ))
}

/// The type with every refinement removed. A binder ranging over this type
/// is unconstrained, so a domain predicate stated under it is not vacuous.
pub(super) fn unrefined(ty: &E::Ty) -> E::Ty {
    match ty {
        E::Ty::Builtin(E::BuiltinTy::BitVector(_)) => int_ty(),
        E::Ty::Refinement(base, _) => unrefined(base),
        E::Ty::Alias(name, inner) => E::Ty::Alias(name.clone(), Box::new(unrefined(inner))),
        E::Ty::Newtype(name, inner) => E::Ty::Newtype(name.clone(), Box::new(unrefined(inner))),
        E::Ty::Set(element) => E::Ty::Set(Box::new(unrefined(element))),
        E::Ty::Seq(element) => E::Ty::Seq(Box::new(unrefined(element))),
        E::Ty::Map(key, value) => E::Ty::Map(Box::new(unrefined(key)), Box::new(unrefined(value))),
        E::Ty::Tuple(elements) => E::Ty::Tuple(elements.iter().map(unrefined).collect()),
        _ => ty.clone(),
    }
}

/// The predicate `value` must satisfy to inhabit `ty`, or `None` when the
/// type places no restriction on its values.
///
/// `value` and every projection of it keep their declared types, so they are
/// encoded on the same sorts as source projections of the same value. Only
/// the binders this predicate introduces range over unrefined types.
pub(super) fn domain_predicate(
    ty: &E::Ty,
    value: &E::EExpr,
    ctx: &DomainCtx<'_>,
) -> Option<E::EExpr> {
    domain_of(ty, value, ctx, &mut HashSet::new())
}

fn domain_of(
    ty: &E::Ty,
    value: &E::EExpr,
    ctx: &DomainCtx<'_>,
    active_enums: &mut HashSet<String>,
) -> Option<E::EExpr> {
    match ty {
        E::Ty::Alias(_, inner) | E::Ty::Newtype(_, inner) => {
            domain_of(inner, value, ctx, active_enums)
        }
        E::Ty::Builtin(E::BuiltinTy::BitVector(width)) => {
            Some(super::bitvectors::domain(value.clone(), *width))
        }
        E::Ty::Refinement(base, predicate) => conjoin(
            domain_of(base, value, ctx, active_enums),
            Some(subst_dollar_value(value, predicate, &ctx.captured)),
        ),
        E::Ty::Seq(element) => {
            let index = ctx.fresh("i");
            let index_var = E::EExpr::Var(int_ty(), index.clone(), None);
            let selected = E::EExpr::Index(
                (**element).clone(),
                Box::new(value.clone()),
                Box::new(index_var.clone()),
                None,
            );
            let element_domain = domain_of(element, &selected, ctx, active_enums)?;
            let zero = E::EExpr::Lit(int_ty(), E::Literal::Int(0), None);
            let length = E::EExpr::Card(int_ty(), Box::new(value.clone()), None);
            let in_bounds = binop(
                E::BinOp::And,
                binop(E::BinOp::Ge, index_var.clone(), zero),
                binop(E::BinOp::Lt, index_var, length),
            );
            Some(for_all(index, int_ty(), in_bounds, element_domain))
        }
        E::Ty::Set(element) => {
            let member = ctx.fresh("x");
            let member_ty = unrefined(element);
            let member_var = E::EExpr::Var(member_ty.clone(), member.clone(), None);
            let element_domain = domain_of(element, &member_var, ctx, active_enums)?;
            let present = E::EExpr::In(
                bool_ty(),
                Box::new(member_var),
                Box::new(value.clone()),
                None,
            );
            Some(for_all(member, member_ty, present, element_domain))
        }
        E::Ty::Map(key, mapped) => {
            let key_name = ctx.fresh("k");
            let key_ty = unrefined(key);
            let key_var = E::EExpr::Var(key_ty.clone(), key_name.clone(), None);
            let selected = E::EExpr::Index(
                (**mapped).clone(),
                Box::new(value.clone()),
                Box::new(key_var.clone()),
                None,
            );
            let entry_domain = conjoin(
                domain_of(key, &key_var, ctx, active_enums),
                domain_of(mapped, &selected, ctx, active_enums),
            )
            .map(|restriction| {
                let present =
                    E::EExpr::In(bool_ty(), Box::new(key_var), Box::new(value.clone()), None);
                for_all(key_name, key_ty, present, restriction)
            });
            let support = if ctx.closed_sets {
                finite_map_support(key, value, ctx)
            } else {
                None
            };
            conjoin(support, entry_domain)
        }
        E::Ty::Tuple(elements) => elements
            .iter()
            .enumerate()
            .fold(None, |domain, (index, ty)| {
                let component = E::EExpr::Field(
                    ty.clone(),
                    Box::new(value.clone()),
                    format!("_{index}"),
                    None,
                );
                conjoin(domain, domain_of(ty, &component, ctx, active_enums))
            }),
        E::Ty::Record(_, fields) => fields.iter().fold(None, |domain, (name, field_ty)| {
            let projected = E::EExpr::Field(
                field_ty.clone(),
                Box::new(value.clone()),
                name.clone(),
                None,
            );
            conjoin(domain, domain_of(field_ty, &projected, ctx, active_enums))
        }),
        E::Ty::Enum(name, _) | E::Ty::Named(name) if ctx.variants.contains_key(name) => {
            if !active_enums.insert(name.clone()) {
                if !has_domain(ty, ctx, &mut HashSet::new()) {
                    return None;
                }
                ctx.helpers.borrow_mut().insert(name.clone());
                if ctx.closed_sets {
                    return Some(support_member(name, ty, value.clone()));
                }
                let function = E::EExpr::Var(
                    E::Ty::Fn(Box::new(ty.clone()), Box::new(bool_ty())),
                    helper_name(name),
                    None,
                );
                return Some(E::EExpr::Call(
                    bool_ty(),
                    Box::new(function),
                    vec![value.clone()],
                    None,
                ));
            }
            let mut arms = Vec::new();
            for variant in ctx.variants.get(name).copied().unwrap_or(&[]) {
                let E::EVariant::Record(constructor, fields) = variant else {
                    continue;
                };
                let mut patterns = Vec::new();
                let mut payload_domain = None;
                for (field, field_ty) in fields {
                    let bound = ctx.fresh("p");
                    let bound_var = E::EExpr::Var(unrefined(field_ty), bound.clone(), None);
                    payload_domain = conjoin(
                        payload_domain,
                        domain_of(field_ty, &bound_var, ctx, active_enums),
                    );
                    patterns.push((field.clone(), E::EPattern::Var(bound)));
                }
                if let Some(payload_domain) = payload_domain {
                    arms.push((
                        E::EPattern::Ctor(constructor.clone(), patterns),
                        None,
                        payload_domain,
                    ));
                }
            }
            active_enums.remove(name);
            if arms.is_empty() {
                return None;
            }
            arms.push((
                E::EPattern::Wild,
                None,
                E::EExpr::Lit(bool_ty(), E::Literal::Bool(true), None),
            ));
            Some(E::EExpr::Match(Box::new(value.clone()), arms, None))
        }
        _ => None,
    }
}

fn support_name(name: &str) -> String {
    format!("$domain_support_{name}")
}

fn support_member(name: &str, ty: &E::Ty, value: E::EExpr) -> E::EExpr {
    let set = E::EExpr::Var(E::Ty::Set(Box::new(ty.clone())), support_name(name), None);
    E::EExpr::In(bool_ty(), Box::new(value), Box::new(set), None)
}

/// A recursive function equation at a free SMT constant cannot define a
/// domain inside a quantifier. Use an exact finite subtree certificate:
/// every selected node satisfies its local domain, and each recursive child
/// belongs to the corresponding selected set. A valid value has such a
/// certificate (its descendants); a bad descendant contradicts closure.
pub(super) fn binder_membership(
    var: &str,
    ty: &E::Ty,
    lower: &super::LowerCtx<'_>,
) -> Option<E::EExpr> {
    if var.starts_with("$domain_") {
        return None;
    }
    // The quantifier encoder already restricts scalar binders.
    match super::unwrap_alias(ty) {
        E::Ty::Builtin(E::BuiltinTy::BitVector(_)) => {}
        E::Ty::Builtin(_) => return None,
        E::Ty::Refinement(inner, _)
            if inner.word_width().is_none()
                && matches!(super::unwrap_alias(inner), E::Ty::Builtin(_)) =>
        {
            return None
        }
        _ => {}
    }
    let mut ctx = DomainCtx::new(lower.variants);
    ctx.closed_sets = true;
    let root = E::EExpr::Var(ty.clone(), var.to_owned(), None);
    let mut predicate = domain_predicate(ty, &root, &ctx)?;
    let mut types = std::collections::BTreeMap::new();
    loop {
        let next = ctx.helpers.borrow_mut().pop_first();
        let Some(name) = next else {
            break;
        };
        if types.contains_key(&name) {
            continue;
        }
        // Recursion edges carry a shallow nominal reference. Reconstruct
        // the same declared carrier for the synthetic binder.
        let constructors = lower.variants[&name]
            .iter()
            .map(|variant| match variant {
                E::EVariant::Simple(n) | E::EVariant::Record(n, _) | E::EVariant::Param(n, _) => {
                    n.clone()
                }
            })
            .collect();
        let carrier = E::Ty::Enum(name.clone(), constructors);
        let binder = ctx.fresh("member");
        let node = E::EExpr::Var(carrier.clone(), binder.clone(), None);
        let Some(local) = domain_predicate(&carrier, &node, &ctx) else {
            lower.push_error(
                format!("missing recursive binder domain for `{name}`"),
                None,
            );
            return None;
        };
        let closure = for_all(
            binder,
            carrier.clone(),
            support_member(&name, &carrier, node),
            local,
        );
        predicate = binop(E::BinOp::And, predicate, closure);
        types.insert(name, carrier);
    }
    for (name, ty) in types {
        predicate = E::EExpr::Quant(
            bool_ty(),
            E::Quantifier::Exists,
            support_name(&name),
            E::Ty::Set(Box::new(ty)),
            Box::new(predicate),
            None,
        );
    }
    if let Some(name) = ctx.take_captured_binder() {
        lower.push_error(
            crate::messages::refinement_binder_captures_value(&name),
            None,
        );
    }
    Some(predicate)
}

pub(super) fn helper_name(name: &str) -> String {
    format!("$domain_{name}")
}

fn has_domain(ty: &E::Ty, ctx: &DomainCtx<'_>, visited: &mut HashSet<String>) -> bool {
    match ty {
        E::Ty::Refinement(..) | E::Ty::Builtin(E::BuiltinTy::BitVector(_)) => true,
        E::Ty::Alias(_, inner)
        | E::Ty::Newtype(_, inner)
        | E::Ty::Seq(inner)
        | E::Ty::Set(inner) => has_domain(inner, ctx, visited),
        E::Ty::Map(key, value) => {
            (ctx.closed_sets
                && !matches!(
                    super::unwrap_alias(&unrefined(key)),
                    E::Ty::Builtin(E::BuiltinTy::Bool)
                ))
                || has_domain(key, ctx, visited)
                || has_domain(value, ctx, visited)
        }
        E::Ty::Tuple(elements) => elements.iter().any(|ty| has_domain(ty, ctx, visited)),
        E::Ty::Record(_, fields) => fields.iter().any(|(_, ty)| has_domain(ty, ctx, visited)),
        E::Ty::Enum(name, _) | E::Ty::Named(name) if visited.insert(name.clone()) => {
            ctx.variants.get(name).is_some_and(|constructors| {
                constructors.iter().any(|ctor| match ctor {
                    E::EVariant::Record(_, fields) => {
                        fields.iter().any(|(_, ty)| has_domain(ty, ctx, visited))
                    }
                    E::EVariant::Param(_, fields) => {
                        fields.iter().any(|ty| has_domain(ty, ctx, visited))
                    }
                    E::EVariant::Simple(_) => false,
                })
            })
        }
        _ => false,
    }
}

/// Declared types of the mutable names in scope, innermost last. `None`
/// records an untyped local that shadows an outer declaration.
pub(super) type LocalScope = Vec<(String, Option<E::Ty>)>;

fn declared_type<'a>(scope: &'a LocalScope, name: &str) -> Option<&'a E::Ty> {
    scope
        .iter()
        .rev()
        .find(|(declared, _)| declared == name)
        .and_then(|(_, ty)| ty.as_ref())
}

// Keep named aliases visible, including inside composite annotations.
fn declared_type_label(ty: &E::Ty) -> String {
    use E::Ty;
    let list = |ts: &[Ty]| {
        ts.iter()
            .map(declared_type_label)
            .collect::<Vec<_>>()
            .join(", ")
    };
    match ty {
        Ty::Set(t) | Ty::Seq(t) => format!("{}<{}>", ty.name(), declared_type_label(t)),
        Ty::Map(k, v) => format!(
            "Map<{}, {}>",
            declared_type_label(k),
            declared_type_label(v)
        ),
        Ty::Tuple(ts) => format!("({})", list(ts)),
        Ty::Param(n, ts) => format!("{n}<{}>", list(ts)),
        Ty::Refinement(base, _) => format!("{} {{ … }}", declared_type_label(base)),
        _ => ty.name().to_owned(),
    }
}

fn domain_assertion(
    ty: &E::Ty,
    name: &str,
    span: Option<crate::span::Span>,
    ctx: &DomainCtx<'_>,
) -> Option<E::EExpr> {
    let value = E::EExpr::Var(ty.clone(), name.to_owned(), None);
    domain_predicate(ty, &value, ctx).map(|domain| {
        let origin = abide_core::diagnostic::LocalDomain {
            name: name.to_owned(),
            declared_type: declared_type_label(ty),
        };
        E::EExpr::Assert(bool_ty(), Box::new(domain), Some(Box::new(origin)), span)
    })
}

/// Make every store into a typed local (or parameter) an obligation: after a
/// typed declaration or a reassignment, the stored value must be in the
/// declared domain of the name. The assertion is proved at that point and is
/// then available to the code that follows.
pub(super) fn enforce_local_domains(
    body: &E::EExpr,
    scope: &mut LocalScope,
    ctx: &DomainCtx<'_>,
) -> E::EExpr {
    match body {
        E::EExpr::Block(items, span) => E::EExpr::Block(
            items
                .iter()
                .map(|item| enforce_local_domains(item, scope, ctx))
                .collect(),
            *span,
        ),
        E::EExpr::VarDecl(name, ty, init, rest, span) => {
            let init = enforce_local_domains(init, scope, ctx);
            scope.push((name.clone(), ty.clone()));
            let rest = enforce_local_domains(rest, scope, ctx);
            scope.pop();
            let rest = match ty
                .as_ref()
                .and_then(|ty| domain_assertion(ty, name, *span, ctx))
            {
                Some(assertion) => E::EExpr::Block(vec![assertion, rest], *span),
                None => rest,
            };
            E::EExpr::VarDecl(
                name.clone(),
                ty.clone(),
                Box::new(init),
                Box::new(rest),
                *span,
            )
        }
        E::EExpr::Assign(_, target, _, span) => {
            let assertion = match target.as_ref() {
                E::EExpr::Var(_, name, _) => {
                    declared_type(scope, name).and_then(|ty| domain_assertion(ty, name, *span, ctx))
                }
                _ => None,
            };
            match assertion {
                Some(assertion) => E::EExpr::Block(vec![body.clone(), assertion], *span),
                None => body.clone(),
            }
        }
        E::EExpr::IfElse(cond, then_body, else_body, span) => E::EExpr::IfElse(
            cond.clone(),
            Box::new(enforce_local_domains(then_body, scope, ctx)),
            else_body
                .as_ref()
                .map(|body| Box::new(enforce_local_domains(body, scope, ctx))),
            *span,
        ),
        E::EExpr::While(cond, contracts, loop_body, span) => E::EExpr::While(
            cond.clone(),
            contracts.clone(),
            Box::new(enforce_local_domains(loop_body, scope, ctx)),
            *span,
        ),
        E::EExpr::Match(scrutinee, arms, span) => E::EExpr::Match(
            scrutinee.clone(),
            arms.iter()
                .map(|(pattern, guard, arm)| {
                    (
                        pattern.clone(),
                        guard.clone(),
                        enforce_local_domains(arm, scope, ctx),
                    )
                })
                .collect(),
            *span,
        ),
        _ => body.clone(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn byte() -> E::Ty {
        // int { $ >= 0 and $ <= 255 }
        let dollar = || E::EExpr::Var(int_ty(), "$".to_owned(), None);
        let lit = |n| E::EExpr::Lit(int_ty(), E::Literal::Int(n), None);
        E::Ty::Refinement(
            Box::new(int_ty()),
            Box::new(binop(
                E::BinOp::And,
                binop(E::BinOp::Ge, dollar(), lit(0)),
                binop(E::BinOp::Le, dollar(), lit(255)),
            )),
        )
    }

    fn var(ty: E::Ty, name: &str) -> E::EExpr {
        E::EExpr::Var(ty, name.to_owned(), None)
    }

    fn shown(ty: &E::Ty, name: &str, variants: &VariantInfo<'_>) -> Option<String> {
        let ctx = DomainCtx::new(variants);
        domain_predicate(ty, &var(ty.clone(), name), &ctx).map(|p| format!("{p:?}"))
    }

    #[test]
    fn unrestricted_types_have_no_domain() {
        let variants = VariantInfo::new();
        for ty in [
            int_ty(),
            E::Ty::Seq(Box::new(int_ty())),
            E::Ty::Map(Box::new(int_ty()), Box::new(bool_ty())),
            E::Ty::Record("Point".into(), vec![("x".into(), int_ty())]),
            E::Ty::Enum("Color".into(), vec!["Red".into()]),
        ] {
            assert_eq!(shown(&ty, "v", &variants), None, "{ty:?}");
        }
    }

    #[test]
    fn a_direct_refinement_is_its_predicate_about_the_value() {
        let variants = VariantInfo::new();
        let aliased = E::Ty::Alias("Byte".into(), Box::new(byte()));
        for ty in [byte(), aliased] {
            let predicate = shown(&ty, "n", &variants).unwrap();
            assert!(predicate.contains("\"n\""), "{predicate}");
            assert!(!predicate.contains("\"$\""), "{predicate}");
            assert!(!predicate.contains("Quant"), "{predicate}");
        }
    }

    #[test]
    fn sequence_domains_quantify_in_bounds_indices_over_the_base_type() {
        let variants = VariantInfo::new();
        let ctx = DomainCtx::new(&variants);
        let ty = E::Ty::Seq(Box::new(byte()));
        let value = var(ty.clone(), "bs");
        let Some(E::EExpr::Quant(_, E::Quantifier::All, index, domain, body, _)) =
            domain_predicate(&ty, &value, &ctx)
        else {
            panic!("expected a universal quantifier");
        };
        assert!(index.starts_with("$domain_i"));
        assert!(matches!(domain, E::Ty::Builtin(E::BuiltinTy::Int)));
        let E::EExpr::BinOp(_, E::BinOp::Implies, guard, element, _) = *body else {
            panic!("expected a guarded body");
        };
        let guard = format!("{guard:?}");
        assert!(guard.contains("Ge") && guard.contains("Lt") && guard.contains("Card"));
        // The placeholder is replaced by the indexed element itself.
        let E::EExpr::BinOp(_, E::BinOp::And, lower_bound, _, _) = *element else {
            panic!("expected the element predicate");
        };
        let E::EExpr::BinOp(_, E::BinOp::Ge, subject, _, _) = *lower_bound else {
            panic!("expected the lower bound");
        };
        let E::EExpr::Index(_, base, selector, _) = *subject else {
            panic!("expected an indexed element, got {subject:?}");
        };
        assert!(matches!(*base, E::EExpr::Var(_, ref name, _) if name == "bs"));
        assert!(matches!(*selector, E::EExpr::Var(_, ref name, _) if *name == index));
    }

    #[test]
    fn set_and_map_domains_bind_unrefined_members_guarded_by_membership() {
        let variants = VariantInfo::new();
        let ctx = DomainCtx::new(&variants);
        let set = E::Ty::Set(Box::new(byte()));
        let Some(E::EExpr::Quant(_, _, _, member_ty, body, _)) =
            domain_predicate(&set, &var(set.clone(), "s"), &ctx)
        else {
            panic!("expected a quantifier");
        };
        // A refined binder would make the domain vacuous.
        assert!(matches!(member_ty, E::Ty::Builtin(E::BuiltinTy::Int)));
        assert!(format!("{body:?}").contains("In("));

        let keyed = E::Ty::Map(Box::new(byte()), Box::new(int_ty()));
        let valued = E::Ty::Map(Box::new(int_ty()), Box::new(byte()));
        let both = E::Ty::Map(Box::new(byte()), Box::new(byte()));
        for (ty, index_expected) in [(keyed, false), (valued, true), (both, true)] {
            let predicate = shown(&ty, "m", &variants).unwrap();
            assert!(predicate.contains("In("), "{predicate}");
            assert_eq!(predicate.contains("Index("), index_expected, "{predicate}");
        }
    }

    #[test]
    fn record_and_enum_domains_reach_fields_and_payloads() {
        let pixel = E::Ty::Record(
            "Pixel".into(),
            vec![("r".into(), byte()), ("label".into(), bool_ty())],
        );
        let none = VariantInfo::new();
        let predicate = shown(&pixel, "p", &none).unwrap();
        assert!(predicate.contains("Field(") && predicate.contains("\"r\""));
        // Only the refined field is projected.
        assert_eq!(predicate.matches("Field(").count(), 2, "{predicate}");

        let packet_variants = [
            E::EVariant::Record("Data".into(), vec![("len".into(), byte())]),
            E::EVariant::Simple("Ack".into()),
        ];
        let mut variants = VariantInfo::new();
        variants.insert("Packet".into(), &packet_variants);
        let packet = E::Ty::Enum("Packet".into(), vec!["Data".into(), "Ack".into()]);
        let ctx = DomainCtx::new(&variants);
        let Some(E::EExpr::Match(_, arms, _)) =
            domain_predicate(&packet, &var(packet.clone(), "p"), &ctx)
        else {
            panic!("expected a match over constructors");
        };
        assert_eq!(arms.len(), 2);
        assert!(matches!(&arms[0].0, E::EPattern::Ctor(name, _) if name == "Data"));
        assert!(matches!(arms[1].0, E::EPattern::Wild));

        // Nested: a sequence of records.
        let row = E::Ty::Seq(Box::new(pixel));
        let predicate = shown(&row, "row", &none).unwrap();
        assert!(predicate.contains("Quant") && predicate.contains("Field("));
    }

    #[test]
    fn tuple_domain_checks_each_refined_component() {
        let variants = VariantInfo::new();
        let tuple = E::Ty::Tuple(vec![int_ty(), byte()]);
        let predicate =
            shown(&tuple, "pair", &variants).expect("typed tuple must restrict its byte");
        assert!(predicate.contains("pair"), "{predicate}");
        assert!(predicate.contains("255"), "{predicate}");
    }

    #[test]
    fn a_quantified_integer_map_has_a_finite_support_condition() {
        let variants = VariantInfo::new();
        let ctx = super::super::LowerCtx::new(&variants, Default::default());
        let map = E::Ty::Map(Box::new(int_ty()), Box::new(int_ty()));
        let formula = binder_membership("m", &map, &ctx).expect("finite map support");
        let text = format!("{formula:?}");
        assert!(
            text.contains("Exists") && text.contains("All") && text.contains("In("),
            "{text}"
        );
    }

    #[test]
    fn quantified_recursive_domain_guards_the_bound_value() {
        let list = E::Ty::Enum("List".into(), vec!["Nil".into(), "Cons".into()]);
        let cases = [
            E::EVariant::Simple("Nil".into()),
            E::EVariant::Record(
                "Cons".into(),
                vec![("head".into(), byte()), ("tail".into(), list.clone())],
            ),
        ];
        let mut variants = VariantInfo::new();
        variants.insert("List".into(), &cases);
        let ctx = super::super::LowerCtx::new(&variants, Default::default());
        let q = E::EExpr::Quant(
            bool_ty(),
            E::Quantifier::All,
            "xs".into(),
            list,
            Box::new(E::EExpr::Lit(bool_ty(), E::Literal::Bool(true), None)),
            None,
        );
        let ir = super::super::lower_expr(&q, &ctx);
        let rendered = format!("{ir:?}");
        assert!(
            rendered.contains("OpImplies") && rendered.contains("Exists"),
            "{rendered}"
        );
    }

    #[test]
    fn a_recursive_enum_terminates_and_keeps_its_direct_payload_domain() {
        let list = E::Ty::Enum("List".into(), vec!["Nil".into(), "Cons".into()]);
        let list_variants = [
            E::EVariant::Simple("Nil".into()),
            E::EVariant::Record(
                "Cons".into(),
                vec![("head".into(), byte()), ("tail".into(), list.clone())],
            ),
        ];
        let mut variants = VariantInfo::new();
        variants.insert("List".into(), &list_variants);
        let predicate = shown(&list, "l", &variants).unwrap();
        assert!(predicate.contains("Match"), "{predicate}");
        assert_eq!(predicate.matches("Match").count(), 1, "{predicate}");
        assert!(
            predicate.contains("Call("),
            "recursive field must have a domain obligation: {predicate}"
        );
    }

    fn assign(name: &str, value: i64) -> E::EExpr {
        E::EExpr::Assign(
            int_ty(),
            Box::new(var(int_ty(), name)),
            Box::new(E::EExpr::Lit(int_ty(), E::Literal::Int(value), None)),
            None,
        )
    }

    fn assertions(expr: &E::EExpr) -> usize {
        format!("{expr:?}").matches("Assert(").count()
    }

    #[test]
    fn typed_declarations_and_reassignments_assert_the_declared_domain() {
        let variants = VariantInfo::new();
        let ctx = DomainCtx::new(&variants);
        // var x: Byte = 0; x = 1; x
        let body = E::EExpr::VarDecl(
            "x".into(),
            Some(byte()),
            Box::new(E::EExpr::Lit(int_ty(), E::Literal::Int(0), None)),
            Box::new(E::EExpr::Block(
                vec![assign("x", 1), var(int_ty(), "x")],
                None,
            )),
            None,
        );
        let enforced = enforce_local_domains(&body, &mut LocalScope::new(), &ctx);
        assert_eq!(assertions(&enforced), 2, "{enforced:?}");
        let E::EExpr::VarDecl(_, _, _, rest, _) = &enforced else {
            panic!("declaration must be preserved");
        };
        // The declaration's assertion precedes the rest of its scope.
        assert!(matches!(rest.as_ref(), E::EExpr::Block(items, _)
            if matches!(items[0], E::EExpr::Assert(..))));
    }

    #[test]
    fn untyped_and_shadowing_locals_are_not_asserted() {
        let variants = VariantInfo::new();
        let ctx = DomainCtx::new(&variants);
        let untyped = E::EExpr::VarDecl(
            "x".into(),
            None,
            Box::new(E::EExpr::Lit(int_ty(), E::Literal::Int(0), None)),
            Box::new(assign("x", 300)),
            None,
        );
        assert_eq!(
            assertions(&enforce_local_domains(
                &untyped,
                &mut LocalScope::new(),
                &ctx
            )),
            0
        );
        // An untyped inner `x` shadows a typed parameter `x`.
        let mut scope: LocalScope = vec![("x".into(), Some(byte()))];
        assert_eq!(
            assertions(&enforce_local_domains(&untyped, &mut scope, &ctx)),
            0
        );
        // Outside the shadow, a store into the typed name is checked, in
        // branches and loop bodies too.
        let branch = E::EExpr::IfElse(
            Box::new(E::EExpr::Lit(bool_ty(), E::Literal::Bool(true), None)),
            Box::new(assign("x", 1)),
            Some(Box::new(assign("y", 1))),
            None,
        );
        assert_eq!(
            assertions(&enforce_local_domains(&branch, &mut scope, &ctx)),
            1
        );
        let looped = E::EExpr::While(
            Box::new(E::EExpr::Lit(bool_ty(), E::Literal::Bool(true), None)),
            vec![],
            Box::new(E::EExpr::Block(vec![assign("x", 1)], None)),
            None,
        );
        assert_eq!(
            assertions(&enforce_local_domains(&looped, &mut scope, &ctx)),
            1
        );
        assert_eq!(scope.len(), 1);
    }

    /// `int { <binder> and $ < 10 }`, where the binder names `x`.
    fn small_with_binder(binder: impl Fn(E::EExpr) -> E::EExpr) -> E::Ty {
        let x = || var(int_ty(), "x");
        let bound = binder(binop(E::BinOp::Eq, x(), x()));
        let below = binop(
            E::BinOp::Lt,
            var(int_ty(), "$"),
            E::EExpr::Lit(int_ty(), E::Literal::Int(10), None),
        );
        E::Ty::Refinement(
            Box::new(int_ty()),
            Box::new(binop(E::BinOp::And, bound, below)),
        )
    }

    #[test]
    fn a_quantifier_in_the_predicate_is_renamed_away_from_the_value() {
        // type Small = int { (all x: int | x == x) and $ < 10 }, about a value
        // that is itself named `x`.
        let ty = small_with_binder(|body| {
            E::EExpr::Quant(
                bool_ty(),
                E::Quantifier::All,
                "x".into(),
                int_ty(),
                Box::new(body),
                None,
            )
        });
        let variants = VariantInfo::new();
        let ctx = DomainCtx::new(&variants);
        let predicate = domain_predicate(&ty, &var(int_ty(), "x"), &ctx).unwrap();
        assert_eq!(ctx.take_captured_binder(), None);

        let E::EExpr::BinOp(_, E::BinOp::And, quantified, bound, _) = &predicate else {
            panic!("expected a conjunction: {predicate:?}");
        };
        // The quantifier binds a fresh name and its body follows the rename.
        let E::EExpr::Quant(_, _, binder, _, body, _) = quantified.as_ref() else {
            panic!("expected a quantifier: {quantified:?}");
        };
        assert_eq!(binder, "$bound_x");
        assert!(
            matches!(
                body.as_ref(),
                E::EExpr::BinOp(_, E::BinOp::Eq, l, r, _)
                    if matches!(l.as_ref(), E::EExpr::Var(_, n, _) if n == "$bound_x")
                        && matches!(r.as_ref(), E::EExpr::Var(_, n, _) if n == "$bound_x")
            ),
            "{body:?}"
        );
        // The bound on the value is about the free `x`, outside the binder.
        assert!(
            matches!(
                bound.as_ref(),
                E::EExpr::BinOp(_, E::BinOp::Lt, l, _, _)
                    if matches!(l.as_ref(), E::EExpr::Var(_, n, _) if n == "x")
            ),
            "{bound:?}"
        );
    }

    #[test]
    fn a_quantifier_over_another_name_is_left_alone() {
        let ty = small_with_binder(|body| {
            E::EExpr::Quant(
                bool_ty(),
                E::Quantifier::All,
                "x".into(),
                int_ty(),
                Box::new(body),
                None,
            )
        });
        let variants = VariantInfo::new();
        let ctx = DomainCtx::new(&variants);
        let predicate = domain_predicate(&ty, &var(int_ty(), "y"), &ctx).unwrap();
        assert_eq!(ctx.take_captured_binder(), None);
        let E::EExpr::BinOp(_, E::BinOp::And, quantified, _, _) = &predicate else {
            panic!("expected a conjunction: {predicate:?}");
        };
        assert!(
            matches!(quantified.as_ref(), E::EExpr::Quant(_, _, binder, _, _, _) if binder == "x"),
            "{quantified:?}"
        );
    }

    #[test]
    fn a_non_quantifier_binder_that_would_capture_is_reported() {
        // type Small = int { (let x = 0 in x == x) and $ < 10 }
        let ty = small_with_binder(|body| {
            E::EExpr::Let(
                vec![(
                    "x".into(),
                    None,
                    E::EExpr::Lit(int_ty(), E::Literal::Int(0), None),
                )],
                Box::new(body),
                None,
            )
        });
        let variants = VariantInfo::new();
        let ctx = DomainCtx::new(&variants);
        let _ = domain_predicate(&ty, &var(int_ty(), "x"), &ctx);
        assert_eq!(ctx.take_captured_binder(), Some("x".to_owned()));
        // The same type about a differently named value captures nothing.
        let _ = domain_predicate(&ty, &var(int_ty(), "y"), &ctx);
        assert_eq!(ctx.take_captured_binder(), None);
    }
}

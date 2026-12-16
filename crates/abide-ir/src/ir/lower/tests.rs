use super::relation_expr::lower_relation_expr;
use super::*;
use crate::ir::relation::{IRRelationExpr, IRRelationSource, IRRelationType};
use crate::ir::types::{IRAction, IRPattern};
use crate::span::Span;

#[test]
fn system_guard_keeps_the_nullary_call_and_its_owner() {
    let ast = abide_syntax::parse::parse_string(
        "system A { x:int=0; query ok() = x == 0; command tick() when ok() = { x' = 1; } }
         system B { x:int=1; pred ok() = x == 1; command tick() when ok() = { x' = 2; } }",
    )
    .unwrap();
    let (typed, errors) = abide_sema::elab::elaborate(&ast);
    assert!(errors.is_empty(), "{errors:?}");
    let (ir, errors) = lower_for_verification(&typed);
    assert!(!errors.has_errors(), "{errors:?}");
    for system in &ir.systems {
        let guard = &system.actions[0].guard;
        assert_eq!(
            guard.nullary_callee(),
            Some(format!("{}::ok", system.name).as_str()),
            "{guard:?}"
        );
    }
}

#[test]

fn query_body_binds_only_free_system_fields() {
    let ast = abide_syntax::parse::parse_string(
        "system S { x:int=0; query pos() = x > 0; query formal(x:int) = x > 0; }",
    )
    .unwrap();
    let (typed, errors) = abide_sema::elab::elaborate(&ast);
    assert!(errors.is_empty(), "{errors:?}");
    let (ir, errors) = lower_for_verification(&typed);
    assert!(!errors.has_errors(), "{errors:?}");
    for query in &ir.systems[0].queries {
        let IRExpr::BinOp { left, .. } = &query.body else {
            panic!()
        };
        let expected = if query.name == "pos" { "S::x" } else { "x" };
        assert!(
            matches!(left.as_ref(),IRExpr::Var{name,..} if name==expected),
            "{query:?}"
        );
    }
}

#[test]

fn entity_guard_embeds_only_resolved_literal_constants() {
    let ast = abide_syntax::parse::parse_string(
        "module Q; const LIMIT = 3; const CALC = 1 + 2;
         entity C { n:int=0; action inc() when n < LIMIT = { n' = n + 1; }
            action shadow(LIMIT: int) when n < LIMIT = { n' = n + 1; }
            action computed() when n < CALC = { n' = n + 1; } }",
    )
    .unwrap();
    let (typed, errors) = abide_sema::elab::elaborate(&ast);
    assert!(errors.is_empty(), "{errors:?}");
    let (ir, errors) = lower_for_verification(&typed);
    assert!(!errors.has_errors(), "{errors:?}");
    let guard = |name: &str| {
        let action = ir.entities[0]
            .transitions
            .iter()
            .find(|a| a.name == name)
            .unwrap();
        let IRExpr::BinOp { right, .. } = &action.guard else {
            panic!()
        };
        right.as_ref()
    };
    assert!(
        matches!(
            guard("inc"),
            IRExpr::Lit {
                value: LitVal::Int { value: 3 },
                ..
            }
        ),
        "{:?}",
        guard("inc")
    );
    assert!(matches!(guard("shadow"),IRExpr::Var{name,..} if name=="LIMIT"));
    assert!(matches!(guard("computed"),IRExpr::Var{name,..} if name.ends_with("::CALC")));
}

#[test]

fn system_derived_reads_lower_in_receiver_scope_and_respect_parameters() {
    let ast = abide_syntax::parse::parse_string(
        "fn fit(): int requires false { 42 }
         system A { n: int = 0; derived fit = offset; derived offset = 5;
            command tick() = { n' = fit; }
            command param(fit: int) = { n' = fit; }
            command call() = { n' = fit(); }
         }
         system B { n: int = 0; derived fit = 9; command tick() = { n' = fit; } }",
    )
    .unwrap();
    let (typed, errors) = abide_sema::elab::elaborate(&ast);
    assert!(errors.is_empty(), "{errors:?}");
    let (ir, errors) = lower_for_verification(&typed);
    assert!(!errors.has_errors(), "{errors:?}");
    let rhs = |owner: &str, action: &str| {
        let system = ir.systems.iter().find(|s| s.name == owner).unwrap();
        let step = system.actions.iter().find(|a| a.name == action).unwrap();
        let IRAction::ExprStmt {
            expr: IRExpr::BinOp { right, .. },
        } = &step.body[0]
        else {
            panic!("expected update")
        };
        right.as_ref()
    };
    assert!(matches!(rhs("A", "param"), IRExpr::Var { name, .. } if name == "fit"));
    assert_eq!(rhs("A", "call").nullary_callee(), Some("fit"));
    for (owner, expected) in [("A", 5), ("B", 9)] {
        let value = rhs(owner, "tick");
        assert!(
            matches!(value, IRExpr::Lit { value: LitVal::Int { value }, .. } if *value == expected),
            "{owner}: {value:?}"
        );
    }
}

#[test]
fn system_derived_reads_reject_dependency_capture_and_writes_to_aliases() {
    for (command, expected) in [
        (
            "tick(serial: int) = { dst' = fit; }",
            "capture local binding `serial`",
        ),
        ("tick() = { fit' = 7; }", "cannot prime derived field `fit`"),
    ] {
        let ast = abide_syntax::parse::parse_string(&format!(
            "system Counter {{ serial: int = 1; dst: int = 0; derived fit = serial; command {command} }}"
        )).unwrap();
        let (typed, errors) = abide_sema::elab::elaborate(&ast);
        assert!(errors.is_empty(), "{errors:?}");
        let (_, errors) = lower_for_verification(&typed);
        assert!(
            errors.has_errors() && format!("{errors:?}").contains(expected),
            "{errors:?}"
        );
    }
}

#[test]
fn nullary_call_survives_lowering_next_to_a_bound_value() {
    let ast = abide_syntax::parse::parse_string(
        "fn fit(): int requires false { 42 }
         system S { fit: int = 5; x: int = 0; command tick() = { x' = fit() + fit; } }",
    )
    .unwrap();
    let (typed, errors) = abide_sema::elab::elaborate(&ast);
    assert!(errors.is_empty(), "{errors:?}");
    let (ir, errors) = lower_for_verification(&typed);
    assert!(!errors.has_errors(), "{errors:?}");
    let action = serde_json::to_value(&ir.systems[0].actions[0].body[0]).unwrap();
    let sum = &action["expr"]["right"];
    assert_eq!(sum["right"]["tag"], "Var", "{sum}");
    assert_eq!(sum["right"]["name"], "fit", "{sum}");
    assert_eq!(sum["left"]["tag"], "App", "{sum}");
    assert_eq!(sum["left"]["func"]["name"], "fit", "{sum}");
    assert!(sum["left"]["arg"].is_null(), "{sum}");
}

#[test]
fn activated_verify_receiver_is_typed_in_initial_and_step_predicates() {
    let ast = abide_syntax::parse::parse_string(r"
        entity Repo { parent: Map<int, int> = Map(4, 3); }
        system Git(repos: Store<Repo>) {}
        verify ancestry {
          assume { store repos: Repo[1]; activate {r} in repos; let g = Git { repos: repos }; assume r.parent[4] == 3; }
          assert always r.parent[4] == 3;
        }
    ").unwrap();
    let (typed, errors) = abide_sema::elab::elaborate(&ast);
    assert!(errors.is_empty(), "{errors:?}");
    let (ir, errors) = lower_for_verification(&typed);
    assert!(!errors.has_errors(), "{errors:?}");
    let block = &ir.verifies[0];
    for predicate in [&block.initial_constraints[0], &block.asserts[0]] {
        let mut expr = predicate;
        while let IRExpr::Assume { expr: body, .. } | IRExpr::Always { body, .. } = expr {
            expr = body;
        }
        let assertion = serde_json::to_value(expr).unwrap();
        let field = &assertion["left"]["map"];
        assert_eq!(field["expr"]["type"]["tag"], "Entity", "{field}");
        assert_eq!(field["type"]["tag"], "Map", "{field}");
    }
}

#[test]
fn activated_scene_receiver_keeps_its_entity_and_map_sorts() {
    let ast = abide_syntax::parse::parse_string(
        r#"
        entity Repo { refs: Map<string, int> = Map("main", 1); }
        system Git(repos: Store<Repo>) {}
        scene read {
          given { store repos: Repo[1]; activate {repo} in repos; let g = Git { repos: repos }; }
          when {} then { assert repo.refs["main"] == 1; }
        }
    "#,
    )
    .unwrap();
    let (typed, errors) = abide_sema::elab::elaborate(&ast);
    assert!(errors.is_empty(), "{errors:?}");
    let (ir, errors) = lower_for_verification(&typed);
    assert!(!errors.has_errors(), "{errors:?}");
    let assertion = serde_json::to_value(&ir.scenes[0].assertions[0]).unwrap();
    let field = &assertion["left"]["map"];
    assert_eq!(field["expr"]["type"]["tag"], "Entity", "{field}");
    assert_eq!(field["type"]["tag"], "Map", "{field}");
}

#[test]
fn scene_query_application_retains_receiver_and_boolean_result() {
    let ast = abide_syntax::parse::parse_string(
        "system HeadRef { tip: int = 1; query points(n:int) = tip == n; }
         scene read { given { let refs = HeadRef {}; } when {} then { assert refs.points(1); } }",
    )
    .unwrap();
    let (typed, errors) = abide_sema::elab::elaborate(&ast);
    assert!(errors.is_empty(), "{errors:?}");
    let (ir, errors) = lower_for_verification(&typed);
    assert!(!errors.has_errors(), "{errors:?}");
    let call = &ir.scenes[0].assertions[0];
    assert!(
        matches!(call, IRExpr::App { func, ty: IRType::Bool, arg: Some(_), .. }
        if matches!(func.as_ref(), IRExpr::Var { name, .. } if name.ends_with("refs::points"))),
        "{call:?}"
    );
}

#[test]
fn scene_system_aliases_survive_lowering() {
    let ast = abide_syntax::parse::parse_string("system S { total: int = 0; } scene read { given { let s = S {}; } when {} then { assert s.total == 0; } }").unwrap();
    let (typed, errors) = abide_sema::elab::elaborate(&ast);
    assert!(errors.is_empty(), "{errors:?}");
    let (ir, errors) = super::lower(&typed);
    assert!(!errors.has_errors(), "{errors:?}");
    let scene = serde_json::to_value(&ir.scenes[0]).unwrap();
    assert_eq!(scene["system_aliases"]["s"], "S", "{scene}");
}

#[test]
fn operational_local_match_preserves_constructor_patterns() {
    let ast = abide_syntax::parse::parse_string("enum Outcome = Good | Bad; system S { command run() = { let outcome: Outcome = @Bad; match outcome { Good => {} Bad => {} } } }").unwrap();
    let (typed, errors) = abide_sema::elab::elaborate(&ast);
    assert!(errors.is_empty(), "{errors:?}");
    let (ir, errors) = super::lower(&typed);
    assert!(!errors.has_errors(), "{errors:?}");
    let IRAction::Match { arms, .. } = &ir.systems[0].actions[0].body[1] else {
        panic!("missing match")
    };
    assert!(
        matches!(&arms[0].pattern, IRPattern::PCtor { .. }),
        "{:?}",
        arms[0].pattern
    );
}

#[test]
fn operational_nested_groups_inherit_local_scope() {
    let ast = abide_syntax::parse::parse_string("entity C { x: int = 0; y: int = 0; } system S(cs: Store<C>) { command run() = { var n = 2; choose c: C where true { c.x' = n; c.y' = c.x; } } }").unwrap();
    let (typed, errors) = abide_sema::elab::elaborate(&ast);
    assert!(errors.is_empty(), "{errors:?}");
    let (ir, errors) = super::lower(&typed);
    assert!(!errors.has_errors(), "{errors:?}");
    let IRAction::Choose { ops, .. } = &ir.systems[0].actions[0].body[1] else {
        panic!("missing choose")
    };
    assert!(
        matches!(&ops[..], [IRAction::UpdateGroup { ops }] if ops.len() == 2),
        "{ops:?}"
    );
}

#[test]
fn operational_update_groups_are_explicit_in_serialized_ir() {
    let ast = abide_syntax::parse::parse_string("system S { x: int = 1; y: int = 0; command run() -> int = { var n = 2; x' = n; y' = x; n = n + 1; x' = n; return n; } }").unwrap();
    let (typed, errors) = abide_sema::elab::elaborate(&ast);
    assert!(errors.is_empty(), "{errors:?}");
    let (ir, errors) = super::lower(&typed);
    assert!(!errors.has_errors(), "{errors:?}");
    let body = serde_json::to_value(&ir.systems[0].actions[0].body).unwrap();
    let groups: Vec<_> = body
        .as_array()
        .unwrap()
        .iter()
        .filter(|item| item["tag"] == "UpdateGroup")
        .collect();
    assert_eq!(
        groups.len(),
        2,
        "source group boundaries must be serialized: {body}"
    );
    assert_eq!(groups[0]["ops"].as_array().unwrap().len(), 2);
    assert_eq!(groups[1]["ops"].as_array().unwrap().len(), 1);
}

#[test]
fn lower_field_preserves_intrinsic_identity_role() {
    let variants = VariantInfo::new();
    let ctx = LowerCtx::new(&variants, std::collections::HashSet::new());
    let mut field = E::EField {
        is_identity: true,
        name: "key".to_owned(),
        ty: E::Ty::Builtin(E::BuiltinTy::Identity),
        default: None,
        span: None,
    };
    assert!(lower_field(&field, &ctx).is_identity);
    field.is_identity = false;
    assert!(!lower_field(&field, &ctx).is_identity);
}

#[test]
fn lower_expr_propagates_span() {
    let sp = Span { start: 10, end: 20 };
    let expr = E::EExpr::Lit(
        E::Ty::Builtin(E::BuiltinTy::Int),
        E::Literal::Int(42),
        Some(sp),
    );
    let vi = VariantInfo::new();
    let ctx = LowerCtx::new(&vi, std::collections::HashSet::new());
    let ir = lower_expr(&expr, &ctx);
    match ir {
        IRExpr::Lit { span, .. } => assert_eq!(span, Some(sp)),
        other => panic!("expected Lit, got {other:?}"),
    }
}

#[test]
fn lower_expr_propagates_none_span() {
    let expr = E::EExpr::Lit(
        E::Ty::Builtin(E::BuiltinTy::Bool),
        E::Literal::Bool(true),
        None,
    );
    let vi = VariantInfo::new();
    let ctx = LowerCtx::new(&vi, std::collections::HashSet::new());
    let ir = lower_expr(&expr, &ctx);
    match ir {
        IRExpr::Lit { span, .. } => assert_eq!(span, None),
        other => panic!("expected Lit, got {other:?}"),
    }
}

/// Assignment (`=`) must lower to a distinct IR operator from equality
/// (`==`), otherwise the function verifier executes a body-position
/// equality comparison as a mutation. A PRIMED assignment is a
/// declarative next-state equality constraint and keeps `OpEq` for the
/// model-checking stack.
#[test]
fn lower_distinguishes_assignment_from_equality() {
    let vi = VariantInfo::new();
    let ctx = LowerCtx::new(&vi, std::collections::HashSet::new());
    let int_ty = || E::Ty::Builtin(E::BuiltinTy::Int);
    let var = |n: &str| E::EExpr::Var(int_ty(), n.to_owned(), None);

    // Unprimed assignment `x = y` → distinct `OpAssign`.
    let assign = E::EExpr::Assign(int_ty(), Box::new(var("x")), Box::new(var("y")), None);
    match lower_expr(&assign, &ctx) {
        IRExpr::BinOp { op, .. } => {
            assert_eq!(op, "OpAssign", "unprimed assignment must lower to OpAssign");
        }
        other => panic!("expected BinOp, got {other:?}"),
    }

    // Equality `x == y` → `OpEq`, never `OpAssign`.
    let eq = E::EExpr::BinOp(
        E::Ty::Builtin(E::BuiltinTy::Bool),
        E::BinOp::Eq,
        Box::new(var("x")),
        Box::new(var("y")),
        None,
    );
    match lower_expr(&eq, &ctx) {
        IRExpr::BinOp { op, .. } => assert_eq!(op, "OpEq", "equality must lower to OpEq"),
        other => panic!("expected BinOp, got {other:?}"),
    }

    // Primed assignment `x' = y` stays `OpEq` (next-state constraint).
    let primed = E::EExpr::Assign(
        int_ty(),
        Box::new(E::EExpr::Prime(int_ty(), Box::new(var("x")), None)),
        Box::new(var("y")),
        None,
    );
    match lower_expr(&primed, &ctx) {
        IRExpr::BinOp { op, left, .. } => {
            assert_eq!(
                op, "OpEq",
                "primed assignment stays OpEq for the transition encoder"
            );
            assert!(
                matches!(left.as_ref(), IRExpr::Prime { .. }),
                "primed assignment keeps its primed lhs"
            );
        }
        other => panic!("expected BinOp, got {other:?}"),
    }
}

#[test]
fn lower_tuple_literal_uses_first_class_tuple_ir() {
    let tuple_ty = E::Ty::Tuple(vec![
        E::Ty::Builtin(E::BuiltinTy::Int),
        E::Ty::Builtin(E::BuiltinTy::Bool),
    ]);
    let expr = E::EExpr::TupleLit(
        tuple_ty,
        vec![
            E::EExpr::Lit(E::Ty::Builtin(E::BuiltinTy::Int), E::Literal::Int(1), None),
            E::EExpr::Lit(
                E::Ty::Builtin(E::BuiltinTy::Bool),
                E::Literal::Bool(true),
                None,
            ),
        ],
        None,
    );
    let vi = VariantInfo::new();
    let ctx = LowerCtx::new(&vi, std::collections::HashSet::new());
    let ir = lower_expr(&expr, &ctx);
    match ir {
        IRExpr::Tuple { elements, ty, .. } => {
            assert_eq!(elements.len(), 2);
            assert_eq!(
                ty,
                IRType::Tuple {
                    elements: vec![IRType::Int, IRType::Bool],
                }
            );
        }
        other => panic!("expected first-class Tuple IR, got {other:?}"),
    }
}

#[test]
fn lower_expr_binop_propagates_span() {
    let sp = Span { start: 5, end: 15 };
    let a = E::EExpr::Lit(E::Ty::Builtin(E::BuiltinTy::Int), E::Literal::Int(1), None);
    let b = E::EExpr::Lit(E::Ty::Builtin(E::BuiltinTy::Int), E::Literal::Int(2), None);
    let expr = E::EExpr::BinOp(
        E::Ty::Builtin(E::BuiltinTy::Int),
        E::BinOp::Add,
        Box::new(a),
        Box::new(b),
        Some(sp),
    );
    let vi = VariantInfo::new();
    let ctx = LowerCtx::new(&vi, std::collections::HashSet::new());
    let ir = lower_expr(&expr, &ctx);
    match ir {
        IRExpr::BinOp { span, .. } => assert_eq!(span, Some(sp)),
        other => panic!("expected BinOp, got {other:?}"),
    }
}

#[test]
fn lower_expr_distinguishes_enum_constructors_from_enum_typed_variables() {
    let status_ty = E::Ty::Enum(
        "Status".to_owned(),
        vec!["Open".to_owned(), "Closed".to_owned()],
    );
    let vi = VariantInfo::new();
    let ctx = LowerCtx::new(&vi, std::collections::HashSet::new());

    let ctor = lower_expr(
        &E::EExpr::Var(status_ty.clone(), "Open".to_owned(), None),
        &ctx,
    );
    assert!(matches!(
        ctor,
        IRExpr::Ctor {
            enum_name,
            ctor,
            ..
        } if enum_name == "Status" && ctor == "Open"
    ));

    let var = lower_expr(
        &E::EExpr::Var(status_ty.clone(), "current".to_owned(), None),
        &ctx,
    );
    assert!(matches!(
        var,
        IRExpr::Var { name, ty, .. }
            if name == "current"
                && matches!(ty, IRType::Enum { ref name, .. } if name == "Status")
    ));

    let qualified_ctor = lower_expr(
        &E::EExpr::Qual(
            status_ty.clone(),
            "Status".to_owned(),
            "Closed".to_owned(),
            None,
        ),
        &ctx,
    );
    assert!(matches!(
        qualified_ctor,
        IRExpr::Ctor {
            enum_name,
            ctor,
            ..
        } if enum_name == "Status" && ctor == "Closed"
    ));

    let qualified_enum_var = lower_expr(
        &E::EExpr::Qual(status_ty, "Status".to_owned(), "current".to_owned(), None),
        &ctx,
    );
    assert!(matches!(
        qualified_enum_var,
        IRExpr::Var { name, ty, .. }
            if name == "Status::current"
                && matches!(ty, IRType::Enum { ref name, .. } if name == "Status")
    ));

    let qualified_field = lower_expr(
        &E::EExpr::Qual(
            E::Ty::Builtin(E::BuiltinTy::Int),
            "Order".to_owned(),
            "total".to_owned(),
            None,
        ),
        &ctx,
    );
    assert!(matches!(
        qualified_field,
        IRExpr::Var { name, ty, .. } if name == "Order::total" && ty == IRType::Int
    ));
}

#[test]
fn lower_ty_treats_resolved_named_enum_as_enum_reference() {
    let expr_variants = vec![
        E::EVariant::Record(
            "Lit".to_owned(),
            vec![("value".to_owned(), E::Ty::Builtin(E::BuiltinTy::Int))],
        ),
        E::EVariant::Record(
            "Neg".to_owned(),
            vec![("inner".to_owned(), E::Ty::Named("Expr".to_owned()))],
        ),
    ];
    let mut variants = VariantInfo::new();
    variants.insert("Expr".to_owned(), expr_variants.as_slice());
    let ctx = LowerCtx::new(&variants, std::collections::HashSet::new());

    let lowered = lower_ty(&E::Ty::Named("Expr".to_owned()), &ctx);

    let IRType::Enum { name, variants } = lowered else {
        panic!("resolved named enum should lower to an enum reference");
    };
    assert_eq!(name, "Expr");
    assert_eq!(variants.len(), 2);
    assert!(
        variants.iter().all(|variant| variant.fields.is_empty()),
        "enum references should be shallow to avoid recursive type expansion"
    );
    assert!(
        !ctx.diagnostics.borrow().has_errors(),
        "resolved named enum references should not emit lower diagnostics"
    );
}

#[test]
fn lower_proc_and_query_preserve_parameter_refinement_predicates() {
    let refinement_ty = positive_int_refinement_ty();
    let vi = VariantInfo::new();
    let ctx = LowerCtx::new(&vi, std::collections::HashSet::new());

    let proc = E::EProc {
        name: "fulfill".to_owned(),
        params: vec![("amount".to_owned(), refinement_ty.clone())],
        requires: None,
        nodes: vec![],
        edges: vec![],
        proc_uses: vec![],
        span: None,
    };
    let lowered_proc = super::system::lower_proc(&proc, &ctx);

    assert_eq!(lowered_proc.params[0].ty, IRType::Int);
    assert!(
        matches!(
            lowered_proc.requires,
            Some(IRExpr::BinOp { ref op, ref left, .. })
                if op == "OpGt"
                    && matches!(left.as_ref(), IRExpr::Var { name, .. } if name == "amount")
        ),
        "proc parameter refinement should lower into requires guard: {:?}",
        lowered_proc.requires
    );

    let query = E::EQuery {
        name: "positive".to_owned(),
        params: vec![("amount".to_owned(), refinement_ty)],
        body: E::EExpr::Lit(
            E::Ty::Builtin(E::BuiltinTy::Bool),
            E::Literal::Bool(true),
            None,
        ),
        span: None,
    };
    let lowered_query = super::system::lower_query(&query, &ctx);

    assert_eq!(lowered_query.params[0].ty, IRType::Int);
    assert!(
        matches!(
            lowered_query.requires.as_slice(),
            [IRExpr::BinOp { op, left, .. }]
                if op == "OpGt"
                    && matches!(left.as_ref(), IRExpr::Var { name, .. } if name == "amount")
        ),
        "query parameter refinement should lower into query preconditions: {:?}",
        lowered_query.requires
    );
}

#[test]
fn lower_interface_strips_refinement_types_from_signature_params() {
    let vi = VariantInfo::new();
    let ctx = LowerCtx::new(&vi, std::collections::HashSet::new());
    let interface = E::EInterface {
        name: "Gateway".to_owned(),
        commands: vec![E::ECommand {
            guards: Vec::new(),
            body_kind: abide_core::operation::OperationBodyKind::Atomic,
            preconditions: Vec::new(),
            name: "authorize".to_owned(),
            params: vec![("amount".to_owned(), positive_int_refinement_ty())],
            return_type: Some(E::Ty::Builtin(E::BuiltinTy::Bool)),
            span: None,
        }],
        queries: vec![E::EQuerySig {
            name: "remaining".to_owned(),
            params: vec![("amount".to_owned(), positive_int_refinement_ty())],
            return_type: E::Ty::Builtin(E::BuiltinTy::Int),
            span: None,
        }],
        span: None,
    };

    let aliases = std::collections::HashMap::new();
    let er = empty_elab_result();
    let lowered = lower_interface(&interface, &er, &aliases, &ctx);

    assert_eq!(lowered.commands[0].params[0].ty, IRType::Int);
    assert_eq!(lowered.queries[0].params[0].ty, IRType::Int);
    assert!(
        !ctx.diagnostics.borrow().has_errors(),
        "interface refinement parameter stripping should not emit lower diagnostics"
    );
}

#[test]
fn lower_fn_preserves_contracts_decreases_and_refinement_requires() {
    let vi = VariantInfo::new();
    let ctx = LowerCtx::new(&vi, std::collections::HashSet::new());
    let ef = E::EFn {
        is_atomic_computation: false,
        is_newtype_constructor: false,
        module: None,
        name: "discount".to_owned(),
        params: vec![("amount".to_owned(), positive_int_refinement_ty())],
        ret_ty: E::Ty::Builtin(E::BuiltinTy::Int),
        contracts: vec![
            E::EContract::Requires(gt_int_var("amount", 1)),
            E::EContract::Ensures(ge_int_var("result", 0)),
            E::EContract::Decreases {
                measures: vec![int_var("amount")],
                star: false,
            },
        ],
        body: int_var("amount"),
        span: None,
        file: None,
    };

    let lowered = lower_fn(&ef, &ctx);

    assert!(
        matches!(
            lowered.ty,
            IRType::Fn { ref param, ref result }
                if param.as_ref() == &IRType::Int && result.as_ref() == &IRType::Int
        ),
        "refined fn parameter should be stripped in fn type: {:?}",
        lowered.ty
    );
    assert!(
        matches!(
            lowered.body,
            IRExpr::Lam { ref param_type, .. } if param_type == &IRType::Int
        ),
        "refined fn parameter should be stripped in lambda body: {:?}",
        lowered.body
    );
    assert_eq!(lowered.requires.len(), 2);
    assert!(
        matches!(
            &lowered.requires[0],
            IRExpr::BinOp { op, left, .. }
                if op == "OpGt"
                    && matches!(left.as_ref(), IRExpr::Var { name, .. } if name == "amount")
        ),
        "refinement-derived requires should be prepended: {:?}",
        lowered.requires
    );
    assert!(
        matches!(
            &lowered.requires[1],
            IRExpr::BinOp { op, left, .. }
                if op == "OpGt"
                    && matches!(left.as_ref(), IRExpr::Var { name, .. } if name == "amount")
        ),
        "explicit requires should be preserved after refinement requires: {:?}",
        lowered.requires
    );
    assert!(
        matches!(
            lowered.ensures.as_slice(),
            [IRExpr::BinOp { op, left, .. }]
                if op == "OpGe"
                    && matches!(left.as_ref(), IRExpr::Var { name, .. } if name == "result")
        ),
        "ensures should be lowered: {:?}",
        lowered.ensures
    );
    let decreases = lowered.decreases.expect("decreases should lower");
    assert!(!decreases.star);
    assert_eq!(decreases.measures.len(), 1);
    assert!(matches!(
        &decreases.measures[0],
        IRExpr::Var { name, .. } if name == "amount"
    ));
}

#[test]
fn lower_while_preserves_invariants_and_decreases() {
    let vi = VariantInfo::new();
    let ctx = LowerCtx::new(&vi, std::collections::HashSet::new());
    let while_expr = E::EExpr::While(
        Box::new(gt_int_var("amount", 0)),
        vec![
            E::EContract::Invariant(ge_int_var("amount", 0)),
            E::EContract::Decreases {
                measures: vec![int_var("amount")],
                star: true,
            },
        ],
        Box::new(E::EExpr::Block(vec![int_var("amount")], None)),
        None,
    );

    let lowered = lower_expr(&while_expr, &ctx);

    let IRExpr::While {
        invariants,
        decreases,
        ..
    } = lowered
    else {
        panic!("expected while expression to lower to IR while");
    };
    assert!(
        matches!(
            invariants.as_slice(),
            [IRExpr::BinOp { op, left, .. }]
                if op == "OpGe"
                    && matches!(left.as_ref(), IRExpr::Var { name, .. } if name == "amount")
        ),
        "while invariant should be lowered: {invariants:?}"
    );
    let decreases = decreases.expect("while decreases should lower");
    assert!(decreases.star);
    assert_eq!(decreases.measures.len(), 1);
    assert!(matches!(
        &decreases.measures[0],
        IRExpr::Var { name, .. } if name == "amount"
    ));
}

#[test]
fn lower_action_strips_refinement_params_and_adds_guard() {
    let vi = VariantInfo::new();
    let ctx = LowerCtx::new(&vi, std::collections::HashSet::new());
    let action = E::EAction {
        body_kind: abide_core::operation::OperationBodyKind::Atomic,
        preconditions: Vec::new(),
        name: "charge".to_owned(),
        refs: vec![],
        params: vec![("amount".to_owned(), positive_int_refinement_ty())],
        guards: vec![],
        ensures: vec![],
        body: vec![],
        span: None,
    };

    let lowered = lower_action(&action, &ctx);

    assert_eq!(lowered.params[0].ty, IRType::Int);
    assert!(
        matches!(
            lowered.guard,
            IRExpr::BinOp { ref op, ref left, .. }
                if op == "OpGt"
                    && matches!(left.as_ref(), IRExpr::Var { name, .. } if name == "amount")
        ),
        "action refinement predicate should lower into guard: {:?}",
        lowered.guard
    );
}

fn positive_int_refinement_ty() -> E::Ty {
    E::Ty::Refinement(
        Box::new(E::Ty::Builtin(E::BuiltinTy::Int)),
        Box::new(E::EExpr::BinOp(
            E::Ty::Builtin(E::BuiltinTy::Bool),
            E::BinOp::Gt,
            Box::new(E::EExpr::Var(
                E::Ty::Builtin(E::BuiltinTy::Int),
                "$".to_owned(),
                None,
            )),
            Box::new(E::EExpr::Lit(
                E::Ty::Builtin(E::BuiltinTy::Int),
                E::Literal::Int(0),
                None,
            )),
            None,
        )),
    )
}

fn int_var(name: &str) -> E::EExpr {
    E::EExpr::Var(E::Ty::Builtin(E::BuiltinTy::Int), name.to_owned(), None)
}

fn int_lit(value: i64) -> E::EExpr {
    E::EExpr::Lit(
        E::Ty::Builtin(E::BuiltinTy::Int),
        E::Literal::Int(value),
        None,
    )
}

fn gt_int_var(name: &str, value: i64) -> E::EExpr {
    E::EExpr::BinOp(
        E::Ty::Builtin(E::BuiltinTy::Bool),
        E::BinOp::Gt,
        Box::new(int_var(name)),
        Box::new(int_lit(value)),
        None,
    )
}

fn ge_int_var(name: &str, value: i64) -> E::EExpr {
    E::EExpr::BinOp(
        E::Ty::Builtin(E::BuiltinTy::Bool),
        E::BinOp::Ge,
        Box::new(int_var(name)),
        Box::new(int_lit(value)),
        None,
    )
}

fn bool_var(name: &str) -> E::EExpr {
    E::EExpr::Var(E::Ty::Builtin(E::BuiltinTy::Bool), name.to_owned(), None)
}

fn bool_lit(value: bool) -> E::EExpr {
    E::EExpr::Lit(
        E::Ty::Builtin(E::BuiltinTy::Bool),
        E::Literal::Bool(value),
        None,
    )
}

fn empty_system(name: &str) -> E::ESystem {
    E::ESystem {
        name: name.to_owned(),
        implements: None,
        deps: vec![],
        fields: vec![],
        store_params: vec![],
        scopes: vec![],
        commands: vec![],
        actions: vec![],
        queries: vec![],
        fsm_decls: vec![],
        derived_fields: vec![],
        invariants: vec![],
        preds: vec![],
        let_bindings: vec![],
        procs: vec![],
        proc_uses: vec![],
        span: None,
    }
}

#[test]
fn lower_system_preserves_composed_entities_and_scoped_names() {
    let vi = VariantInfo::new();
    let ctx = LowerCtx::new(&vi, std::collections::HashSet::new());
    let aliases = std::collections::HashMap::new();
    let mut inventory = empty_system("Inventory");
    inventory.store_params = vec![E::EStoreParam {
        name: "products".to_owned(),
        entity_type: "Product".to_owned(),
        lo: Some(0),
        hi: Some(10),
    }];
    let mut billing = empty_system("Billing");
    billing.store_params = vec![E::EStoreParam {
        name: "orders".to_owned(),
        entity_type: "Order".to_owned(),
        lo: Some(0),
        hi: Some(10),
    }];
    let mut storefront = empty_system("Storefront");
    storefront.store_params = vec![E::EStoreParam {
        name: "carts".to_owned(),
        entity_type: "Cart".to_owned(),
        lo: Some(0),
        hi: Some(10),
    }];
    storefront.let_bindings = vec![
        E::ELetBinding {
            name: "inventory".to_owned(),
            system_type: "Inventory".to_owned(),
            store_bindings: vec![("products".to_owned(), "products".to_owned())],
        },
        E::ELetBinding {
            name: "inventory_read_model".to_owned(),
            system_type: "Inventory".to_owned(),
            store_bindings: vec![("products".to_owned(), "products".to_owned())],
        },
        E::ELetBinding {
            name: "billing".to_owned(),
            system_type: "Billing".to_owned(),
            store_bindings: vec![("orders".to_owned(), "orders".to_owned())],
        },
    ];
    storefront.commands = vec![E::ECommand {
        guards: Vec::new(),
        body_kind: abide_core::operation::OperationBodyKind::Atomic,
        preconditions: Vec::new(),
        name: "checkout".to_owned(),
        params: vec![("amount".to_owned(), positive_int_refinement_ty())],
        return_type: Some(E::Ty::Builtin(E::BuiltinTy::Bool)),
        span: None,
    }];
    storefront.actions = vec![E::ESystemAction {
        body_kind: abide_core::operation::OperationBodyKind::Atomic,
        preconditions: Vec::new(),
        name: "checkout".to_owned(),
        params: vec![("amount".to_owned(), positive_int_refinement_ty())],
        ensures: vec![],
        guards: vec![bool_var("can_ship")],
        body: vec![E::EEventAction::Expr(bool_var("internal_ok"))],
        return_expr: Some(bool_var("can_ship")),
        span: None,
    }];
    storefront.queries = vec![E::EQuery {
        name: "can_ship".to_owned(),
        params: vec![],
        body: bool_var("internal_ok"),
        span: None,
    }];
    storefront.preds = vec![E::EPred {
        name: "internal_ok".to_owned(),
        params: vec![],
        body: bool_var("can_ship"),
        span: None,
        file: None,
    }];
    storefront.derived_fields = vec![E::EDerived {
        name: "eligible".to_owned(),
        body: bool_var("can_ship"),
        ty: E::Ty::Builtin(E::BuiltinTy::Bool),
        span: None,
    }];
    storefront.invariants = vec![E::EInvariant {
        name: "safe".to_owned(),
        body: bool_var("can_ship"),
        span: None,
    }];
    let all_systems = vec![inventory, billing, storefront.clone()];

    let lowered = super::system::lower_system(&storefront, &all_systems, &aliases, &ctx);

    assert_eq!(lowered.store_params.len(), 1);
    assert_eq!(
        lowered.entities,
        vec!["Cart".to_owned(), "Product".to_owned(), "Order".to_owned()],
        "composed system entity types should be included without duplicate entries"
    );
    assert_eq!(lowered.commands[0].params[0].ty, IRType::Int);
    assert_eq!(lowered.actions[0].params[0].ty, IRType::Int);
    assert!(
        matches!(
            &lowered.actions[0].guard,
            IRExpr::BinOp { op, left, right, .. }
                if op == "OpAnd"
                    && matches!(left.as_ref(), IRExpr::BinOp { op, .. } if op == "OpGt")
                    && matches!(right.as_ref(), IRExpr::Var { name, .. } if name == "Storefront::can_ship")
        ),
        "action guard should combine refinement requires with qualified local query names: {:?}",
        lowered.actions[0].guard
    );
    assert!(
        matches!(
            lowered.actions[0].body.as_slice(),
            [IRAction::ExprStmt { expr: IRExpr::Var { name, .. } }]
                if name == "Storefront::internal_ok"
        ),
        "action bodies should qualify local pred/query references: {:?}",
        lowered.actions[0].body
    );
    assert!(
        matches!(
            lowered.actions[0].return_expr.as_ref(),
            Some(IRExpr::Var { name, .. }) if name == "Storefront::can_ship"
        ),
        "return expressions should qualify local pred/query references: {:?}",
        lowered.actions[0].return_expr
    );
    assert!(matches!(
        &lowered.derived_fields[0].body,
        IRExpr::Var { name, .. } if name == "Storefront::can_ship"
    ));
    assert!(matches!(
        &lowered.invariants[0].body,
        IRExpr::Var { name, .. } if name == "Storefront::can_ship"
    ));
    assert!(matches!(
        &lowered.preds[0].body,
        IRExpr::Var { name, .. } if name == "Storefront::can_ship"
    ));
    assert!(matches!(
        &lowered.queries[0].body,
        IRExpr::Var { name, .. } if name == "Storefront::internal_ok"
    ));
}

#[test]
fn lower_extern_preserves_may_params_and_local_fairness_assumptions() {
    let vi = VariantInfo::new();
    let ctx = LowerCtx::new(&vi, std::collections::HashSet::new());
    let ext = E::EExtern {
        name: "Gateway".to_owned(),
        implements: None,
        commands: vec![
            E::ECommand {
                guards: Vec::new(),
                body_kind: abide_core::operation::OperationBodyKind::Atomic,
                preconditions: Vec::new(),
                name: "authorize".to_owned(),
                params: vec![("amount".to_owned(), E::Ty::Builtin(E::BuiltinTy::Int))],
                return_type: Some(E::Ty::Builtin(E::BuiltinTy::Bool)),
                span: None,
            },
            E::ECommand {
                guards: Vec::new(),
                body_kind: abide_core::operation::OperationBodyKind::Atomic,
                preconditions: Vec::new(),
                name: "settle".to_owned(),
                params: vec![],
                return_type: None,
                span: None,
            },
        ],
        mays: vec![E::EMay {
            command: "authorize".to_owned(),
            returns: vec![bool_lit(true)],
            span: None,
        }],
        assumes: vec![
            E::EExternAssume::Fair(vec!["authorize".to_owned()], None),
            E::EExternAssume::StrongFair(vec!["settle".to_owned()], None),
            E::EExternAssume::Expr(bool_var("provider_ready"), None),
        ],
        span: None,
    };

    let lowered = super::system::lower_extern(&ext, &ctx);

    assert_eq!(lowered.commands.len(), 2);
    // May clauses remain available as call-triggered outcomes. The extern
    // marker lets schedulers exclude them from autonomous command selection.
    assert_eq!(lowered.actions.len(), 1);
    let outcome = &lowered.actions[0];
    assert_eq!(outcome.name, "authorize");
    assert_eq!(outcome.params.len(), 1);
    assert_eq!(outcome.params[0].name, "amount");
    assert_eq!(outcome.params[0].ty, IRType::Int);
    assert!(matches!(
        &outcome.return_expr,
        Some(IRExpr::Lit {
            value: LitVal::Bool { value: true },
            ..
        })
    ));
    assert!(outcome.body.is_empty());
    let pred_names: Vec<_> = lowered
        .preds
        .iter()
        .map(|pred| pred.name.as_str())
        .collect();
    assert!(pred_names.contains(&"__abide_extern__marker"));
    assert!(
        pred_names.contains(&"__abide_extern_assume_wf__authorize"),
        "weak fairness assumption should lower to hidden local predicate: {pred_names:?}"
    );
    assert!(
        pred_names.contains(&"__abide_extern_assume_sf__settle"),
        "strong fairness assumption should lower to hidden local predicate: {pred_names:?}"
    );
    assert!(
        pred_names.contains(&"__abide_extern_assume_expr__3"),
        "expression assumption should lower to hidden local predicate: {pred_names:?}"
    );
}

#[test]
fn lower_program_proc_synthesizes_refined_params_and_outcome_actions() {
    let mut variants = VariantInfo::new();
    let payment_variants = vec![
        E::EVariant::Simple("ok".to_owned()),
        E::EVariant::Simple("fail".to_owned()),
    ];
    variants.insert("PaymentResult".to_owned(), payment_variants.as_slice());
    let ctx = LowerCtx::new(&variants, std::collections::HashSet::new());
    let aliases = std::collections::HashMap::new();
    let mut gateway = empty_system("Gateway");
    gateway.commands = vec![E::ECommand {
        guards: Vec::new(),
        body_kind: abide_core::operation::OperationBodyKind::Atomic,
        preconditions: Vec::new(),
        name: "authorize".to_owned(),
        params: vec![("amount".to_owned(), E::Ty::Builtin(E::BuiltinTy::Int))],
        return_type: Some(E::Ty::Enum(
            "PaymentResult".to_owned(),
            vec!["ok".to_owned(), "fail".to_owned()],
        )),
        span: None,
    }];
    let mut program = empty_system("CheckoutProgram");
    program.let_bindings = vec![E::ELetBinding {
        name: "gateway".to_owned(),
        system_type: "Gateway".to_owned(),
        store_bindings: vec![],
    }];
    program.procs = vec![E::EProc {
        name: "checkout".to_owned(),
        params: vec![("amount".to_owned(), positive_int_refinement_ty())],
        requires: Some(gt_int_var("amount", 1)),
        nodes: vec![
            E::EProcNode {
                name: "charge".to_owned(),
                instance: "gateway".to_owned(),
                command: "authorize".to_owned(),
                args: vec![int_var("amount")],
            },
            E::EProcNode {
                name: "ship".to_owned(),
                instance: "self".to_owned(),
                command: "ship".to_owned(),
                args: vec![],
            },
        ],
        edges: vec![E::EProcEdge {
            target: "ship".to_owned(),
            condition: E::EProcDepCond::Fact {
                node: "charge".to_owned(),
                qualifier: Some("ok".to_owned()),
            },
        }],
        proc_uses: vec![],
        span: None,
    }];
    let all_systems = vec![gateway, program.clone()];

    let lowered = super::system::lower_system(&program, &all_systems, &aliases, &ctx);

    assert!(
        lowered
            .entities
            .iter()
            .any(|entity| entity.contains("checkout")),
        "program procs should add their hidden workflow entity to system entities: {:?}",
        lowered.entities
    );
    assert_eq!(lowered.procs[0].params.len(), 1);
    assert_eq!(lowered.procs[0].params[0].ty, IRType::Int);
    assert!(
        matches!(
            lowered.procs[0].requires.as_ref(),
            Some(IRExpr::BinOp { op, left, right, .. })
                if op == "OpAnd"
                    && matches!(left.as_ref(), IRExpr::BinOp { op, .. } if op == "OpGt")
                    && matches!(right.as_ref(), IRExpr::BinOp { op, .. } if op == "OpGt")
        ),
        "proc requires should include refinement and explicit guards: {:?}",
        lowered.procs[0].requires
    );
    assert!(
        lowered
            .commands
            .iter()
            .any(|command| command.name == "checkout" && command.params[0].ty == IRType::Int),
        "synthetic proc start command should use stripped refined params: {:?}",
        lowered.commands
    );
    let charge_action = lowered
        .actions
        .iter()
        .find(|action| {
            action.body.iter().any(|step| {
                matches!(
                    step,
                    IRAction::LetCrossCall { system, command, args, .. }
                        if system == "Gateway" && command == "authorize" && args.len() == 1
                )
            })
        })
        .expect("charge proc node should synthesize a cross-call action");
    assert!(
        charge_action
            .body
            .iter()
            .any(|step| matches!(step, IRAction::Match { arms, .. }
                if arms.iter().any(|arm| matches!(&arm.pattern, IRPattern::PCtor { name, .. } if name == "ok"))
                    && arms.iter().any(|arm| matches!(&arm.pattern, IRPattern::PCtor { name, .. } if name == "fail"))
                    && arms.len() == 2)),
        "each possible outcome must enable exactly its own arm: {:?}",
        charge_action.body
    );
    let Some(IRAction::Choose {
        var,
        entity,
        filter,
        ..
    }) = charge_action.body.iter().find_map(|op| {
        if let IRAction::Match { arms, .. } = op {
            arms.first()?.body.first()
        } else {
            None
        }
    })
    else {
        panic!("outcome node selects its instance")
    };
    assert!(
        matches!(&charge_action.guard, IRExpr::Exists { var: binder, domain: IRType::Entity { name }, body, .. }
        if binder == var && name == entity && body == filter),
        "the call must be enabled for precisely the instances it can advance"
    );
    let ok_arm_transition = charge_action.body.iter().find_map(|step| {
        let IRAction::Match { arms, .. } = step else {
            return None;
        };
        arms.iter().find_map(|arm| {
            if !matches!(&arm.pattern, IRPattern::PCtor { name, .. } if name == "ok") {
                return None;
            }
            arm.body.iter().find_map(|body_step| {
                let IRAction::Choose { ops, .. } = body_step else {
                    return None;
                };
                ops.iter().find_map(|op| {
                    let IRAction::Apply { transition, .. } = op else {
                        return None;
                    };
                    Some(transition.as_str())
                })
            })
        })
    });
    assert!(
        ok_arm_transition.is_some_and(|transition| transition.contains("ok")),
        "ok outcome arm should apply an ok-specific workflow transition, got {:?}",
        charge_action.body
    );
}

#[test]
fn lower_program_preserves_interface_metadata_and_implementors() {
    let mut er = empty_elab_result();
    er.interfaces.push(E::EInterface {
        name: "PaymentProcessor".to_owned(),
        commands: vec![E::ECommand {
            guards: Vec::new(),
            body_kind: abide_core::operation::OperationBodyKind::Atomic,
            preconditions: Vec::new(),
            name: "authorize".to_owned(),
            params: vec![("amount".to_owned(), E::Ty::Builtin(E::BuiltinTy::Int))],
            return_type: Some(E::Ty::Builtin(E::BuiltinTy::String)),
            span: None,
        }],
        queries: vec![],
        span: None,
    });
    er.systems.push(E::ESystem {
        name: "LocalGateway".to_owned(),
        implements: Some("PaymentProcessor".to_owned()),
        deps: vec![],
        fields: vec![],
        store_params: vec![],
        scopes: vec![],
        commands: vec![],
        actions: vec![],
        queries: vec![],
        fsm_decls: vec![],
        derived_fields: vec![],
        invariants: vec![],
        preds: vec![],
        let_bindings: vec![],
        procs: vec![],
        proc_uses: vec![],
        span: None,
    });
    er.externs.push(E::EExtern {
        name: "StripeGateway".to_owned(),
        implements: Some("PaymentProcessor".to_owned()),
        commands: vec![E::ECommand {
            guards: Vec::new(),
            body_kind: abide_core::operation::OperationBodyKind::Atomic,
            preconditions: Vec::new(),
            name: "authorize".to_owned(),
            params: vec![("amount".to_owned(), E::Ty::Builtin(E::BuiltinTy::Int))],
            return_type: Some(E::Ty::Builtin(E::BuiltinTy::String)),
            span: None,
        }],
        mays: vec![],
        assumes: vec![],
        span: None,
    });

    let (program, diagnostics) = lower(&er);

    assert!(
        !diagnostics.has_errors(),
        "interface metadata lowering should not report diagnostics: {:?}",
        diagnostics.diagnostics
    );
    let interface = program.interfaces.first().expect("interface metadata");
    assert_eq!(interface.name, "PaymentProcessor");
    assert_eq!(interface.commands.len(), 1);
    assert_eq!(interface.commands[0].name, "authorize");
    assert_eq!(interface.commands[0].params.len(), 1);
    assert_eq!(interface.commands[0].return_type, Some(IRType::String));
    assert!(interface.queries.is_empty());
    assert_eq!(interface.implementors.len(), 2);
    assert_eq!(interface.implementors[0].name, "LocalGateway");
    assert_eq!(
        interface.implementors[0].kind,
        IRInterfaceImplementorKind::System
    );
    assert_eq!(interface.implementors[1].name, "StripeGateway");
    assert_eq!(
        interface.implementors[1].kind,
        IRInterfaceImplementorKind::Extern
    );
}

#[test]
fn lower_extern_reports_multi_segment_fairness_instead_of_dropping_it() {
    let vi = VariantInfo::new();
    let ctx = LowerCtx::new(&vi, std::collections::HashSet::new());
    let span = Span { start: 10, end: 25 };
    let ext = E::EExtern {
        name: "Gateway".to_owned(),
        implements: None,
        commands: vec![
            E::ECommand {
                guards: Vec::new(),
                body_kind: abide_core::operation::OperationBodyKind::Atomic,
                preconditions: Vec::new(),
                name: "authorize".to_owned(),
                params: vec![],
                return_type: None,
                span: None,
            },
            E::ECommand {
                guards: Vec::new(),
                body_kind: abide_core::operation::OperationBodyKind::Atomic,
                preconditions: Vec::new(),
                name: "settle".to_owned(),
                params: vec![],
                return_type: None,
                span: None,
            },
        ],
        mays: vec![],
        assumes: vec![
            E::EExternAssume::Fair(
                vec!["Gateway".to_owned(), "authorize".to_owned()],
                Some(span),
            ),
            E::EExternAssume::StrongFair(
                vec!["Gateway".to_owned(), "settle".to_owned()],
                Some(span),
            ),
        ],
        span: None,
    };

    let lowered = super::system::lower_extern(&ext, &ctx);
    let diagnostics = ctx.take_diagnostics();

    assert!(
        diagnostics.has_errors(),
        "multi-segment extern fairness must produce a lower diagnostic"
    );
    assert!(
        diagnostics.diagnostics.iter().any(|diagnostic| diagnostic
            .message
            .contains("fairness assumptions must reference a local command name")),
        "expected actionable local-command diagnostic, got: {:?}",
        diagnostics.diagnostics
    );
    assert!(
        lowered
            .preds
            .iter()
            .all(|pred| !pred.name.contains("Gateway")),
        "multi-segment fairness should not synthesize misleading hidden preds: {:?}",
        lowered.preds
    );
}

fn empty_elab_result() -> E::ElabResult {
    E::ElabResult {
        module_name: None,
        includes: vec![],
        use_decls: vec![],
        aliases: std::collections::HashMap::new(),
        types: vec![],
        entities: vec![],
        interfaces: vec![],
        externs: vec![],
        systems: vec![],
        preds: vec![],
        props: vec![],
        verifies: vec![],
        scenes: vec![],
        theorems: vec![],
        axioms: vec![],
        lemmas: vec![],
        consts: vec![],
        fns: vec![],
        under_blocks: vec![],
    }
}

#[test]
fn lower_relation_join_uses_relation_ir() {
    let relation_ty =
        |left: E::Ty, right: E::Ty| E::Ty::Set(Box::new(E::Ty::Tuple(vec![left, right])));
    let customer_ty = E::Ty::Entity("Customer".to_owned());
    let order_customer = E::EExpr::Var(
        relation_ty(E::Ty::Entity("Order".to_owned()), customer_ty.clone()),
        "order_customer".to_owned(),
        None,
    );
    let customer_segment = E::EExpr::Var(
        relation_ty(customer_ty, E::Ty::Builtin(E::BuiltinTy::String)),
        "customer_segment".to_owned(),
        None,
    );
    let expr = E::EExpr::QualCall(
        relation_ty(
            E::Ty::Entity("Order".to_owned()),
            E::Ty::Builtin(E::BuiltinTy::String),
        ),
        "Rel".to_owned(),
        "join".to_owned(),
        vec![order_customer, customer_segment],
        None,
    );
    let vi = VariantInfo::new();
    let ctx = LowerCtx::new(&vi, std::collections::HashSet::new());

    let lowered = lower_relation_expr(&expr, &ctx).expect("relation join should lower");

    assert!(matches!(lowered, IRRelationExpr::Join(_, _)));
    assert_eq!(
        lowered.relation_type().expect("join type"),
        IRRelationType::binary(
            IRType::Entity {
                name: "Order".to_owned()
            },
            IRType::String
        )
    );
    let IRRelationExpr::Join(left, right) = lowered else {
        unreachable!("asserted above")
    };
    let IRRelationExpr::Symbol(left_symbol) = left.as_ref() else {
        panic!("left side should lower to a relation symbol")
    };
    assert_eq!(
        left_symbol.source,
        IRRelationSource::UserRelation {
            name: "order_customer".to_owned()
        }
    );
    let IRRelationExpr::Symbol(right_symbol) = right.as_ref() else {
        panic!("right side should lower to a relation symbol")
    };
    assert_eq!(
        right_symbol.source,
        IRRelationSource::UserRelation {
            name: "customer_segment".to_owned()
        }
    );
}

#[test]
fn lower_relation_project_uses_literal_columns() {
    let tuple_set_ty = E::Ty::Set(Box::new(E::Ty::Tuple(vec![
        E::Ty::Entity("Order".to_owned()),
        E::Ty::Entity("Customer".to_owned()),
        E::Ty::Builtin(E::BuiltinTy::String),
    ])));
    let projected_ty = E::Ty::Set(Box::new(E::Ty::Tuple(vec![
        E::Ty::Entity("Order".to_owned()),
        E::Ty::Builtin(E::BuiltinTy::String),
    ])));
    let expr = E::EExpr::QualCall(
        projected_ty,
        "Rel".to_owned(),
        "project".to_owned(),
        vec![
            E::EExpr::Var(tuple_set_ty, "order_customer_segment".to_owned(), None),
            E::EExpr::Lit(E::Ty::Builtin(E::BuiltinTy::Int), E::Literal::Int(0), None),
            E::EExpr::Lit(E::Ty::Builtin(E::BuiltinTy::Int), E::Literal::Int(2), None),
        ],
        None,
    );
    let vi = VariantInfo::new();
    let ctx = LowerCtx::new(&vi, std::collections::HashSet::new());

    let lowered = lower_relation_expr(&expr, &ctx).expect("relation project should lower");

    assert!(matches!(lowered, IRRelationExpr::Project { .. }));
    assert_eq!(
        lowered.relation_type().expect("project type"),
        IRRelationType::binary(
            IRType::Entity {
                name: "Order".to_owned()
            },
            IRType::String
        )
    );
    let IRRelationExpr::Project { columns, .. } = lowered else {
        unreachable!("asserted above")
    };
    assert_eq!(columns, vec![0, 2]);
}

#[test]
fn lower_relation_derived_operators_use_relation_ir() {
    let unary_ty = |name: &str| E::Ty::Set(Box::new(E::Ty::Entity(name.to_owned())));
    let binary_ty = |left: &str, right: &str| {
        E::Ty::Set(Box::new(E::Ty::Tuple(vec![
            E::Ty::Entity(left.to_owned()),
            E::Ty::Entity(right.to_owned()),
        ])))
    };
    let vi = VariantInfo::new();
    let ctx = LowerCtx::new(&vi, std::collections::HashSet::new());

    let product = E::EExpr::QualCall(
        binary_ty("Order", "Customer"),
        "Rel".to_owned(),
        "product".to_owned(),
        vec![
            E::EExpr::Var(unary_ty("Order"), "orders".to_owned(), None),
            E::EExpr::Var(unary_ty("Customer"), "customers".to_owned(), None),
        ],
        None,
    );
    assert!(matches!(
        lower_relation_expr(&product, &ctx).expect("product should lower"),
        IRRelationExpr::Product(_, _)
    ));

    let transpose = E::EExpr::QualCall(
        binary_ty("Customer", "Order"),
        "Rel".to_owned(),
        "transpose".to_owned(),
        vec![E::EExpr::Var(
            binary_ty("Order", "Customer"),
            "order_customer".to_owned(),
            None,
        )],
        None,
    );
    assert!(matches!(
        lower_relation_expr(&transpose, &ctx).expect("transpose should lower"),
        IRRelationExpr::Transpose(_)
    ));

    let edge = E::EExpr::Var(binary_ty("Node", "Node"), "edge".to_owned(), None);
    let closure = E::EExpr::QualCall(
        binary_ty("Node", "Node"),
        "Rel".to_owned(),
        "closure".to_owned(),
        vec![edge.clone()],
        None,
    );
    assert!(matches!(
        lower_relation_expr(&closure, &ctx).expect("closure should lower"),
        IRRelationExpr::TransitiveClosure(_)
    ));

    let reach = E::EExpr::QualCall(
        binary_ty("Node", "Node"),
        "Rel".to_owned(),
        "reach".to_owned(),
        vec![edge],
        None,
    );
    assert!(matches!(
        lower_relation_expr(&reach, &ctx).expect("reach should lower"),
        IRRelationExpr::ReflexiveTransitiveClosure(_)
    ));
}

#[test]
fn lower_relation_set_operators_use_relation_ir() {
    let rel_ty = E::Ty::Set(Box::new(E::Ty::Tuple(vec![
        E::Ty::Entity("Order".to_owned()),
        E::Ty::Entity("Customer".to_owned()),
    ])));
    let lhs = E::EExpr::Var(rel_ty.clone(), "lhs".to_owned(), None);
    let rhs = E::EExpr::Var(rel_ty.clone(), "rhs".to_owned(), None);
    let vi = VariantInfo::new();
    let ctx = LowerCtx::new(&vi, std::collections::HashSet::new());

    let union = E::EExpr::BinOp(
        rel_ty.clone(),
        E::BinOp::Add,
        Box::new(lhs.clone()),
        Box::new(rhs.clone()),
        None,
    );
    assert!(matches!(
        lower_relation_expr(&union, &ctx).expect("union should lower"),
        IRRelationExpr::Union(_, _)
    ));

    let intersection = E::EExpr::BinOp(
        rel_ty.clone(),
        E::BinOp::Mul,
        Box::new(lhs.clone()),
        Box::new(rhs.clone()),
        None,
    );
    assert!(matches!(
        lower_relation_expr(&intersection, &ctx).expect("intersection should lower"),
        IRRelationExpr::Intersection(_, _)
    ));

    let difference = E::EExpr::BinOp(rel_ty, E::BinOp::Sub, Box::new(lhs), Box::new(rhs), None);
    assert!(matches!(
        lower_relation_expr(&difference, &ctx).expect("difference should lower"),
        IRRelationExpr::Difference(_, _)
    ));
}

#[test]
fn lower_relation_tuple_set_literals_use_relation_ir() {
    let rel_ty = E::Ty::Set(Box::new(E::Ty::Tuple(vec![
        E::Ty::Entity("Order".to_owned()),
        E::Ty::Entity("Customer".to_owned()),
    ])));
    let vi = VariantInfo::new();
    let ctx = LowerCtx::new(&vi, std::collections::HashSet::new());

    let empty = E::EExpr::SetLit(rel_ty.clone(), vec![], None);
    assert!(matches!(
        lower_relation_expr(&empty, &ctx).expect("empty relation should lower"),
        IRRelationExpr::Empty(_)
    ));

    let tuple = E::EExpr::TupleLit(
        E::Ty::Tuple(vec![
            E::Ty::Entity("Order".to_owned()),
            E::Ty::Entity("Customer".to_owned()),
        ]),
        vec![
            E::EExpr::Var(E::Ty::Entity("Order".to_owned()), "order".to_owned(), None),
            E::EExpr::Var(
                E::Ty::Entity("Customer".to_owned()),
                "customer".to_owned(),
                None,
            ),
        ],
        None,
    );
    let singleton = E::EExpr::SetLit(rel_ty, vec![tuple], None);
    assert!(matches!(
        lower_relation_expr(&singleton, &ctx).expect("singleton relation should lower"),
        IRRelationExpr::SingletonTuple { .. }
    ));
}

#[test]
fn lower_relation_type_literal_preserves_nary_columns() {
    let rel_ty = E::Ty::Relation(vec![
        E::Ty::Entity("Order".to_owned()),
        E::Ty::Entity("Customer".to_owned()),
        E::Ty::Builtin(E::BuiltinTy::String),
    ]);
    let vi = VariantInfo::new();
    let ctx = LowerCtx::new(&vi, std::collections::HashSet::new());

    let empty = E::EExpr::SetLit(rel_ty, vec![], None);
    let lowered = lower_relation_expr(&empty, &ctx).expect("empty relation should lower");

    assert_eq!(lowered.relation_type().expect("relation type").arity(), 3);
}

#[test]
fn lower_relation_field_uses_store_scoped_relation_symbol() {
    let result_ty = E::Ty::Relation(vec![
        E::Ty::Entity("Order".to_owned()),
        E::Ty::Enum("Status".to_owned(), vec!["Pending".to_owned()]),
    ]);
    let expr = E::EExpr::QualCall(
        result_ty,
        "Rel".to_owned(),
        "field".to_owned(),
        vec![
            E::EExpr::Var(E::Ty::Store("Order".to_owned()), "orders".to_owned(), None),
            E::EExpr::Qual(
                E::Ty::Named("Order".to_owned()),
                "Order".to_owned(),
                "status".to_owned(),
                None,
            ),
        ],
        None,
    );
    let vi = VariantInfo::new();
    let ctx = LowerCtx::new(&vi, std::collections::HashSet::new());

    let lowered = lower_relation_expr(&expr, &ctx).expect("field relation should lower");

    let IRRelationExpr::Symbol(symbol) = lowered else {
        panic!("expected relation symbol");
    };
    assert_eq!(symbol.name, "orders.status");
    assert_eq!(
        symbol.source,
        IRRelationSource::EntityField {
            entity: "Order".to_owned(),
            field: "status".to_owned()
        }
    );
    assert_eq!(symbol.relation_type.arity(), 2);
}

#[test]
fn lower_expr_dispatches_only_supported_relation_qualified_calls() {
    let result_ty = E::Ty::Relation(vec![
        E::Ty::Entity("Order".to_owned()),
        E::Ty::Builtin(E::BuiltinTy::String),
    ]);
    let vi = VariantInfo::new();
    let ctx = LowerCtx::new(&vi, std::collections::HashSet::new());

    let field_call = lower_expr(
        &E::EExpr::QualCall(
            result_ty.clone(),
            "Rel".to_owned(),
            "field".to_owned(),
            vec![
                E::EExpr::Var(E::Ty::Store("Order".to_owned()), "orders".to_owned(), None),
                E::EExpr::Qual(
                    E::Ty::Named("Order".to_owned()),
                    "Order".to_owned(),
                    "status".to_owned(),
                    None,
                ),
            ],
            None,
        ),
        &ctx,
    );
    assert!(
        matches!(
            field_call,
            IRExpr::BinOp { ref op, ref right, .. }
                if op == "OpRelationField"
                    && matches!(right.as_ref(), IRExpr::Var { name, .. } if name == "Order::status")
        ),
        "Rel::field should lower to the relation-field IR operator: {field_call:?}"
    );

    let tuple_set_ty = E::Ty::Set(Box::new(E::Ty::Tuple(vec![
        E::Ty::Entity("Order".to_owned()),
        E::Ty::Entity("Customer".to_owned()),
        E::Ty::Builtin(E::BuiltinTy::String),
    ])));
    let project_call = lower_expr(
        &E::EExpr::QualCall(
            result_ty.clone(),
            "Rel".to_owned(),
            "project".to_owned(),
            vec![
                E::EExpr::Var(tuple_set_ty, "order_customer_segment".to_owned(), None),
                int_lit(0),
                int_lit(2),
            ],
            None,
        ),
        &ctx,
    );
    assert!(
        matches!(
            project_call,
            IRExpr::BinOp { ref op, .. } if op == "OpRelProject"
        ),
        "Rel::project with at least two args should lower to the relation-project IR operator: {project_call:?}"
    );

    let rel_project_without_columns = lower_expr(
        &E::EExpr::QualCall(
            result_ty.clone(),
            "Rel".to_owned(),
            "project".to_owned(),
            vec![E::EExpr::Var(
                E::Ty::Set(Box::new(E::Ty::Tuple(vec![
                    E::Ty::Entity("Order".to_owned()),
                    E::Ty::Builtin(E::BuiltinTy::String),
                ]))),
                "order_status".to_owned(),
                None,
            )],
            None,
        ),
        &ctx,
    );
    assert!(
        !matches!(rel_project_without_columns, IRExpr::BinOp { ref op, .. } if op == "OpRelProject"),
        "Rel::project without projection columns should stay off the relation-project path: {rel_project_without_columns:?}"
    );

    let set_project = lower_expr(
        &E::EExpr::QualCall(
            result_ty,
            "Set".to_owned(),
            "project".to_owned(),
            vec![E::EExpr::Var(
                E::Ty::Set(Box::new(E::Ty::Builtin(E::BuiltinTy::Int))),
                "xs".to_owned(),
                None,
            )],
            None,
        ),
        &ctx,
    );
    assert!(
        !matches!(set_project, IRExpr::BinOp { ref op, .. } if op == "OpRelProject"),
        "non-Rel project calls should stay off the Rel::project path: {set_project:?}"
    );
}

#[test]
fn lower_match_patterns_resolve_enum_constructor_binders_through_or_patterns() {
    let status_ty = E::Ty::Enum(
        "Status".to_owned(),
        vec!["Open".to_owned(), "Closed".to_owned(), "Paused".to_owned()],
    );
    let match_expr = E::EExpr::Match(
        Box::new(E::EExpr::Var(status_ty.clone(), "status".to_owned(), None)),
        vec![
            (E::EPattern::Var("Open".to_owned()), None, bool_lit(true)),
            (
                E::EPattern::Or(
                    Box::new(E::EPattern::Var("Closed".to_owned())),
                    Box::new(E::EPattern::Var("Paused".to_owned())),
                ),
                None,
                bool_lit(false),
            ),
            (
                E::EPattern::Var("other_status".to_owned()),
                None,
                bool_lit(false),
            ),
        ],
        None,
    );
    let vi = VariantInfo::new();
    let ctx = LowerCtx::new(&vi, std::collections::HashSet::new());

    let lowered = lower_expr(&match_expr, &ctx);

    let IRExpr::Match { arms, .. } = lowered else {
        panic!("expected match expression");
    };
    assert!(matches!(
        &arms[0].pattern,
        IRPattern::PCtor { name, fields } if name == "Open" && fields.is_empty()
    ));
    assert!(matches!(
        &arms[1].pattern,
        IRPattern::POr { left, right }
            if matches!(left.as_ref(), IRPattern::PCtor { name, .. } if name == "Closed")
                && matches!(right.as_ref(), IRPattern::PCtor { name, .. } if name == "Paused")
    ));
    assert!(matches!(
        &arms[2].pattern,
        IRPattern::PVar { name } if name == "other_status"
    ));
}

#[test]
fn lower_verify_propagates_span_and_file() {
    let sp = Span {
        start: 100,
        end: 200,
    };
    let ev = E::EVerify {
        name: "test".to_owned(),
        depth: None,
        stores: vec![E::EStoreDecl {
            name: "es".to_owned(),
            entity_type: "E".to_owned(),
            lo: 0,
            hi: 10,
        }],
        proc_bounds: vec![],
        let_bindings: vec![E::ELetBinding {
            name: "sys".to_owned(),
            system_type: "Sys".to_owned(),
            store_bindings: vec![("es".to_owned(), "es".to_owned())],
        }],
        activations: vec![],
        initial_constraints: vec![],
        assume_block: None,
        assumption_set: E::AssumptionSet::default_for_verify(),
        asserts: vec![E::EExpr::Lit(
            E::Ty::Builtin(E::BuiltinTy::Bool),
            E::Literal::Bool(true),
            None,
        )],
        return_claims: vec![],
        returns: vec![],
        span: Some(sp),
        file: Some("/test.ab".to_owned()),
    };
    let vi = VariantInfo::new();
    let ctx = LowerCtx::new(&vi, std::collections::HashSet::new());
    let ir = lower_verify(&ev, &std::collections::HashMap::new(), &ctx);
    assert_eq!(ir.span, Some(sp));
    assert_eq!(ir.file.as_deref(), Some("/test.ab"));
}

#[test]
fn lower_theorem_propagates_span_and_file() {
    let sp = Span { start: 50, end: 80 };
    let et = E::ETheorem {
        name: "thm".to_owned(),
        targets: vec!["Sys".to_owned()],
        assume_block: None,
        enclosing_under_idx: None,
        assumption_set: E::AssumptionSet::default_for_theorem_or_lemma(),
        invariants: vec![],
        shows: vec![E::EExpr::Lit(
            E::Ty::Builtin(E::BuiltinTy::Bool),
            E::Literal::Bool(true),
            None,
        )],
        by_file: Some("proofs/thm.agda".to_owned()),
        by_lemmas: vec![],
        span: Some(sp),
        file: Some("/proof.ab".to_owned()),
    };
    let vi = VariantInfo::new();
    let ctx = LowerCtx::new(&vi, std::collections::HashSet::new());
    let ir = lower_theorem(&et, &[], &[], &std::collections::HashMap::new(), &ctx);
    assert_eq!(ir.span, Some(sp));
    assert_eq!(ir.file.as_deref(), Some("/proof.ab"));
    assert_eq!(ir.by_file.as_deref(), Some("proofs/thm.agda"));
}

#[test]
fn lower_scene_propagates_span_and_file() {
    let sp = Span { start: 30, end: 60 };
    let es = E::EScene {
        name: "sc".to_owned(),
        stores: vec![],
        let_bindings: vec![E::ELetBinding {
            name: "sys".to_owned(),
            system_type: "Sys".to_owned(),
            store_bindings: vec![],
        }],
        givens: vec![],
        whens: vec![],
        thens: vec![],
        given_constraints: vec![],
        activations: vec![],
        span: Some(sp),
        file: Some("/scene.ab".to_owned()),
    };
    let vi = VariantInfo::new();
    let ctx = LowerCtx::new(&vi, std::collections::HashSet::new());
    let ir = lower_scene(&es, &std::collections::HashMap::new(), &ctx);
    assert_eq!(ir.span, Some(sp));
    assert_eq!(ir.file.as_deref(), Some("/scene.ab"));
}

#[test]
fn lower_scene_action_stays_operational_not_app() {
    let es = E::EScene {
        name: "sc".to_owned(),
        stores: vec![],
        let_bindings: vec![E::ELetBinding {
            name: "auth".to_owned(),
            system_type: "Auth".to_owned(),
            store_bindings: vec![],
        }],
        givens: vec![],
        whens: vec![E::ESceneWhen::Action {
            instance: "auth".to_owned(),
            store_bindings: vec![],
            var: "login_failed".to_owned(),
            system: "Auth".to_owned(),
            event: "login_failed".to_owned(),
            args: vec![E::EExpr::Lit(
                E::Ty::Builtin(E::BuiltinTy::Int),
                E::Literal::Int(5),
                None,
            )],
            card: Some("one".to_owned()),
        }],
        thens: vec![],
        given_constraints: vec![],
        activations: vec![],
        span: None,
        file: None,
    };
    let vi = VariantInfo::new();
    let ctx = LowerCtx::new(&vi, std::collections::HashSet::new());
    let ir = lower_scene(&es, &std::collections::HashMap::new(), &ctx);
    assert_eq!(ir.events.len(), 1);
    assert_eq!(ir.events[0].system, "Auth");
    assert_eq!(ir.events[0].event, "login_failed");
    assert_eq!(ir.events[0].args.len(), 1);
    assert!(
        !matches!(ir.events[0].args[0], IRExpr::App { .. }),
        "scene event occurrence should lower to IRSceneEvent metadata, not App"
    );
}

#[test]
fn lower_scene_records_textual_order_for_unordered_when_actions() {
    let es = E::EScene {
        name: "sc".to_owned(),
        stores: vec![],
        let_bindings: vec![E::ELetBinding {
            name: "doors".to_owned(),
            system_type: "Doors".to_owned(),
            store_bindings: vec![],
        }],
        givens: vec![],
        whens: vec![
            E::ESceneWhen::Action {
                instance: "doors".to_owned(),
                store_bindings: vec![],
                var: "doors_close".to_owned(),
                system: "Doors".to_owned(),
                event: "close".to_owned(),
                args: vec![],
                card: Some("one".to_owned()),
            },
            E::ESceneWhen::Action {
                instance: "doors".to_owned(),
                store_bindings: vec![],
                var: "doors_open".to_owned(),
                system: "Doors".to_owned(),
                event: "open".to_owned(),
                args: vec![],
                card: Some("one".to_owned()),
            },
        ],
        thens: vec![],
        given_constraints: vec![],
        activations: vec![],
        span: None,
        file: None,
    };
    let vi = VariantInfo::new();
    let ctx = LowerCtx::new(&vi, std::collections::HashSet::new());
    let ir = lower_scene(&es, &std::collections::HashMap::new(), &ctx);

    assert_eq!(ir.ordering.len(), 1);
    assert!(
        matches!(
            &ir.ordering[0],
            IRExpr::BinOp { op, left, right, .. }
                if op == "OpSeq"
                    && matches!(left.as_ref(), IRExpr::Var { name, .. } if name == "doors_close")
                    && matches!(right.as_ref(), IRExpr::Var { name, .. } if name == "doors_open")
        ),
        "unordered when actions should lower with textual OpSeq ordering, got: {:?}",
        ir.ordering
    );
}

#[test]
fn lower_axiom_propagates_span_and_file() {
    let sp = Span { start: 0, end: 25 };
    let ea = E::EAxiom {
        name: "ax".to_owned(),
        body: E::EExpr::Lit(
            E::Ty::Builtin(E::BuiltinTy::Bool),
            E::Literal::Bool(true),
            None,
        ),
        by_file: Some("proofs/ax.agda".to_owned()),
        span: Some(sp),
        file: Some("/ax.ab".to_owned()),
    };
    let vi = VariantInfo::new();
    let ctx = LowerCtx::new(&vi, std::collections::HashSet::new());
    let ir = lower_axiom(&ea, &ctx);
    assert_eq!(ir.span, Some(sp));
    assert_eq!(ir.file.as_deref(), Some("/ax.ab"));
    assert_eq!(ir.by_file.as_deref(), Some("proofs/ax.agda"));
}

#[test]
fn lower_fn_propagates_file() {
    let sp = Span { start: 10, end: 40 };
    let ef = E::EFn {
        is_atomic_computation: false,
        is_newtype_constructor: false,
        module: None,
        name: "f".to_owned(),
        params: vec![("x".to_owned(), E::Ty::Builtin(E::BuiltinTy::Int))],
        ret_ty: E::Ty::Builtin(E::BuiltinTy::Int),
        contracts: vec![],
        body: E::EExpr::Var(E::Ty::Builtin(E::BuiltinTy::Int), "x".to_owned(), None),
        span: Some(sp),
        file: Some("/fn.ab".to_owned()),
    };
    let vi = VariantInfo::new();
    let ctx = LowerCtx::new(&vi, std::collections::HashSet::new());
    let ir = lower_fn(&ef, &ctx);
    assert_eq!(ir.span, Some(sp));
    assert_eq!(ir.file.as_deref(), Some("/fn.ab"));
}

#[test]
fn lower_pred_propagates_file() {
    let sp = Span { start: 20, end: 50 };
    let ep = E::EPred {
        name: "p".to_owned(),
        params: vec![("x".to_owned(), E::Ty::Builtin(E::BuiltinTy::Int))],
        body: E::EExpr::Lit(
            E::Ty::Builtin(E::BuiltinTy::Bool),
            E::Literal::Bool(true),
            None,
        ),
        span: Some(sp),
        file: Some("/pred.ab".to_owned()),
    };
    let vi = VariantInfo::new();
    let ctx = LowerCtx::new(&vi, std::collections::HashSet::new());
    let ir = lower_pred(&ep, &ctx);
    assert_eq!(ir.span, Some(sp));
    assert_eq!(ir.file.as_deref(), Some("/pred.ab"));
}

#[test]
fn lower_prop_propagates_file() {
    let sp = Span { start: 30, end: 70 };
    let ep = E::EProp {
        name: "safe".to_owned(),
        target: Some("Sys".to_owned()),
        body: E::EExpr::Lit(
            E::Ty::Builtin(E::BuiltinTy::Bool),
            E::Literal::Bool(true),
            None,
        ),
        span: Some(sp),
        file: Some("/prop.ab".to_owned()),
    };
    let vi = VariantInfo::new();
    let ctx = LowerCtx::new(&vi, std::collections::HashSet::new());
    let ir = lower_prop(&ep, &ctx);
    assert_eq!(ir.span, Some(sp));
    assert_eq!(ir.file.as_deref(), Some("/prop.ab"));
}

#[test]
fn lower_create_preserves_explicit_target_store() {
    let vi = VariantInfo::new();
    let ctx = LowerCtx::new(&vi, std::collections::HashSet::new());
    let action = E::EEventAction::Create("Item".to_owned(), Some("target".to_owned()), vec![]);
    let lowered = system::lower_event_action(
        &action,
        &std::collections::HashMap::new(),
        &ctx,
        &mut std::collections::HashMap::new(),
    );
    let json = serde_json::to_value(lowered).unwrap();
    assert_eq!(json["store"], "target");
}

#[test]
fn operation_metadata_survives_elaboration_and_lowering_without_becoming_guards() {
    use abide_core::operation::OperationBodyKind;
    for (body, kind) in [
        ("= { value' = 1; }", OperationBodyKind::Atomic),
        ("{ value' = 1; }", OperationBodyKind::Process),
    ] {
        let source = format!("entity Item {{ value: int; action put() when true requires false {body} }} system S {{ value: int; command put() when true requires false {body} }} interface I {{ command put() requires false; }}");
        let ast = abide_syntax::parse::parse_string(&source).unwrap();
        let (typed, errors) = abide_sema::elab::elaborate(&ast);
        // Defined-operation contracts are verification obligations; the
        // interface signature has no checked caller boundary (abide-69cg.6).
        assert!(
            errors.iter().any(|error| error
                .message
                .contains("interface or extern command signatures")),
            "unchecked signature contracts must reject: {errors:?}"
        );
        assert_eq!(
            errors
                .iter()
                .any(|error| error.message.contains("process bodies")),
            kind == OperationBodyKind::Process
        );
        assert_eq!(typed.entities[0].actions[0].body_kind, kind);
        assert_eq!(typed.entities[0].actions[0].guards.len(), 1);
        assert_eq!(typed.entities[0].actions[0].preconditions.len(), 1);
        let (ir, errors) = super::lower(&typed);
        assert!(
            errors.has_errors(),
            "unchecked typed AST must not bypass capability checking"
        );
        let action = &ir.entities[0].transitions[0];
        assert_eq!(action.body_kind, kind);
        assert!(matches!(
            action.guard,
            IRExpr::Lit {
                value: LitVal::Bool { value: true },
                ..
            }
        ));
        assert!(matches!(
            action.preconditions.as_slice(),
            [IRExpr::Lit {
                value: LitVal::Bool { value: false },
                ..
            }]
        ));
        assert_eq!(ir.systems[0].actions[0].body_kind, kind);
        assert_eq!(ir.systems[0].commands[0].body_kind, kind);
        assert_eq!(ir.systems[0].actions[0].preconditions.len(), 1);
        assert_eq!(ir.interfaces[0].commands[0].preconditions.len(), 1);
    }
}

#[test]
fn lower_process_entity_retains_local_statements_instead_of_atomic_updates() {
    let ast = abide_syntax::parse::parse_string(
        "entity Cell { total: int = 0; action add() { var saved = total; total' = saved + 1; } }",
    )
    .unwrap();
    let (typed, _) =
        abide_sema::elab::elaborate_env_for_execution(abide_sema::elab::collect::collect(&ast));
    // Collection currently rejects this shape; test preservation independently
    // of that semantic capability gate, rather than accepting a parser failure.
    assert_eq!(typed.entities[0].actions[0].body.len(), 2);
    let (ir, _) = super::lower_for_execution(&typed);
    let transition = &ir.entities[0].transitions[0];
    assert!(matches!(
        transition.process_body.as_deref(),
        Some([IRExpr::VarDecl { .. }, IRExpr::BinOp { .. }])
    ));
    assert!(
        transition.updates.is_empty(),
        "a process is not also an atomic update relation"
    );
}

#[test]
fn lower_process_execution_preserves_parameter_domain_before_contracts() {
    let ast = abide_syntax::parse::parse_string(
        "system S { command run(n: int { $ > 0 }) requires 1 / n > 0 { } }",
    )
    .unwrap();
    let (env, errors) =
        abide_sema::elab::elaborate_env_for_execution(abide_sema::elab::collect::collect(&ast));
    assert!(errors.is_empty(), "{errors:?}");
    let (ir, diagnostics) = super::lower_for_execution(&env);
    assert!(!diagnostics.has_errors());
    assert!(
        matches!(
            ir.systems[0].actions[0].params[0].ty,
            crate::ir::types::IRType::Refinement { .. }
        ),
        "execution must retain the domain before requires/when"
    );
}

#[test]
fn repeated_system_bindings_retain_the_receiver_of_each_scene_event_and_verify_root() {
    let text = "system S { command run() = {} } scene example { given { let east = S {}; let west = S {}; } when { let a = west.run(); east.run(); } then { assert true; } } verify test { assume { let east = S {}; let west = S {}; } assert always true; }";
    let ast = abide_syntax::parse::parse_string(text).unwrap();
    let (typed, errors) = abide_sema::elab::elaborate(&ast);
    assert!(errors.is_empty(), "{errors:?}");
    let (ir, errors) = super::lower(&typed);
    assert!(!errors.has_errors(), "{errors:?}");
    let scene = serde_json::to_value(&ir.scenes[0]).unwrap();
    let verify = serde_json::to_value(&ir.verifies[0]).unwrap();
    assert_eq!(scene["events"][0]["instance"], "west");
    assert_eq!(scene["events"][1]["instance"], "east");
    assert_eq!(verify["systems"][0]["instance"], "east");
    assert_eq!(verify["systems"][1]["instance"], "west");
}

#[test]
fn replica_operations_remain_distinct_in_worker_transport() {
    let ast = abide_syntax::parse::parse_string("system Pay { command run() {} } verify v [depth: 4] { assume { let east = Pay {}; let west = Pay {}; fair* east.run; strong fair* west.run; } assert returns east.run; }").unwrap();
    let (typed, errors) =
        abide_sema::elab::elaborate_env_for_verification(abide_sema::elab::collect::collect(&ast));
    assert!(errors.is_empty(), "{errors:?}");
    let (ir, errors) = super::lower_for_verification(&typed);
    assert!(!errors.has_errors(), "{errors:?}");
    let encoded = serde_json::to_value(&ir.verifies[0]).unwrap();
    let assumptions = &encoded["assumption_set"];
    assert_eq!(assumptions["weak_fair"][0]["instance"], "east", "{encoded}");
    assert_eq!(assumptions["strong_fair"][0]["instance"], "west");
    assert_eq!(assumptions["process_fair"].as_array().unwrap().len(), 2);
    assert_eq!(encoded["returns"][0]["instance"], "east");
}

#[test]
fn checkout_index_keeps_its_record_type_and_function_initializer() {
    let ast = abide_syntax::parse::parse_string(
        "struct IndexState { staged: int } fn initial(): IndexState = IndexState { staged: 7 }; system Checkout { index: IndexState = initial(); }"
    ).unwrap();
    let (typed, errors) = abide_sema::elab::elaborate(&ast);
    assert!(errors.is_empty(), "{errors:?}");
    let (ir, errors) = super::lower(&typed);
    assert!(!errors.has_errors(), "{errors:?}");
    let fields = &ir.systems[0].fields;
    let [IRField {
        name,
        ty,
        default: Some(initializer),
        ..
    }] = fields.as_slice()
    else {
        panic!("expected a single initialized field: {fields:?}");
    };
    assert_eq!(name, "index");
    assert!(matches!(ty, IRType::Record { name, .. } if name == "IndexState"));
    assert_eq!(initializer.nullary_callee(), Some("initial"));
    assert!(matches!(initializer, IRExpr::App { ty: result, .. } if result == ty));
}

#[test]
fn a_detached_head_declares_a_string_object_id() {
    let ast = abide_syntax::parse::parse_string(include_str!(
        "../../../../abide/tests/fixtures/git-detached-head.ab"
    ))
    .unwrap();
    let (typed, errors) = abide_sema::elab::elaborate(&ast);
    assert!(errors.is_empty(), "{errors:?}");
    let (ir, diagnostics) = super::lower(&typed);
    assert!(!diagnostics.has_errors(), "{diagnostics:?}");
    let IRType::Enum { variants, .. } = &ir.systems[0].fields[0].ty else {
        panic!("expected Head")
    };
    assert_eq!(
        variants.iter().find(|v| v.name == "Direct").unwrap().fields[0].ty,
        IRType::String
    );
}

#[test]
fn nested_fairness_resolves_a_transitive_process_without_adding_a_scheduled_system() {
    let source = "system Leaf { phase: int = 0; command run() { phase' = 1; } command unused() { phase' = 2; } }
        system Middle { command visit() { Leaf::run(); } }
        system Root { command start() { Middle::visit(); } }
        verify nested { assume { let r = Root {}; strong fair* Leaf::run; } assert returns Leaf::run; }";
    for (target, valid) in [("Leaf::run", true), ("Leaf::unused", false)] {
        let ast = abide_syntax::parse::parse_string(
            &source.replace("strong fair* Leaf::run", &format!("strong fair* {target}")),
        )
        .unwrap();
        let (typed, errors) = abide_sema::elab::elaborate_env_for_verification(
            abide_sema::elab::collect::collect(&ast),
        );
        let (ir, diagnostics) = super::lower_for_verification(&typed);
        assert_eq!(
            errors
                .iter()
                .all(|e| e.severity != abide_sema::elab::error::Severity::Error)
                && !diagnostics.has_errors(),
            valid,
            "{errors:?} {diagnostics:?}"
        );
        if valid {
            let v = &ir.verifies[0];
            assert_eq!(v.systems.len(), 1);
            assert_eq!(v.systems[0].name, "Root");
            assert!(v
                .assumption_set
                .process_fair
                .iter()
                .any(|f| f.system == "Leaf" && f.command == "run" && f.strong));
        }
    }
}

#[test]
fn bitvector_reduces_before_division_and_carries_its_input_domain() {
    let ast = abide_syntax::parse::parse_string("fn step(x: bv<4>): bv<4> = (x + 1) / 2;").unwrap();
    let (typed, errors) = abide_sema::elab::elaborate(&ast);
    assert!(errors.is_empty(), "{errors:?}");
    let (ir, errors) = super::lower(&typed);
    assert!(!errors.has_errors(), "{errors:?}");
    let function = &ir.functions[0];
    assert!(!function.requires.is_empty());
    let IRExpr::Lam { body, .. } = &function.body else {
        panic!("missing parameter")
    };
    let IRExpr::BinOp { op, left, .. } = body.as_ref() else {
        panic!("missing division")
    };
    assert_eq!(op, "OpDiv");
    let IRExpr::BinOp { op, right, .. } = left.as_ref() else {
        panic!("missing reduction")
    };
    assert_eq!(op, "OpMod");
    assert!(matches!(
        right.as_ref(),
        IRExpr::Lit {
            value: LitVal::Int { value: 16 },
            ..
        }
    ));
}

#[test]
fn bitvector_signed_projection_uses_the_high_bit_instead_of_an_unresolved_call() {
    let ast = abide_syntax::parse::parse_string("fn decode(x: bv<4>): int = signed(x);").unwrap();
    let (typed, errors) = abide_sema::elab::elaborate(&ast);
    assert!(errors.is_empty(), "{errors:?}");
    let (ir, errors) = super::lower(&typed);
    assert!(!errors.has_errors(), "{errors:?}");
    let IRExpr::Lam { body, .. } = &ir.functions[0].body else {
        panic!("missing parameter")
    };
    let text = format!("{body:?}");
    assert!(
        text.contains("OpMod")
            && text.contains("value: 8")
            && text.contains("value: 16")
            && !text.contains("Apply"),
        "{text}"
    );
}

#[test]
fn bitvector_conversion_emits_a_single_checked_domain_per_width() {
    let ast = abide_syntax::parse::parse_string(
        "fn check(n: int): bv<8> { bv<8>(n) } fn twice(n: int): bv<8> { bv<8>(n+1) }",
    )
    .unwrap();
    let (typed, errors) = abide_sema::elab::elaborate(&ast);
    assert!(errors.is_empty(), "{errors:?}");
    let (ir, errors) = super::lower(&typed);
    assert!(!errors.has_errors(), "{errors:?}");
    assert_eq!(ir.functions.len(), 3);
    let helper = &ir.functions[2];
    assert_eq!(helper.name, "$bv<8>");
    assert_eq!(helper.requires.len(), 1);
    let req = format!("{:?}", helper.requires);
    for fragment in ["OpGe", "value: 0", "OpLt", "value: 256"] {
        assert!(req.contains(fragment), "{req}");
    }
    for f in &ir.functions[..2] {
        let IRExpr::Lam { body, .. } = &f.body else {
            panic!("missing body")
        };
        assert!(
            matches!(body.as_ref(), IRExpr::App { func, .. } if matches!(func.as_ref(), IRExpr::Var {name,..} if name == &helper.name))
        );
    }
}

#[test]
fn bitvector_conversion_narrowing_and_sign_extension_reduce_at_destination_width() {
    let ast = abide_syntax::parse::parse_string(
        "fn low(n: bv<16>): bv<8> { truncate<8>(n) } fn wide(n: bv<4>): bv<8> { sign_extend<8>(n) }"
    ).unwrap();
    let (typed, errors) = abide_sema::elab::elaborate(&ast);
    assert!(errors.is_empty(), "{errors:?}");
    let (ir, errors) = super::lower(&typed);
    assert!(!errors.has_errors(), "{errors:?}");
    assert_eq!(ir.functions.len(), 2);
    for f in &ir.functions {
        let IRExpr::Lam { body, .. } = &f.body else {
            panic!("missing body")
        };
        let IRExpr::BinOp { op, right, .. } = body.as_ref() else {
            panic!("missing reduction")
        };
        assert_eq!(op, "OpMod");
        assert!(matches!(
            right.as_ref(),
            IRExpr::Lit {
                value: LitVal::Int { value: 256 },
                ..
            }
        ));
    }
}

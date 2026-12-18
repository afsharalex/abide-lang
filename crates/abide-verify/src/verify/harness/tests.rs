#![allow(clippy::needless_borrows_for_generic_args)]

use super::super::smt::{self, AbideSolver, SatResult};
use super::*;
use crate::ir::types::{
    IRAction, IRAssumptionSet, IRCommand, IRCommandRef, IRField, IRFsm, IRFsmTransition, IRProgram,
    IRQuery, IRStutterProvenance, IRSystem, IRSystemAction, IRTransRef, IRTypeEntry, IRUpdate,
    IRVariant, IRVariantField, LitVal,
};

fn make_order_entity() -> IREntity {
    IREntity {
        name: "Order".to_owned(),
        fields: vec![
            IRField {
                is_identity: false,
                name: "id".to_owned(),
                ty: IRType::Identity,
                default: None,
                initial_constraint: None,
            },
            IRField {
                is_identity: false,
                name: "status".to_owned(),
                ty: IRType::Enum {
                    name: "OrderStatus".to_owned(),
                    variants: vec![
                        IRVariant::simple("Pending"),
                        IRVariant::simple("Confirmed"),
                        IRVariant::simple("Shipped"),
                    ],
                },
                default: None,
                initial_constraint: None,
            },
            IRField {
                is_identity: false,
                name: "total".to_owned(),
                ty: IRType::Int,
                default: None,
                initial_constraint: None,
            },
        ],
        transitions: vec![IRTransition {
            process_body: None,
            body_kind: abide_core::operation::OperationBodyKind::Atomic,
            preconditions: Vec::new(),
            param_domains: Vec::new(),
            name: "confirm".to_owned(),
            refs: vec![],
            params: vec![],
            guard: IRExpr::BinOp {
                op: "OpEq".to_owned(),
                left: Box::new(IRExpr::Var {
                    name: "status".to_owned(),
                    ty: IRType::Int,

                    span: None,
                }),
                right: Box::new(IRExpr::Ctor {
                    enum_name: "OrderStatus".to_owned(),
                    ctor: "Pending".to_owned(),
                    args: vec![],
                    span: None,
                }),
                ty: IRType::Bool,

                span: None,
            },
            updates: vec![IRUpdate {
                field: "status".to_owned(),
                value: IRExpr::Ctor {
                    enum_name: "OrderStatus".to_owned(),
                    ctor: "Confirmed".to_owned(),
                    args: vec![],
                    span: None,
                },
            }],
            postcondition: None,
        }],
        derived_fields: vec![],
        invariants: vec![],
        fsm_decls: vec![],
    }
}

fn make_vctx() -> VerifyContext {
    let mut vctx = VerifyContext {
        match_depth: 0,
        invariant_candidates: Default::default(),
        variants: super::super::context::VariantMap::new(),
        enum_ranges: HashMap::new(),
        entities: HashMap::new(),
        adt_sorts: HashMap::new(),
        enum_types: HashMap::new(),
        command_params: HashMap::new(),
        extern_systems: HashSet::new(),
        system_queries: HashMap::new(),
        defs: super::defenv::DefEnv::from_ir(&crate::ir::types::IRProgram {
            interfaces: vec![],
            types: vec![],
            constants: vec![],
            functions: vec![],
            entities: vec![],
            systems: vec![],
            verifies: vec![],
            theorems: vec![],
            axioms: vec![],
            lemmas: vec![],
            scenes: vec![],
        }),
    };
    let (min, max) = vctx.variants.register_enum(
        "OrderStatus",
        &[
            "Pending".to_owned(),
            "Confirmed".to_owned(),
            "Shipped".to_owned(),
        ],
    );
    vctx.enum_ranges
        .insert("OrderStatus".to_owned(), (min, max));
    let (min, max) = vctx.variants.register_enum(
        "UiStatus",
        &["Idle".to_owned(), "Ready".to_owned(), "Done".to_owned()],
    );
    vctx.enum_ranges.insert("UiStatus".to_owned(), (min, max));
    vctx
}

#[test]
fn payload_enum_state_slots_have_the_constructor_sort() {
    let mut entity = make_order_entity();
    let ty = IRType::Enum {
        name: "Head".into(),
        variants: vec![IRVariant {
            name: "Direct".into(),
            fields: vec![IRVariantField {
                name: "oid".into(),
                ty: IRType::Int,
            }],
        }],
    };
    entity.fields[1].ty = ty.clone();
    let pool = create_slot_pool(&[entity], &HashMap::new(), 1).unwrap();
    let value = pool.field_at("Order", 0, "status", 0).unwrap();
    assert_eq!(
        smt::dynamic_sort(&value.to_dynamic()),
        smt::ir_type_to_sort(&ty).unwrap()
    );
}

#[test]
fn intrinsic_identity_is_unique_stable_and_separate_from_references() {
    let mut user = make_order_entity();
    user.name = "User".to_owned();
    user.fields[0].is_identity = true;
    user.fields.push(IRField {
        is_identity: false,
        name: "owner_ref".to_owned(),
        ty: IRType::Identity,
        default: None,
        initial_constraint: None,
    });
    let mut other = user.clone();
    other.name = "Session".to_owned();
    let pool = create_slot_pool(
        &[user, other],
        &HashMap::from([("User".to_owned(), 2), ("Session".to_owned(), 1)]),
        2,
    )
    .expect("valid test encoding");
    let a = pool.field_at("User", 0, "id", 0).unwrap();
    for (entity, slot) in [("User", 1), ("Session", 0)] {
        let b = pool.field_at(entity, slot, "id", 0).unwrap();
        let solver = AbideSolver::new();
        solver.assert(&smt::smt_eq(a, b).unwrap());
        assert_eq!(
            solver.check(),
            SatResult::Unsat,
            "different entities must have different identities"
        );
    }
    let solver = AbideSolver::new();
    solver.assert(&smt::bool_not(
        &smt::smt_eq(a, pool.field_at("User", 0, "id", 2).unwrap()).unwrap(),
    ));
    assert_eq!(
        solver.check(),
        SatResult::Unsat,
        "identity cannot change over time"
    );
    let solver = AbideSolver::new();
    for slot in 0..2 {
        solver
            .assert(&smt::smt_eq(a, pool.field_at("User", slot, "owner_ref", 0).unwrap()).unwrap());
    }
    assert_eq!(
        solver.check(),
        SatResult::Sat,
        "references may share an identity"
    );
}

fn make_system_with_int_fields() -> IRSystem {
    IRSystem {
        name: "Ui".to_owned(),
        store_params: vec![],
        fields: vec![
            IRField {
                is_identity: false,
                name: "screen".to_owned(),
                ty: IRType::Int,
                default: None,
                initial_constraint: None,
            },
            IRField {
                is_identity: false,
                name: "mode".to_owned(),
                ty: IRType::Int,
                default: None,
                initial_constraint: None,
            },
        ],
        entities: vec![],
        commands: vec![IRCommand {
            body_kind: abide_core::operation::OperationBodyKind::Atomic,
            guards: Vec::new(),
            preconditions: Vec::new(),
            name: "handle".to_owned(),
            params: vec![],
            return_type: None,
        }],
        actions: vec![IRSystemAction {
            body_kind: abide_core::operation::OperationBodyKind::Atomic,
            preconditions: Vec::new(),
            param_domains: Vec::new(),
            postcondition: None,
            name: "handle".to_owned(),
            params: vec![],
            guard: IRExpr::Lit {
                ty: IRType::Bool,
                value: LitVal::Bool { value: true },
                span: None,
            },
            body: vec![IRAction::ExprStmt {
                expr: IRExpr::BinOp {
                    op: "OpEq".to_owned(),
                    left: Box::new(IRExpr::Prime {
                        expr: Box::new(IRExpr::Var {
                            name: "screen".to_owned(),
                            ty: IRType::Int,
                            span: None,
                        }),
                        span: None,
                    }),
                    right: Box::new(IRExpr::Lit {
                        ty: IRType::Int,
                        value: LitVal::Int { value: 1 },
                        span: None,
                    }),
                    ty: IRType::Bool,
                    span: None,
                },
            }],
            return_expr: None,
        }],
        fsm_decls: vec![],
        derived_fields: vec![],
        invariants: vec![],
        queries: vec![],
        preds: vec![],
        let_bindings: vec![],
        procs: vec![],
    }
}

fn make_system_with_fsm_field() -> IRSystem {
    IRSystem {
        name: "Ui".to_owned(),
        store_params: vec![],
        fields: vec![IRField {
            is_identity: false,
            name: "status".to_owned(),
            ty: IRType::Enum {
                name: "UiStatus".to_owned(),
                variants: vec![],
            },
            default: None,
            initial_constraint: None,
        }],
        entities: vec![],
        commands: vec![IRCommand {
            body_kind: abide_core::operation::OperationBodyKind::Atomic,
            guards: Vec::new(),
            preconditions: Vec::new(),
            name: "advance".to_owned(),
            params: vec![],
            return_type: None,
        }],
        actions: vec![IRSystemAction {
            body_kind: abide_core::operation::OperationBodyKind::Atomic,
            preconditions: Vec::new(),
            param_domains: Vec::new(),
            postcondition: None,
            name: "advance".to_owned(),
            params: vec![],
            guard: IRExpr::Lit {
                ty: IRType::Bool,
                value: LitVal::Bool { value: true },
                span: None,
            },
            body: vec![IRAction::ExprStmt {
                expr: IRExpr::BinOp {
                    op: "OpEq".to_owned(),
                    left: Box::new(IRExpr::Prime {
                        expr: Box::new(IRExpr::Var {
                            name: "status".to_owned(),
                            ty: IRType::Enum {
                                name: "UiStatus".to_owned(),
                                variants: vec![],
                            },
                            span: None,
                        }),
                        span: None,
                    }),
                    right: Box::new(IRExpr::Ctor {
                        enum_name: "UiStatus".to_owned(),
                        ctor: "Done".to_owned(),
                        span: None,
                        args: vec![],
                    }),
                    ty: IRType::Bool,
                    span: None,
                },
            }],
            return_expr: None,
        }],
        fsm_decls: vec![IRFsm {
            field: "status".to_owned(),
            enum_name: "UiStatus".to_owned(),
            transitions: vec![IRFsmTransition {
                from: "Idle".to_owned(),
                to: "Ready".to_owned(),
            }],
        }],
        derived_fields: vec![],
        invariants: vec![],
        queries: vec![],
        preds: vec![],
        let_bindings: vec![],
        procs: vec![],
    }
}

fn make_billing_query_program() -> (IRProgram, IRSystem) {
    let system = IRSystem {
        name: "Billing".to_owned(),
        store_params: vec![],
        fields: vec![],
        entities: vec![],
        commands: vec![],
        actions: vec![],
        fsm_decls: vec![],
        derived_fields: vec![],
        invariants: vec![],
        queries: vec![IRQuery {
            name: "payable".to_owned(),
            params: vec![IRTransParam {
                name: "amount".to_owned(),
                ty: IRType::Int,
            }],
            requires: vec![],
            body: IRExpr::BinOp {
                op: "OpGe".to_owned(),
                left: Box::new(IRExpr::Var {
                    name: "amount".to_owned(),
                    ty: IRType::Int,
                    span: None,
                }),
                right: Box::new(IRExpr::Lit {
                    ty: IRType::Int,
                    value: LitVal::Int { value: 0 },
                    span: None,
                }),
                ty: IRType::Bool,
                span: None,
            },
        }],
        preds: vec![],
        let_bindings: vec![],
        procs: vec![],
    };
    let program = IRProgram {
        interfaces: vec![],
        types: vec![],
        constants: vec![],
        functions: vec![],
        entities: vec![],
        systems: vec![system.clone()],
        verifies: vec![],
        theorems: vec![],
        axioms: vec![],
        lemmas: vec![],
        scenes: vec![],
    };
    (program, system)
}

fn assert_value_eq(actual: &SmtValue, expected: &SmtValue) {
    let solver = AbideSolver::new();
    solver.assert(&smt::smt_eq(actual, expected).expect("value equality"));
    assert_eq!(solver.check(), SatResult::Sat);
}

#[test]
fn slot_expr_family_helpers_cover_representative_dispatch() {
    let entity = make_order_entity();
    let vctx = make_vctx();
    let pool = create_slot_pool(
        std::slice::from_ref(&entity),
        &HashMap::from([(entity.name.clone(), 1_usize)]),
        2,
    )
    .expect("valid test encoding");
    let entity_param_types = HashMap::new();
    let store_param_types = HashMap::new();
    let ctx = SlotEncodeCtx {
        pool: &pool,
        vctx: &vctx,
        entity: "Order",
        slot: 0,
        params: HashMap::new(),
        bindings: HashMap::new(),
        system_name: "",
        entity_param_types: &entity_param_types,
        store_param_types: &store_param_types,
    };

    let int_lit = IRExpr::Lit {
        ty: IRType::Int,
        value: LitVal::Int { value: 4 },
        span: None,
    };
    assert_value_eq(
        &super::expr::try_encode_slot_literal_expr(&int_lit).expect("literal family"),
        &smt::int_val(4),
    );

    let status_var = IRExpr::Var {
        name: "status".to_owned(),
        ty: IRType::Int,
        span: None,
    };
    let status_value = super::expr::try_encode_slot_var_or_field_expr(&ctx, &status_var, 0)
        .expect("var family")
        .expect("var value");
    assert_value_eq(
        &status_value,
        pool.field_at("Order", 0, "status", 0).unwrap(),
    );

    let other_total_expr = IRExpr::Field {
        expr: Box::new(IRExpr::Var {
            name: "other".to_owned(),
            ty: IRType::Identity,
            span: None,
        }),
        field: "total".to_owned(),
        ty: IRType::Int,
        span: None,
    };
    let bound_ctx = SlotEncodeCtx {
        pool: &pool,
        vctx: &vctx,
        entity: "Order",
        slot: 0,
        params: HashMap::new(),
        bindings: HashMap::from([("other".to_owned(), ("Order".to_owned(), 0_usize))]),
        system_name: "",
        entity_param_types: &entity_param_types,
        store_param_types: &store_param_types,
    };
    let other_total =
        super::expr::try_encode_slot_var_or_field_expr(&bound_ctx, &other_total_expr, 0)
            .expect("field family")
            .expect("field value");
    assert_value_eq(&other_total, pool.field_at("Order", 0, "total", 0).unwrap());

    let pending_ctor = IRExpr::Ctor {
        enum_name: "OrderStatus".to_owned(),
        ctor: "Pending".to_owned(),
        args: vec![],
        span: None,
    };
    super::expr::try_encode_slot_constructor_expr(&ctx, &pending_ctor, 0)
        .expect("ctor family")
        .expect("ctor value");

    let decision_ty = IRType::Enum {
        name: "Decision".to_owned(),
        variants: vec![
            IRVariant {
                name: "Accept".to_owned(),
                fields: vec![IRVariantField {
                    name: "allowed".to_owned(),
                    ty: IRType::Bool,
                }],
            },
            IRVariant::simple("Reject"),
        ],
    };
    let payload_ir = IRProgram {
        types: vec![IRTypeEntry {
            name: "Decision".to_owned(),
            ty: decision_ty,
        }],
        ..IRProgram {
            interfaces: vec![],
            types: vec![],
            constants: vec![],
            functions: vec![],
            entities: vec![],
            systems: vec![],
            verifies: vec![],
            theorems: vec![],
            axioms: vec![],
            lemmas: vec![],
            scenes: vec![],
        }
    };
    let payload_vctx = VerifyContext::from_ir(&payload_ir);
    let payload_ctx = SlotEncodeCtx {
        pool: &pool,
        vctx: &payload_vctx,
        entity: "Order",
        slot: 0,
        params: HashMap::new(),
        bindings: HashMap::new(),
        system_name: "",
        entity_param_types: &entity_param_types,
        store_param_types: &store_param_types,
    };
    let accept_true = IRExpr::Ctor {
        enum_name: "Decision".to_owned(),
        ctor: "Accept".to_owned(),
        args: vec![(
            "allowed".to_owned(),
            IRExpr::Lit {
                ty: IRType::Bool,
                value: LitVal::Bool { value: true },
                span: None,
            },
        )],
        span: None,
    };
    assert!(matches!(
        super::expr::try_encode_slot_constructor_expr(&payload_ctx, &accept_true, 0)
            .expect("payload ctor family")
            .expect("payload ctor value"),
        SmtValue::Dynamic(_)
    ));
    let reject = IRExpr::Ctor {
        enum_name: "Decision".to_owned(),
        ctor: "Reject".to_owned(),
        args: vec![],
        span: None,
    };
    assert!(matches!(
        super::expr::try_encode_slot_constructor_expr(&payload_ctx, &reject, 0)
            .expect("fieldless payload enum ctor family")
            .expect("fieldless payload enum ctor value"),
        SmtValue::Dynamic(_)
    ));
    let accept_missing_field = IRExpr::Ctor {
        enum_name: "Decision".to_owned(),
        ctor: "Accept".to_owned(),
        args: vec![],
        span: None,
    };
    let missing_field_error =
        super::expr::try_encode_slot_constructor_expr(&payload_ctx, &accept_missing_field, 0)
            .expect("payload ctor family")
            .expect_err("payload ctor should require its field");
    assert!(
        missing_field_error.contains("requires 1 field argument"),
        "{missing_field_error}"
    );

    let equals_expr = IRExpr::BinOp {
        op: "OpEq".to_owned(),
        left: Box::new(int_lit.clone()),
        right: Box::new(IRExpr::Lit {
            ty: IRType::Int,
            value: LitVal::Int { value: 4 },
            span: None,
        }),
        ty: IRType::Bool,
        span: None,
    };
    assert_value_eq(
        &super::expr::try_encode_slot_operator_expr(&ctx, &equals_expr, 0)
            .expect("operator family")
            .expect("operator value"),
        &smt::bool_val(true),
    );

    let seq_expr = IRExpr::SeqLit {
        elements: vec![int_lit.clone()],
        ty: IRType::Seq {
            element: Box::new(IRType::Int),
        },
        span: None,
    };
    let sequence = super::expr::try_encode_slot_collection_expr(&ctx, &seq_expr, 0)
        .expect("collection family")
        .expect("collection value");
    assert_value_eq(
        &smt::seq_length(&sequence, &IRType::Int).unwrap(),
        &smt::int_val(1),
    );
    assert_value_eq(
        &smt::seq_index(&sequence, &smt::int_val(0), &IRType::Int).unwrap(),
        &smt::int_val(4),
    );

    let exact_choose_expr = IRExpr::Choose {
        var: "n".to_owned(),
        domain: IRType::Int,
        predicate: Some(Box::new(IRExpr::BinOp {
            op: "OpEq".to_owned(),
            left: Box::new(IRExpr::Var {
                name: "n".to_owned(),
                ty: IRType::Int,
                span: None,
            }),
            right: Box::new(IRExpr::Lit {
                ty: IRType::Int,
                value: LitVal::Int { value: 3 },
                span: None,
            }),
            ty: IRType::Bool,
            span: None,
        })),
        ty: IRType::Int,
        span: None,
    };
    assert_value_eq(
        &super::expr::try_encode_slot_choose_expr(&ctx, &exact_choose_expr, 0)
            .expect("choose family")
            .expect("choose value"),
        &smt::int_val(3),
    );

    let range_choose_expr = IRExpr::Choose {
        var: "n".to_owned(),
        domain: IRType::Int,
        predicate: Some(Box::new(IRExpr::BinOp {
            op: "OpGe".to_owned(),
            left: Box::new(IRExpr::Var {
                name: "n".to_owned(),
                ty: IRType::Int,
                span: None,
            }),
            right: Box::new(IRExpr::Lit {
                ty: IRType::Int,
                value: LitVal::Int { value: 3 },
                span: None,
            }),
            ty: IRType::Bool,
            span: None,
        })),
        ty: IRType::Int,
        span: None,
    };
    let range_choose_error = super::expr::try_encode_slot_choose_expr(&ctx, &range_choose_expr, 0)
        .expect("choose family")
        .expect_err("non-singleton choose should be unsupported");
    assert!(
        range_choose_error.contains("slot expression encoding not yet supported"),
        "{range_choose_error}"
    );

    let prime_total = IRExpr::Prime {
        expr: Box::new(IRExpr::Var {
            name: "total".to_owned(),
            ty: IRType::Int,
            span: None,
        }),
        span: None,
    };
    let next_total = super::expr::try_encode_slot_control_expr(&ctx, &prime_total, 1)
        .expect("control family")
        .expect("control value");
    let total_t0 = pool.field_at("Order", 0, "total", 0).unwrap();
    let total_t1 = pool.field_at("Order", 0, "total", 1).unwrap();
    let total_t2 = pool.field_at("Order", 0, "total", 2).unwrap();
    let solver = AbideSolver::new();
    solver.assert(smt::smt_neq(total_t0, total_t2).expect("distinguish step 0"));
    solver.assert(smt::smt_neq(total_t1, total_t2).expect("distinguish step 1"));
    solver.assert(smt::smt_eq(&next_total, total_t2).expect("prime step"));
    assert_eq!(solver.check(), SatResult::Sat);
}

#[test]
fn slot_expr_field_respects_system_struct_context() {
    let entity = make_order_entity();
    let vctx = make_vctx();
    let system = IRSystem {
        fields: vec![IRField {
            is_identity: false,
            name: "ui.screen".to_owned(),
            ty: IRType::Int,
            default: None,
            initial_constraint: None,
        }],
        ..make_system_with_int_fields()
    };
    let pool = create_slot_pool_with_systems(
        std::slice::from_ref(&entity),
        &HashMap::from([(entity.name.clone(), 1_usize)]),
        0,
        std::slice::from_ref(&system),
    )
    .expect("valid test encoding");
    let entity_param_types = HashMap::new();
    let store_param_types = HashMap::new();
    let ctx = SlotEncodeCtx {
        pool: &pool,
        vctx: &vctx,
        entity: "Order",
        slot: 0,
        params: HashMap::new(),
        bindings: HashMap::new(),
        system_name: "Ui",
        entity_param_types: &entity_param_types,
        store_param_types: &store_param_types,
    };

    let struct_field_expr = IRExpr::Field {
        expr: Box::new(IRExpr::Var {
            name: "ui".to_owned(),
            ty: IRType::Int,
            span: None,
        }),
        field: "screen".to_owned(),
        ty: IRType::Int,
        span: None,
    };
    let encoded = super::expr::try_encode_slot_var_or_field_expr(&ctx, &struct_field_expr, 0)
        .expect("system struct field family")
        .expect("system struct field value");
    assert_value_eq(
        &encoded,
        pool.system_field_at("Ui", "ui.screen", 0)
            .expect("ui.screen"),
    );

    let mut pool_with_unregistered_system_field = create_slot_pool_with_systems(
        std::slice::from_ref(&entity),
        &HashMap::from([(entity.name.clone(), 1_usize)]),
        0,
        std::slice::from_ref(&system),
    )
    .expect("valid test encoding");
    pool_with_unregistered_system_field
        .system_field_vars
        .insert(
            ("Ui".to_owned(), "ghost.total".to_owned()),
            vec![smt::int_val(999)],
        );
    let ctx_with_unregistered_system_field = SlotEncodeCtx {
        pool: &pool_with_unregistered_system_field,
        vctx: &vctx,
        entity: "Order",
        slot: 0,
        params: HashMap::new(),
        bindings: HashMap::new(),
        system_name: "Ui",
        entity_param_types: &entity_param_types,
        store_param_types: &store_param_types,
    };
    let unregistered_struct_field_expr = IRExpr::Field {
        expr: Box::new(IRExpr::Var {
            name: "ghost".to_owned(),
            ty: IRType::Int,
            span: None,
        }),
        field: "total".to_owned(),
        ty: IRType::Int,
        span: None,
    };
    let encoded = super::expr::try_encode_slot_var_or_field_expr(
        &ctx_with_unregistered_system_field,
        &unregistered_struct_field_expr,
        0,
    )
    .expect("field family")
    .expect("field value");
    let current_total = pool_with_unregistered_system_field
        .field_at("Order", 0, "total", 0)
        .expect("current slot total");
    let solver = AbideSolver::new();
    solver.assert(smt::smt_neq(current_total, &smt::int_val(999)).expect("distinguishing value"));
    solver.assert(smt::smt_eq(&encoded, current_total).expect("field resolution"));
    assert_eq!(solver.check(), SatResult::Sat);
}

#[test]
fn slot_expr_field_ignores_system_fields_without_system_context() {
    let entity = make_order_entity();
    let vctx = make_vctx();
    let mut pool = create_slot_pool(
        std::slice::from_ref(&entity),
        &HashMap::from([(entity.name.clone(), 1_usize)]),
        0,
    )
    .expect("valid test encoding");
    pool.system_field_vars.insert(
        ("".to_owned(), "ghost.total".to_owned()),
        vec![smt::int_val(999)],
    );
    let entity_param_types = HashMap::new();
    let store_param_types = HashMap::new();
    let ctx = SlotEncodeCtx {
        pool: &pool,
        vctx: &vctx,
        entity: "Order",
        slot: 0,
        params: HashMap::new(),
        bindings: HashMap::new(),
        system_name: "",
        entity_param_types: &entity_param_types,
        store_param_types: &store_param_types,
    };

    let field_expr = IRExpr::Field {
        expr: Box::new(IRExpr::Var {
            name: "ghost".to_owned(),
            ty: IRType::Int,
            span: None,
        }),
        field: "total".to_owned(),
        ty: IRType::Int,
        span: None,
    };
    let encoded = super::expr::try_encode_slot_var_or_field_expr(&ctx, &field_expr, 0)
        .expect("field family")
        .expect("field value");
    assert_value_eq(
        &encoded,
        pool.field_at("Order", 0, "total", 0)
            .expect("current slot total"),
    );
}

#[test]
fn fire_tracking_keeps_underscore_command_and_clause_identities_distinct() {
    let systems: Vec<_> = [("Gateway_mail", "send"), ("Gateway", "mail_send")]
        .into_iter()
        .map(|(system, command)| IRSystem {
            name: system.to_owned(),
            store_params: vec![],
            fields: vec![],
            entities: vec![],
            commands: vec![IRCommand {
                body_kind: abide_core::operation::OperationBodyKind::Atomic,
                guards: Vec::new(),
                preconditions: Vec::new(),
                name: command.to_owned(),
                params: vec![],
                return_type: None,
            }],
            actions: vec![IRSystemAction {
                body_kind: abide_core::operation::OperationBodyKind::Atomic,
                preconditions: Vec::new(),
                param_domains: Vec::new(),
                postcondition: None,
                name: command.to_owned(),
                params: vec![],
                guard: IRExpr::Lit {
                    ty: IRType::Bool,
                    value: LitVal::Bool { value: true },
                    span: None,
                },
                body: vec![],
                return_expr: None,
            }],
            fsm_decls: vec![],
            derived_fields: vec![],
            invariants: vec![],
            queries: vec![],
            preds: vec![],
            let_bindings: vec![],
            procs: vec![],
        })
        .collect();
    let vctx = make_vctx();
    let pool = create_slot_pool_with_systems(&[], &HashMap::new(), 1, &systems)
        .expect("valid test encoding");
    let tracking = transition_constraints_with_fire(
        &pool,
        &vctx,
        &[],
        &systems,
        1,
        &IRAssumptionSet::default_for_verify(),
    );
    for selected in 0..2 {
        let solver = AbideSolver::new();
        for constraint in &tracking.constraints {
            solver.assert(constraint);
        }
        for (index, system) in systems.iter().enumerate() {
            let key = (system.name.clone(), system.commands[0].name.clone());
            let fire = &tracking.fire_vars[&key][0];
            solver.assert(if index == selected {
                fire.clone()
            } else {
                smt::bool_not(fire)
            });
        }
        assert_eq!(
            solver.check(),
            SatResult::Sat,
            "either command must fire independently"
        );
    }
}

#[test]
fn fire_tracking_aggregates_multi_clause_commands_per_step() {
    let entity = make_order_entity();
    let vctx = make_vctx();
    let pool = create_slot_pool_with_systems(
        std::slice::from_ref(&entity),
        &HashMap::from([(entity.name.clone(), 1_usize)]),
        2,
        &[IRSystem {
            name: "Shop".to_owned(),
            store_params: vec![],
            fields: vec![],
            entities: vec![entity.name.clone()],
            commands: vec![IRCommand {
                body_kind: abide_core::operation::OperationBodyKind::Atomic,
                guards: Vec::new(),
                preconditions: Vec::new(),
                name: "tick".to_owned(),
                params: vec![],
                return_type: None,
            }],
            actions: vec![
                IRSystemAction {
                    body_kind: abide_core::operation::OperationBodyKind::Atomic,
                    preconditions: Vec::new(),
                    param_domains: Vec::new(),
                    postcondition: None,
                    name: "tick".to_owned(),
                    params: vec![],
                    guard: IRExpr::Lit {
                        ty: IRType::Bool,
                        value: LitVal::Bool { value: true },
                        span: None,
                    },
                    body: vec![],
                    return_expr: None,
                },
                IRSystemAction {
                    body_kind: abide_core::operation::OperationBodyKind::Atomic,
                    preconditions: Vec::new(),
                    param_domains: Vec::new(),
                    postcondition: None,
                    name: "tick".to_owned(),
                    params: vec![],
                    guard: IRExpr::Lit {
                        ty: IRType::Bool,
                        value: LitVal::Bool { value: true },
                        span: None,
                    },
                    body: vec![],
                    return_expr: None,
                },
            ],
            fsm_decls: vec![],
            derived_fields: vec![],
            invariants: vec![],
            queries: vec![],
            preds: vec![],
            let_bindings: vec![],
            procs: vec![],
        }],
    )
    .expect("valid test encoding");

    let fire_tracking = transition_constraints_with_fire(
        &pool,
        &vctx,
        &[entity],
        &[IRSystem {
            name: "Shop".to_owned(),
            store_params: vec![],
            fields: vec![],
            entities: vec!["Order".to_owned()],
            commands: vec![IRCommand {
                body_kind: abide_core::operation::OperationBodyKind::Atomic,
                guards: Vec::new(),
                preconditions: Vec::new(),
                name: "tick".to_owned(),
                params: vec![],
                return_type: None,
            }],
            actions: vec![
                IRSystemAction {
                    body_kind: abide_core::operation::OperationBodyKind::Atomic,
                    preconditions: Vec::new(),
                    param_domains: Vec::new(),
                    postcondition: None,
                    name: "tick".to_owned(),
                    params: vec![],
                    guard: IRExpr::Lit {
                        ty: IRType::Bool,
                        value: LitVal::Bool { value: true },
                        span: None,
                    },
                    body: vec![],
                    return_expr: None,
                },
                IRSystemAction {
                    body_kind: abide_core::operation::OperationBodyKind::Atomic,
                    preconditions: Vec::new(),
                    param_domains: Vec::new(),
                    postcondition: None,
                    name: "tick".to_owned(),
                    params: vec![],
                    guard: IRExpr::Lit {
                        ty: IRType::Bool,
                        value: LitVal::Bool { value: true },
                        span: None,
                    },
                    body: vec![],
                    return_expr: None,
                },
            ],
            fsm_decls: vec![],
            derived_fields: vec![],
            invariants: vec![],
            queries: vec![],
            preds: vec![],
            let_bindings: vec![],
            procs: vec![],
        }],
        2,
        &IRAssumptionSet::default_for_verify(),
    );

    let command_fire = fire_tracking
        .fire_vars
        .get(&("Shop".to_owned(), "tick".to_owned()))
        .expect("command fire entry");
    assert_eq!(command_fire.len(), 2);
    let first_clause_fire = fire_tracking
        .clause_fire_vars
        .get(&("Shop".to_owned(), "tick".to_owned(), 0))
        .expect("first clause fire entry");
    let second_clause_fire = fire_tracking
        .clause_fire_vars
        .get(&("Shop".to_owned(), "tick".to_owned(), 1))
        .expect("second clause fire entry");
    assert_eq!(first_clause_fire.len(), 2);
    assert_eq!(second_clause_fire.len(), 2);
}

#[test]
fn fire_tracking_frames_unmodified_system_fields() {
    let vctx = make_vctx();
    let system = make_system_with_int_fields();
    let pool = create_slot_pool_with_systems(&[], &HashMap::new(), 1, &[system.clone()])
        .expect("valid test encoding");

    let fire_tracking = transition_constraints_with_fire(
        &pool,
        &vctx,
        &[],
        std::slice::from_ref(&system),
        1,
        &IRAssumptionSet::default_for_verify(),
    );

    let solver = AbideSolver::new();
    for c in &fire_tracking.constraints {
        solver.assert(c);
    }

    let fire = fire_tracking
        .clause_fire_vars
        .get(&("Ui".to_owned(), "handle".to_owned(), 0))
        .expect("handle clause fire entry");
    solver.assert(&fire[0]);

    let screen_t0 = pool.system_field_at("Ui", "screen", 0).expect("screen t0");
    let screen_t1 = pool.system_field_at("Ui", "screen", 1).expect("screen t1");
    let mode_t0 = pool.system_field_at("Ui", "mode", 0).expect("mode t0");
    let mode_t1 = pool.system_field_at("Ui", "mode", 1).expect("mode t1");

    if let SmtValue::Int(v) = screen_t0 {
        solver.assert(smt::int_eq(v, &smt::int_lit(0)));
    }
    if let SmtValue::Int(v) = screen_t1 {
        solver.assert(smt::int_eq(v, &smt::int_lit(1)));
    }
    if let SmtValue::Int(v) = mode_t0 {
        solver.assert(smt::int_eq(v, &smt::int_lit(7)));
    }
    if let SmtValue::Int(v) = mode_t1 {
        solver.assert(smt::int_eq(v, &smt::int_lit(9)));
    }

    assert_eq!(solver.check(), SatResult::Unsat);
}

#[test]
fn fire_tracking_enforces_system_field_fsm_transitions() {
    let vctx = make_vctx();
    let system = make_system_with_fsm_field();
    let pool = create_slot_pool_with_systems(&[], &HashMap::new(), 1, &[system.clone()])
        .expect("valid test encoding");

    let fire_tracking = transition_constraints_with_fire(
        &pool,
        &vctx,
        &[],
        std::slice::from_ref(&system),
        1,
        &IRAssumptionSet::default_for_verify(),
    );

    let solver = AbideSolver::new();
    for c in &fire_tracking.constraints {
        solver.assert(c);
    }

    let fire = fire_tracking
        .clause_fire_vars
        .get(&("Ui".to_owned(), "advance".to_owned(), 0))
        .expect("advance clause fire entry");
    solver.assert(&fire[0]);

    let status_t0 = pool.system_field_at("Ui", "status", 0).expect("status t0");
    let status_t1 = pool.system_field_at("Ui", "status", 1).expect("status t1");
    let idle_id = vctx
        .variants
        .try_id_of("UiStatus", "Idle")
        .expect("Idle variant id");
    let done_id = vctx
        .variants
        .try_id_of("UiStatus", "Done")
        .expect("Done variant id");
    if let SmtValue::Int(v) = status_t0 {
        solver.assert(smt::int_eq(v, &smt::int_lit(idle_id)));
    }
    if let SmtValue::Int(v) = status_t1 {
        solver.assert(smt::int_eq(v, &smt::int_lit(done_id)));
    }

    assert_eq!(solver.check(), SatResult::Unsat);
}

#[test]
fn lasso_loopback_includes_system_fields() {
    let system = make_system_with_int_fields();
    let pool = create_slot_pool_with_systems(&[], &HashMap::new(), 1, &[system.clone()])
        .expect("valid test encoding");
    let lasso = lasso_loopback(&pool, &[], &[system]);

    let solver = AbideSolver::new();
    for c in &lasso.constraints {
        solver.assert(c);
    }

    let mode_t0 = pool.system_field_at("Ui", "mode", 0).expect("mode t0");
    let mode_t1 = pool.system_field_at("Ui", "mode", 1).expect("mode t1");
    if let SmtValue::Int(v) = mode_t0 {
        solver.assert(smt::int_eq(v, &smt::int_lit(1)));
    }
    if let SmtValue::Int(v) = mode_t1 {
        solver.assert(smt::int_eq(v, &smt::int_lit(2)));
    }

    assert_eq!(solver.check(), SatResult::Unsat);
}

#[test]
fn slot_pool_creation() {
    let entity = make_order_entity();
    let mut scopes = HashMap::new();
    scopes.insert("Order".to_owned(), 3);

    let pool = create_slot_pool(&[entity], &scopes, 2).expect("valid test encoding");

    // 3 slots × 3 fields = 9 field var sets
    assert_eq!(pool.slots_for("Order"), 3);
    // Each slot has variables for all 3 steps (bound=2 → steps 0,1,2)
    assert!(pool.field_at("Order", 0, "status", 0).is_some());
    assert!(pool.field_at("Order", 2, "total", 2).is_some());
    assert!(pool.field_at("Order", 3, "status", 0).is_none()); // out of slots
                                                               // Active flags
    assert!(pool.active_at("Order", 0, 0).is_some());
    assert!(pool.active_at("Order", 2, 2).is_some());
}

#[test]
fn initial_state_all_inactive() {
    let entity = make_order_entity();
    let mut scopes = HashMap::new();
    scopes.insert("Order".to_owned(), 3);
    let pool = create_slot_pool(&[entity], &scopes, 2).expect("valid test encoding");

    let constraints = initial_state_constraints(&pool, &HashSet::new());
    // 3 slots should produce 3 "not active at step 0" constraints
    assert_eq!(constraints.len(), 3);
}

#[test]
fn initial_state_activates_only_explicit_slots() {
    let entity = make_order_entity();
    let mut scopes = HashMap::new();
    scopes.insert("Order".to_owned(), 3);
    let pool = create_slot_pool(&[entity], &scopes, 0).expect("valid test encoding");
    let active_slots = HashSet::from([("Order".to_owned(), 1usize)]);

    let constraints = initial_state_constraints(&pool, &active_slots);
    assert_eq!(constraints.len(), 3);

    let solver = AbideSolver::new();
    for constraint in &constraints {
        solver.assert(constraint);
    }
    if let Some(SmtValue::Bool(active_1)) = pool.active_at("Order", 1, 0) {
        solver.assert(smt::bool_not(active_1));
    }
    assert_eq!(
        solver.check(),
        SatResult::Unsat,
        "explicitly activated slots must start active"
    );
}

#[test]
fn nullary_default_of_payload_enum_uses_the_field_datatype() {
    let ir = super::super::tests::lower_source_file(
        "default.ab",
        "enum Head = Empty | Direct { oid: int }; entity Repo { head: Head = @Empty; }",
    );
    let vctx = VerifyContext::from_ir(&ir);
    let pool = create_slot_pool(&ir.entities, &HashMap::from([("Repo".to_owned(), 1)]), 1).unwrap();
    let initial = try_entity_field_initial_constraints(
        &pool,
        &vctx,
        &ir.entities,
        &HashSet::from([("Repo".to_owned(), 0)]),
    )
    .unwrap();
    let solver = AbideSolver::new();
    for c in initial {
        solver.assert(c);
    }
    assert_eq!(solver.check(), SatResult::Sat);
}

#[test]
fn entity_field_initial_constraints_apply_defaults_to_explicit_active_slots() {
    let mut entity = make_order_entity();
    entity.fields[1].default = Some(IRExpr::Ctor {
        enum_name: "OrderStatus".to_owned(),
        ctor: "Pending".to_owned(),
        args: vec![],
        span: None,
    });
    entity.fields[2].default = Some(IRExpr::Lit {
        ty: IRType::Int,
        value: LitVal::Int { value: 0 },
        span: None,
    });
    entity.fields.push(IRField {
        is_identity: false,
        name: "active".to_owned(),
        ty: IRType::Bool,
        default: Some(IRExpr::Lit {
            ty: IRType::Bool,
            value: LitVal::Bool { value: true },
            span: None,
        }),
        initial_constraint: None,
    });
    let vctx = make_vctx();
    let mut scopes = HashMap::new();
    scopes.insert("Order".to_owned(), 2);
    let pool = create_slot_pool(&[entity.clone()], &scopes, 0).expect("valid test encoding");
    let active_slots = HashSet::from([("Order".to_owned(), 0usize)]);

    let constraints = try_entity_field_initial_constraints(&pool, &vctx, &[entity], &active_slots)
        .expect("entity initial defaults should encode");
    assert_eq!(constraints.len(), 6);

    let solver = AbideSolver::new();
    for constraint in &constraints {
        solver.assert(constraint);
    }
    let Some(SmtValue::Int(slot_0_total)) = pool.field_at("Order", 0, "total", 0) else {
        panic!("expected Order.total slot 0");
    };
    solver.assert(&smt::bool_not(&smt::int_eq(slot_0_total, &smt::int_lit(0))));
    let Some(SmtValue::Int(slot_0_status)) = pool.field_at("Order", 0, "status", 0) else {
        panic!("expected Order.status slot 0");
    };
    let pending_id = vctx
        .variants
        .try_id_of("OrderStatus", "Pending")
        .expect("Pending variant id");
    solver.assert(&smt::bool_not(&smt::int_eq(
        slot_0_status,
        &smt::int_lit(pending_id),
    )));
    let Some(SmtValue::Bool(slot_0_active_field)) = pool.field_at("Order", 0, "active", 0) else {
        panic!("expected Order.active slot 0");
    };
    solver.assert(&smt::bool_not(slot_0_active_field));
    assert_eq!(
        solver.check(),
        SatResult::Unsat,
        "explicitly active initial slots must satisfy entity field defaults"
    );
}

fn initial_zero_constraint(binding: &str) -> IRExpr {
    IRExpr::BinOp {
        op: "OpEq".to_owned(),
        left: Box::new(IRExpr::Var {
            name: binding.to_owned(),
            ty: IRType::Int,
            span: None,
        }),
        right: Box::new(IRExpr::Lit {
            ty: IRType::Int,
            value: LitVal::Int { value: 0 },
            span: None,
        }),
        ty: IRType::Bool,
        span: None,
    }
}

#[test]
fn system_initial_predicates_restrict_only_the_initial_value() {
    for binding in ["$", "screen"] {
        let mut system = make_system_with_int_fields();
        system.fields[0].initial_constraint = Some(initial_zero_constraint(binding));
        let vctx = make_vctx();
        let pool = create_slot_pool_with_systems(&[], &HashMap::new(), 1, &[system.clone()])
            .expect("valid test encoding");
        let constraints = try_system_field_initial_constraints(&pool, &vctx, &system)
            .expect("encode system initialization");
        for (initial, expected) in [(-1, SatResult::Unsat), (0, SatResult::Sat)] {
            let solver = AbideSolver::new();
            for constraint in &constraints {
                solver.assert(constraint);
            }
            solver.assert(
                &smt::smt_eq(
                    pool.system_field_at("Ui", "screen", 0).unwrap(),
                    &smt::int_val(initial),
                )
                .unwrap(),
            );
            solver.assert(
                &smt::smt_eq(
                    pool.system_field_at("Ui", "screen", 1).unwrap(),
                    &smt::int_val(7),
                )
                .unwrap(),
            );
            assert_eq!(
                solver.check(),
                expected,
                "binding={binding}, initial={initial}"
            );
        }
    }
}

#[test]
fn entity_initial_predicates_restrict_only_active_initial_slots() {
    for binding in ["$", "total"] {
        let mut entity = make_order_entity();
        entity.fields[2].initial_constraint = Some(initial_zero_constraint(binding));
        let vctx = make_vctx();
        let pool = create_slot_pool(
            &[entity.clone()],
            &HashMap::from([("Order".to_owned(), 1)]),
            1,
        )
        .expect("valid test encoding");
        for (explicit, active, initial, expected) in [
            (true, true, -1, SatResult::Unsat),
            (false, true, -1, SatResult::Unsat),
            (false, false, -1, SatResult::Sat),
            (true, true, 0, SatResult::Sat),
        ] {
            let slots = if explicit {
                HashSet::from([("Order".to_owned(), 0)])
            } else {
                HashSet::new()
            };
            let constraints =
                try_entity_field_initial_constraints(&pool, &vctx, &[entity.clone()], &slots)
                    .expect("encode entity initialization");
            let solver = AbideSolver::new();
            for constraint in &constraints {
                solver.assert(constraint);
            }
            solver.assert(
                &smt::smt_eq(
                    pool.active_at("Order", 0, 0).unwrap(),
                    &smt::bool_val(active),
                )
                .unwrap(),
            );
            solver.assert(
                &smt::smt_eq(
                    pool.field_at("Order", 0, "total", 0).unwrap(),
                    &smt::int_val(initial),
                )
                .unwrap(),
            );
            solver.assert(
                &smt::smt_eq(
                    pool.field_at("Order", 0, "total", 1).unwrap(),
                    &smt::int_val(7),
                )
                .unwrap(),
            );
            assert_eq!(
                solver.check(),
                expected,
                "binding={binding}, explicit={explicit}, active={active}, initial={initial}"
            );
        }
    }
}

#[test]
fn store_active_cardinality_constraints_allow_empty_capacity() {
    let entity = make_order_entity();
    let mut scopes = HashMap::new();
    scopes.insert("Order".to_owned(), 2);
    let pool = create_slot_pool(&[entity], &scopes, 0).expect("valid test encoding");
    let mut ranges = HashMap::new();
    ranges.insert(
        "orders".to_owned(),
        crate::verify::scope::VerifyStoreRange {
            entity_type: "Order".to_owned(),
            start_slot: 0,
            min_active: 0,
            slot_count: 2,
        },
    );

    let constraints = store_active_cardinality_constraints(&pool, &ranges);
    let both_inactive = AbideSolver::new();
    for constraint in &constraints {
        both_inactive.assert(constraint);
    }
    if let Some(SmtValue::Bool(active_0)) = pool.active_at("Order", 0, 0) {
        both_inactive.assert(smt::bool_not(active_0));
    }
    if let Some(SmtValue::Bool(active_1)) = pool.active_at("Order", 1, 0) {
        both_inactive.assert(smt::bool_not(active_1));
    }
    assert_eq!(both_inactive.check(), SatResult::Sat);

    let exactly_one = AbideSolver::new();
    for constraint in &constraints {
        exactly_one.assert(constraint);
    }
    if let Some(SmtValue::Bool(active_0)) = pool.active_at("Order", 0, 0) {
        exactly_one.assert(active_0);
    }
    if let Some(SmtValue::Bool(active_1)) = pool.active_at("Order", 1, 0) {
        exactly_one.assert(smt::bool_not(active_1));
    }
    assert_eq!(exactly_one.check(), SatResult::Sat);
}

#[test]
fn domain_constraints_for_enum() {
    let entity = make_order_entity();
    let vctx = make_vctx();
    let mut scopes = HashMap::new();
    scopes.insert("Order".to_owned(), 2);
    let pool = create_slot_pool(&[entity.clone()], &scopes, 1).expect("valid test encoding");

    let constraints = domain_constraints(&pool, &vctx, &[entity]).expect("valid test encoding");
    // 2 slots × 1 enum field × 2 steps × 2 constraints (min,max) = 8
    assert_eq!(constraints.len(), 8);
}

#[test]
fn encode_action_produces_formula() {
    let entity = make_order_entity();
    let vctx = make_vctx();
    let mut scopes = HashMap::new();
    scopes.insert("Order".to_owned(), 2);
    let pool = create_slot_pool(&[entity.clone()], &scopes, 2).expect("valid test encoding");

    let action = &entity.transitions[0]; // confirm
    let no_params = HashMap::new();
    let formula = encode_action(&pool, &vctx, &entity, action, 0, 0, &no_params);
    // Should produce a non-trivial Bool formula
    assert!(!format!("{formula:?}").is_empty());
}

#[test]
fn encode_action_sat_check() {
    let entity = make_order_entity();
    let vctx = make_vctx();
    let mut scopes = HashMap::new();
    scopes.insert("Order".to_owned(), 1);
    let pool = create_slot_pool(&[entity.clone()], &scopes, 1).expect("valid test encoding");

    let action = &entity.transitions[0]; // confirm: requires status == Pending

    // Set status at step 0 to Pending (variant ID 0)
    let pending_id = vctx.variants.id_of("OrderStatus", "Pending");
    let status_t0 = pool.field_at("Order", 0, "status", 0).unwrap();

    let solver = AbideSolver::new();
    // Slot is active
    if let Some(SmtValue::Bool(active)) = pool.active_at("Order", 0, 0) {
        solver.assert(active);
    }
    if let Some(SmtValue::Bool(active)) = pool.active_at("Order", 0, 1) {
        solver.assert(active);
    }
    // Status = Pending at step 0
    if let SmtValue::Int(s) = status_t0 {
        solver.assert(smt::int_eq(&s, &smt::int_lit(pending_id)));
    }

    // Encode and assert the action
    let no_params = HashMap::new();
    let formula = encode_action(&pool, &vctx, &entity, action, 0, 0, &no_params);
    solver.assert(&formula);

    assert_eq!(solver.check(), SatResult::Sat);

    // Verify: status at step 1 should be Confirmed
    let confirmed_id = vctx.variants.id_of("OrderStatus", "Confirmed");
    let status_t1 = pool.field_at("Order", 0, "status", 1).unwrap();
    solver.push();
    if let SmtValue::Int(s) = status_t1 {
        solver.assert(smt::int_eq(&s, &smt::int_lit(confirmed_id)));
    }
    assert_eq!(solver.check(), SatResult::Sat);
    solver.pop();

    // Verify: status at step 1 should NOT be Pending
    solver.push();
    if let SmtValue::Int(s) = status_t1 {
        solver.assert(smt::int_eq(&s, &smt::int_lit(pending_id)));
    }
    assert_eq!(solver.check(), SatResult::Unsat);
    solver.pop();
}

#[test]
fn stutter_preserves_state() {
    let entity = make_order_entity();
    let mut scopes = HashMap::new();
    scopes.insert("Order".to_owned(), 1);
    let pool = create_slot_pool(&[entity.clone()], &scopes, 1).expect("valid test encoding");

    let stutter = stutter_constraint(&pool, &[entity], 0);

    let solver = AbideSolver::new();
    // Set status at step 0
    if let Some(SmtValue::Int(s0)) = pool.field_at("Order", 0, "status", 0) {
        solver.assert(smt::int_eq(&s0, &smt::int_lit(42)));
    }
    solver.assert(&stutter);

    // Status at step 1 should equal step 0
    if let Some(SmtValue::Int(s1)) = pool.field_at("Order", 0, "status", 1) {
        solver.push();
        solver.assert(smt::int_eq(&s1, &smt::int_lit(42)));
        assert_eq!(solver.check(), SatResult::Sat);
        solver.pop();

        solver.push();
        solver.assert(smt::int_eq(&s1, &smt::int_lit(99)));
        assert_eq!(solver.check(), SatResult::Unsat);
        solver.pop();
    }
}

// ── Fix 5: Focused tests ────────────────────────────────────────

/// Helper: create an Account entity with a `balance: Int` field and
/// a `deposit(amount: Int)` action that requires `amount > 0` and sets
/// `balance' = balance + amount`.
fn make_account_entity() -> IREntity {
    IREntity {
        name: "Account".to_owned(),
        fields: vec![IRField {
            is_identity: false,
            name: "balance".to_owned(),
            ty: IRType::Int,
            default: None,
            initial_constraint: None,
        }],
        transitions: vec![IRTransition {
            process_body: None,
            body_kind: abide_core::operation::OperationBodyKind::Atomic,
            preconditions: Vec::new(),
            param_domains: Vec::new(),
            name: "deposit".to_owned(),
            refs: vec![],
            params: vec![IRTransParam {
                name: "amount".to_owned(),
                ty: IRType::Int,
            }],
            guard: IRExpr::BinOp {
                op: "OpGt".to_owned(),
                left: Box::new(IRExpr::Var {
                    name: "amount".to_owned(),
                    ty: IRType::Int,

                    span: None,
                }),
                right: Box::new(IRExpr::Lit {
                    ty: IRType::Int,
                    value: LitVal::Int { value: 0 },

                    span: None,
                }),
                ty: IRType::Bool,

                span: None,
            },
            updates: vec![IRUpdate {
                field: "balance".to_owned(),
                value: IRExpr::BinOp {
                    op: "OpAdd".to_owned(),
                    left: Box::new(IRExpr::Var {
                        name: "balance".to_owned(),
                        ty: IRType::Int,

                        span: None,
                    }),
                    right: Box::new(IRExpr::Var {
                        name: "amount".to_owned(),
                        ty: IRType::Int,

                        span: None,
                    }),
                    ty: IRType::Int,

                    span: None,
                },
            }],
            postcondition: None,
        }],
        derived_fields: vec![],
        invariants: vec![],
        fsm_decls: vec![],
    }
}

fn make_account_vctx() -> VerifyContext {
    VerifyContext {
        match_depth: 0,
        invariant_candidates: Default::default(),
        variants: super::super::context::VariantMap::new(),
        enum_ranges: HashMap::new(),
        entities: HashMap::new(),
        adt_sorts: HashMap::new(),
        enum_types: HashMap::new(),
        command_params: HashMap::new(),
        extern_systems: HashSet::new(),
        system_queries: HashMap::new(),
        defs: super::defenv::DefEnv::from_ir(&crate::ir::types::IRProgram {
            interfaces: vec![],
            types: vec![],
            constants: vec![],
            functions: vec![],
            entities: vec![],
            systems: vec![],
            verifies: vec![],
            theorems: vec![],
            axioms: vec![],
            lemmas: vec![],
            scenes: vec![],
        }),
    }
}

#[test]
fn test_apply_with_params() {
    let entity = make_account_entity();
    let vctx = make_account_vctx();
    let mut scopes = HashMap::new();
    scopes.insert("Account".to_owned(), 1);
    let pool = create_slot_pool(&[entity.clone()], &scopes, 1).expect("valid test encoding");

    let action = &entity.transitions[0]; // deposit

    // Build params: amount = 100
    let mut params = HashMap::new();
    params.insert("amount".to_owned(), smt::int_val(100));

    let solver = AbideSolver::new();
    // Slot is active
    if let Some(SmtValue::Bool(active)) = pool.active_at("Account", 0, 0) {
        solver.assert(active);
    }
    if let Some(SmtValue::Bool(active)) = pool.active_at("Account", 0, 1) {
        solver.assert(active);
    }
    // Balance = 50 at step 0
    if let Some(SmtValue::Int(b0)) = pool.field_at("Account", 0, "balance", 0) {
        solver.assert(smt::int_eq(&b0, &smt::int_lit(50)));
    }

    let formula = encode_action(&pool, &vctx, &entity, action, 0, 0, &params);
    solver.assert(&formula);

    // Should be SAT (amount=100 > 0, balance becomes 150)
    assert_eq!(solver.check(), SatResult::Sat);

    // Verify: balance at step 1 should be 150
    if let Some(SmtValue::Int(b1)) = pool.field_at("Account", 0, "balance", 1) {
        solver.push();
        solver.assert(smt::int_eq(&b1, &smt::int_lit(150)));
        assert_eq!(solver.check(), SatResult::Sat);
        solver.pop();

        // balance at step 1 should NOT be 50 (unchanged)
        solver.push();
        solver.assert(smt::int_eq(&b1, &smt::int_lit(50)));
        assert_eq!(solver.check(), SatResult::Unsat);
        solver.pop();
    }

    // Now test with amount = -5 (violates guard), should be UNSAT
    let mut bad_params = HashMap::new();
    bad_params.insert("amount".to_owned(), smt::int_val(-5));
    let solver2 = AbideSolver::new();
    if let Some(SmtValue::Bool(active)) = pool.active_at("Account", 0, 0) {
        solver2.assert(active);
    }
    if let Some(SmtValue::Bool(active)) = pool.active_at("Account", 0, 1) {
        solver2.assert(active);
    }
    let formula2 = encode_action(&pool, &vctx, &entity, action, 0, 0, &bad_params);
    solver2.assert(&formula2);
    assert_eq!(solver2.check(), SatResult::Unsat);
}

#[test]
fn test_forall_inactive_slot_framed() {
    // 2 slots: slot 0 active, slot 1 inactive.
    // After ForAll encoding, inactive slot 1's fields must be unchanged.
    let entity = make_account_entity();
    let vctx = make_account_vctx();
    let mut scopes = HashMap::new();
    scopes.insert("Account".to_owned(), 2);
    let pool = create_slot_pool(&[entity.clone()], &scopes, 1).expect("valid test encoding");

    // Build a ForAll event with deposit action
    let event = IRSystemAction {
        body_kind: abide_core::operation::OperationBodyKind::Atomic,
        preconditions: Vec::new(),
        param_domains: Vec::new(),
        postcondition: None,
        name: "deposit_all".to_owned(),
        params: vec![],
        guard: IRExpr::Lit {
            ty: IRType::Bool,
            value: LitVal::Bool { value: true },

            span: None,
        },
        body: vec![IRAction::ForAll {
            var: "a".to_owned(),
            entity: "Account".to_owned(),
            ops: vec![IRAction::Apply {
                target: "Account".to_owned(),
                transition: "deposit".to_owned(),
                refs: vec![],
                args: vec![IRExpr::Lit {
                    ty: IRType::Int,
                    value: LitVal::Int { value: 10 },

                    span: None,
                }],
            }],
        }],
        return_expr: None,
    };

    let solver = AbideSolver::new();
    // Slot 0: active
    if let Some(SmtValue::Bool(a0)) = pool.active_at("Account", 0, 0) {
        solver.assert(a0);
    }
    if let Some(SmtValue::Bool(a0_next)) = pool.active_at("Account", 0, 1) {
        solver.assert(a0_next);
    }
    // Slot 1: inactive
    if let Some(SmtValue::Bool(a1)) = pool.active_at("Account", 1, 0) {
        solver.assert(smt::bool_not(&a1));
    }

    // Set slot 1 balance at step 0
    if let Some(SmtValue::Int(b1_t0)) = pool.field_at("Account", 1, "balance", 0) {
        solver.assert(smt::int_eq(&b1_t0, &smt::int_lit(200)));
    }

    // Set slot 0 balance at step 0
    if let Some(SmtValue::Int(b0_t0)) = pool.field_at("Account", 0, "balance", 0) {
        solver.assert(smt::int_eq(&b0_t0, &smt::int_lit(100)));
    }

    let formula = encode_step(&pool, &vctx, &[entity], &[], &event, 0);
    solver.assert(&formula);
    assert_eq!(solver.check(), SatResult::Sat);

    // Inactive slot 1: balance at step 1 must equal step 0 (200)
    if let Some(SmtValue::Int(b1_t1)) = pool.field_at("Account", 1, "balance", 1) {
        solver.push();
        solver.assert(smt::int_eq(&b1_t1, &smt::int_lit(200)));
        assert_eq!(solver.check(), SatResult::Sat);
        solver.pop();

        // Must NOT be possible for slot 1 balance to change
        solver.push();
        solver.assert(smt::int_eq(&b1_t1, &smt::int_lit(999)));
        assert_eq!(solver.check(), SatResult::Unsat);
        solver.pop();
    }

    // Inactive slot 1: active flag at step 1 must still be false
    if let Some(SmtValue::Bool(a1_t1)) = pool.active_at("Account", 1, 1) {
        solver.push();
        solver.assert(smt::bool_not(&a1_t1));
        assert_eq!(solver.check(), SatResult::Sat);
        solver.pop();

        solver.push();
        solver.assert(a1_t1);
        assert_eq!(solver.check(), SatResult::Unsat);
        solver.pop();
    }
}

#[test]
fn test_create_non_selected_slot_stable() {
    // 2 slots, both inactive. Create for slot 0.
    // Slot 1's fields must be unchanged (not arbitrary).
    let entity = make_account_entity();
    let vctx = make_account_vctx();
    let mut scopes = HashMap::new();
    scopes.insert("Account".to_owned(), 2);
    let pool = create_slot_pool(&[entity.clone()], &scopes, 1).expect("valid test encoding");

    let solver = AbideSolver::new();
    // Both slots inactive at step 0
    if let Some(SmtValue::Bool(a0)) = pool.active_at("Account", 0, 0) {
        solver.assert(smt::bool_not(&a0));
    }
    if let Some(SmtValue::Bool(a1)) = pool.active_at("Account", 1, 0) {
        solver.assert(smt::bool_not(&a1));
    }

    // Set slot 1 balance at step 0
    if let Some(SmtValue::Int(b1_t0)) = pool.field_at("Account", 1, "balance", 0) {
        solver.assert(smt::int_eq(&b1_t0, &smt::int_lit(500)));
    }

    // Encode create for Account with balance = 100
    let create_fields = vec![(
        "balance".to_owned(),
        IRExpr::Lit {
            ty: IRType::Int,
            value: LitVal::Int { value: 100 },

            span: None,
        },
    )];
    let formula = encode_create(
        &pool,
        &vctx,
        "Account",
        Some(&entity),
        &create_fields,
        0,
        &HashMap::new(),
    );
    solver.assert(&formula);

    assert_eq!(solver.check(), SatResult::Sat);

    // The non-selected slot's balance at step 1 must be unchanged (500)
    // We need to check that at least one disjunct constrains the other slot.
    // Since both slots are inactive and one gets created, the other must be framed.
    //
    // The create chose one of the two slots. In either branch, the other is framed.
    // So slot 1's balance at step 1 must be 500 if slot 0 was chosen,
    // and slot 0's balance at step 1 must be unchanged if slot 1 was chosen.
    //
    // Let's force slot 0 to be the created one and verify slot 1 is framed.
    solver.push();
    if let Some(SmtValue::Bool(a0_t1)) = pool.active_at("Account", 0, 1) {
        solver.assert(a0_t1); // slot 0 becomes active
    }
    // Slot 1 balance at step 1 must equal step 0
    if let Some(SmtValue::Int(b1_t1)) = pool.field_at("Account", 1, "balance", 1) {
        solver.push();
        solver.assert(smt::int_eq(&b1_t1, &smt::int_lit(500)));
        assert_eq!(solver.check(), SatResult::Sat);
        solver.pop();

        solver.push();
        solver.assert(smt::int_eq(&b1_t1, &smt::int_lit(999)));
        assert_eq!(solver.check(), SatResult::Unsat);
        solver.pop();
    }
    solver.pop();
}

/// / regression: when a top-level Apply targets an
/// entity-typed event parameter (e.g. `tick(j: Job) { j.toggle() }`),
/// the encoder must constrain the per-step `param_<target>_<step>`
/// Z3 var to equal the slot index that the body actually mutates.
/// Without this tie, per-tuple fairness encoding cannot identify
/// which tuple actually fired.
#[test]
fn apply_on_entity_param_ties_param_to_slot() {
    // entity Job { triggered: Bool = false action toggle() { triggered' = not triggered } }
    let job = IREntity {
        name: "Job".to_owned(),
        fields: vec![IRField {
            is_identity: false,
            name: "triggered".to_owned(),
            ty: IRType::Bool,
            default: None,
            initial_constraint: None,
        }],
        transitions: vec![IRTransition {
            process_body: None,
            body_kind: abide_core::operation::OperationBodyKind::Atomic,
            preconditions: Vec::new(),
            param_domains: Vec::new(),
            name: "toggle".to_owned(),
            refs: vec![],
            params: vec![],
            guard: IRExpr::Lit {
                ty: IRType::Bool,
                value: LitVal::Bool { value: true },
                span: None,
            },
            updates: vec![IRUpdate {
                field: "triggered".to_owned(),
                value: IRExpr::UnOp {
                    op: "OpNot".to_owned(),
                    operand: Box::new(IRExpr::Var {
                        name: "triggered".to_owned(),
                        ty: IRType::Bool,
                        span: None,
                    }),
                    ty: IRType::Bool,
                    span: None,
                },
            }],
            postcondition: None,
        }],
        derived_fields: vec![],
        invariants: vec![],
        fsm_decls: vec![],
    };

    // event tick(j: Job) { j.toggle() }
    let tick = IRSystemAction {
        body_kind: abide_core::operation::OperationBodyKind::Atomic,
        preconditions: Vec::new(),
        param_domains: Vec::new(),
        postcondition: None,
        name: "tick".to_owned(),
        params: vec![IRTransParam {
            name: "j".to_owned(),
            ty: IRType::Entity {
                name: "Job".to_owned(),
            },
        }],
        guard: IRExpr::Lit {
            ty: IRType::Bool,
            value: LitVal::Bool { value: true },
            span: None,
        },
        body: vec![IRAction::Apply {
            target: "j".to_owned(),
            transition: "toggle".to_owned(),
            refs: vec![],
            args: vec![],
        }],
        return_expr: None,
    };

    let vctx = make_account_vctx();
    let mut scopes = HashMap::new();
    scopes.insert("Job".to_owned(), 2);
    let pool = create_slot_pool(&[job.clone()], &scopes, 1).expect("valid test encoding");

    // Two active Job slots, both initially triggered=false
    let solver = AbideSolver::new();
    if let Some(SmtValue::Bool(a0)) = pool.active_at("Job", 0, 0) {
        solver.assert(a0);
    }
    if let Some(SmtValue::Bool(a1)) = pool.active_at("Job", 1, 0) {
        solver.assert(a1);
    }
    if let Some(SmtValue::Bool(a0_t1)) = pool.active_at("Job", 0, 1) {
        solver.assert(a0_t1);
    }
    if let Some(SmtValue::Bool(a1_t1)) = pool.active_at("Job", 1, 1) {
        solver.assert(a1_t1);
    }
    if let Some(SmtValue::Bool(t0)) = pool.field_at("Job", 0, "triggered", 0) {
        solver.assert(smt::bool_not(&t0));
    }
    if let Some(SmtValue::Bool(t1)) = pool.field_at("Job", 1, "triggered", 0) {
        solver.assert(smt::bool_not(&t1));
    }

    let system = IRSystem {
        name: "S".to_owned(),
        store_params: vec![],
        fields: vec![],
        entities: vec!["Job".to_owned()],
        commands: vec![],
        actions: vec![tick.clone()],
        fsm_decls: vec![],
        derived_fields: vec![],
        invariants: vec![],
        queries: vec![],
        let_bindings: vec![],
        preds: vec![],
        procs: vec![],
    };
    let formula = encode_step(&pool, &vctx, &[job], &[system], &tick, 0);
    solver.assert(&formula);

    // Force the param value to slot 0
    let param_j_0 = smt::int_var("param_j_0");
    if let SmtValue::Int(p) = &param_j_0 {
        solver.assert(smt::int_eq(&p, &smt::int_lit(0)));
    }

    // Sanity: the constrained system is satisfiable
    assert_eq!(solver.check(), SatResult::Sat);

    // With the param-slot link, picking param=0 forces the body to
    // act on slot 0 → slot 0's `triggered` flips to true and slot 1
    // stays at false. Asserting "slot 1 triggered at step 1 is true"
    // must therefore be UNSAT.
    if let Some(SmtValue::Bool(t1_t1)) = pool.field_at("Job", 1, "triggered", 1) {
        solver.push();
        solver.assert(t1_t1);
        assert_eq!(
            solver.check(),
            SatResult::Unsat,
            "with param_j_0 = 0, slot 1 must be framed (triggered must stay false)"
        );
        solver.pop();

        // And asserting "slot 1 triggered at step 1 stays false" must be SAT.
        solver.push();
        solver.assert(smt::bool_not(&t1_t1));
        assert_eq!(solver.check(), SatResult::Sat);
        solver.pop();
    }

    // Symmetrically, slot 0 must have toggled to true.
    if let Some(SmtValue::Bool(t0_t1)) = pool.field_at("Job", 0, "triggered", 1) {
        solver.push();
        solver.assert(t0_t1);
        assert_eq!(solver.check(), SatResult::Sat);
        solver.pop();

        solver.push();
        solver.assert(smt::bool_not(&t0_t1));
        assert_eq!(
            solver.check(),
            SatResult::Unsat,
            "with param_j_0 = 0, slot 0's triggered must flip to true"
        );
        solver.pop();
    }
}

/// / regression: `encode_step_enabled` for an
/// event whose body is a top-level Apply on an entity-typed param
/// must consult the action's guard at the targeted slot. Without
/// this, fairness obligations get the wrong enablement and either
/// produce spurious liveness violations or overconstrain the lasso.
#[test]
fn enabled_for_apply_on_param_checks_action_guard() {
    // entity Job { triggered: Bool action toggle() requires not triggered { triggered' = not triggered } }
    let job = IREntity {
        name: "Job".to_owned(),
        fields: vec![IRField {
            is_identity: false,
            name: "triggered".to_owned(),
            ty: IRType::Bool,
            default: None,
            initial_constraint: None,
        }],
        transitions: vec![IRTransition {
            process_body: None,
            body_kind: abide_core::operation::OperationBodyKind::Atomic,
            preconditions: Vec::new(),
            param_domains: Vec::new(),
            name: "toggle".to_owned(),
            refs: vec![],
            params: vec![],
            guard: IRExpr::UnOp {
                op: "OpNot".to_owned(),
                operand: Box::new(IRExpr::Var {
                    name: "triggered".to_owned(),
                    ty: IRType::Bool,
                    span: None,
                }),
                ty: IRType::Bool,
                span: None,
            },
            updates: vec![IRUpdate {
                field: "triggered".to_owned(),
                value: IRExpr::Lit {
                    ty: IRType::Bool,
                    value: LitVal::Bool { value: true },
                    span: None,
                },
            }],
            postcondition: None,
        }],
        derived_fields: vec![],
        invariants: vec![],
        fsm_decls: vec![],
    };

    let tick = IRSystemAction {
        body_kind: abide_core::operation::OperationBodyKind::Atomic,
        preconditions: Vec::new(),
        param_domains: Vec::new(),
        postcondition: None,
        name: "tick".to_owned(),
        params: vec![IRTransParam {
            name: "j".to_owned(),
            ty: IRType::Entity {
                name: "Job".to_owned(),
            },
        }],
        guard: IRExpr::Lit {
            ty: IRType::Bool,
            value: LitVal::Bool { value: true },
            span: None,
        },
        body: vec![IRAction::Apply {
            target: "j".to_owned(),
            transition: "toggle".to_owned(),
            refs: vec![],
            args: vec![],
        }],
        return_expr: None,
    };

    let vctx = make_account_vctx();
    let mut scopes = HashMap::new();
    scopes.insert("Job".to_owned(), 2);
    let pool = create_slot_pool(&[job.clone()], &scopes, 1).expect("valid test encoding");

    // Slot 0 active and already triggered (so toggle's guard `not triggered` fails);
    // slot 1 active and not triggered (so toggle's guard succeeds).
    let solver = AbideSolver::new();
    if let Some(SmtValue::Bool(a0)) = pool.active_at("Job", 0, 0) {
        solver.assert(a0);
    }
    if let Some(SmtValue::Bool(a1)) = pool.active_at("Job", 1, 0) {
        solver.assert(a1);
    }
    if let Some(SmtValue::Bool(t0)) = pool.field_at("Job", 0, "triggered", 0) {
        solver.assert(t0); // slot 0 is already triggered
    }
    if let Some(SmtValue::Bool(t1)) = pool.field_at("Job", 1, "triggered", 0) {
        solver.assert(smt::bool_not(&t1)); // slot 1 is not triggered
    }

    // Per-tuple enabledness for j = 0: tick(j=0) tries to toggle slot 0,
    // but slot 0 is already triggered, so the action guard fails →
    // enabledness must be FALSE (UNSAT when asserted as true).
    let mut params_for_j_0 = HashMap::new();
    params_for_j_0.insert("j".to_owned(), smt::int_val(0));
    let enabled_with_j_0 = encode_step_enabled_with_params(
        &pool,
        &vctx,
        &[job.clone()],
        &[],
        &tick,
        0,
        params_for_j_0,
    );
    solver.push();
    solver.assert(&enabled_with_j_0);
    assert_eq!(
        solver.check(),
        SatResult::Unsat,
        "tick(j=0) must be DISABLED when slot 0's `not triggered` guard is false"
    );
    solver.pop();

    // Per-tuple enabledness for j = 1: slot 1 is not triggered, so the
    // action guard holds → enabledness must be TRUE (SAT).
    let mut params_for_j_1 = HashMap::new();
    params_for_j_1.insert("j".to_owned(), smt::int_val(1));
    let enabled_with_j_1 = encode_step_enabled_with_params(
        &pool,
        &vctx,
        &[job.clone()],
        &[],
        &tick,
        0,
        params_for_j_1,
    );
    solver.push();
    solver.assert(&enabled_with_j_1);
    assert_eq!(
        solver.check(),
        SatResult::Sat,
        "tick(j=1) must be ENABLED when slot 1's `not triggered` guard holds"
    );
    solver.pop();
}

#[test]
fn unused_entity_inputs_must_be_active_for_steps_and_enabledness() {
    let ir = crate::verify::tests::lower_source_file(
        "input.ab",
        &include_str!("../../../../abide/tests/fixtures/unused-entity-input.ab")
            .replace("n' = n+amount;", ""),
    );
    let ctx = VerifyContext::from_ir(&ir);
    let pool = create_slot_pool_with_systems(
        &ir.entities,
        &HashMap::from([("Item".to_owned(), 1)]),
        1,
        &ir.systems,
    )
    .unwrap();
    let event = &ir.systems[0].actions[0];
    for (active, slot, expected) in [
        (true, 0, SatResult::Sat),
        (false, 0, SatResult::Unsat),
        (true, 1, SatResult::Unsat),
    ] {
        let params = HashMap::from([
            ("a".to_owned(), smt::int_val(slot)),
            ("amount".to_owned(), smt::int_val(1)),
        ]);
        let (step, _) = try_encode_step_inner(
            &pool,
            &ctx,
            &ir.entities,
            &ir.systems,
            event,
            0,
            StepEncodingOptions::with_override(0, params.clone()),
        )
        .unwrap();
        let enabled = encode_step_enabled_with_params(
            &pool,
            &ctx,
            &ir.entities,
            &ir.systems,
            event,
            0,
            params,
        );
        for fact in [step, enabled] {
            let solver = AbideSolver::new();
            solver.assert(smt::bool_eq(
                pool.active_at("Item", 0, 0).unwrap().as_bool().unwrap(),
                &smt::bool_const(active),
            ));
            solver.assert(fact);
            assert_eq!(solver.check(), expected, "active {active}, slot {slot}");
        }
    }
}

#[test]
fn enabled_and_step_both_reject_out_of_domain_enum_params() {
    let event = IRSystemAction {
        body_kind: abide_core::operation::OperationBodyKind::Atomic,
        preconditions: Vec::new(),
        param_domains: Vec::new(),
        postcondition: None,
        name: "tick".to_owned(),
        params: vec![IRTransParam {
            name: "mode".to_owned(),
            ty: IRType::Enum {
                name: "OrderStatus".to_owned(),
                variants: vec![],
            },
        }],
        guard: IRExpr::Lit {
            ty: IRType::Bool,
            value: LitVal::Bool { value: true },
            span: None,
        },
        body: vec![],
        return_expr: None,
    };

    let vctx = make_vctx();
    let scopes = HashMap::new();
    let pool = create_slot_pool(&[], &scopes, 1).expect("valid test encoding");
    let params = HashMap::from([("mode".to_owned(), smt::int_val(999))]);

    let (step_formula, _) = try_encode_step_inner(
        &pool,
        &vctx,
        &[],
        &[],
        &event,
        0,
        StepEncodingOptions::with_override(0, params.clone()),
    )
    .expect("step formula");
    let step_solver = AbideSolver::new();
    step_solver.assert(&step_formula);
    assert_eq!(
        step_solver.check(),
        SatResult::Unsat,
        "actual step execution must reject out-of-domain enum parameter values"
    );

    let enabled_formula =
        encode_step_enabled_with_params(&pool, &vctx, &[], &[], &event, 0, params);
    let enabled_solver = AbideSolver::new();
    enabled_solver.assert(&enabled_formula);
    assert_eq!(
        enabled_solver.check(),
        SatResult::Unsat,
        "enabledness must use the same enum parameter domain constraints as step execution"
    );
}

/// / regression: when a top-level Apply targets an
/// entity-typed event parameter AND another entity in the program
/// defines a transition with the same name, the enabledness encoder
/// must resolve the target via the param's entity type, not via
/// "unique transition" name matching. The body encoder uses
/// `var_to_entity` (populated from event params) to disambiguate;
/// the enabledness encoder must mirror that to keep fairness
/// obligations consistent with the actual transition semantics.
#[test]
fn enabled_for_apply_resolves_param_target_when_transition_name_is_shared() {
    // entity Job { triggered: Bool action toggle() requires not triggered { triggered' = true } }
    let job = IREntity {
        name: "Job".to_owned(),
        fields: vec![IRField {
            is_identity: false,
            name: "triggered".to_owned(),
            ty: IRType::Bool,
            default: None,
            initial_constraint: None,
        }],
        transitions: vec![IRTransition {
            process_body: None,
            body_kind: abide_core::operation::OperationBodyKind::Atomic,
            preconditions: Vec::new(),
            param_domains: Vec::new(),
            name: "toggle".to_owned(),
            refs: vec![],
            params: vec![],
            guard: IRExpr::UnOp {
                op: "OpNot".to_owned(),
                operand: Box::new(IRExpr::Var {
                    name: "triggered".to_owned(),
                    ty: IRType::Bool,
                    span: None,
                }),
                ty: IRType::Bool,
                span: None,
            },
            updates: vec![IRUpdate {
                field: "triggered".to_owned(),
                value: IRExpr::Lit {
                    ty: IRType::Bool,
                    value: LitVal::Bool { value: true },
                    span: None,
                },
            }],
            postcondition: None,
        }],
        derived_fields: vec![],
        invariants: vec![],
        fsm_decls: vec![],
    };

    // entity Worker { busy: Bool action toggle() requires not busy { busy' = true } }
    // The transition name `toggle` is shared with Job. Without proper
    // var_to_entity-style resolution, the enabledness encoder's
    // unique-transition fallback returns None and silently skips the
    // body precondition.
    let worker = IREntity {
        name: "Worker".to_owned(),
        fields: vec![IRField {
            is_identity: false,
            name: "busy".to_owned(),
            ty: IRType::Bool,
            default: None,
            initial_constraint: None,
        }],
        transitions: vec![IRTransition {
            process_body: None,
            body_kind: abide_core::operation::OperationBodyKind::Atomic,
            preconditions: Vec::new(),
            param_domains: Vec::new(),
            name: "toggle".to_owned(),
            refs: vec![],
            params: vec![],
            guard: IRExpr::UnOp {
                op: "OpNot".to_owned(),
                operand: Box::new(IRExpr::Var {
                    name: "busy".to_owned(),
                    ty: IRType::Bool,
                    span: None,
                }),
                ty: IRType::Bool,
                span: None,
            },
            updates: vec![IRUpdate {
                field: "busy".to_owned(),
                value: IRExpr::Lit {
                    ty: IRType::Bool,
                    value: LitVal::Bool { value: true },
                    span: None,
                },
            }],
            postcondition: None,
        }],
        derived_fields: vec![],
        invariants: vec![],
        fsm_decls: vec![],
    };

    // event tick(j: Job) { j.toggle() }
    let tick = IRSystemAction {
        body_kind: abide_core::operation::OperationBodyKind::Atomic,
        preconditions: Vec::new(),
        param_domains: Vec::new(),
        postcondition: None,
        name: "tick".to_owned(),
        params: vec![IRTransParam {
            name: "j".to_owned(),
            ty: IRType::Entity {
                name: "Job".to_owned(),
            },
        }],
        guard: IRExpr::Lit {
            ty: IRType::Bool,
            value: LitVal::Bool { value: true },
            span: None,
        },
        body: vec![IRAction::Apply {
            target: "j".to_owned(),
            transition: "toggle".to_owned(),
            refs: vec![],
            args: vec![],
        }],
        return_expr: None,
    };

    let vctx = make_account_vctx();
    let mut scopes = HashMap::new();
    scopes.insert("Job".to_owned(), 1);
    scopes.insert("Worker".to_owned(), 1);
    let pool =
        create_slot_pool(&[job.clone(), worker.clone()], &scopes, 1).expect("valid test encoding");

    // Job slot 0 is active and ALREADY triggered (so toggle's guard fails).
    // Worker slot 0 is active and not busy (so Worker::toggle's guard would
    // succeed, but tick(j: Job) should target Job, not Worker).
    let solver = AbideSolver::new();
    if let Some(SmtValue::Bool(j0)) = pool.active_at("Job", 0, 0) {
        solver.assert(j0);
    }
    if let Some(SmtValue::Bool(w0)) = pool.active_at("Worker", 0, 0) {
        solver.assert(w0);
    }
    if let Some(SmtValue::Bool(jt0)) = pool.field_at("Job", 0, "triggered", 0) {
        solver.assert(jt0); // Job is already triggered
    }
    if let Some(SmtValue::Bool(wb0)) = pool.field_at("Worker", 0, "busy", 0) {
        solver.assert(smt::bool_not(&wb0)); // Worker is not busy
    }

    // tick(j=0) should be DISABLED because Job slot 0's `not triggered`
    // guard fails. If the enabledness encoder confuses Job::toggle with
    // Worker::toggle (unique-transition fallback fails because there
    // are TWO entities with `toggle`), it will silently drop the
    // precondition and report enablement as true.
    let mut params_for_j_0 = HashMap::new();
    params_for_j_0.insert("j".to_owned(), smt::int_val(0));
    let enabled_with_j_0 = encode_step_enabled_with_params(
        &pool,
        &vctx,
        &[job.clone(), worker.clone()],
        &[],
        &tick,
        0,
        params_for_j_0,
    );
    solver.assert(&enabled_with_j_0);
    assert_eq!(
        solver.check(),
        SatResult::Unsat,
        "tick(j=0) must resolve to Job::toggle (not Worker::toggle) and report DISABLED"
    );
}

#[test]
fn try_eval_expr_with_vars_resolves_params_vars_and_qualified_fields() {
    let entity = make_order_entity();
    let vctx = make_vctx();
    let vars = HashMap::from([
        ("status".to_owned(), smt::int_val(5)),
        ("total".to_owned(), smt::int_val(9)),
    ]);
    let params = HashMap::from([
        ("limit".to_owned(), smt::int_val(7)),
        ("other.status".to_owned(), smt::int_val(11)),
    ]);

    let param_val = super::action::try_eval_expr_with_vars(
        &IRExpr::Var {
            name: "limit".to_owned(),
            ty: IRType::Int,
            span: None,
        },
        &entity,
        &vars,
        &vctx,
        &params,
    )
    .expect("param value");
    assert_value_eq(&param_val, &smt::int_val(7));

    let var_val = super::action::try_eval_expr_with_vars(
        &IRExpr::Var {
            name: "total".to_owned(),
            ty: IRType::Int,
            span: None,
        },
        &entity,
        &vars,
        &vctx,
        &params,
    )
    .expect("slot var value");
    assert_value_eq(&var_val, &smt::int_val(9));

    let qualified_field = super::action::try_eval_expr_with_vars(
        &IRExpr::Field {
            expr: Box::new(IRExpr::Var {
                name: "other".to_owned(),
                ty: IRType::Entity {
                    name: "Order".to_owned(),
                },
                span: None,
            }),
            field: "status".to_owned(),
            ty: IRType::Int,
            span: None,
        },
        &entity,
        &vars,
        &vctx,
        &params,
    )
    .expect("qualified field");
    assert_value_eq(&qualified_field, &smt::int_val(11));
}

#[test]
fn try_eval_expr_with_vars_reports_missing_and_unsupported_inputs() {
    let entity = make_order_entity();
    let vctx = make_vctx();
    let vars = HashMap::new();
    let params = HashMap::new();

    let missing = super::action::try_eval_expr_with_vars(
        &IRExpr::Var {
            name: "missing".to_owned(),
            ty: IRType::Int,
            span: None,
        },
        &entity,
        &vars,
        &vctx,
        &params,
    )
    .expect_err("missing var should fail");
    assert!(missing.contains("variable not found"));

    let unsupported = super::action::try_eval_expr_with_vars(
        &IRExpr::Exists {
            var: "x".to_owned(),
            domain: IRType::Int,
            body: Box::new(IRExpr::Lit {
                ty: IRType::Bool,
                value: LitVal::Bool { value: true },
                span: None,
            }),
            span: None,
        },
        &entity,
        &vars,
        &vctx,
        &params,
    )
    .expect_err("unsupported expr should fail");
    assert!(unsupported.contains("unsupported expression"));
}

#[test]
fn try_build_apply_params_resolves_refs_from_params_and_pool_fields() {
    let entity = make_order_entity();
    let vctx = make_vctx();
    let scopes = HashMap::from([(entity.name.clone(), 1_usize)]);
    let pool =
        create_slot_pool(std::slice::from_ref(&entity), &scopes, 1).expect("valid test encoding");
    let entity_param_types = HashMap::new();
    let store_param_types = HashMap::new();
    let ctx = SlotEncodeCtx {
        pool: &pool,
        vctx: &vctx,
        entity: "Order",
        slot: 0,
        params: HashMap::from([("external".to_owned(), smt::int_val(41))]),
        bindings: HashMap::new(),
        system_name: "",
        entity_param_types: &entity_param_types,
        store_param_types: &store_param_types,
    };
    let action = IRTransition {
        process_body: None,
        body_kind: abide_core::operation::OperationBodyKind::Atomic,
        preconditions: Vec::new(),
        param_domains: Vec::new(),
        name: "apply".to_owned(),
        refs: vec![
            IRTransRef {
                name: "from_param".to_owned(),
                entity: "Order".to_owned(),
            },
            IRTransRef {
                name: "from_slot".to_owned(),
                entity: "Order".to_owned(),
            },
        ],
        params: vec![IRTransParam {
            name: "amount".to_owned(),
            ty: IRType::Int,
        }],
        guard: IRExpr::Lit {
            ty: IRType::Bool,
            value: LitVal::Bool { value: true },
            span: None,
        },
        updates: vec![],
        postcondition: None,
    };

    let built = super::action::try_build_apply_params(
        &ctx,
        &action,
        &[IRExpr::Lit {
            ty: IRType::Int,
            value: LitVal::Int { value: 7 },
            span: None,
        }],
        &["external".to_owned(), "status".to_owned()],
        0,
    )
    .expect("build params");

    assert_value_eq(built.get("amount").expect("amount"), &smt::int_val(7));
    assert_value_eq(
        built.get("from_param").expect("param ref"),
        &smt::int_val(41),
    );
    let status_at_step = pool
        .field_at("Order", 0, "status", 0)
        .expect("status field")
        .clone();
    assert_value_eq(built.get("from_slot").expect("slot ref"), &status_at_step);
}

#[test]
fn fairness_tuple_enumeration_covers_entity_params_and_rejects_non_entity() {
    let entity = make_order_entity();
    let pool = create_slot_pool(
        std::slice::from_ref(&entity),
        &HashMap::from([(entity.name.clone(), 2_usize)]),
        1,
    )
    .expect("valid test encoding");
    let event = IRSystemAction {
        body_kind: abide_core::operation::OperationBodyKind::Atomic,
        preconditions: Vec::new(),
        param_domains: Vec::new(),
        postcondition: None,
        name: "tick".to_owned(),
        params: vec![
            IRTransParam {
                name: "lhs".to_owned(),
                ty: IRType::Entity {
                    name: "Order".to_owned(),
                },
            },
            IRTransParam {
                name: "rhs".to_owned(),
                ty: IRType::Entity {
                    name: "Order".to_owned(),
                },
            },
        ],
        guard: IRExpr::Lit {
            ty: IRType::Bool,
            value: LitVal::Bool { value: true },
            span: None,
        },
        body: vec![],
        return_expr: None,
    };
    let tuples =
        super::fairness::enumerate_entity_param_tuples(&event, &pool).expect("entity tuples");
    assert_eq!(tuples.len(), 4);

    let mixed_event = IRSystemAction {
        params: vec![IRTransParam {
            name: "count".to_owned(),
            ty: IRType::Int,
        }],
        ..event
    };
    assert!(super::fairness::enumerate_entity_param_tuples(&mixed_event, &pool).is_none());
}

#[test]
fn fair_mixed_arguments_forbid_the_all_stutter_loop() {
    let ir = crate::verify::tests::lower_source_file(
        "fair.ab",
        include_str!("../../../../abide/tests/fixtures/fair-input.ab"),
    );
    let vctx = VerifyContext::from_ir(&ir);
    let pool = create_slot_pool_with_systems(
        &ir.entities,
        &HashMap::from([("Item".to_owned(), 1)]),
        1,
        &ir.systems,
    )
    .unwrap();
    let fire = FireTracking {
        fire_vars: HashMap::from([(
            ("Queue".to_owned(), "run".to_owned()),
            vec![smt::bool_const(false)],
        )]),
        clause_fire_vars: HashMap::new(),
        stutter_vars: vec![],
        constraints: vec![],
    };
    let lasso = LassoLoop {
        loop_indicators: vec![smt::bool_const(true)],
        constraints: vec![],
    };
    let facts = try_fairness_constraints(
        &pool,
        &vctx,
        &ir.entities,
        &ir.systems,
        &fire,
        &lasso,
        &ir.verifies[0].assumption_set,
    )
    .unwrap();
    for (active, expected) in [(false, SatResult::Sat), (true, SatResult::Unsat)] {
        let solver = AbideSolver::new();
        let alive = pool.active_at("Item", 0, 0).unwrap().as_bool().unwrap();
        solver.assert(smt::bool_eq(alive, &smt::bool_const(active)));
        for fact in &facts {
            solver.assert(fact);
        }
        assert_eq!(solver.check(), expected);
    }
}

#[test]
fn fairness_constraints_expand_per_tuple_entity_events() {
    let entity = make_order_entity();
    let vctx = make_vctx();
    let pool = create_slot_pool(
        std::slice::from_ref(&entity),
        &HashMap::from([(entity.name.clone(), 2_usize)]),
        2,
    )
    .expect("valid test encoding");
    let system = IRSystem {
        name: "Shop".to_owned(),
        store_params: vec![],
        fields: vec![],
        entities: vec!["Order".to_owned()],
        commands: vec![],
        actions: vec![IRSystemAction {
            body_kind: abide_core::operation::OperationBodyKind::Atomic,
            preconditions: Vec::new(),
            param_domains: Vec::new(),
            postcondition: None,
            name: "tick".to_owned(),
            params: vec![IRTransParam {
                name: "o".to_owned(),
                ty: IRType::Entity {
                    name: "Order".to_owned(),
                },
            }],
            guard: IRExpr::Lit {
                ty: IRType::Bool,
                value: LitVal::Bool { value: true },
                span: None,
            },
            body: vec![],
            return_expr: None,
        }],
        fsm_decls: vec![],
        derived_fields: vec![],
        invariants: vec![],
        queries: vec![],
        preds: vec![],
        let_bindings: vec![],
        procs: vec![],
    };
    let fire = FireTracking {
        fire_vars: HashMap::from([(
            ("Shop".to_owned(), "tick".to_owned()),
            vec![smt::bool_const(false), smt::bool_const(false)],
        )]),
        clause_fire_vars: HashMap::new(),
        stutter_vars: vec![],
        constraints: vec![],
    };
    let lasso = LassoLoop {
        loop_indicators: vec![smt::bool_const(true), smt::bool_const(true)],
        constraints: vec![],
    };
    let assumption_set = IRAssumptionSet {
        stutter: false,
        stutter_provenance: IRStutterProvenance::ExplicitNoStutter,
        weak_fair: vec![IRCommandRef {
            instance: None,
            system: "Shop".to_owned(),
            command: "tick".to_owned(),
        }],
        strong_fair: vec![],
        per_tuple: vec![IRCommandRef {
            instance: None,
            system: "Shop".to_owned(),
            command: "tick".to_owned(),
        }],
        process_fair: Vec::new(),
    };

    let constraints = super::fairness::try_fairness_constraints(
        &pool,
        &vctx,
        std::slice::from_ref(&entity),
        std::slice::from_ref(&system),
        &fire,
        &lasso,
        &assumption_set,
    )
    .expect("fairness constraints");

    assert_eq!(constraints.len(), 4);
}

#[test]
fn guard_store_membership_and_store_quant_inference_cover_recursive_paths() {
    let entity = make_order_entity();
    let pool = create_slot_pool(
        std::slice::from_ref(&entity),
        &HashMap::from([(entity.name.clone(), 2_usize)]),
        1,
    )
    .expect("valid test encoding");
    let membership = super::guard::encode_store_membership(
        &pool,
        "Order",
        &smt::int_val(0),
        0,
        0..pool.slots_for("Order"),
    )
    .unwrap();
    let solver = AbideSolver::new();
    if let Some(SmtValue::Bool(active)) = pool.active_at("Order", 0, 0) {
        solver.assert(active);
    }
    solver.assert(&membership.to_bool().expect("membership bool"));
    assert_eq!(solver.check(), SatResult::Sat);

    let store_param_types = HashMap::from([("orders".to_owned(), "Order".to_owned())]);
    let body = IRExpr::BinOp {
        op: "OpAnd".to_owned(),
        left: Box::new(IRExpr::Index {
            map: Box::new(IRExpr::Var {
                name: "orders".to_owned(),
                ty: IRType::Int,
                span: None,
            }),
            key: Box::new(IRExpr::Var {
                name: "i".to_owned(),
                ty: IRType::Int,
                span: None,
            }),
            ty: IRType::Bool,
            span: None,
        }),
        right: Box::new(IRExpr::UnOp {
            op: "OpNot".to_owned(),
            operand: Box::new(IRExpr::Lit {
                ty: IRType::Bool,
                value: LitVal::Bool { value: false },
                span: None,
            }),
            ty: IRType::Bool,
            span: None,
        }),
        ty: IRType::Bool,
        span: None,
    };
    assert_eq!(
        super::guard::infer_store_quant_entity("i", &body, &store_param_types),
        Some("Order".to_owned())
    );
}

#[test]
fn try_encode_create_applies_defaults_and_initial_constraints() {
    let entity = IREntity {
        name: "Ticket".to_owned(),
        fields: vec![
            IRField {
                is_identity: false,
                name: "status".to_owned(),
                ty: IRType::Int,
                default: Some(IRExpr::Lit {
                    ty: IRType::Int,
                    value: LitVal::Int { value: 5 },
                    span: None,
                }),
                initial_constraint: None,
            },
            IRField {
                is_identity: false,
                name: "priority".to_owned(),
                ty: IRType::Int,
                default: None,
                initial_constraint: Some(IRExpr::BinOp {
                    op: "OpGt".to_owned(),
                    left: Box::new(IRExpr::Var {
                        name: "$".to_owned(),
                        ty: IRType::Int,
                        span: None,
                    }),
                    right: Box::new(IRExpr::Lit {
                        ty: IRType::Int,
                        value: LitVal::Int { value: 0 },
                        span: None,
                    }),
                    ty: IRType::Bool,
                    span: None,
                }),
            },
        ],
        transitions: vec![],
        derived_fields: vec![],
        invariants: vec![],
        fsm_decls: vec![],
    };
    let vctx = make_vctx();
    let pool = create_slot_pool(
        std::slice::from_ref(&entity),
        &HashMap::from([(entity.name.clone(), 1_usize)]),
        1,
    )
    .expect("valid test encoding");
    let create = super::action::try_encode_create(
        &pool,
        &vctx,
        "Ticket",
        Some(&entity),
        &[],
        0,
        &HashMap::new(),
    )
    .expect("create encoding");

    let solver = AbideSolver::new();
    solver.assert(&create);
    if let Some(status_next) = pool.field_at("Ticket", 0, "status", 1) {
        solver.assert(&smt::smt_eq(status_next, &smt::int_val(5)).expect("status eq"));
    }
    if let Some(priority_next) = pool.field_at("Ticket", 0, "priority", 1) {
        solver.assert(
            &smt::binop("OpGt", priority_next, &smt::int_val(0))
                .expect("priority gt")
                .to_bool()
                .expect("priority bool"),
        );
    }
    assert_eq!(solver.check(), SatResult::Sat);
}

#[test]
fn try_encode_guard_expr_for_system_reads_system_fields_and_empty_quantifiers() {
    let system = make_system_with_int_fields();
    let pool =
        create_slot_pool_with_systems(&[], &HashMap::new(), 1, std::slice::from_ref(&system))
            .expect("valid test encoding");
    let vctx = make_vctx();
    let guard = IRExpr::BinOp {
        op: "OpEq".to_owned(),
        left: Box::new(IRExpr::Var {
            name: "screen".to_owned(),
            ty: IRType::Int,
            span: None,
        }),
        right: Box::new(IRExpr::Lit {
            ty: IRType::Int,
            value: LitVal::Int { value: 1 },
            span: None,
        }),
        ty: IRType::Bool,
        span: None,
    };
    let encoded = super::guard::try_encode_guard_expr_for_system(
        &pool,
        &vctx,
        &guard,
        0,
        super::guard::SystemGuardScope {
            step_params: &HashMap::new(),
            system_name: "Ui",
            entity_param_types: &HashMap::new(),
            store_param_types: &HashMap::new(),
        },
    )
    .expect("system guard");

    let solver = AbideSolver::new();
    solver.assert(&encoded);
    if let Some(screen) = pool.system_field_at("Ui", "screen", 0) {
        solver.assert(&smt::smt_eq(screen, &smt::int_val(1)).expect("screen eq"));
    }
    assert_eq!(solver.check(), SatResult::Sat);

    let entity = make_order_entity();
    let empty_pool = create_slot_pool(
        std::slice::from_ref(&entity),
        &HashMap::from([(entity.name.clone(), 0_usize)]),
        1,
    )
    .expect("valid test encoding");
    let exists = super::guard::try_encode_guard_expr(
        &empty_pool,
        &vctx,
        &IRExpr::Exists {
            var: "o".to_owned(),
            domain: IRType::Entity {
                name: "Order".to_owned(),
            },
            body: Box::new(IRExpr::Lit {
                ty: IRType::Bool,
                value: LitVal::Bool { value: true },
                span: None,
            }),
            span: None,
        },
        &HashMap::new(),
        &HashMap::new(),
        0,
    )
    .expect("empty exists");
    let forall = super::guard::try_encode_guard_expr(
        &empty_pool,
        &vctx,
        &IRExpr::Forall {
            var: "o".to_owned(),
            domain: IRType::Entity {
                name: "Order".to_owned(),
            },
            body: Box::new(IRExpr::Lit {
                ty: IRType::Bool,
                value: LitVal::Bool { value: true },
                span: None,
            }),
            span: None,
        },
        &HashMap::new(),
        &HashMap::new(),
        0,
    )
    .expect("empty forall");
    let exists_solver = AbideSolver::new();
    exists_solver.assert(&exists);
    assert_eq!(exists_solver.check(), SatResult::Unsat);
    let forall_solver = AbideSolver::new();
    forall_solver.assert(&forall);
    assert_eq!(forall_solver.check(), SatResult::Sat);
}

#[test]
fn try_encode_slot_expr_supports_collections_bindings_and_store_quantifiers() {
    let entity = make_order_entity();
    let system = make_system_with_int_fields();
    let vctx = make_vctx();
    let pool = create_slot_pool_with_systems(
        std::slice::from_ref(&entity),
        &HashMap::from([(entity.name.clone(), 2_usize)]),
        1,
        std::slice::from_ref(&system),
    )
    .expect("valid test encoding");
    let entity_param_types = HashMap::new();
    let store_param_types = HashMap::from([("orders".to_owned(), "Order".to_owned())]);
    let ctx = SlotEncodeCtx {
        pool: &pool,
        vctx: &vctx,
        entity: "Order",
        slot: 0,
        params: HashMap::new(),
        bindings: HashMap::from([("other".to_owned(), ("Order".to_owned(), 1_usize))]),
        system_name: "Ui",
        entity_param_types: &entity_param_types,
        store_param_types: &store_param_types,
    };

    let bound_var = super::expr::try_encode_slot_expr(
        &ctx,
        &IRExpr::Var {
            name: "other".to_owned(),
            ty: IRType::Identity,
            span: None,
        },
        0,
    )
    .expect("bound slot var");
    assert_value_eq(&bound_var, &smt::int_val(1));

    let system_field = super::expr::try_encode_slot_expr(
        &ctx,
        &IRExpr::Var {
            name: "screen".to_owned(),
            ty: IRType::Int,
            span: None,
        },
        0,
    )
    .expect("system field");
    let screen_at_0 = pool
        .system_field_at("Ui", "screen", 0)
        .expect("screen")
        .clone();
    assert_value_eq(&system_field, &screen_at_0);

    let seq_card = super::expr::try_encode_slot_expr(
        &ctx,
        &IRExpr::Card {
            expr: Box::new(IRExpr::SeqLit {
                elements: vec![
                    IRExpr::Lit {
                        ty: IRType::Int,
                        value: LitVal::Int { value: 1 },
                        span: None,
                    },
                    IRExpr::Lit {
                        ty: IRType::Int,
                        value: LitVal::Int { value: 2 },
                        span: None,
                    },
                ],
                ty: IRType::Seq {
                    element: Box::new(IRType::Int),
                },
                span: None,
            }),
            span: None,
        },
        0,
    )
    .expect("seq card");
    assert_value_eq(&seq_card, &smt::int_val(2));

    let set_card = super::expr::try_encode_slot_expr(
        &ctx,
        &IRExpr::Card {
            expr: Box::new(IRExpr::SetLit {
                elements: vec![
                    IRExpr::Lit {
                        ty: IRType::Int,
                        value: LitVal::Int { value: 1 },
                        span: None,
                    },
                    IRExpr::Lit {
                        ty: IRType::Int,
                        value: LitVal::Int { value: 1 },
                        span: None,
                    },
                    IRExpr::Lit {
                        ty: IRType::Int,
                        value: LitVal::Int { value: 2 },
                        span: None,
                    },
                ],
                ty: IRType::Set {
                    element: Box::new(IRType::Int),
                },
                span: None,
            }),
            span: None,
        },
        0,
    )
    .expect("set card");
    assert_value_eq(&set_card, &smt::int_val(2));

    let bool_setcomp_card = super::expr::try_encode_slot_expr(
        &ctx,
        &IRExpr::Card {
            expr: Box::new(IRExpr::SetComp {
                var: "b".to_owned(),
                domain: IRType::Bool,
                source: None,
                filter: Box::new(IRExpr::Var {
                    name: "b".to_owned(),
                    ty: IRType::Bool,
                    span: None,
                }),
                projection: None,
                ty: IRType::Set {
                    element: Box::new(IRType::Bool),
                },
                span: None,
            }),
            span: None,
        },
        0,
    )
    .expect("bool set comprehension card");
    assert_value_eq(&bool_setcomp_card, &smt::int_val(1));

    let bool_setcomp_value = super::expr::try_encode_slot_expr(
        &ctx,
        &IRExpr::Index {
            map: Box::new(IRExpr::SetComp {
                var: "b".to_owned(),
                domain: IRType::Bool,
                source: None,
                filter: Box::new(IRExpr::Lit {
                    ty: IRType::Bool,
                    value: LitVal::Bool { value: true },
                    span: None,
                }),
                projection: Some(Box::new(IRExpr::Lit {
                    ty: IRType::Bool,
                    value: LitVal::Bool { value: true },
                    span: None,
                })),
                ty: IRType::Set {
                    element: Box::new(IRType::Bool),
                },
                span: None,
            }),
            key: Box::new(IRExpr::Lit {
                ty: IRType::Bool,
                value: LitVal::Bool { value: true },
                span: None,
            }),
            ty: IRType::Bool,
            span: None,
        },
        0,
    )
    .expect("bool set comprehension value");
    let bool_setcomp_solver = AbideSolver::new();
    bool_setcomp_solver.assert(smt::bool_not(
        &bool_setcomp_value
            .to_bool()
            .expect("set membership should be bool"),
    ));
    assert_eq!(bool_setcomp_solver.check(), SatResult::Unsat);

    let enum_ty = IRType::Enum {
        name: "OrderStatus".to_owned(),
        variants: vec![
            IRVariant::simple("Pending"),
            IRVariant::simple("Confirmed"),
            IRVariant::simple("Shipped"),
        ],
    };
    let enum_projected_card = super::expr::try_encode_slot_expr(
        &ctx,
        &IRExpr::Card {
            expr: Box::new(IRExpr::SetComp {
                var: "status".to_owned(),
                domain: enum_ty.clone(),
                source: None,
                filter: Box::new(IRExpr::Lit {
                    ty: IRType::Bool,
                    value: LitVal::Bool { value: true },
                    span: None,
                }),
                projection: Some(Box::new(IRExpr::BinOp {
                    op: "OpEq".to_owned(),
                    left: Box::new(IRExpr::Var {
                        name: "status".to_owned(),
                        ty: enum_ty,
                        span: None,
                    }),
                    right: Box::new(IRExpr::Ctor {
                        enum_name: "OrderStatus".to_owned(),
                        ctor: "Pending".to_owned(),
                        args: vec![],
                        span: None,
                    }),
                    ty: IRType::Bool,
                    span: None,
                })),
                ty: IRType::Set {
                    element: Box::new(IRType::Bool),
                },
                span: None,
            }),
            span: None,
        },
        0,
    )
    .expect("enum projected set comprehension card");
    assert_value_eq(&enum_projected_card, &smt::int_val(2));

    let sourced_setcomp_card = super::expr::try_encode_slot_expr(
        &ctx,
        &IRExpr::Card {
            expr: Box::new(IRExpr::SetComp {
                var: "i".to_owned(),
                domain: IRType::Int,
                source: Some(Box::new(IRExpr::SetLit {
                    elements: vec![
                        IRExpr::Lit {
                            ty: IRType::Int,
                            value: LitVal::Int { value: 1 },
                            span: None,
                        },
                        IRExpr::Lit {
                            ty: IRType::Int,
                            value: LitVal::Int { value: 2 },
                            span: None,
                        },
                        IRExpr::Lit {
                            ty: IRType::Int,
                            value: LitVal::Int { value: 3 },
                            span: None,
                        },
                    ],
                    ty: IRType::Set {
                        element: Box::new(IRType::Int),
                    },
                    span: None,
                })),
                filter: Box::new(IRExpr::BinOp {
                    op: "OpGt".to_owned(),
                    left: Box::new(IRExpr::Var {
                        name: "i".to_owned(),
                        ty: IRType::Int,
                        span: None,
                    }),
                    right: Box::new(IRExpr::Lit {
                        ty: IRType::Int,
                        value: LitVal::Int { value: 1 },
                        span: None,
                    }),
                    ty: IRType::Bool,
                    span: None,
                }),
                projection: None,
                ty: IRType::Set {
                    element: Box::new(IRType::Int),
                },
                span: None,
            }),
            span: None,
        },
        0,
    )
    .expect("sourced set comprehension card");
    assert_value_eq(&sourced_setcomp_card, &smt::int_val(2));

    let unsupported_int_setcomp_card = super::expr::try_encode_slot_expr(
        &ctx,
        &IRExpr::Card {
            expr: Box::new(IRExpr::SetComp {
                var: "n".to_owned(),
                domain: IRType::Int,
                source: None,
                filter: Box::new(IRExpr::Lit {
                    ty: IRType::Bool,
                    value: LitVal::Bool { value: true },
                    span: None,
                }),
                projection: None,
                ty: IRType::Set {
                    element: Box::new(IRType::Int),
                },
                span: None,
            }),
            span: None,
        },
        0,
    )
    .expect_err("unsourced Int set comprehension cardinality should be unsupported");
    assert!(
        unsupported_int_setcomp_card.contains("unsupported cardinality in action context"),
        "{unsupported_int_setcomp_card}"
    );

    let unsupported_int_setcomp_value = super::expr::try_encode_slot_expr(
        &ctx,
        &IRExpr::SetComp {
            var: "n".to_owned(),
            domain: IRType::Int,
            source: None,
            filter: Box::new(IRExpr::Lit {
                ty: IRType::Bool,
                value: LitVal::Bool { value: true },
                span: None,
            }),
            projection: None,
            ty: IRType::Set {
                element: Box::new(IRType::Int),
            },
            span: None,
        },
        0,
    )
    .expect_err("unsourced Int set comprehension value should be unsupported");
    assert!(
        unsupported_int_setcomp_value.contains("slot expression encoding not yet supported"),
        "{unsupported_int_setcomp_value}"
    );

    let map_card = super::expr::try_encode_slot_expr(
        &ctx,
        &IRExpr::Card {
            expr: Box::new(IRExpr::MapLit {
                entries: vec![
                    (
                        IRExpr::Lit {
                            ty: IRType::Int,
                            value: LitVal::Int { value: 1 },
                            span: None,
                        },
                        IRExpr::Lit {
                            ty: IRType::Int,
                            value: LitVal::Int { value: 7 },
                            span: None,
                        },
                    ),
                    (
                        IRExpr::Lit {
                            ty: IRType::Int,
                            value: LitVal::Int { value: 1 },
                            span: None,
                        },
                        IRExpr::Lit {
                            ty: IRType::Int,
                            value: LitVal::Int { value: 9 },
                            span: None,
                        },
                    ),
                ],
                ty: IRType::Map {
                    key: Box::new(IRType::Int),
                    value: Box::new(IRType::Int),
                },
                span: None,
            }),
            span: None,
        },
        0,
    )
    .expect("map card");
    assert_value_eq(&map_card, &smt::int_val(1));

    let map_domain = super::expr::try_encode_slot_expr(
        &ctx,
        &IRExpr::UnOp {
            op: "OpMapDomain".to_owned(),
            operand: Box::new(IRExpr::MapLit {
                entries: vec![(
                    IRExpr::Lit {
                        ty: IRType::Int,
                        value: LitVal::Int { value: 1 },
                        span: None,
                    },
                    IRExpr::Lit {
                        ty: IRType::Int,
                        value: LitVal::Int { value: 7 },
                        span: None,
                    },
                )],
                ty: IRType::Map {
                    key: Box::new(IRType::Int),
                    value: Box::new(IRType::Int),
                },
                span: None,
            }),
            ty: IRType::Set {
                element: Box::new(IRType::Int),
            },
            span: None,
        },
        0,
    )
    .expect("map domain");
    assert!(matches!(map_domain, SmtValue::Array(_)));

    let exists = super::expr::try_encode_slot_expr(
        &ctx,
        &IRExpr::Exists {
            var: "i".to_owned(),
            domain: IRType::Int,
            body: Box::new(IRExpr::Index {
                map: Box::new(IRExpr::Var {
                    name: "orders".to_owned(),
                    ty: IRType::Int,
                    span: None,
                }),
                key: Box::new(IRExpr::Var {
                    name: "i".to_owned(),
                    ty: IRType::Int,
                    span: None,
                }),
                ty: IRType::Bool,
                span: None,
            }),
            span: None,
        },
        0,
    )
    .expect("exists membership");
    let exists_solver = AbideSolver::new();
    if let Some(SmtValue::Bool(active)) = pool.active_at("Order", 0, 0) {
        exists_solver.assert(active);
    }
    exists_solver.assert(&exists.to_bool().expect("exists bool"));
    assert_eq!(exists_solver.check(), SatResult::Sat);

    let forall = super::expr::try_encode_slot_expr(
        &ctx,
        &IRExpr::Forall {
            var: "i".to_owned(),
            domain: IRType::Int,
            body: Box::new(IRExpr::Index {
                map: Box::new(IRExpr::Var {
                    name: "orders".to_owned(),
                    ty: IRType::Int,
                    span: None,
                }),
                key: Box::new(IRExpr::Var {
                    name: "i".to_owned(),
                    ty: IRType::Int,
                    span: None,
                }),
                ty: IRType::Bool,
                span: None,
            }),
            span: None,
        },
        0,
    )
    .expect("forall membership");
    let forall_solver = AbideSolver::new();
    for slot in 0..2 {
        if let Some(SmtValue::Bool(active)) = pool.active_at("Order", slot, 0) {
            forall_solver.assert(active);
        }
    }
    forall_solver.assert(&forall.to_bool().expect("forall bool"));
    assert_eq!(forall_solver.check(), SatResult::Sat);

    assert_value_eq(
        &super::expr::encode_slot_literal(&LitVal::Real {
            value: "1.25".parse().unwrap(),
        }),
        &smt::real_val(1_250_000, 1_000_000),
    );
}

#[test]
fn guard_helpers_cover_wrappers_unary_values_and_non_empty_forall() {
    let entity = make_order_entity();
    let system = make_system_with_int_fields();
    let vctx = make_vctx();
    let pool = create_slot_pool_with_systems(
        std::slice::from_ref(&entity),
        &HashMap::from([(entity.name.clone(), 1_usize)]),
        1,
        std::slice::from_ref(&system),
    )
    .expect("valid test encoding");
    let store_param_types = HashMap::from([("orders".to_owned(), "Order".to_owned())]);

    let membership_expr = IRExpr::UnOp {
        op: "OpNot".to_owned(),
        operand: Box::new(IRExpr::Index {
            map: Box::new(IRExpr::Var {
                name: "orders".to_owned(),
                ty: IRType::Int,
                span: None,
            }),
            key: Box::new(IRExpr::Var {
                name: "i".to_owned(),
                ty: IRType::Int,
                span: None,
            }),
            ty: IRType::Bool,
            span: None,
        }),
        ty: IRType::Bool,
        span: None,
    };
    assert_eq!(
        super::guard::infer_store_quant_entity("i", &membership_expr, &store_param_types),
        Some("Order".to_owned())
    );

    let empty_membership =
        super::guard::encode_store_membership(&pool, "Missing", &smt::int_val(0), 0, 0..0).unwrap();
    assert_value_eq(&empty_membership, &smt::bool_val(false));

    let forall = IRExpr::Forall {
        var: "o".to_owned(),
        domain: IRType::Entity {
            name: "Order".to_owned(),
        },
        body: Box::new(IRExpr::Lit {
            ty: IRType::Bool,
            value: LitVal::Bool { value: true },
            span: None,
        }),
        span: None,
    };
    let forall_guard =
        super::guard::encode_guard_expr(&pool, &vctx, &forall, &HashMap::new(), &HashMap::new(), 0);
    let forall_solver = AbideSolver::new();
    if let Some(SmtValue::Bool(active)) = pool.active_at("Order", 0, 0) {
        forall_solver.assert(active);
    }
    forall_solver.assert(&forall_guard);
    assert_eq!(forall_solver.check(), SatResult::Sat);

    let unary_value_guard = IRExpr::BinOp {
        op: "OpEq".to_owned(),
        left: Box::new(IRExpr::UnOp {
            op: "OpNeg".to_owned(),
            operand: Box::new(IRExpr::Lit {
                ty: IRType::Int,
                value: LitVal::Int { value: 1 },
                span: None,
            }),
            ty: IRType::Int,
            span: None,
        }),
        right: Box::new(IRExpr::Lit {
            ty: IRType::Int,
            value: LitVal::Int { value: -1 },
            span: None,
        }),
        ty: IRType::Bool,
        span: None,
    };
    let unary_guard = super::guard::try_encode_guard_expr(
        &pool,
        &vctx,
        &unary_value_guard,
        &HashMap::new(),
        &HashMap::new(),
        0,
    )
    .expect("unary value guard");
    let unary_solver = AbideSolver::new();
    unary_solver.assert(&unary_guard);
    assert_eq!(unary_solver.check(), SatResult::Sat);

    let system_guard = super::guard::encode_guard_expr_for_system(
        &pool,
        &vctx,
        &IRExpr::Lit {
            ty: IRType::Bool,
            value: LitVal::Bool { value: true },
            span: None,
        },
        0,
        super::guard::SystemGuardScope {
            step_params: &HashMap::new(),
            system_name: "Ui",
            entity_param_types: &HashMap::new(),
            store_param_types: &HashMap::new(),
        },
    );
    let system_solver = AbideSolver::new();
    system_solver.assert(&system_guard);
    assert_eq!(system_solver.check(), SatResult::Sat);
}

#[test]
fn try_encode_action_and_with_vars_enforce_fsm_tables() {
    let mut entity = make_order_entity();
    entity.fsm_decls = vec![IRFsm {
        field: "status".to_owned(),
        enum_name: "OrderStatus".to_owned(),
        transitions: vec![IRFsmTransition {
            from: "Pending".to_owned(),
            to: "Confirmed".to_owned(),
        }],
    }];
    let illegal = IRTransition {
        process_body: None,
        body_kind: abide_core::operation::OperationBodyKind::Atomic,
        preconditions: Vec::new(),
        param_domains: Vec::new(),
        name: "skip_to_shipped".to_owned(),
        refs: vec![],
        params: vec![],
        guard: IRExpr::Lit {
            ty: IRType::Bool,
            value: LitVal::Bool { value: true },
            span: None,
        },
        updates: vec![IRUpdate {
            field: "status".to_owned(),
            value: IRExpr::Ctor {
                enum_name: "OrderStatus".to_owned(),
                ctor: "Shipped".to_owned(),
                args: vec![],
                span: None,
            },
        }],
        postcondition: None,
    };
    let vctx = make_vctx();
    let pending = smt::int_val(vctx.variants.try_id_of("OrderStatus", "Pending").unwrap());
    let confirmed = smt::int_val(vctx.variants.try_id_of("OrderStatus", "Confirmed").unwrap());
    let shipped = smt::int_val(vctx.variants.try_id_of("OrderStatus", "Shipped").unwrap());

    let pool = create_slot_pool(
        std::slice::from_ref(&entity),
        &HashMap::from([(entity.name.clone(), 1_usize)]),
        1,
    )
    .expect("valid test encoding");
    let legal = super::action::try_encode_action(
        &pool,
        &vctx,
        &entity,
        &entity.transitions[0],
        0,
        0,
        &HashMap::new(),
    )
    .expect("legal action");
    let legal_solver = AbideSolver::new();
    if let Some(SmtValue::Bool(active)) = pool.active_at("Order", 0, 0) {
        legal_solver.assert(active);
    }
    if let Some(curr) = pool.field_at("Order", 0, "status", 0) {
        legal_solver.assert(&smt::smt_eq(curr, &pending).expect("pending"));
    }
    if let Some(next) = pool.field_at("Order", 0, "status", 1) {
        legal_solver.assert(&smt::smt_eq(next, &confirmed).expect("confirmed"));
    }
    legal_solver.assert(&legal);
    assert_eq!(legal_solver.check(), SatResult::Sat);

    let illegal_formula =
        super::action::try_encode_action(&pool, &vctx, &entity, &illegal, 0, 0, &HashMap::new())
            .expect("illegal action formula");
    let illegal_solver = AbideSolver::new();
    if let Some(SmtValue::Bool(active)) = pool.active_at("Order", 0, 0) {
        illegal_solver.assert(active);
    }
    if let Some(curr) = pool.field_at("Order", 0, "status", 0) {
        illegal_solver.assert(&smt::smt_eq(curr, &pending).expect("pending"));
    }
    if let Some(next) = pool.field_at("Order", 0, "status", 1) {
        illegal_solver.assert(&smt::smt_eq(next, &shipped).expect("shipped"));
    }
    illegal_solver.assert(&illegal_formula);
    assert_eq!(illegal_solver.check(), SatResult::Unsat);

    let read_vars = HashMap::from([
        ("id".to_owned(), smt::int_val(0)),
        ("status".to_owned(), pending.clone()),
        ("total".to_owned(), smt::int_val(0)),
    ]);
    let write_vars = HashMap::from([
        ("id".to_owned(), smt::int_val(0)),
        ("status".to_owned(), shipped),
        ("total".to_owned(), smt::int_val(0)),
    ]);
    let chained = super::action::try_encode_action_with_vars(
        &entity,
        &illegal,
        0,
        &read_vars,
        &write_vars,
        &vctx,
        &HashMap::new(),
    )
    .expect("chained action");
    let chained_solver = AbideSolver::new();
    chained_solver.assert(&chained);
    assert_eq!(chained_solver.check(), SatResult::Unsat);
}

#[test]
fn transition_constraints_choose_apply_can_confirm_existing_entity() {
    let entity = make_order_entity();
    let vctx = make_vctx();
    let pending = smt::int_val(vctx.variants.try_id_of("OrderStatus", "Pending").unwrap());
    let confirmed = smt::int_val(vctx.variants.try_id_of("OrderStatus", "Confirmed").unwrap());
    let system = IRSystem {
        name: "Commerce".to_owned(),
        store_params: vec![],
        fields: vec![],
        entities: vec!["Order".to_owned()],
        commands: vec![],
        actions: vec![IRSystemAction {
            body_kind: abide_core::operation::OperationBodyKind::Atomic,
            preconditions: Vec::new(),
            param_domains: Vec::new(),
            postcondition: None,
            name: "confirm_order".to_owned(),
            params: vec![],
            guard: IRExpr::Lit {
                ty: IRType::Bool,
                value: LitVal::Bool { value: true },
                span: None,
            },
            body: vec![IRAction::Choose {
                var: "o".to_owned(),
                entity: "Order".to_owned(),
                filter: Box::new(IRExpr::Lit {
                    ty: IRType::Bool,
                    value: LitVal::Bool { value: true },
                    span: None,
                }),
                ops: vec![IRAction::Apply {
                    target: "o".to_owned(),
                    transition: "confirm".to_owned(),
                    refs: vec![],
                    args: vec![],
                }],
            }],
            return_expr: None,
        }],
        fsm_decls: vec![],
        derived_fields: vec![],
        invariants: vec![],
        queries: vec![],
        preds: vec![],
        let_bindings: vec![],
        procs: vec![],
    };
    let pool = create_slot_pool_with_systems(
        std::slice::from_ref(&entity),
        &HashMap::from([(entity.name.clone(), 1_usize)]),
        1,
        std::slice::from_ref(&system),
    )
    .expect("valid test encoding");
    let transition = super::temporal::try_transition_constraints(
        &pool,
        &vctx,
        std::slice::from_ref(&entity),
        std::slice::from_ref(&system),
        0,
        &IRAssumptionSet::default_for_theorem_or_lemma(),
    )
    .expect("transition constraints");
    let solver = AbideSolver::new();
    solver.assert(&transition);
    if let Some(SmtValue::Bool(active_t0)) = pool.active_at("Order", 0, 0) {
        solver.assert(active_t0);
    }
    if let Some(SmtValue::Bool(active_t1)) = pool.active_at("Order", 0, 1) {
        solver.assert(active_t1);
    }
    if let Some(status_t0) = pool.field_at("Order", 0, "status", 0) {
        solver.assert(&smt::smt_eq(status_t0, &pending).expect("pending status at t0"));
    }
    if let Some(status_t1) = pool.field_at("Order", 0, "status", 1) {
        solver.assert(&smt::smt_eq(status_t1, &confirmed).expect("confirmed status at t1"));
    }

    assert_eq!(solver.check(), SatResult::Sat);
}

#[test]
fn try_eval_expr_with_vars_supports_field_fallback_and_map_ops() {
    let entity = make_order_entity();
    let vctx = make_vctx();
    let int_sort = smt::ir_type_to_sort(&IRType::Int).expect("valid test encoding");
    let base = smt::const_array(
        &int_sort,
        &smt::map_none_dynamic(&IRType::Int).expect("empty finite map"),
    );
    let vars = HashMap::from([
        ("total".to_owned(), smt::int_val(9)),
        ("items".to_owned(), SmtValue::Array(base)),
    ]);
    let params = HashMap::from([("status".to_owned(), smt::int_val(13))]);

    let same_entity_field = super::action::try_eval_expr_with_vars(
        &IRExpr::Field {
            expr: Box::new(IRExpr::Var {
                name: "self".to_owned(),
                ty: IRType::Entity {
                    name: "Order".to_owned(),
                },
                span: None,
            }),
            field: "total".to_owned(),
            ty: IRType::Int,
            span: None,
        },
        &entity,
        &vars,
        &vctx,
        &HashMap::new(),
    )
    .expect("same-entity field");
    assert_value_eq(&same_entity_field, &smt::int_val(9));

    let unqualified_param_field = super::action::try_eval_expr_with_vars(
        &IRExpr::Field {
            expr: Box::new(IRExpr::Var {
                name: "self".to_owned(),
                ty: IRType::Entity {
                    name: "Order".to_owned(),
                },
                span: None,
            }),
            field: "status".to_owned(),
            ty: IRType::Int,
            span: None,
        },
        &entity,
        &HashMap::new(),
        &vctx,
        &params,
    )
    .expect("unqualified param field");
    assert_value_eq(&unqualified_param_field, &smt::int_val(13));

    let updated_lookup = super::action::try_eval_expr_with_vars(
        &IRExpr::Index {
            map: Box::new(IRExpr::MapUpdate {
                map: Box::new(IRExpr::Var {
                    name: "items".to_owned(),
                    ty: IRType::Map {
                        key: Box::new(IRType::Int),
                        value: Box::new(IRType::Int),
                    },
                    span: None,
                }),
                key: Box::new(IRExpr::Lit {
                    ty: IRType::Int,
                    value: LitVal::Int { value: 2 },
                    span: None,
                }),
                value: Box::new(IRExpr::Lit {
                    ty: IRType::Int,
                    value: LitVal::Int { value: 17 },
                    span: None,
                }),
                ty: IRType::Map {
                    key: Box::new(IRType::Int),
                    value: Box::new(IRType::Int),
                },
                span: None,
            }),
            key: Box::new(IRExpr::Lit {
                ty: IRType::Int,
                value: LitVal::Int { value: 2 },
                span: None,
            }),
            ty: IRType::Int,
            span: None,
        },
        &entity,
        &vars,
        &vctx,
        &HashMap::new(),
    )
    .expect("updated map lookup");
    assert_value_eq(&updated_lookup, &smt::int_val(17));

    let negated = super::action::try_eval_expr_with_vars(
        &IRExpr::UnOp {
            op: "OpNot".to_owned(),
            operand: Box::new(IRExpr::Lit {
                ty: IRType::Bool,
                value: LitVal::Bool { value: true },
                span: None,
            }),
            ty: IRType::Bool,
            span: None,
        },
        &entity,
        &vars,
        &vctx,
        &HashMap::new(),
    )
    .expect("negated bool");
    assert_value_eq(&negated, &smt::bool_val(false));
}

#[test]
fn try_encode_guard_expr_for_system_supports_entity_param_prime_and_logic() {
    let entity = make_order_entity();
    let vctx = make_vctx();
    let pool = create_slot_pool(
        std::slice::from_ref(&entity),
        &HashMap::from([(entity.name.clone(), 1_usize)]),
        1,
    )
    .expect("valid test encoding");
    let params = HashMap::from([("order".to_owned(), smt::int_val(0))]);
    let entity_param_types = HashMap::from([("order".to_owned(), "Order".to_owned())]);
    let guard = IRExpr::BinOp {
        op: "OpAnd".to_owned(),
        left: Box::new(IRExpr::BinOp {
            op: "OpEq".to_owned(),
            left: Box::new(IRExpr::Field {
                expr: Box::new(IRExpr::Var {
                    name: "order".to_owned(),
                    ty: IRType::Entity {
                        name: "Order".to_owned(),
                    },
                    span: None,
                }),
                field: "status".to_owned(),
                ty: IRType::Enum {
                    name: "OrderStatus".to_owned(),
                    variants: vec![],
                },
                span: None,
            }),
            right: Box::new(IRExpr::Ctor {
                enum_name: "OrderStatus".to_owned(),
                ctor: "Pending".to_owned(),
                args: vec![],
                span: None,
            }),
            ty: IRType::Bool,
            span: None,
        }),
        right: Box::new(IRExpr::BinOp {
            op: "OpImplies".to_owned(),
            left: Box::new(IRExpr::UnOp {
                op: "OpNot".to_owned(),
                operand: Box::new(IRExpr::Lit {
                    ty: IRType::Bool,
                    value: LitVal::Bool { value: false },
                    span: None,
                }),
                ty: IRType::Bool,
                span: None,
            }),
            right: Box::new(IRExpr::BinOp {
                op: "OpGe".to_owned(),
                left: Box::new(IRExpr::Prime {
                    expr: Box::new(IRExpr::Field {
                        expr: Box::new(IRExpr::Var {
                            name: "order".to_owned(),
                            ty: IRType::Entity {
                                name: "Order".to_owned(),
                            },
                            span: None,
                        }),
                        field: "total".to_owned(),
                        ty: IRType::Int,
                        span: None,
                    }),
                    span: None,
                }),
                right: Box::new(IRExpr::Lit {
                    ty: IRType::Int,
                    value: LitVal::Int { value: 0 },
                    span: None,
                }),
                ty: IRType::Bool,
                span: None,
            }),
            ty: IRType::Bool,
            span: None,
        }),
        ty: IRType::Bool,
        span: None,
    };
    let encoded = super::guard::try_encode_guard_expr_for_system(
        &pool,
        &vctx,
        &guard,
        0,
        super::guard::SystemGuardScope {
            step_params: &params,
            system_name: "",
            entity_param_types: &entity_param_types,
            store_param_types: &HashMap::new(),
        },
    )
    .expect("entity-param guard");
    let pending = smt::int_val(vctx.variants.try_id_of("OrderStatus", "Pending").unwrap());
    let solver = AbideSolver::new();
    solver.assert(&encoded);
    if let Some(curr) = pool.field_at("Order", 0, "status", 0) {
        solver.assert(&smt::smt_eq(curr, &pending).expect("pending"));
    }
    if let Some(next) = pool.field_at("Order", 0, "total", 1) {
        solver.assert(
            &smt::binop("OpGe", next, &smt::int_val(0))
                .expect("ge")
                .to_bool()
                .unwrap(),
        );
    }
    assert_eq!(solver.check(), SatResult::Sat);
}

#[test]
fn try_encode_slot_expr_supports_seq_map_ops_and_reports_type_errors() {
    let entity = make_order_entity();
    let vctx = make_vctx();
    let pool = create_slot_pool(
        std::slice::from_ref(&entity),
        &HashMap::from([(entity.name.clone(), 1_usize)]),
        1,
    )
    .expect("valid test encoding");
    let entity_param_types = HashMap::new();
    let store_param_types = HashMap::new();
    let ctx = SlotEncodeCtx {
        pool: &pool,
        vctx: &vctx,
        entity: "Order",
        slot: 0,
        params: HashMap::new(),
        bindings: HashMap::new(),
        system_name: "",
        entity_param_types: &entity_param_types,
        store_param_types: &store_param_types,
    };

    let seq_ty = IRType::Seq {
        element: Box::new(IRType::Int),
    };
    let seq = IRExpr::SeqLit {
        elements: vec![
            IRExpr::Lit {
                ty: IRType::Int,
                value: LitVal::Int { value: 4 },
                span: None,
            },
            IRExpr::Lit {
                ty: IRType::Int,
                value: LitVal::Int { value: 5 },
                span: None,
            },
        ],
        ty: seq_ty.clone(),
        span: None,
    };
    let seq_head = super::expr::try_encode_slot_expr(
        &ctx,
        &IRExpr::UnOp {
            op: "OpSeqHead".to_owned(),
            operand: Box::new(seq.clone()),
            ty: IRType::Int,
            span: None,
        },
        0,
    )
    .expect("seq head");
    assert_value_eq(&seq_head, &smt::int_val(4));

    let seq_tail_first = super::expr::try_encode_slot_expr(
        &ctx,
        &IRExpr::Index {
            map: Box::new(IRExpr::UnOp {
                op: "OpSeqTail".to_owned(),
                operand: Box::new(seq.clone()),
                ty: seq_ty.clone(),
                span: None,
            }),
            key: Box::new(IRExpr::Lit {
                ty: IRType::Int,
                value: LitVal::Int { value: 0 },
                span: None,
            }),
            ty: IRType::Int,
            span: None,
        },
        0,
    )
    .expect("seq tail");
    assert_value_eq(&seq_tail_first, &smt::int_val(5));

    let concat_card = super::expr::try_encode_slot_expr(
        &ctx,
        &IRExpr::Card {
            expr: Box::new(IRExpr::BinOp {
                op: "OpSeqConcat".to_owned(),
                left: Box::new(seq.clone()),
                right: Box::new(IRExpr::SeqLit {
                    elements: vec![IRExpr::Lit {
                        ty: IRType::Int,
                        value: LitVal::Int { value: 6 },
                        span: None,
                    }],
                    ty: seq_ty.clone(),
                    span: None,
                }),
                ty: seq_ty.clone(),
                span: None,
            }),
            span: None,
        },
        0,
    )
    .expect("concat card");
    assert_value_eq(&concat_card, &smt::int_val(3));

    let seq_empty = super::expr::try_encode_slot_expr(
        &ctx,
        &IRExpr::UnOp {
            op: "OpSeqEmpty".to_owned(),
            operand: Box::new(seq.clone()),
            ty: IRType::Bool,
            span: None,
        },
        0,
    )
    .expect("seq empty");
    assert_value_eq(&seq_empty, &smt::bool_val(false));

    let map_ty = IRType::Map {
        key: Box::new(IRType::Int),
        value: Box::new(IRType::Int),
    };
    let map_expr = IRExpr::MapLit {
        entries: vec![(
            IRExpr::Lit {
                ty: IRType::Int,
                value: LitVal::Int { value: 1 },
                span: None,
            },
            IRExpr::Lit {
                ty: IRType::Int,
                value: LitVal::Int { value: 7 },
                span: None,
            },
        )],
        ty: map_ty.clone(),
        span: None,
    };
    let has_value = super::expr::try_encode_slot_expr(
        &ctx,
        &IRExpr::BinOp {
            op: "OpMapHas".to_owned(),
            left: Box::new(map_expr.clone()),
            right: Box::new(IRExpr::Lit {
                ty: IRType::Int,
                value: LitVal::Int { value: 1 },
                span: None,
            }),
            ty: IRType::Bool,
            span: None,
        },
        0,
    )
    .expect("map has");
    assert_value_eq(&has_value, &smt::bool_val(true));

    let merged = super::expr::try_encode_slot_expr(
        &ctx,
        &IRExpr::BinOp {
            op: "OpMapMerge".to_owned(),
            left: Box::new(map_expr.clone()),
            right: Box::new(IRExpr::MapLit {
                entries: vec![(
                    IRExpr::Lit {
                        ty: IRType::Int,
                        value: LitVal::Int { value: 2 },
                        span: None,
                    },
                    IRExpr::Lit {
                        ty: IRType::Int,
                        value: LitVal::Int { value: 9 },
                        span: None,
                    },
                )],
                ty: map_ty.clone(),
                span: None,
            }),
            ty: map_ty.clone(),
            span: None,
        },
        0,
    )
    .expect("map merge");
    assert!(matches!(merged, SmtValue::Array(_)));

    let map_range = super::expr::try_encode_slot_expr(
        &ctx,
        &IRExpr::UnOp {
            op: "OpMapRange".to_owned(),
            operand: Box::new(map_expr.clone()),
            ty: IRType::Set {
                element: Box::new(IRType::Int),
            },
            span: None,
        },
        0,
    )
    .expect("map range");
    assert!(matches!(map_range, SmtValue::Array(_)));

    let bool_map_ty = IRType::Map {
        key: Box::new(IRType::Bool),
        value: Box::new(IRType::Bool),
    };
    let bool_map_expr = IRExpr::MapLit {
        entries: vec![(
            IRExpr::Lit {
                ty: IRType::Bool,
                value: LitVal::Bool { value: true },
                span: None,
            },
            IRExpr::Lit {
                ty: IRType::Bool,
                value: LitVal::Bool { value: false },
                span: None,
            },
        )],
        ty: bool_map_ty,
        span: None,
    };
    let bool_domain_has_true = super::expr::try_encode_slot_expr(
        &ctx,
        &IRExpr::Index {
            map: Box::new(IRExpr::UnOp {
                op: "OpMapDomain".to_owned(),
                operand: Box::new(bool_map_expr.clone()),
                ty: IRType::Set {
                    element: Box::new(IRType::Bool),
                },
                span: None,
            }),
            key: Box::new(IRExpr::Lit {
                ty: IRType::Bool,
                value: LitVal::Bool { value: true },
                span: None,
            }),
            ty: IRType::Bool,
            span: None,
        },
        0,
    )
    .expect("bool map literal domain membership");
    assert_value_eq(&bool_domain_has_true, &smt::bool_val(true));

    let bool_range_has_false = super::expr::try_encode_slot_expr(
        &ctx,
        &IRExpr::Index {
            map: Box::new(IRExpr::UnOp {
                op: "OpMapRange".to_owned(),
                operand: Box::new(bool_map_expr),
                ty: IRType::Set {
                    element: Box::new(IRType::Bool),
                },
                span: None,
            }),
            key: Box::new(IRExpr::Lit {
                ty: IRType::Bool,
                value: LitVal::Bool { value: false },
                span: None,
            }),
            ty: IRType::Bool,
            span: None,
        },
        0,
    )
    .expect("bool map literal range membership");
    assert_value_eq(&bool_range_has_false, &smt::bool_val(true));

    let map_param_value =
        super::expr::try_encode_slot_expr(&ctx, &map_expr, 0).expect("map param value");
    let map_param_ctx = SlotEncodeCtx {
        pool: &pool,
        vctx: &vctx,
        entity: "Order",
        slot: 0,
        params: HashMap::from([("m".to_owned(), map_param_value)]),
        bindings: HashMap::new(),
        system_name: "",
        entity_param_types: &entity_param_types,
        store_param_types: &store_param_types,
    };
    let map_var = IRExpr::Var {
        name: "m".to_owned(),
        ty: map_ty.clone(),
        span: None,
    };
    let map_domain_has_key = super::expr::try_encode_slot_expr(
        &map_param_ctx,
        &IRExpr::Index {
            map: Box::new(IRExpr::UnOp {
                op: "OpMapDomain".to_owned(),
                operand: Box::new(map_var.clone()),
                ty: IRType::Set {
                    element: Box::new(IRType::Int),
                },
                span: None,
            }),
            key: Box::new(IRExpr::Lit {
                ty: IRType::Int,
                value: LitVal::Int { value: 1 },
                span: None,
            }),
            ty: IRType::Bool,
            span: None,
        },
        0,
    )
    .expect("symbolic map domain membership");
    assert_value_eq(&map_domain_has_key, &smt::bool_val(true));

    let map_range_has_value = super::expr::try_encode_slot_expr(
        &map_param_ctx,
        &IRExpr::Index {
            map: Box::new(IRExpr::UnOp {
                op: "OpMapRange".to_owned(),
                operand: Box::new(map_var),
                ty: IRType::Set {
                    element: Box::new(IRType::Int),
                },
                span: None,
            }),
            key: Box::new(IRExpr::Lit {
                ty: IRType::Int,
                value: LitVal::Int { value: 7 },
                span: None,
            }),
            ty: IRType::Bool,
            span: None,
        },
        0,
    )
    .expect("symbolic map range membership");
    assert_value_eq(&map_range_has_value, &smt::bool_val(true));

    let updated_lookup = super::expr::try_encode_slot_expr(
        &ctx,
        &IRExpr::Index {
            map: Box::new(IRExpr::MapUpdate {
                map: Box::new(map_expr.clone()),
                key: Box::new(IRExpr::Lit {
                    ty: IRType::Int,
                    value: LitVal::Int { value: 1 },
                    span: None,
                }),
                value: Box::new(IRExpr::Lit {
                    ty: IRType::Int,
                    value: LitVal::Int { value: 11 },
                    span: None,
                }),
                ty: map_ty.clone(),
                span: None,
            }),
            key: Box::new(IRExpr::Lit {
                ty: IRType::Int,
                value: LitVal::Int { value: 1 },
                span: None,
            }),
            ty: IRType::Int,
            span: None,
        },
        0,
    )
    .expect("map update lookup");
    assert_value_eq(&updated_lookup, &smt::int_val(11));

    let unsupported_int_set_comp = IRExpr::SetComp {
        var: "n".to_owned(),
        domain: IRType::Int,
        source: None,
        filter: Box::new(IRExpr::Lit {
            ty: IRType::Bool,
            value: LitVal::Bool { value: true },
            span: None,
        }),
        projection: None,
        ty: IRType::Set {
            element: Box::new(IRType::Int),
        },
        span: None,
    };
    assert!(
        super::expr::try_encode_slot_collection_expr(&ctx, &unsupported_int_set_comp, 0).is_none(),
        "unsourced Int set comprehensions are not finite slot collection expressions"
    );

    let bad_concat = super::expr::try_encode_slot_expr(
        &ctx,
        &IRExpr::BinOp {
            op: "OpSeqConcat".to_owned(),
            left: Box::new(IRExpr::Lit {
                ty: IRType::Int,
                value: LitVal::Int { value: 1 },
                span: None,
            }),
            right: Box::new(IRExpr::Lit {
                ty: IRType::Int,
                value: LitVal::Int { value: 2 },
                span: None,
            }),
            ty: IRType::Int,
            span: None,
        },
        0,
    )
    .expect_err("non-seq concat should fail");
    assert!(bad_concat.contains("Seq::concat requires sequence operands"));
}

#[test]
fn try_encode_slot_expr_and_guard_support_query_apps() {
    let (program, system) = make_billing_query_program();
    let vctx = VerifyContext::from_ir(&program);
    let pool =
        create_slot_pool_with_systems(&[], &HashMap::new(), 1, std::slice::from_ref(&system))
            .expect("valid test encoding");
    let entity_param_types = HashMap::new();
    let store_param_types = HashMap::new();
    let ctx = SlotEncodeCtx {
        pool: &pool,
        vctx: &vctx,
        entity: "",
        slot: 0,
        params: HashMap::new(),
        bindings: HashMap::new(),
        system_name: "Billing",
        entity_param_types: &entity_param_types,
        store_param_types: &store_param_types,
    };
    let query_app = IRExpr::App {
        func: Box::new(IRExpr::Var {
            name: "payable".to_owned(),
            ty: IRType::Bool,
            span: None,
        }),
        arg: Some(Box::new(IRExpr::Lit {
            ty: IRType::Int,
            value: LitVal::Int { value: 1 },
            span: None,
        })),
        ty: IRType::Bool,
        span: None,
    };

    let query_value = super::expr::try_encode_slot_expr(&ctx, &query_app, 0).expect("query value");
    assert_value_eq(&query_value, &smt::bool_val(true));

    let query_guard = super::guard::try_encode_guard_expr_for_system(
        &pool,
        &vctx,
        &query_app,
        0,
        super::guard::SystemGuardScope {
            step_params: &HashMap::new(),
            system_name: "Billing",
            entity_param_types: &HashMap::new(),
            store_param_types: &HashMap::new(),
        },
    )
    .expect("query guard");
    let solver = AbideSolver::new();
    solver.assert(&query_guard);
    assert_eq!(solver.check(), SatResult::Sat);
}

#[test]
fn float_state_slots_use_binary64_sorts_at_every_step() {
    let mut entity = make_order_entity();
    for field in &mut entity.fields {
        field.ty = IRType::Float;
    }
    let mut system = make_system_with_int_fields();
    for field in &mut system.fields {
        field.ty = IRType::Float;
    }
    let pool = create_slot_pool_with_systems(
        &[entity],
        &HashMap::from([("Order".to_owned(), 2)]),
        2,
        &[system],
    )
    .expect("valid test encoding");
    for values in pool
        .field_vars
        .values()
        .chain(pool.system_field_vars.values())
    {
        assert!(
            values
                .iter()
                .all(|value| matches!(value, SmtValue::Float(_))),
            "{values:?}"
        );
    }
}

#[test]
fn symbolic_map_arguments_cannot_have_every_integer_key() {
    let ir = crate::verify::tests::lower_source_file(
        "arg.ab",
        "system S { command paint(m:Map<int,int>) = {} }",
    );
    let ctx = VerifyContext::from_ir(&ir);
    let params = &ir.systems[0].actions[0].params;
    let symbols = build_step_params(params, 0, &ctx).unwrap();
    let solver = AbideSolver::new();
    for constraint in step_param_domain_constraints(params, &symbols, &ctx).unwrap() {
        solver.assert(constraint);
    }
    let key = smt::dynamic_fresh("probe_key", &smt::sort_int());
    let value = smt::dynamic_to_typed_value(key.clone(), &IRType::Int);
    let present = smt::map_has(&symbols["m"], &value, &IRType::Int)
        .unwrap()
        .to_bool()
        .unwrap();
    solver.assert(smt::forall(&[&key], &present));
    assert_eq!(solver.check(), SatResult::Unsat);
}

#[test]
fn step_parameters_use_their_declared_record_and_sequence_sorts() {
    let ir = crate::verify::tests::lower_source_file(
        "parameters.ab",
        "struct Pixel { r:int } system S { command paint(p:Pixel, row:Seq<int>) = {} }",
    );
    let params = &ir.systems[0].actions[0].params;
    let symbols = build_step_params(params, 0, &VerifyContext::from_ir(&ir)).unwrap();
    for p in params {
        assert_eq!(
            smt::dynamic_sort(&symbols[&p.name].to_dynamic()),
            smt::ir_type_to_sort(&p.ty).unwrap(),
            "{}",
            p.name
        );
    }
}

#[test]
fn float_step_parameters_use_binary64_sort() {
    let ir = crate::verify::tests::lower_source_file("float.ab", "fn zero(): int { 0 }");
    let params = build_step_params(
        &[IRTransParam {
            name: "amount".to_owned(),
            ty: IRType::Float,
        }],
        0,
        &VerifyContext::from_ir(&ir),
    )
    .unwrap();
    assert!(matches!(params["amount"], SmtValue::Float(_)), "{params:?}");
}

#[test]
fn float_system_assignment_can_store_nan() {
    let ir = crate::verify::tests::lower_source_file(
        "float_nan.ab",
        "module M; system S { x: float = 0.0f; command set() = { x' = 0.0f / 0.0f; } }",
    );
    let vctx = VerifyContext::from_ir(&ir);
    let pool = create_slot_pool_with_systems(&[], &HashMap::new(), 1, &ir.systems)
        .expect("valid test encoding");
    let formula =
        try_encode_step(&pool, &vctx, &[], &ir.systems, &ir.systems[0].actions[0], 0).unwrap();
    let solver = AbideSolver::new();
    solver.assert(formula);
    solver.assert(
        smt::smt_eq(
            pool.system_field_at("S", "x", 1).unwrap(),
            &smt::float_lit(f64::NAN),
        )
        .unwrap(),
    );
    assert_eq!(
        solver.check(),
        SatResult::Sat,
        "storing NaN must not disable the transition"
    );
}

#[test]
fn slot_conditional_values_preserve_selected_scalar_and_sequence_branches() {
    let entity = make_order_entity();
    let vctx = make_vctx();
    let pool = create_slot_pool(
        std::slice::from_ref(&entity),
        &HashMap::from([(entity.name.clone(), 1_usize)]),
        0,
    )
    .expect("valid test encoding");
    let entity_param_types = HashMap::new();
    let store_param_types = HashMap::new();
    let lit = |value| IRExpr::Lit {
        ty: IRType::Int,
        value: LitVal::Int { value },
        span: None,
    };
    for condition in [false, true] {
        let ctx = SlotEncodeCtx {
            pool: &pool,
            vctx: &vctx,
            entity: "Order",
            slot: 0,
            params: HashMap::from([("condition".to_owned(), smt::bool_val(condition))]),
            bindings: HashMap::new(),
            system_name: "",
            entity_param_types: &entity_param_types,
            store_param_types: &store_param_types,
        };
        for sequence in [false, true] {
            let branch = |value| {
                if sequence {
                    IRExpr::SeqLit {
                        ty: IRType::Seq {
                            element: Box::new(IRType::Int),
                        },
                        elements: vec![lit(value)],
                        span: None,
                    }
                } else {
                    lit(value)
                }
            };
            let expr = IRExpr::IfElse {
                cond: Box::new(IRExpr::Var {
                    name: "condition".to_owned(),
                    ty: IRType::Bool,
                    span: None,
                }),
                then_body: Box::new(branch(7)),
                else_body: Some(Box::new(branch(9))),
                span: None,
            };
            let value =
                super::expr::try_encode_slot_expr(&ctx, &expr, 0).expect("conditional value");
            let expected =
                super::expr::try_encode_slot_expr(&ctx, &branch(if condition { 7 } else { 9 }), 0)
                    .unwrap();
            assert_value_eq(&value, &expected);
        }
    }
}

#[test]
fn slot_record_product_preserves_named_projection() {
    let entity = make_order_entity();
    let vctx = make_vctx();
    let pool = create_slot_pool(
        std::slice::from_ref(&entity),
        &HashMap::from([(entity.name.clone(), 1_usize)]),
        0,
    )
    .expect("valid test encoding");
    let entity_param_types = HashMap::new();
    let store_param_types = HashMap::new();
    let ctx = SlotEncodeCtx {
        pool: &pool,
        vctx: &vctx,
        entity: "Order",
        slot: 0,
        params: HashMap::new(),
        bindings: HashMap::new(),
        system_name: "",
        entity_param_types: &entity_param_types,
        store_param_types: &store_param_types,
    };
    let ty = IRType::Record {
        name: "Point".to_owned(),
        fields: vec![crate::ir::types::IRRecordField {
            name: "x".to_owned(),
            ty: IRType::Int,
        }],
    };
    let value = IRExpr::Tuple {
        ty,
        elements: vec![IRExpr::Lit {
            ty: IRType::Int,
            value: LitVal::Int { value: 7 },
            span: None,
        }],
        span: None,
    };
    let expr = IRExpr::Field {
        expr: Box::new(value),
        field: "x".to_owned(),
        ty: IRType::Int,
        span: None,
    };
    let encoded = try_encode_slot_expr(&ctx, &expr, 0).expect("record projection in transition");
    let solver = AbideSolver::new();
    solver.assert(&smt::bool_not(&smt::int_eq(
        encoded.as_int().unwrap(),
        &smt::int_lit(7),
    )));
    assert_eq!(solver.check(), SatResult::Unsat);
}

#[test]
fn uniform_record_update_entity_fields_retain_record_sorts() {
    let ir = crate::verify::tests::lower_source_file("record.ab", "struct Cell { value: int, reserved: int } entity Register { entry: Cell = Cell { value: 5, reserved: 7 }; }");
    let pool = create_slot_pool(
        &ir.entities,
        &HashMap::from([("Register".to_owned(), 1)]),
        1,
    )
    .expect("valid test encoding");
    for step in 0..=1 {
        let value = pool.field_at("Register", 0, "entry", step).unwrap();
        assert_eq!(
            format!("{:?}", smt::dynamic_sort(&value.to_dynamic())),
            format!(
                "{:?}",
                smt::ir_type_to_sort(&ir.entities[0].fields[0].ty).expect("valid test encoding")
            )
        );
    }
}

#[test]
fn record_state_enum_domains_exclude_nonmembers() {
    let ir = crate::verify::tests::lower_source_file("record_domain.ab", "enum Status = Open | Closed; struct Cell { status: Status, value: int } entity E { cell: Cell; }");
    let vctx = VerifyContext::from_ir(&ir);
    let pool = create_slot_pool(&ir.entities, &HashMap::from([("E".to_owned(), 1)]), 1)
        .expect("valid test encoding");
    let solver = AbideSolver::new();
    for constraint in domain_constraints(&pool, &vctx, &ir.entities).expect("valid test encoding") {
        solver.assert(constraint);
    }
    let value = pool.field_at("E", 0, "cell", 1).unwrap();
    let status = smt::record_field(value, &ir.entities[0].fields[0].ty, "status").unwrap();
    solver.assert(smt::int_eq(status.as_int().unwrap(), &smt::int_lit(2)));
    assert_eq!(solver.check(), SatResult::Unsat);
}

#[test]
fn system_enum_domain_applies_at_every_state() {
    let vctx = make_vctx();
    let status = make_order_entity().fields.remove(1);
    let system = IRSystem {
        fields: vec![status],
        ..make_system_with_int_fields()
    };
    let pool = create_slot_pool_with_systems(&[], &HashMap::new(), 1, &[system]).unwrap();
    let domains = domain_constraints(&pool, &vctx, &[]).unwrap();
    let (first, last) = vctx.enum_ranges["OrderStatus"];
    for step in 0..=1 {
        for (id, expected) in [(first, SatResult::Sat), (last + 1, SatResult::Unsat)] {
            let solver = AbideSolver::new();
            for domain in &domains {
                solver.assert(domain);
            }
            solver.assert(
                smt::smt_eq(
                    pool.system_field_at("Ui", "status", step).unwrap(),
                    &smt::int_val(id),
                )
                .unwrap(),
            );
            assert_eq!(solver.check(), expected, "step {step}, id {id}");
        }
    }
}

#[test]
fn nested_checkout_writes_name_the_full_primed_path() {
    let ir = crate::verify::tests::lower_source_file(
        "checkout.ab",
        include_str!("../../../../abide/tests/fixtures/git-deep-update.ab"),
    );
    let action = &ir.systems[0].actions[0];
    assert_eq!(
        extract_primed_system_fields(&action.body, &HashSet::from(["index".to_owned()])),
        HashSet::from(["index.leaf.value".to_owned()])
    );
}

#[test]
fn branch_listing_relation_frames_the_read_only_repository() {
    let ir = super::super::tests::lower_source_file(
        "listing.ab",
        include_str!("../../../../abide/tests/fixtures/git-list-frame.ab"),
    );
    let scopes = HashMap::from([("RepoCell".into(), 1), ("Output".into(), 1)]);
    let pool = create_slot_pool_with_systems(&ir.entities, &scopes, 1, &ir.systems).unwrap();
    let event = ir
        .systems
        .iter()
        .find(|s| s.name == "Listing")
        .unwrap()
        .actions
        .iter()
        .find(|a| a.name == "list")
        .unwrap();
    let solver = AbideSolver::new();
    solver.assert(
        try_encode_step(
            &pool,
            &VerifyContext::from_ir(&ir),
            &ir.entities,
            &ir.systems,
            event,
            0,
        )
        .unwrap(),
    );
    assert_eq!(solver.check(), SatResult::Sat);
    solver.assert(
        smt::smt_neq(
            pool.field_at("RepoCell", 0, "tip", 0).unwrap(),
            pool.field_at("RepoCell", 0, "tip", 1).unwrap(),
        )
        .unwrap(),
    );
    assert_eq!(solver.check(), SatResult::Unsat);
}

#[test]
fn atomic_transfer_encodes_both_receiver_calls_in_one_step() {
    let ir = super::super::tests::lower_source_file(
        "bank.ab",
        include_str!("../../../../abide/tests/fixtures/same-type-transfer.ab"),
    );
    let pool = create_slot_pool_with_systems(
        &ir.entities,
        &HashMap::from([("Acct".into(), 2)]),
        1,
        &ir.systems,
    )
    .unwrap();
    let event = &ir.systems[0].actions[0];
    let relation = try_encode_step(
        &pool,
        &VerifyContext::from_ir(&ir),
        &ir.entities,
        &ir.systems,
        event,
        0,
    )
    .unwrap();
    for balances in [[7, 15], [12, 10], [10, 10]] {
        let solver = AbideSolver::new();
        solver.assert(&relation);
        for (slot, after) in balances.into_iter().enumerate() {
            solver.assert(pool.active_at("Acct", slot, 0).unwrap().to_bool().unwrap());
            for (time, balance) in [(0, 10), (1, after)] {
                solver.assert(
                    smt::smt_eq(
                        pool.field_at("Acct", slot, "bal", time).unwrap(),
                        &smt::int_val(balance),
                    )
                    .unwrap(),
                );
            }
        }
        assert_eq!(
            solver.check(),
            if balances == [10, 10] {
                SatResult::Unsat
            } else {
                SatResult::Sat
            },
            "{balances:?}"
        );
    }
}

#[test]
fn entity_map_domain_checks_the_raw_enum_key_carrier() {
    let ir = crate::verify::tests::lower_source_file(
        "entities.ab",
        "enum Color = Red | Blue; entity Pair { a:Map<Color,int>; }",
    );
    let ctx = VerifyContext::from_ir(&ir);
    let ty = &ir.entities[0].fields[0].ty;
    let absent = smt::map_none_dynamic(&IRType::Int).unwrap();
    let empty = smt::const_array(&smt::ir_type_to_sort(&IRType::Int).unwrap(), &absent);
    let seven = smt::map_some_dynamic(&IRType::Int, &smt::int_val(7)).unwrap();
    for (tag, expected) in [
        (-1, smt::SatResult::Unsat),
        (
            ctx.variants.try_id_of("Color", "Red").unwrap(),
            smt::SatResult::Sat,
        ),
    ] {
        let value = SmtValue::Array(empty.store(&smt::int_val(tag).to_dynamic(), &seven));
        let mut domains = Vec::new();
        append_enum_domains(
            &ctx,
            ty,
            &value,
            &mut domains,
            DomainTraversal::Products,
            None,
        )
        .unwrap();
        let solver = smt::AbideSolver::new();
        for d in domains {
            solver.assert(d);
        }
        assert_eq!(solver.check(), expected, "slot key {tag}");
    }
}

#[test]
fn recursive_input_checks_even_deeply_nested_constructor_fields() {
    let ir = crate::verify::tests::lower_source_file(
        "input.ab",
        "type Byte = int { $ >= 0 and $ <= 255 };
     enum Chain = End | Node { byte:Byte, tail:Chain };
     system S { command accept(xs:Chain) = {} }",
    );
    let ctx = VerifyContext::from_ir(&ir);
    let params = &ir.systems[0].actions[0].params;
    let dt = &ctx.adt_sorts["Chain"];
    for (byte, expected) in [
        (256, SatResult::Unsat),
        (-1, SatResult::Unsat),
        (255, SatResult::Sat),
    ] {
        let mut xs = smt::func_decl_apply(&dt.variants[0].constructor, &[]);
        // Force the invalid values beyond the explicitly expanded prefix.
        let depth = if byte == 255 { 6 } else { 13 };
        for n in std::iter::once(byte).chain(0..depth - 1) {
            xs = smt::func_decl_apply(
                &dt.variants[1].constructor,
                &[&smt::int_val(n).to_dynamic(), &xs],
            );
        }
        let input = HashMap::from([("xs".to_owned(), SmtValue::Dynamic(xs))]);
        let solver = AbideSolver::new();
        solver.set_timeout(2500);
        for fact in step_param_domain_constraints(params, &input, &ctx).unwrap() {
            solver.assert(fact);
        }
        // The caller owes declared refinements separately from the native
        // tag domain. Neither can stand in for the other.
        let pool = create_slot_pool(&[], &HashMap::new(), 1).unwrap();
        solver.assert(
            try_encode_guard_expr(
                &pool,
                &ctx,
                &ir.systems[0].actions[0].guard,
                &input,
                &HashMap::new(),
                0,
            )
            .unwrap(),
        );
        assert_eq!(solver.check(), expected);
    }
}

#[test]
fn recursive_input_certificate_admits_a_deep_observed_byte() {
    use crate::verify::solver::{active_solver_family, set_active_solver_family, SolverFamily};
    let previous = active_solver_family();
    set_active_solver_family(SolverFamily::Cvc5).unwrap();
    let source = format!(
        "type Byte = int {{ $ >= 0 and $ <= 255 }};
      enum Chain = End | Node {{ byte:Byte, tail:Chain }};
      fn read(xs:Chain): int {{ match xs {{ {}Node {{ byte:n, .. }}{} => n _ => 0 }} }}",
        "Node { tail:".repeat(11),
        ", .. }".repeat(11)
    );
    let ir = crate::verify::tests::lower_source_file("chain.ab", &source);
    let ctx = VerifyContext::from_ir(&ir);
    let dt = &ctx.adt_sorts["Chain"];
    let root = smt::dynamic_fresh("input", &dt.sort());
    let node = &dt.variants[1];
    let valid = recursive_input::membership(&ctx, "Chain", &root, true).unwrap();
    let solver = AbideSolver::new();
    solver.set_timeout(3000);
    solver.assert(valid);
    let mut cursor = root;
    for _ in 0..11 {
        solver.assert(
            smt::func_decl_apply(&node.tester, &[&cursor])
                .as_bool()
                .unwrap(),
        );
        cursor = smt::func_decl_apply(&node.accessors[1], &[&cursor]);
    }
    solver.assert(
        smt::func_decl_apply(&node.tester, &[&cursor])
            .as_bool()
            .unwrap(),
    );
    let byte = smt::func_decl_apply(&node.accessors[0], &[&cursor]);
    solver.assert(smt::dynamic_eq(&byte, &smt::int_val(255).to_dynamic()));
    let status = solver.check();
    set_active_solver_family(previous).unwrap();
    assert_eq!(status, SatResult::Sat);
}

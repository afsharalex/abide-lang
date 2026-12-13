//! Call-site obligations of the helpers a claim calls.
//!
//! Expanding a helper into a claim must not drop its `requires`: a claim
//! that calls `positive(n)` where `n = 0` is not proved by evaluating the
//! body. Each reachable call site contributes `guard implies requirement`,
//! where the guard is the path condition under which the claim evaluates the
//! call (an `if` branch, the right side of `and`/`or`/`implies`), wrapped in
//! the `let` and quantifier binders that scope it. Nested helpers contribute
//! their own call sites, guarded by the enclosing helper's `requires`.
//!
//! A temporal operator evaluates its body in other states than the one it
//! is reached in, so no guard or `let` value of that state scopes the calls
//! inside it. The body of an `eventually` is evaluated only where its
//! liveness monitor uses the response (when triggered and while pending):
//! [`state_call_obligations`] leaves those calls to the monitor, which
//! checks [`property_call_obligations`] of the response there.

#[cfg(test)]
use crate::ir::types::LitVal;
use crate::ir::types::{IRExpr, IRType};
use crate::verify::defenv::DefEnv;

/// One call-site obligation: `expr` must hold in every state the claim is
/// evaluated in.
#[derive(Debug, Clone)]
pub(crate) struct CallObligation {
    /// The called helper whose `requires` this checks.
    pub helper: String,
    pub expr: IRExpr,
}

/// The call-site obligations of `properties`. A helper with a precondition
/// in a form whose evaluation order is not tracked here is an error, never
/// a dropped obligation.
pub(crate) fn property_call_obligations(
    properties: &[IRExpr],
    defs: &DefEnv,
) -> Result<Vec<CallObligation>, String> {
    collect(properties, defs, false)
}

/// The call-site obligations of `properties` that hold state by state,
/// leaving out the calls in `eventually` bodies: those are obligations of
/// the liveness monitor that evaluates the response.
pub(crate) fn state_call_obligations(
    properties: &[IRExpr],
    defs: &DefEnv,
) -> Result<Vec<CallObligation>, String> {
    collect(properties, defs, true)
}

/// Collect the response domains during the same definition expansion that
/// discovers state obligations. Each call is instantiated before we cross
/// its temporal boundary, so named propositions and predicates retain the
/// same domains as their inline definitions.
pub(crate) fn response_domains(
    assertion: &IRExpr,
    defs: &DefEnv,
) -> Result<Vec<CallObligation>, String> {
    let mut collector = Collector {
        defs,
        out: Vec::new(),
        monitored: true,
        responses: Vec::new(),
    };
    collector.walk(assertion, &mut Vec::new(), 0)?;
    if collector.responses.len() > 1 && collector.responses.iter().any(|domain| !domain.is_empty())
    {
        return Err("cannot associate partial helper calls with multiple temporal responses in one assertion".into());
    }
    Ok(collector.responses.into_iter().flatten().collect())
}

fn collect(
    properties: &[IRExpr],
    defs: &DefEnv,
    monitored: bool,
) -> Result<Vec<CallObligation>, String> {
    let mut collector = Collector {
        defs,
        out: Vec::new(),
        monitored,
        responses: Vec::new(),
    };
    for property in properties {
        collector.walk(property, &mut Vec::new(), 0)?;
    }
    Ok(collector.out)
}

/// Helper expansion depth beyond which a claim is rejected (recursion).
const MAX_DEPTH: usize = 64;

/// The context of a call site, outermost first.
#[derive(Clone)]
enum Scope {
    /// The call is evaluated only when this holds.
    Guard(IRExpr),
    Let(Vec<crate::ir::types::LetBinding>),
    /// The call is evaluated for (some) values of this bound variable.
    Bound(String, IRType),
}

struct Collector<'d> {
    defs: &'d DefEnv,
    out: Vec<CallObligation>,
    /// `eventually` bodies are checked by their liveness monitor.
    monitored: bool,
    responses: Vec<Vec<CallObligation>>,
}

impl Collector<'_> {
    fn walk(&mut self, expr: &IRExpr, scope: &mut Vec<Scope>, depth: usize) -> Result<(), String> {
        if depth > MAX_DEPTH {
            return Err("a helper called by the claim expands recursively or too deeply".into());
        }
        match expr {
            IRExpr::App { .. } => self.call(expr, scope, depth),
            IRExpr::Var { name, .. } if !bound(scope, name) => {
                let Some(body) = self.defs.expand_var(name) else {
                    return Ok(());
                };
                // Bare definitions such as propositions can contain calls.
                let entry = self.defs.value_entry(name).ok_or_else(|| format!("missing definition for '{name}'"))?;
                self.definition(name, &entry.requires, &body, scope, depth)
            }
            IRExpr::BinOp {
                op, left, right, ..
            } if matches!(op.as_str(), "OpAnd" | "OpOr" | "OpImplies") => {
                self.walk(left, scope, depth)?;
                let guard = if op == "OpOr" {
                    not(left)
                } else {
                    left.as_ref().clone()
                };
                self.guarded(Scope::Guard(guard), right, scope, depth)
            }
            IRExpr::IfElse {
                cond,
                then_body,
                else_body,
                ..
            } => {
                self.walk(cond, scope, depth)?;
                self.guarded(Scope::Guard(cond.as_ref().clone()), then_body, scope, depth)?;
                if let Some(else_body) = else_body {
                    self.guarded(Scope::Guard(not(cond)), else_body, scope, depth)?;
                }
                Ok(())
            }
            IRExpr::Let { bindings, body, .. } => {
                // Bindings are sequential: each sees the earlier ones.
                for (index, binding) in bindings.iter().enumerate() {
                    if index == 0 {
                        self.walk(&binding.expr, scope, depth)?;
                    } else {
                        self.guarded(
                            Scope::Let(bindings[..index].to_vec()),
                            &binding.expr,
                            scope,
                            depth,
                        )?;
                    }
                }
                self.guarded(Scope::Let(bindings.clone()), body, scope, depth)
            }
            IRExpr::Forall {
                var, domain, body, ..
            }
            | IRExpr::Exists {
                var, domain, body, ..
            }
            | IRExpr::One {
                var, domain, body, ..
            }
            | IRExpr::Lone {
                var, domain, body, ..
            } => self.guarded(Scope::Bound(var.clone(), domain.clone()), body, scope, depth),
            IRExpr::Eventually { body, .. } if self.monitored => {
                self.elsewhere(&[body], scope, depth, false)?;
                self.responses.push(property_call_obligations(std::slice::from_ref(body.as_ref()), self.defs)?);
                Ok(())
            }
            IRExpr::Always { body, .. }
            | IRExpr::Eventually { body, .. }
            | IRExpr::Historically { body, .. }
            | IRExpr::Once { body, .. }
            | IRExpr::Previously { body, .. } => self.elsewhere(&[body], scope, depth, true),
            IRExpr::Until { left, right, .. } | IRExpr::Since { left, right, .. } => {
                self.elsewhere(&[left, right], scope, depth, true)
            }
            IRExpr::Lam { .. }
            | IRExpr::Match { .. }
            | IRExpr::Choose { .. }
            | IRExpr::Aggregate { .. }
            | IRExpr::SetComp { .. }
            | IRExpr::RelComp { .. }
            | IRExpr::VarDecl { .. }
            | IRExpr::While { .. }
            | IRExpr::Block { .. } => match self.checked_helper_in(expr, scope, depth)? {
                Some(helper) => Err(format!(
                    "the claim calls `{helper}`, which has a precondition, inside a form whose evaluation order the process route does not track; its call-site obligation cannot be checked"
                )),
                None => Ok(()),
            },
            // Everything else is evaluated in the current state.
            _ => {
                let mut result = Ok(());
                expr.for_each_child(&mut |child| {
                    if result.is_ok() {
                        result = self.walk(child, scope, depth);
                    }
                });
                result
            }
        }
    }

    /// Calls in `bodies`, which a temporal operator evaluates in other
    /// states: the guards of the current state do not scope them, and a
    /// value bound in it cannot. With `walk`, their obligations are those of
    /// any state; without, they are left to the liveness monitor.
    fn elsewhere(
        &mut self,
        bodies: &[&IRExpr],
        scope: &[Scope],
        depth: usize,
        walk: bool,
    ) -> Result<(), String> {
        if scope.iter().any(|entry| !matches!(entry, Scope::Guard(_))) {
            for body in bodies {
                if let Some(helper) = self.checked_helper_at(body, scope, depth)? {
                    return Err(format!(
                        "the claim calls `{helper}`, which has a precondition, inside a temporal operator under a binder of another state; its call-site obligation cannot be checked"
                    ));
                }
            }
            // No helper with a precondition: nothing to collect.
            return Ok(());
        }
        if walk {
            for body in bodies {
                self.walk(body, &mut Vec::new(), depth)?;
            }
        }
        Ok(())
    }

    fn guarded(
        &mut self,
        entry: Scope,
        expr: &IRExpr,
        scope: &mut Vec<Scope>,
        depth: usize,
    ) -> Result<(), String> {
        scope.push(entry);
        let result = self.walk(expr, scope, depth);
        scope.pop();
        result
    }

    fn call(&mut self, expr: &IRExpr, scope: &mut Vec<Scope>, depth: usize) -> Result<(), String> {
        let Some((name, args)) = crate::verify::defenv::decompose_app_chain_public(expr) else {
            let mut result = Ok(());
            expr.for_each_child(&mut |child| {
                if result.is_ok() {
                    result = self.walk(child, scope, depth);
                }
            });
            return result;
        };
        for arg in &args {
            self.walk(arg, scope, depth)?;
        }
        if self.defs.get(&name).is_none() {
            return Ok(());
        }
        // A call whose preconditions cannot be instantiated (its arguments
        // do not match the helper's parameters) is rejected, never treated
        // as having none.
        let requires = self.defs.call_preconditions(expr).ok_or_else(|| {
            format!(
                "the preconditions of helper '{name}' cannot be determined at a call in the claim"
            )
        })?;
        let Some(body) = self.defs.expand_app(expr) else {
            return Err(format!(
                "the definition of helper '{name}' cannot be instantiated"
            ));
        };
        self.definition(&name, &requires, &body, scope, depth)
    }

    fn definition(
        &mut self,
        name: &str,
        requires: &[IRExpr],
        body: &IRExpr,
        scope: &mut Vec<Scope>,
        depth: usize,
    ) -> Result<(), String> {
        for requirement in requires {
            // A requirement may itself call helpers.
            self.walk(requirement, scope, depth + 1)?;
            self.out.push(CallObligation {
                helper: name.to_owned(),
                expr: close(scope, requirement.clone()),
            });
        }
        // Nested call sites are reached only when this call is valid; an
        // invalid call is already reported against this helper.
        let pushed = requires.len();
        for requirement in requires {
            scope.push(Scope::Guard(requirement.clone()));
        }
        let result = self.walk(body, scope, depth + 1);
        scope.truncate(scope.len() - pushed);
        result
    }

    /// The first helper with a call-site obligation in `expr` itself.
    fn checked_helper_at(
        &self,
        expr: &IRExpr,
        scope: &[Scope],
        depth: usize,
    ) -> Result<Option<String>, String> {
        let mut probe = Collector {
            defs: self.defs,
            out: Vec::new(),
            monitored: false,
            responses: Vec::new(),
        };
        probe.walk(expr, &mut scope.to_vec(), depth + 1)?;
        Ok(probe.out.into_iter().next().map(|o| o.helper))
    }

    /// The first helper with a reachable call-site obligation inside `expr`.
    fn checked_helper_in(
        &self,
        expr: &IRExpr,
        scope: &[Scope],
        depth: usize,
    ) -> Result<Option<String>, String> {
        let mut probe = Collector {
            defs: self.defs,
            out: Vec::new(),
            monitored: false,
            responses: Vec::new(),
        };
        let mut nested = scope.to_vec();
        let mut result = Ok(());
        expr.for_each_child(&mut |child| {
            if result.is_ok() {
                result = probe.walk(child, &mut nested, depth + 1);
            }
        });
        // An untracked form nested inside is itself a rejection.
        result?;
        Ok(probe.out.into_iter().next().map(|o| o.helper))
    }
}

fn bound(scope: &[Scope], name: &str) -> bool {
    scope.iter().any(|entry| match entry {
        Scope::Let(bindings) => bindings.iter().any(|b| b.name == name),
        Scope::Bound(var, _) => var == name,
        Scope::Guard(_) => false,
    })
}

fn not(expr: &IRExpr) -> IRExpr {
    IRExpr::UnOp {
        op: "OpNot".into(),
        operand: Box::new(expr.clone()),
        ty: IRType::Bool,
        span: None,
    }
}

/// `requirement` under its scope: guards become implications and binders
/// enclose it, innermost first.
fn close(scope: &[Scope], requirement: IRExpr) -> IRExpr {
    scope
        .iter()
        .rev()
        .fold(requirement, |acc, entry| match entry {
            Scope::Guard(guard) => IRExpr::BinOp {
                op: "OpImplies".into(),
                left: Box::new(guard.clone()),
                right: Box::new(acc),
                ty: IRType::Bool,
                span: None,
            },
            Scope::Let(bindings) => IRExpr::Let {
                bindings: bindings.clone(),
                body: Box::new(acc),
                span: None,
            },
            Scope::Bound(var, domain) => IRExpr::Forall {
                var: var.clone(),
                domain: domain.clone(),
                body: Box::new(acc),
                span: None,
            },
        })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::types::IRProgram;

    fn lower(source: &str) -> IRProgram {
        let ast = abide_syntax::parse::parse_string(source).unwrap();
        let (elaborated, errors) = abide_sema::elab::elaborate_env_for_verification(
            abide_sema::elab::collect::collect(&ast),
        );
        assert!(errors.is_empty(), "{errors:?}");
        let (ir, diagnostics) = abide_ir::ir::lower::lower_for_verification(&elaborated);
        assert!(!diagnostics.has_errors(), "{diagnostics:?}");
        ir
    }

    /// Obligations of the single assertion of `verify v`, by helper, with
    /// each obligation evaluated at `n`.
    fn obligations_at(claim: &str) -> (Vec<String>, IRProgram) {
        let ir = lower(&format!(
            "fn positive(n: int): int requires n > 0 {{ 1 }}\n\
             fn wrap(m: int): int {{ positive(m) }}\n\
             fn total(m: int): int {{ m + 1 }}\n\
             system Job {{\n    n: int = 0;\n    command step() when false {{ n' = 1; }}\n}}\n\
             verify v [depth: 1] {{ assume {{ let j = Job {{}}; stutter; }} assert {claim}; }}\n"
        ));
        let defs = DefEnv::from_ir(&ir);
        let found = property_call_obligations(&ir.verifies[0].asserts, &defs)
            .unwrap_or_else(|error| panic!("{claim}: {error}"));
        (found.into_iter().map(|o| o.helper).collect(), ir)
    }

    #[test]
    fn named_responses_retain_the_instantiated_helper_obligation() {
        let ir = lower(
            "fn valid(x: int): int requires x == 0 { x }
pred reaches(y: int) = eventually valid(y) == 1;
system Job { n: int = 0; command tick() = { n' = 1; } }
prop done for Job = always (n == 0 implies reaches(n));
verify v { assume { let j = Job {}; stutter; } assert done; }",
        );
        let defs = DefEnv::from_ir(&ir);
        let formula = crate::verify::temporal::CompiledTemporalFormula::for_verify_assert(
            &ir.verifies[0].asserts[0],
            &defs,
        );
        let found = formula.response_domains().unwrap();
        assert_eq!(found.len(), 1);
        assert_eq!(found[0].0, "valid");
        assert!(format!("{:?}", found[0].1).contains("\"n\""));
    }

    #[test]
    fn multiple_responses_with_partial_helpers_need_separate_monitors() {
        let (_, ir) = obligations_at("(eventually positive(n) == 1) and (eventually n == 2)");
        let defs = DefEnv::from_ir(&ir);
        assert!(response_domains(&ir.verifies[0].asserts[0], &defs)
            .unwrap_err()
            .contains("multiple temporal responses"));
        let (_, ir) = obligations_at("(eventually n == 1) and (eventually n == 2)");
        assert!(
            response_domains(&ir.verifies[0].asserts[0], &DefEnv::from_ir(&ir))
                .unwrap()
                .is_empty()
        );
    }

    #[test]
    fn nullary_helper_domain_only_attaches_to_calls() {
        let ir = lower(
            "fn fit(): int requires false { 42 }
system Job { fit: int = 5; command tick() = { fit' = 5; } }
verify v { assume { let j = Job {}; stutter; } assert always fit == 5; assert eventually fit() == 42; }",
        );
        let defs = DefEnv::from_ir(&ir);
        let claims = &ir.verifies[0].asserts;
        let field = property_call_obligations(&claims[..1], &defs).unwrap();
        assert!(
            field.is_empty(),
            "the bare field inherited a function precondition"
        );
        let call = property_call_obligations(&claims[1..], &defs).unwrap();
        assert_eq!(call.len(), 1);
        assert_eq!(call[0].helper, "fit");
    }

    #[test]
    fn zero_argument_helpers_retain_their_response_preconditions() {
        let ir = lower(
            "fn unavailable(): int requires false { 1 }
system Job { n: int = 0; command tick() = { n' = 1; } }
verify v { assume { let j = Job {}; stutter; } assert eventually unavailable() == 1; }",
        );
        let domains =
            property_call_obligations(&ir.verifies[0].asserts, &DefEnv::from_ir(&ir)).unwrap();
        assert_eq!(domains.len(), 1);
        assert_eq!(domains[0].helper, "unavailable");
    }

    #[test]
    fn every_reached_helper_call_contributes_its_requires() {
        // Direct, nested through a helper without a contract, and inside
        // temporal operators: each reaches `positive`.
        for claim in [
            "always positive(n) == 1",
            "always wrap(n) == 1",
            "always (n == 0 implies eventually positive(n) == 1)",
            "always (positive(n) == 1 implies eventually n == 0)",
            "always (all k: bool | positive(n) == 1)",
            "always (let m = n in positive(m) == 1)",
        ] {
            let (helpers, _) = obligations_at(claim);
            assert_eq!(helpers, vec!["positive".to_owned()], "{claim}");
        }
        // A helper without a precondition contributes nothing.
        assert!(obligations_at("always total(n) > 0").0.is_empty());
    }

    #[test]
    fn a_call_guarded_by_its_requires_is_vacuous_when_not_taken() {
        // Guarded calls still contribute; the guard makes them hold at n = 0.
        for claim in [
            "always (if n > 0 { positive(n) == 1 } else { true })",
            "always (n > 0 implies positive(n) == 1)",
            "always (n > 0 and positive(n) == 1 or n == 0)",
            "always (not (n > 0) or positive(n) == 1)",
        ] {
            let (helpers, ir) = obligations_at(claim);
            assert_eq!(helpers, vec!["positive".to_owned()], "{claim}");
            let defs = DefEnv::from_ir(&ir);
            let obligation = &property_call_obligations(&ir.verifies[0].asserts, &defs).unwrap()[0];
            assert!(
                holds_initially(&ir, &obligation.expr),
                "{claim}: {:?}",
                obligation.expr
            );
        }
    }

    /// A temporal operator evaluates its body in other states: a guard or a
    /// `let` value of the state the operator is reached in says nothing
    /// there.
    #[test]
    fn a_guard_from_an_earlier_state_does_not_reach_into_a_temporal_body() {
        for claim in [
            "always (n > 0 implies eventually positive(n) == 1)",
            "always (n > 0 implies always positive(n) == 1)",
            "n > 0 implies always positive(n) == 1",
        ] {
            let (helpers, ir) = obligations_at(claim);
            assert_eq!(helpers, vec!["positive".to_owned()], "{claim}");
            let defs = DefEnv::from_ir(&ir);
            let obligation = &property_call_obligations(&ir.verifies[0].asserts, &defs).unwrap()[0];
            assert!(
                !holds_initially(&ir, &obligation.expr),
                "{claim}: {:?}",
                obligation.expr
            );
        }
        // A guard inside the temporal body is evaluated in the same state.
        let (_, ir) = obligations_at("always eventually (n > 0 and positive(n) == 1)");
        let defs = DefEnv::from_ir(&ir);
        let obligation = &property_call_obligations(&ir.verifies[0].asserts, &defs).unwrap()[0];
        assert!(
            holds_initially(&ir, &obligation.expr),
            "{:?}",
            obligation.expr
        );
        // A value bound in another state cannot scope the call.
        let ir = lower(
            "fn positive(n: int): int requires n > 0 { 1 }\n\
             system Job {\n    n: int = 0;\n    command step() when false { n' = 1; }\n}\n\
             verify v [depth: 1] { assume { let j = Job {}; stutter; } assert always (let m = n in eventually positive(m) == 1); }\n",
        );
        let defs = DefEnv::from_ir(&ir);
        let error = property_call_obligations(&ir.verifies[0].asserts, &defs).unwrap_err();
        assert!(error.contains("positive"), "{error}");
    }

    #[test]
    fn helper_preconditions_in_untracked_forms_are_rejected() {
        let ir = lower(
            "fn positive(n: int): int requires n > 0 { 1 }\n\
             system Job {\n    n: int = 0;\n    command step() when false { n' = 1; }\n}\n\
             verify v [depth: 1] { assume { let j = Job {}; stutter; } assert always (match n { _ if n > 0 => positive(n) == 1 _ => true }); }\n",
        );
        let defs = DefEnv::from_ir(&ir);
        let error = property_call_obligations(&ir.verifies[0].asserts, &defs).unwrap_err();
        assert!(error.contains("positive"), "{error}");
    }

    #[test]
    fn a_call_whose_preconditions_cannot_be_determined_is_rejected() {
        let (_, ir) = obligations_at("always positive(n) == 1");
        let defs = DefEnv::from_ir(&ir);
        fn first_app(expr: &IRExpr) -> Option<IRExpr> {
            if matches!(expr, IRExpr::App { .. }) {
                return Some(expr.clone());
            }
            let mut found = None;
            expr.for_each_child(&mut |child| {
                if found.is_none() {
                    found = first_app(child);
                }
            });
            found
        }
        let Some(IRExpr::App { arg, ty, .. }) = first_app(&ir.verifies[0].asserts[0]) else {
            panic!("no helper application in the claim");
        };
        let call = first_app(&ir.verifies[0].asserts[0]).unwrap();
        // The helper applied to one argument too many: its preconditions
        // cannot be instantiated, so the call must not silently contribute
        // no obligation.
        let overapplied = IRExpr::BinOp {
            op: "OpEq".into(),
            left: Box::new(IRExpr::App {
                func: Box::new(call),
                arg,
                ty: ty.clone(),
                span: None,
            }),
            right: Box::new(IRExpr::Lit {
                ty,
                value: crate::ir::types::LitVal::Int { value: 1 },
                span: None,
            }),
            ty: IRType::Bool,
            span: None,
        };
        let error = property_call_obligations(&[overapplied], &defs).unwrap_err();
        assert!(error.contains("positive"), "{error}");
    }

    fn holds_initially(ir: &IRProgram, expr: &IRExpr) -> bool {
        super::super::replay_with_properties(
            ir,
            &[],
            &Default::default(),
            std::slice::from_ref(expr),
        )
        .expect("the obligation is executable in the initial state")
        .1
    }

    #[test]
    fn a_response_contract_is_assigned_to_its_monitor_and_not_the_state_pass() {
        let ir = lower(
            "fn started(x: int): bool requires x >= 0 { x > 0 }
fn response(x: int): int requires x > 0 { x }
system Job { n: int = 0; command tick() when false { n' = 1; } }
verify v { assume { let j = Job {}; stutter; } assert always (started(n) implies eventually response(n) == 1); }"
        );
        let assertions = &ir.verifies[0].asserts;
        let defs = DefEnv::from_ir(&ir);
        let state = state_call_obligations(assertions, &defs).unwrap();
        let response = response_domains(&assertions[0], &defs).unwrap();
        let outcomes = |checks: &[CallObligation]| {
            checks
                .iter()
                .map(|o| (o.helper.clone(), holds_initially(&ir, &o.expr)))
                .collect::<Vec<_>>()
        };
        assert_eq!(outcomes(&state), [("started".to_owned(), true)]);
        assert_eq!(outcomes(&response), [("response".to_owned(), false)]);
    }

    #[test]
    fn inner_helper_obligations_apply_only_after_the_outer_precondition() {
        for (n, expected) in [(-1, [false, true]), (0, [true, false]), (1, [true, true])] {
            let ir = lower(&format!(
                "fn inner(x: int): int requires x > 0 {{ x }}
fn outer(x: int): int requires x >= 0 {{ inner(x) }}
system Job {{ n: int = {n}; command tick() when false {{ n' = 1; }} }}
verify v {{ assume {{ let j = Job {{}}; stutter; }} assert always outer(n) >= 0; }}"
            ));
            let defs = DefEnv::from_ir(&ir);
            let found = property_call_obligations(&ir.verifies[0].asserts, &defs).unwrap();
            let observed: Vec<_> = found
                .iter()
                .map(|o| (o.helper.as_str(), holds_initially(&ir, &o.expr)))
                .collect();
            assert_eq!(
                observed,
                [("outer", expected[0]), ("inner", expected[1])],
                "n = {n}"
            );
        }
    }

    #[allow(dead_code)]
    fn bool_lit(value: bool) -> IRExpr {
        IRExpr::Lit {
            ty: IRType::Bool,
            value: LitVal::Bool { value },
            span: None,
        }
    }
}

//! Finite, deterministic guarded transitions for the first bounded safety route.
//! IDs are declaration indices, never display names or solver symbols.

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct VarId(pub usize);

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct EnumId(pub usize);

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct TransitionId(pub usize);

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Sort {
    Bool,
    Enum(EnumId),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Value {
    Bool(bool),
    Enum { domain: EnumId, variant: usize },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Expr {
    Literal(Value),
    Var(VarId),
    Not(Box<Expr>),
    And(Vec<Expr>),
    Or(Vec<Expr>),
    Implies(Box<Expr>, Box<Expr>),
    Eq(Box<Expr>, Box<Expr>),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EnumDomain {
    pub name: String,
    pub variants: Vec<String>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Variable {
    pub name: String,
    pub sort: Sort,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Assignment {
    pub target: VarId,
    pub value: Expr,
}

/// Updates read the prestate simultaneously; unassigned variables are framed.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Transition {
    pub name: String,
    pub guard: Expr,
    pub updates: Vec<Assignment>,
}

/// Untrusted construction input. Boolean/enum domains are exhaustive and finite.
/// No fairness, temporal goals, havoc, parameters or trusted assumptions are
/// represented by this first fragment; adapters must reject those explicitly.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Specification {
    pub enums: Vec<EnumDomain>,
    pub variables: Vec<Variable>,
    pub init: Expr,
    pub transitions: Vec<Transition>,
    pub invariant: Expr,
    pub stutter: bool,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ValidationError {
    pub location: String,
    pub message: String,
}

/// Validated, immutable input boundary. Provenance is retained, not certified.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Item<P> {
    specification: Specification,
    provenance: P,
}

impl<P> Item<P> {
    /// Validate all declarations and expressions before allowing execution.
    ///
    /// # Errors
    /// Returns a location-bearing error for an invalid finite specification.
    pub fn new(specification: Specification, provenance: P) -> Result<Self, ValidationError> {
        validate(&specification)?;
        Ok(Self {
            specification,
            provenance,
        })
    }

    pub fn specification(&self) -> &Specification {
        &self.specification
    }

    pub fn provenance(&self) -> &P {
        &self.provenance
    }
}

impl std::fmt::Display for ValidationError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}: {}", self.location, self.message)
    }
}

impl std::error::Error for ValidationError {}

fn invalid(location: &str, message: impl Into<String>) -> ValidationError {
    ValidationError {
        location: location.into(),
        message: message.into(),
    }
}

fn validate(spec: &Specification) -> Result<(), ValidationError> {
    for (index, domain) in spec.enums.iter().enumerate() {
        if domain.variants.is_empty() {
            return Err(invalid(
                &format!("enums[{index}]"),
                "enum domain must be nonempty",
            ));
        }
    }
    for (index, variable) in spec.variables.iter().enumerate() {
        if let Sort::Enum(domain) = variable.sort {
            if spec.enums.get(domain.0).is_none() {
                return Err(invalid(
                    &format!("variables[{index}]"),
                    "undeclared enum domain",
                ));
            }
        }
    }
    expect_sort(spec, &spec.init, Sort::Bool, "init")?;
    expect_sort(spec, &spec.invariant, Sort::Bool, "invariant")?;
    for (index, transition) in spec.transitions.iter().enumerate() {
        expect_sort(
            spec,
            &transition.guard,
            Sort::Bool,
            &format!("transitions[{index}].guard"),
        )?;
        let mut writes = std::collections::BTreeSet::new();
        for (update_index, update) in transition.updates.iter().enumerate() {
            let location = format!("transitions[{index}].updates[{update_index}]");
            if !writes.insert(update.target) {
                return Err(invalid(&location, "duplicate simultaneous assignment"));
            }
            let target = variable_sort(spec, update.target, &location)?;
            expect_sort(spec, &update.value, target, &location)?;
        }
    }
    Ok(())
}

fn variable_sort(spec: &Specification, id: VarId, location: &str) -> Result<Sort, ValidationError> {
    spec.variables
        .get(id.0)
        .map(|variable| variable.sort)
        .ok_or_else(|| invalid(location, format!("undeclared variable {}", id.0)))
}

fn expect_sort(
    spec: &Specification,
    expr: &Expr,
    expected: Sort,
    location: &str,
) -> Result<(), ValidationError> {
    let actual = infer_sort(spec, expr, location)?;
    if actual != expected {
        return Err(invalid(
            location,
            format!("expected {expected:?}, got {actual:?}"),
        ));
    }
    Ok(())
}

fn infer_sort(spec: &Specification, expr: &Expr, location: &str) -> Result<Sort, ValidationError> {
    match expr {
        Expr::Literal(Value::Bool(_)) => Ok(Sort::Bool),
        Expr::Literal(Value::Enum { domain, variant }) => {
            let declaration = spec
                .enums
                .get(domain.0)
                .ok_or_else(|| invalid(location, "undeclared enum literal domain"))?;
            if *variant >= declaration.variants.len() {
                return Err(invalid(location, "enum variant outside its domain"));
            }
            Ok(Sort::Enum(*domain))
        }
        Expr::Var(id) => variable_sort(spec, *id, location),
        Expr::Not(value) => {
            expect_sort(spec, value, Sort::Bool, location)?;
            Ok(Sort::Bool)
        }
        Expr::And(values) | Expr::Or(values) => {
            for value in values {
                expect_sort(spec, value, Sort::Bool, location)?;
            }
            Ok(Sort::Bool)
        }
        Expr::Implies(left, right) => {
            expect_sort(spec, left, Sort::Bool, location)?;
            expect_sort(spec, right, Sort::Bool, location)?;
            Ok(Sort::Bool)
        }
        Expr::Eq(left, right) => {
            let left_sort = infer_sort(spec, left, location)?;
            expect_sort(spec, right, left_sort, location)?;
            Ok(Sort::Bool)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn bool_expr() -> Expr {
        Expr::Literal(Value::Bool(true))
    }

    fn fixture() -> Specification {
        Specification {
            enums: vec![EnumDomain {
                name: "Mode".into(),
                variants: vec!["A".into(), "B".into()],
            }],
            variables: vec![Variable {
                name: "flag".into(),
                sort: Sort::Bool,
            }],
            init: bool_expr(),
            transitions: vec![Transition {
                name: "flip".into(),
                guard: bool_expr(),
                updates: vec![Assignment {
                    target: VarId(0),
                    value: Expr::Not(Box::new(Expr::Var(VarId(0)))),
                }],
            }],
            invariant: bool_expr(),
            stutter: false,
        }
    }

    #[test]
    fn all_formula_positions_reject_undeclared_variables() {
        for position in 0..4 {
            let mut spec = fixture();
            let bad = Expr::Var(VarId(7));
            match position {
                0 => spec.init = bad,
                1 => spec.invariant = bad,
                2 => spec.transitions[0].guard = bad,
                _ => spec.transitions[0].updates[0].value = bad,
            }
            assert!(
                validate(&spec).is_err(),
                "undeclared variable at position {position}"
            );
        }
    }

    #[test]
    fn reject_empty_undeclared_and_out_of_range_enum_domains() {
        let mut spec = fixture();
        spec.enums[0].variants.clear();
        assert!(validate(&spec).is_err(), "empty domain");
        let mut spec = fixture();
        spec.variables[0].sort = Sort::Enum(EnumId(4));
        assert!(validate(&spec).is_err(), "undeclared variable sort");
        for domain in [EnumId(0), EnumId(4)] {
            let mut spec = fixture();
            let bad = Expr::Literal(Value::Enum { domain, variant: 2 });
            // An equality has Bool sort, but invalid literals must still be rejected.
            spec.invariant = Expr::Eq(Box::new(bad.clone()), Box::new(bad));
            assert!(validate(&spec).is_err(), "invalid enum literal {domain:?}");
        }
    }

    #[test]
    fn reject_duplicate_or_undeclared_assignment_targets() {
        let mut spec = fixture();
        let duplicate = spec.transitions[0].updates[0].clone();
        spec.transitions[0].updates.push(duplicate);
        assert!(validate(&spec).is_err(), "two simultaneous writes");
        let mut spec = fixture();
        spec.transitions[0].updates[0].target = VarId(9);
        assert!(validate(&spec).is_err(), "undeclared write");
    }

    #[test]
    fn recursive_sort_checks_do_not_short_circuit_on_boolean_constants() {
        let non_bool = Expr::Literal(Value::Enum {
            domain: EnumId(0),
            variant: 0,
        });
        let bad_expressions = [
            non_bool.clone(),
            Expr::Not(Box::new(non_bool.clone())),
            Expr::And(vec![Expr::Literal(Value::Bool(false)), non_bool.clone()]),
            Expr::Or(vec![bool_expr(), non_bool.clone()]),
            Expr::Implies(Box::new(bool_expr()), Box::new(non_bool.clone())),
            Expr::Eq(Box::new(bool_expr()), Box::new(non_bool)),
        ];
        for bad in bad_expressions {
            let mut spec = fixture();
            spec.invariant = bad;
            assert!(
                validate(&spec).is_err(),
                "ill-sorted expression {:?}",
                spec.invariant
            );
        }
    }

    #[test]
    fn distinct_enum_domains_are_not_interchangeable() {
        let mut spec = fixture();
        spec.enums.push(spec.enums[0].clone());
        spec.invariant = Expr::Eq(
            Box::new(Expr::Literal(Value::Enum {
                domain: EnumId(0),
                variant: 0,
            })),
            Box::new(Expr::Literal(Value::Enum {
                domain: EnumId(1),
                variant: 0,
            })),
        );
        assert!(validate(&spec).is_err());
    }

    #[test]
    fn empty_boolean_connectives_and_zero_state_variables_are_valid() {
        let mut spec = fixture();
        spec.variables.clear();
        spec.transitions.clear();
        spec.init = Expr::And(vec![]);
        spec.invariant = Expr::Or(vec![]);
        // Well-formedness is not satisfiability or validity.
        assert!(validate(&spec).is_ok());
    }
}

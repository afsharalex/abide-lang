//! Short, checked borrows of the maintained native term manager.
//!
//! Arguments are evaluated before a manager borrow starts. No native term or
//! sort is fabricated when a constructor fails; errors travel as Result values.
use super::{checked, errors, BackendError, BackendResult, SolverFamily};
use cvc5::{DatatypeConstructorDecl, DatatypeDecl, Kind, Solver, Sort, Term, TermManager};
use std::{cell::RefCell, rc::Rc};

pub(crate) fn error(operation: &'static str, message: impl ToString) -> BackendError {
    let error = BackendError {
        backend: SolverFamily::Cvc5,
        operation,
        message: message.to_string(),
    };
    errors::record(&error);
    error
}

pub(crate) fn native<T>(operation: &'static str, result: cvc5::Result<T>) -> BackendResult<T> {
    result.map_err(|reason| error(operation, reason))
}

pub(crate) fn value<T>(result: &BackendResult<T>) -> BackendResult<&T> {
    result.as_ref().map_err(|reason| {
        errors::record(reason);
        reason.clone()
    })
}

#[derive(Clone)]
pub(crate) struct Manager(Rc<RefCell<TermManager>>);

macro_rules! fallible {
    ($name:ident ($($arg:ident: $ty:ty),*) -> $out:ty) => {
        pub(crate) fn $name(&self, $($arg: $ty),*) -> BackendResult<$out> {
            self.call(stringify!($name), |tm| tm.$name($($arg),*))
        }
    };
}
macro_rules! infallible {
    ($name:ident ($($arg:ident: $ty:ty),*) -> $out:ty) => {
        pub(crate) fn $name(&self, $($arg: $ty),*) -> BackendResult<$out> {
            self.call(stringify!($name), |tm| Ok(tm.$name($($arg),*)))
        }
    };
}

impl Manager {
    pub(crate) fn new() -> Self {
        Self(Rc::new(RefCell::new(TermManager::new())))
    }

    fn call<T>(
        &self,
        operation: &'static str,
        f: impl FnOnce(&mut TermManager) -> cvc5::Result<T>,
    ) -> BackendResult<T> {
        checked(SolverFamily::Cvc5, operation, || {
            let mut manager = self
                .0
                .try_borrow_mut()
                .map_err(|reason| error(operation, reason))?;
            native(operation, f(&mut manager))
        })
    }

    pub(crate) fn solver(&self) -> BackendResult<Solver> {
        self.call("solver_new", |manager| Ok(Solver::new(manager)))
    }

    infallible!(boolean_sort() -> Sort);
    infallible!(integer_sort() -> Sort);
    infallible!(real_sort() -> Sort);
    infallible!(mk_boolean(value: bool) -> Term);
    infallible!(mk_integer(value: i64) -> Term);
    #[cfg(test)]
    infallible!(mk_true() -> Term);
    fallible!(mk_term(kind: Kind, children: &[Term]) -> Term);
    fallible!(mk_array_sort(index: Sort, element: Sort) -> Sort);
    fallible!(mk_fun_sort(domain: &[Sort], codomain: Sort) -> Sort);
    fallible!(mk_sequence_sort(element: Sort) -> Sort);
    fallible!(mk_empty_sequence(element: Sort) -> Term);
    fallible!(mk_const_array(sort: Sort, value: Term) -> Term);
    fallible!(mk_anonymous_const(sort: Sort) -> Term);
    fallible!(mk_anonymous_var(sort: Sort) -> Term);
    fallible!(mk_real_from_rational(numerator: i64, denominator: i64) -> Term);
    fallible!(mk_dt_sort(declaration: &DatatypeDecl) -> Sort);
    fallible!(mk_dt_sorts(declarations: &[DatatypeDecl]) -> Vec<Sort>);

    // Upstream CString conversion is infallible only for strings without NUL.
    pub(crate) fn name(operation: &'static str, name: &str) -> BackendResult<()> {
        if name.contains('\0') {
            Err(error(operation, "native strings cannot contain NUL"))
        } else {
            Ok(())
        }
    }
    pub(crate) fn mk_const(&self, sort: Sort, name: &str) -> BackendResult<Term> {
        Self::name("mk_const", name)?;
        self.call("mk_const", |tm| tm.mk_const(sort, name))
    }
    pub(crate) fn mk_var(&self, sort: Sort, name: &str) -> BackendResult<Term> {
        Self::name("mk_var", name)?;
        self.call("mk_var", |tm| tm.mk_var(sort, name))
    }
    #[cfg(test)]
    pub(crate) fn mk_uninterpreted_sort(&self, name: &str) -> BackendResult<Sort> {
        Self::name("mk_uninterpreted_sort", name)?;
        self.call("mk_uninterpreted_sort", |tm| {
            Ok(tm.mk_uninterpreted_sort(name))
        })
    }
    pub(crate) fn mk_unresolved_dt_sort(&self, name: &str) -> BackendResult<Sort> {
        Self::name("mk_unresolved_dt_sort", name)?;
        self.call("mk_unresolved_dt_sort", |tm| {
            Ok(tm.mk_unresolved_dt_sort(name, 0))
        })
    }
    pub(crate) fn mk_dt_decl(&self, name: &str, codata: bool) -> BackendResult<DatatypeDecl> {
        Self::name("mk_dt_decl", name)?;
        self.call("mk_dt_decl", |tm| Ok(tm.mk_dt_decl(name, codata)))
    }
    pub(crate) fn mk_dt_cons_decl(&self, name: &str) -> BackendResult<DatatypeConstructorDecl> {
        Self::name("mk_dt_cons_decl", name)?;
        self.call("mk_dt_cons_decl", |tm| Ok(tm.mk_dt_cons_decl(name)))
    }
    pub(crate) fn mk_integer_from_str(&self, text: &str) -> BackendResult<Term> {
        Self::name("mk_integer_from_str", text)?;
        self.call("mk_integer_from_str", |tm| tm.mk_integer_from_str(text))
    }
    pub(crate) fn mk_real_from_str(&self, text: &str) -> BackendResult<Term> {
        Self::name("mk_real_from_str", text)?;
        self.call("mk_real_from_str", |tm| tm.mk_real_from_str(text))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cloned_manager_preserves_identity_and_nested_argument_construction() {
        let manager = Manager::new();
        let clone = manager.clone();
        let x = manager
            .mk_const(manager.integer_sort().unwrap(), "x")
            .unwrap();
        drop(manager);
        let equality = clone
            .mk_term(Kind::Equal, &[x.clone(), clone.mk_integer(7).unwrap()])
            .unwrap();
        let mut solver = clone.solver().unwrap();
        assert!(
            solver.version().starts_with("1.4.2"),
            "{}",
            solver.version()
        );
        solver.set_option("produce-models", "true").unwrap();
        solver.assert_formula(equality).unwrap();
        assert!(solver.check_sat().unwrap().is_sat());
        assert_eq!(solver.get_value(x).unwrap().int64_value().unwrap(), 7);
    }

    #[test]
    fn term_and_solver_handles_survive_manager_handle_drop() {
        let (mut solver, term) = {
            let manager = Manager::new();
            (
                manager.solver().unwrap(),
                manager.mk_boolean(false).unwrap(),
            )
        };
        solver.assert_formula(term.clone()).unwrap();
        assert!(solver.check_sat().unwrap().is_unsat());
        drop(solver);
        assert!(!term.boolean_value().unwrap());
    }

    #[test]
    fn conflicting_manager_borrow_and_nul_name_are_structured_errors() {
        let manager = Manager::new();
        let borrow = manager.0.borrow_mut();
        assert!(manager.integer_sort().is_err());
        drop(borrow);
        assert!(manager
            .mk_const(manager.integer_sort().unwrap(), "bad\0name")
            .is_err());
        assert!(manager.mk_integer(1).is_ok());
    }
}

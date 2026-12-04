//! History of successful calls mentioned by a receiver-bound `saw` expression.
//! A set of argument tuples is sufficient: order and multiplicity do not affect
//! whether a matching completion exists. This is part of the search key.
use super::*;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct ObservedCommand {
    owner: String,
    tuples: BTreeSet<Vec<ExplicitValue>>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(in crate::verify::explicit) struct CompletionHistory(
    BTreeMap<(String, String), ObservedCommand>,
);

impl CompletionHistory {
    pub(super) fn register<'a>(
        &mut self,
        model: &ExplicitModel<'_>,
        expressions: impl IntoIterator<Item = &'a IRExpr>,
    ) -> Result<(), String> {
        fn collect(expr: &IRExpr, out: &mut BTreeSet<(String, String, String)>) {
            if let IRExpr::Saw {
                instance: Some(alias),
                system_name,
                event_name,
                ..
            } = expr
            {
                out.insert((alias.clone(), system_name.clone(), event_name.clone()));
            }
            expr.for_each_child(&mut |child| collect(child, out));
        }
        let mut requests = BTreeSet::new();
        for expr in expressions {
            collect(expr, &mut requests);
        }
        for (alias, nominal, command) in requests {
            let replica = instances::replica_owner(&nominal, &alias);
            let operation = model
                .step_by_key(&replica, &command)
                .or_else(|| model.step_by_key(&nominal, &command))
                .ok_or_else(|| format!("unresolved observed operation {alias}.{command}"))?;
            let owner = operation.system.clone();
            self.0.insert(
                (alias, command),
                ObservedCommand {
                    owner,
                    tuples: BTreeSet::new(),
                },
            );
        }
        Ok(())
    }

    pub(super) fn record(&mut self, trace: &ProcessTrace) -> Result<(), DecisionError> {
        if self.0.is_empty() {
            return Ok(());
        }
        let event = trace.events.last().ok_or("missing process boundary")?;
        if !matches!(
            event.kind,
            ProcessEventKind::Completion | ProcessEventKind::Atomic
        ) {
            return Ok(());
        }
        let call = event
            .invocation
            .and_then(|id| trace.invocations.get(id))
            .ok_or("completed operation has no invocation")?;
        self.record_call(&call.system, &call.command, || {
            call.args
                .iter()
                .map(|arg| {
                    witness_to_explicit_value(arg)
                        .ok_or_else(|| "observed argument has no concrete value".to_owned())
                })
                .collect()
        })
        .map_err(DecisionError::from)
    }

    pub(in crate::verify::explicit) fn record_call(
        &mut self,
        owner: &str,
        name: &str,
        args: impl Fn() -> Result<Vec<ExplicitValue>, String>,
    ) -> Result<(), String> {
        for ((_, command), observed) in &mut self.0 {
            if observed.owner == owner && command == name {
                observed.tuples.insert(args()?);
            }
        }
        Ok(())
    }

    pub(in crate::verify::explicit) fn matches(
        &self,
        ctx: ExplicitEvalCtx<'_, '_>,
        alias: &str,
        command: &str,
        args: &[Option<Box<IRExpr>>],
    ) -> Result<ExplicitValue, String> {
        let observed = self
            .0
            .get(&(alias.to_owned(), command.to_owned()))
            .ok_or_else(|| format!("no completion history for {alias}.{command}"))?;
        let values = args
            .iter()
            .map(|arg| {
                arg.as_deref()
                    .map(|expr| eval_expr_with_store_ranges(ctx, expr))
                    .transpose()
            })
            .collect::<Result<Vec<_>, _>>()?;
        for tuple in &observed.tuples {
            if tuple.len() != values.len() {
                return Err(format!("wrong observation arity for {alias}.{command}"));
            }
            let mut matched = true;
            for (pattern, actual) in values.iter().zip(tuple) {
                if let Some(value) = pattern {
                    if !expect_bool(eval_eq(value.clone(), actual.clone())?)? {
                        matched = false;
                        break;
                    }
                }
            }
            if matched {
                return Ok(ExplicitValue::Bool(true));
            }
        }
        Ok(ExplicitValue::Bool(false))
    }
}

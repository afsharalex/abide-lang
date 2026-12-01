//! Contract checking and proof reuse across functions and operations.
//!
//! A checked summary may be reused only under the domain, assumptions and
//! termination evidence that its own proof established. Mutated callees,
//! admitted prerequisites and invalid caller inputs must never authorize a
//! downstream proof.
use serde_json::Value;
use std::process::Command;

fn verify(source: &str, solver: &str) -> Value {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("contracts.ab");
    std::fs::write(&path, source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("verify")
        .arg(path)
        .args([
            "--bounded-only",
            "--solver",
            solver,
            "--timeout",
            "15",
            "--report",
            "json",
        ])
        .arg(dir.path())
        .output()
        .unwrap();
    let text = std::fs::read_to_string(dir.path().join("contracts.report.json"))
        .unwrap_or_else(|error| panic!("{error}: {output:?}"));
    let report: Value = serde_json::from_str(&text).unwrap();
    assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
    report
}

fn result<'a>(report: &'a Value, name: &str) -> &'a Value {
    report["results"]
        .as_array()
        .unwrap()
        .iter()
        .find(|result| result["name"] == name || result["name"] == format!("fn_{name}"))
        .unwrap_or_else(|| panic!("missing {name}: {report}"))
}

fn assert_kind(report: &Value, name: &str, expected: &str) {
    assert_eq!(result(report, name)["kind"], expected, "{report}");
}

fn assert_not_proved(report: &Value, name: &str) {
    let kind = &result(report, name)["kind"];
    assert_ne!(kind, "fn_contract_proved", "{report}");
    assert_ne!(kind, "proved", "{report}");
}

/// The original general priority/FIFO/eligibility scan, shared with the
/// atomic-transition regressions.
fn selector() -> &'static str {
    let source = include_str!("fixtures/atomic_selection.ab");
    &source[..source.find("entity Decision").unwrap()]
}

const TIED_CLIENT: &str = r"
fn tied_choice(): int
  ensures result == 1
{
  select(Seq(
    JobValue { id: 3, priority: 99, affinity: Set(0), deps: Set(8) },
    JobValue { id: 1, priority: 5, affinity: Set(0), deps: Set() },
    JobValue { id: 2, priority: 5, affinity: Set(0, 1), deps: Set() },
    JobValue { id: 4, priority: 100, affinity: Set(1), deps: Set() }
  ), 0, Set())
}
";

fn client_source() -> String {
    format!("{}{TIED_CLIENT}", selector())
}

#[test]
fn checked_selector_contract_composes_at_ordinary_call_sites() {
    let report = verify(&client_source(), "z3");
    assert_kind(&report, "select", "fn_contract_proved");
    assert_kind(&report, "tied_choice", "fn_contract_proved");
}

#[test]
fn selector_summary_cannot_prove_a_wrong_caller_claim() {
    let wrong = client_source().replace("ensures result == 1", "ensures result == 2");
    let report = verify(&wrong, "z3");
    assert_kind(&report, "select", "fn_contract_proved");
    // Every result admitted by the checked contract is 1, so the violation is
    // genuine rather than an artifact of the abstraction.
    assert_kind(&report, "tied_choice", "fn_contract_failed");
}

#[test]
fn mutated_selector_bodies_cannot_authorize_their_clients() {
    let source = client_source();
    let tie = source.replace(
        "q[i].priority > q[best].priority)",
        "q[i].priority >= q[best].priority)",
    );
    assert_ne!(tie, source);
    let affinity = source.replace(
        "if eligible(q[i], core, completed) and",
        "if q[i].deps <= completed and",
    );
    assert_ne!(affinity, source);
    for mutant in [tie, affinity] {
        let report = verify(&mutant, "z3");
        assert_not_proved(&report, "select");
        assert_not_proved(&report, "tied_choice");
    }
}

#[test]
fn unproved_termination_and_admissions_cannot_authorize_their_clients() {
    let source = client_source();
    let nonterminating = source.replace("    decreases #q - i\n", "");
    assert_ne!(nonterminating, source);
    let admitted = source.replace("  best\n}", "  assume best >= -1;\n  best\n}");
    assert_ne!(admitted, source);
    // Without a measure the callee's loop is checked for partial correctness
    // only; that verdict is pre-existing and is not a reusable total summary.
    let report = verify(&nonterminating, "z3");
    assert_not_proved(&report, "tied_choice");
    let report = verify(&admitted, "z3");
    assert_kind(&report, "select", "fn_contract_admitted");
    assert_not_proved(&report, "tied_choice");
}

#[test]
fn reused_contracts_still_check_caller_preconditions() {
    let source = r"
        fn first_positive(q: Seq<int>, start: int): int
          requires start >= 0
          ensures result >= -1 and result < #q
          ensures result >= 0 implies q[result] > 0
        {
          var found = -1;
          var i = start;
          while i < #q and found == -1
            invariant i >= start
            invariant found >= -1 and found < #q
            invariant found >= 0 implies q[found] > 0
            decreases #q - i + (if found == -1 { 1 } else { 0 })
          {
            if q[i] > 0 {
              found = i;
            } else {
              i = i + 1;
            }
          }
          found
        }
        fn valid_client(q: Seq<int>): int
          ensures result >= 0 implies q[result] > 0
        { first_positive(q, 0) }
        fn invalid_client(q: Seq<int>): int
          ensures result >= 0 implies q[result] > 0
        { first_positive(q, -1) }
    ";
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver);
        assert_kind(&report, "first_positive", "fn_contract_proved");
        assert_kind(&report, "valid_client", "fn_contract_proved");
        assert_not_proved(&report, "invalid_client");
        let invalid = result(&report, "invalid_client");
        assert!(
            invalid["hint"].as_str().unwrap().contains("precondition"),
            "{report}"
        );
    }
}

#[test]
fn nullary_checked_loops_compose_without_breaking_later_proofs() {
    let source = r"
        fn ten(): int
          ensures result == 10
        {
          var n = 0;
          while n < 10
            invariant n >= 0 and n <= 10
            decreases 10 - n
          {
            n = n + 1;
          }
          n
        }
        fn twenty(): int
          ensures result == 20
        { ten() + ten() }
        fn later(x: int): int
          ensures result == x + 1
        { x + 1 }
    ";
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver);
        assert_kind(&report, "ten", "fn_contract_proved");
        assert_kind(&report, "twenty", "fn_contract_proved");
        assert_kind(&report, "later", "fn_contract_proved");
    }
}

// ---------------------------------------------------------------------------
// Operation postconditions are checked, never assumed (abide-69cg.6.3/.6.1)
// ---------------------------------------------------------------------------

fn run_verify(source: &str, extra: &[&str]) -> (Value, String) {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("contracts.ab");
    std::fs::write(&path, source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("verify")
        .arg(path)
        .args(extra)
        .args(["--timeout", "15", "--report", "json"])
        .arg(dir.path())
        .output()
        .unwrap();
    let text = std::fs::read_to_string(dir.path().join("contracts.report.json"))
        .unwrap_or_else(|error| panic!("{error}: {output:?}"));
    let report: Value = serde_json::from_str(&text).unwrap();
    assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
    (report, format!("{output:?}"))
}

const STAGE: &str = r"
entity Stage {
  n: int = 0;
  action advance()
    when n < 5
    ensures n < 4
  = {
    n' = n + 1;
  }
}
system Line(stages: Store<Stage>) {
  command step() = { choose s: Stage where true { s.advance(); } }
}
verify below_four [depth: 6] {
  assume { store stages: Stage[1]; let l = Line { stages: stages }; }
  assert always all s: Stage in stages | s.n < 4;
}
";

#[test]
fn false_postconditions_cannot_filter_reachable_transitions() {
    // Without the clause the same model has a depth-four counterexample.
    let control = STAGE.replace("    ensures n < 4\n", "");
    for solver in ["z3", "cvc5"] {
        let (report, _) = run_verify(&control, &["--solver", solver]);
        assert_kind(&report, "below_four", "counterexample");
        for extra in [&[][..], &["--unbounded-only"][..]] {
            let mut args = vec!["--solver", solver];
            args.extend_from_slice(extra);
            let (report, _) = run_verify(STAGE, &args);
            let below = result(&report, "below_four");
            assert_ne!(below["kind"], "proved", "{report}");
            assert_ne!(below["kind"], "checked", "{report}");
            if below["kind"] == "unprovable" {
                let hint = below["hint"].as_str().unwrap();
                assert!(hint.contains("postcondition"), "{report}");
            }
        }
    }
}

#[test]
fn true_unprimed_postconditions_still_prove_by_exhaustive_search() {
    let source = STAGE
        .replace("    ensures n < 4\n", "    ensures n <= 5\n")
        .replace("s.n < 4;", "s.n <= 5;");
    for solver in ["z3", "cvc5"] {
        let (report, _) = run_verify(&source, &["--solver", solver]);
        assert_kind(&report, "below_four", "proved");
    }
}

#[test]
fn unchecked_postcondition_forms_are_reported_not_silently_ignored() {
    let source = r"
entity Account {
  balance: int = 10;
  action withdraw(amount: int)
    when balance >= amount and amount > 0
    ensures balance' == balance + amount
  = {
    balance' = balance - amount;
  }
}
system Bank(accounts: Store<Account>) {
  command withdraw(amount: int) = {
    choose a: Account where a.balance >= 0 { a.withdraw(amount); }
  }
}
verify safe [depth: 2] {
  assume { store accounts: Account[1]; let b = Bank { accounts: accounts }; }
  assert always all a: Account in accounts | a.balance <= 10;
}
";
    for solver in ["z3", "cvc5"] {
        let (report, _) = run_verify(source, &["--bounded-only", "--solver", solver]);
        let safe = result(&report, "safe");
        assert_eq!(safe["kind"], "unprovable", "{report}");
        assert!(
            safe["hint"].as_str().unwrap().contains("postcondition"),
            "{report}"
        );
    }
}

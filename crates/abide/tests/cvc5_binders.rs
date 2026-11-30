use serde_json::Value;
use std::process::Command;

#[test]
fn cli_symbolic_collection_arrays_preserve_membership() {
    let source = r"
fn union_member(s: Set<int>, t: Set<int>, x: int): bool
 ensures result == ((x in s) or (x in t))
{ x in Set::union(s, t) }
fn union_wrong(s: Set<int>, t: Set<int>, x: int): bool
 ensures result == ((x in s) and (x in t))
{ x in Set::union(s, t) }
fn domain_member(m: Map<int, int>, x: int): bool
 ensures result == Map::has(m, x)
{ x in Map::domain(m) }
fn domain_wrong(m: Map<int, int>, x: int): bool
 ensures result == (not Map::has(m, x))
{ x in Map::domain(m) }
fn merge_right(m: Map<int, int>, n: Map<int, int>, x: int): int
 requires Map::has(n, x)
 ensures result == n[x]
{ Map::merge(m, n)[x] }
fn merge_wrong(m: Map<int, int>, n: Map<int, int>, x: int): int
 requires Map::has(m, x) and Map::has(n, x) and m[x] != n[x]
 ensures result == m[x]
{ Map::merge(m, n)[x] }
fn range_present(m: Map<int, int>, x: int): bool
 requires Map::has(m, x)
 ensures result
{ m[x] in Map::range(m) }
fn range_wrong(m: Map<int, int>, x: int): bool
 requires Map::has(m, x)
 ensures not result
{ m[x] in Map::range(m) }
";
    for solver in ["z3", "cvc5"] {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("collections.ab");
        std::fs::write(&path, source).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_abide"))
            .arg("verify")
            .arg(&path)
            .args(["--solver", solver, "--timeout", "5", "--report", "json"])
            .arg(dir.path())
            .output()
            .unwrap();
        let report: Value = serde_json::from_str(
            &std::fs::read_to_string(dir.path().join("collections.report.json"))
                .unwrap_or_else(|e| panic!("{solver}: {e}: {output:?}")),
        )
        .unwrap();
        assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
        for (name, kind) in [
            ("union_member", "fn_contract_proved"),
            ("union_wrong", "fn_contract_failed"),
            ("domain_member", "fn_contract_proved"),
            ("domain_wrong", "fn_contract_failed"),
            ("merge_right", "fn_contract_proved"),
            ("merge_wrong", "fn_contract_failed"),
            ("range_present", "fn_contract_proved"),
            ("range_wrong", "fn_contract_failed"),
        ] {
            assert!(
                report["results"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|r| r["name"] == name && r["kind"] == kind),
                "{solver}: {report}"
            );
        }
        assert!(!output.status.success());
    }
}

#[test]
fn cli_symbolic_subset_quantifies_elements_on_both_solvers() {
    let source = r"
module QuantifiedSets;
fn subset_reflexive(s: Set<int>): bool
  ensures result
{ Set::subset(s, s) }
fn subset_arbitrary(s: Set<int>, t: Set<int>): bool
  ensures result
{ Set::subset(s, t) }
";
    for solver in ["z3", "cvc5"] {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("binders.ab");
        std::fs::write(&path, source).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_abide"))
            .arg("verify")
            .arg(&path)
            .args(["--solver", solver, "--timeout", "5", "--report", "json"])
            .arg(dir.path())
            .output()
            .unwrap();
        let report_path = dir.path().join("binders.report.json");
        assert!(
            report_path.exists(),
            "{solver} must return a report: {output:?}"
        );
        let report: Value =
            serde_json::from_str(&std::fs::read_to_string(report_path).unwrap()).unwrap();
        assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
        let results = report["results"].as_array().unwrap();
        for (name, kind) in [
            ("subset_reflexive", "fn_contract_proved"),
            ("subset_arbitrary", "fn_contract_failed"),
        ] {
            assert!(
                results
                    .iter()
                    .any(|r| r["name"] == name && r["kind"] == kind),
                "{solver}: {report}"
            );
        }
        assert!(!output.status.success());
    }
}

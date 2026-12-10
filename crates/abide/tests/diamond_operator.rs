//! `<>` on sequences is concatenation and on maps is right-biased merge, in
//! lemmas and in function bodies, with the same verdicts as the named
//! operations. On sets it stays union.

use serde_json::Value;
use std::process::Command;

const SOURCE: &str = "module Diamond;

lemma concat_seq { (Seq(1, 2) <> Seq(3)) == Seq(1, 2, 3); }
lemma concat_seq_matches_named { (Seq(1, 2) <> Seq(3)) == Seq::concat(Seq(1, 2), Seq(3)); }
lemma concat_seq_is_ordered { (Seq(1, 2) <> Seq(3)) == Seq(3, 1, 2); }
lemma merge_map { (Map(1, 4) <> Map(1, 7)) == Map(1, 7); }
lemma merge_map_matches_named { (Map(1, 4) <> Map(2, 7)) == Map::merge(Map(1, 4), Map(2, 7)); }
lemma merge_map_is_right_biased { (Map(1, 4) <> Map(1, 7)) == Map(1, 4); }
lemma merge_bool_map { (Map(1, true) <> Map(1, false)) == Map(1, false); }
lemma merge_bool_map_keeps_right { (Map(1, true) <> Map(1, false)) == Map(1, true); }
lemma union_set { (Set(1) <> Set(2)) == Set(1, 2); }
lemma union_set_is_not_left { (Set(1) <> Set(2)) == Set(1); }

fn cat(a: Seq<int>, b: Seq<int>): Seq<int>
  ensures result == Seq::concat(a, b)
  ensures #result == #a + #b
{ a <> b }
fn cat_swapped(a: Seq<int>, b: Seq<int>): Seq<int> ensures result == Seq::concat(b, a) { a <> b }
fn mrg(a: Map<int, int>, b: Map<int, int>): Map<int, int> ensures result == Map::merge(a, b) { a <> b }
fn mrg_left(a: Map<int, int>, b: Map<int, int>): Map<int, int> ensures result == Map::merge(b, a) { a <> b }
";

fn verify(solver: &str) -> Value {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("diamond.ab");
    std::fs::write(&path, SOURCE).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("verify")
        .arg(&path)
        .args(["--solver", solver, "--timeout", "20", "--report", "json"])
        .arg(dir.path())
        .output()
        .unwrap();
    let report: Value = serde_json::from_str(
        &std::fs::read_to_string(dir.path().join("diamond.report.json"))
            .unwrap_or_else(|e| panic!("{e}: {output:?}")),
    )
    .unwrap();
    assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
    report
}

fn kind(report: &Value, name: &str) -> String {
    report["results"]
        .as_array()
        .unwrap()
        .iter()
        .find(|r| r["name"] == name)
        .unwrap_or_else(|| panic!("no result for {name}: {report}"))["kind"]
        .as_str()
        .unwrap()
        .to_owned()
}

#[test]
fn diamond_concatenates_sequences_and_merges_maps_in_lemmas() {
    for solver in ["z3", "cvc5"] {
        let report = verify(solver);
        for proved in [
            "concat_seq",
            "concat_seq_matches_named",
            "merge_map",
            "merge_map_matches_named",
            "merge_bool_map",
            "union_set",
        ] {
            assert_eq!(
                kind(&report, proved),
                "proved",
                "{solver} {proved}: {report}"
            );
        }
        for refuted in [
            "concat_seq_is_ordered",
            "merge_map_is_right_biased",
            "merge_bool_map_keeps_right",
            "union_set_is_not_left",
        ] {
            assert_eq!(
                kind(&report, refuted),
                "counterexample",
                "{solver} {refuted}: {report}"
            );
        }
    }
}

#[test]
fn diamond_concatenates_sequences_and_merges_maps_in_function_bodies() {
    for solver in ["z3", "cvc5"] {
        let report = verify(solver);
        for proved in ["cat", "mrg"] {
            assert_eq!(
                kind(&report, proved),
                "fn_contract_proved",
                "{solver} {proved}: {report}"
            );
        }
        for failed in ["cat_swapped", "mrg_left"] {
            assert_eq!(
                kind(&report, failed),
                "fn_contract_failed",
                "{solver} {failed}: {report}"
            );
        }
    }
}

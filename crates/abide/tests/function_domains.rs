use serde_json::Value;
use std::process::Command;

fn verify(source: &str, solver: &str) -> Value {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("domains.ab");
    std::fs::write(&path, source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("verify")
        .arg(&path)
        .args(["--solver", solver, "--timeout", "10", "--report", "json"])
        .arg(dir.path())
        .output()
        .unwrap();
    let report: Value = serde_json::from_slice(
        &std::fs::read(dir.path().join("domains.report.json"))
            .unwrap_or_else(|e| panic!("{e}: {output:?}")),
    )
    .unwrap();
    assert_eq!(report["diagnostics"], serde_json::json!([]), "{report}");
    report
}

#[test]
fn cli_function_parameters_preserve_enum_domains_and_real_counterexamples() {
    let source = r"
enum Earlier = X | Y;
enum Page = A | B | C;
enum Choice = None | Selected { page: Page };
struct Write { page: Page, value: int }
fn direct(p: Page): bool ensures result { p == @A or p == @B or p == @C }
fn nested(e: Write): bool ensures result { e.page == @A or e.page == @B or e.page == @C }
fn sequence(xs: Seq<Page>): bool requires #xs > 0 ensures result
{ xs[0] == @A or xs[0] == @B or xs[0] == @C }
fn nested_sequence(xs: Seq<Write>): bool requires #xs > 0 ensures result
{ xs[0].page == @A or xs[0].page == @B or xs[0].page == @C }
fn payload(x: Choice): bool ensures result
{ match x { None => true Selected { page: p } => p == @A or p == @B or p == @C } }
fn nested_sequences(xs: Seq<Seq<Page>>): bool requires #xs > 0 and #xs[0] > 0 ensures result
{ xs[0][0] == @A or xs[0][0] == @B or xs[0][0] == @C }
fn empty_is_possible(xs: Seq<Page>): bool requires #xs == 0 ensures result { false }
fn bad_sequence(xs: Seq<Page>): bool requires #xs == 1 and xs[0] == @C ensures result { xs[0] == @A }
fn map_domain(m: Map<int, Page>): bool requires 0 in Map::domain(m) ensures result
{ m[0] == @A or m[0] == @B or m[0] == @C }
fn bad_map(m: Map<int, Page>): bool requires 0 in Map::domain(m) and m[0] == @C ensures result
{ m[0] == @A }
fn empty_map(m: Map<int, Page>): bool requires not (0 in Map::domain(m)) ensures result { false }
fn set_domain(xs: Set<Page>): bool ensures result { Set::subset(xs, Set(@A, @B, @C)) }
fn bad_set(xs: Set<Page>): bool requires @C in xs ensures result { Set::subset(xs, Set(@A, @B)) }
fn last_member(p: Page): bool requires p == @C ensures result { p == @C }
fn bad(p: Page): bool requires p == @C ensures result { p == @A }
";
    for solver in ["z3", "cvc5"] {
        let report = verify(source, solver);
        let results = report["results"].as_array().unwrap();
        assert_eq!(results.len(), 15, "{solver}: {report}");
        for result in results {
            assert_eq!(
                result["kind"],
                if [
                    "bad",
                    "bad_sequence",
                    "empty_is_possible",
                    "bad_map",
                    "empty_map",
                    "bad_set"
                ]
                .contains(&result["name"].as_str().unwrap())
                {
                    "fn_contract_failed"
                } else {
                    "fn_contract_proved"
                },
                "{solver}: {report}"
            );
            if result["name"] == "bad" {
                assert!(result["counterexample"].to_string().contains("Page::C"));
            }
        }
    }
}

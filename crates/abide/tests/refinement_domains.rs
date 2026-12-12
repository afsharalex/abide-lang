//! A refinement type restricts every value of that type, wherever the type
//! appears. A producer (argument, return, local, constructor field) must
//! establish the full declared domain, including domains nested in records,
//! enum payloads and collections; only then may a consumer rely on it.

use serde_json::Value;
use std::process::Command;

const TYPES: &str = r"module Domains;
type Byte = int { $ >= 0 and $ <= 255 };
type U16 = int { $ >= 0 and $ <= 65535 };
type Natural = int { $ >= 0 };
struct Pixel { r: Byte, g: Byte }
struct Row { cells: Seq<Byte>, width: Natural }
enum Packet = Data { len: Byte } | Ack;
";

fn report(body: &str, solver: &str) -> Value {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("domains.ab");
    std::fs::write(&path, format!("{TYPES}{body}")).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_abide"))
        .arg("verify")
        .arg(&path)
        .args(["--solver", solver, "--timeout", "20", "--report", "json"])
        .arg(dir.path())
        .output()
        .unwrap();
    serde_json::from_str(
        &std::fs::read_to_string(dir.path().join("domains.report.json"))
            .unwrap_or_else(|error| panic!("{error}: {output:?}")),
    )
    .unwrap()
}

/// Verify `body` on both solvers and require exactly the listed verdicts.
/// `proved` names must be `fn_contract_proved`; `rejected` names must have a
/// result that is not a proof. Every reported function must be listed.
fn expect(body: &str, proved: &[&str], rejected: &[&str]) {
    for solver in ["z3", "cvc5"] {
        let report = report(body, solver);
        assert_eq!(
            report["diagnostics"],
            serde_json::json!([]),
            "{body}\n{report}"
        );
        let results = report["results"].as_array().unwrap();
        let kind = |name: &str| {
            results
                .iter()
                // A function that is not proved for an encoding or obligation
                // reason is reported under `fn_<name>`.
                .find(|result| result["name"] == name || result["name"] == format!("fn_{name}"))
                .unwrap_or_else(|| panic!("{solver}: no result for `{name}`\n{body}\n{report}"))
                ["kind"]
                .as_str()
                .unwrap()
                .to_owned()
        };
        for name in proved {
            assert_eq!(
                kind(name),
                "fn_contract_proved",
                "{solver}: `{name}`\n{body}\n{report}"
            );
        }
        for name in rejected {
            assert!(
                matches!(kind(name).as_str(), "fn_contract_failed" | "unprovable"),
                "{solver}: `{name}` must not be accepted, got {}\n{body}\n{report}",
                kind(name)
            );
        }
        assert_eq!(
            results.len(),
            proved.len() + rejected.len(),
            "{solver}: unexpected result set\n{body}\n{report}"
        );
    }
}

fn expect_system_results(source: &str, expected: &[(&str, &str)]) {
    for solver in ["z3", "cvc5"] {
        let value = report(source, solver);
        let results = value["results"].as_array().unwrap();
        assert_eq!(results.len(), expected.len(), "{solver}: {value}");
        for (name, kind) in expected {
            assert!(
                results
                    .iter()
                    .any(|r| r["name"] == *name && r["kind"] == *kind),
                "{solver}: {value}"
            );
        }
    }
}

#[test]
fn state_and_operation_domains_preserve_real_boundary_values() {
    let record = r"entity Cell {
        level:Byte; px:Pixel = Pixel { r:0, g:0 };
        action paint(p:Pixel) = { px' = p; }
        action bump() when level < 255 = { level' = level + 1; }
    }
    system Palette(cells:Store<Cell>) {
        command paint(p:Pixel) = { choose c:Cell where true { c.paint(p); } }
        command bump() = { choose c:Cell where true { c.bump(); } }
    }
    verify safe [depth:2] {
        assume { store cells:Cell[1]; let p = Palette{cells:cells}; }
        assert always all c:Cell | c.px.r <= 255 and c.level >= 0;
    }";
    expect_system_results(record, &[("safe", "checked")]);
    expect_system_results(
        &record.replace("level < 255", "level < 256"),
        &[("safe", "counterexample")],
    );
    expect_system_results(
        &record.replace("c.px.r <= 255", "c.px.r < 255"),
        &[("safe", "counterexample")],
    );

    let seq = r"entity Buffer { data:Seq<int> = Seq();
        action accept(xs:Seq<Byte>) = { data' = xs; } }
    system Input(buf:Store<Buffer>) {
        command accept(xs:Seq<Byte>) = { choose b:Buffer where true { b.accept(xs); } }
    }
    verify safe [depth:2] {
        assume { store buf:Buffer[1]; let input=Input{buf:buf}; }
        assert always all b:Buffer | #b.data > 0 implies b.data[0] <= 255;
    }";
    expect_system_results(seq, &[("safe", "checked")]);
    expect_system_results(
        &seq.replace("Seq<Byte>", "Seq<int>"),
        &[("safe", "counterexample")],
    );
}

#[test]
fn symbolic_command_arguments_have_only_source_values() {
    let source = r"enum Color = Red | Blue;
        struct Sample { tone:Color }
        entity Swatch { changed:bool = false; }
        system Paint(ws:Store<Swatch>) {
            command set(m:Sample) = { choose s:Swatch where true { s.changed' = m.tone != @Red and m.tone != @Blue; } }
        }
        verify safe [depth:1] { assume {store ws:Swatch[1]; let p=Paint{ws:ws};}
            assert always all s:Swatch | not s.changed; }";
    expect_system_results(source, &[("safe", "checked")]);
    expect_system_results(
        &source.replace("m.tone != @Red and ", ""),
        &[("safe", "counterexample")],
    );
    let enum_map = source.replace("m:Sample", "m:Map<Color,int>").replace(
        "m.tone != @Red and m.tone != @Blue",
        "m != Map() and not (@Red in m) and not (@Blue in m)",
    );
    expect_system_results(&enum_map, &[("safe", "checked")]);
    expect_system_results(
        &enum_map.replace(
            "m != Map() and not (@Red in m) and not (@Blue in m)",
            "@Red in m",
        ),
        &[("safe", "counterexample")],
    );
    let maps = source
        .replace("m:Sample", "m:Map<int,int>")
        .replace("m.tone != @Red and m.tone != @Blue", "(all i:int | i in m)");
    expect_system_results(&maps, &[("safe", "checked")]);
    expect_system_results(
        &maps.replace("(all i:int | i in m)", "256 in m"),
        &[("safe", "counterexample")],
    );
}

#[test]
fn nested_field_writes_must_establish_the_byte_domain() {
    let source = r"entity Cell {
    px:Pixel = Pixel {r:0, g:0};
    action paint(n:int) = { px' = Pixel { r:n, g:0 }; }
}
system Palette(cells:Store<Cell>) {
    command paint(n:int) = { choose c:Cell where true { c.paint(n); } }
}
verify writes_respect_domains [depth: 1] {
    assume { store cells:Cell[1]; let palette = Palette {cells:cells}; }
    assert always true;
}
";
    for solver in ["z3", "cvc5"] {
        for (field, kind) in [("r:n", "counterexample"), ("r:127", "checked")] {
            let result = report(&source.replace("r:n", field), solver);
            assert_eq!(result["results"][0]["kind"], kind, "{solver}: {result}");
        }
    }
}

#[test]
fn sequence_elements_satisfy_their_declared_domain() {
    // Previously refuted with the out-of-domain witness `bs = [-1]`.
    expect(
        r"fn first(bs: Seq<Byte>): int
  requires #bs > 0
  ensures result >= 0 and result <= 255
{ bs[0] }
fn any(bs: Seq<Byte>, i: int): int
  requires i >= 0 and i < #bs
  ensures result >= 0 and result <= 255
{ bs[i] }
fn length(bs: Seq<Byte>): int
  ensures result >= 0
{ #bs }
fn too_tight(bs: Seq<Byte>): int
  requires #bs > 0
  ensures result <= 254
{ bs[0] }
fn empty_gives_nothing(bs: Seq<Byte>): int
  ensures result > 0
{ #bs }
",
        &["first", "any", "length"],
        &["too_tight", "empty_gives_nothing"],
    );
}

#[test]
fn nested_argument_domains_are_caller_obligations() {
    expect(
        r"fn first(bs: Seq<Byte>): int
  requires #bs > 0
  ensures result >= 0 and result <= 255
{ bs[0] }
fn low(): int
  ensures result == 0
{ first(Seq(0)) }
fn high(): int
  ensures result == 255
{ first(Seq(255, 7)) }
fn negative(): int
  ensures true
{ first(Seq(0 - 1)) }
fn above(): int
  ensures true
{ first(Seq(7, 256)) }
fn forwarded(bs: Seq<Byte>): int
  requires #bs > 0
  ensures result <= 255
{ first(bs) }
fn unconstrained(xs: Seq<int>): int
  requires #xs > 0
  ensures true
{ first(xs) }
",
        &["first", "low", "high", "forwarded"],
        &["negative", "above", "unconstrained"],
    );
}

#[test]
fn map_and_set_domains_cover_keys_values_and_members() {
    expect(
        r"fn value(m: Map<int, Byte>, k: int): int
  requires k in m
  ensures result >= 0 and result <= 255
{ m[k] }
fn key(m: Map<Byte, int>, k: int): bool
  ensures result implies k <= 255
{ k in m }
fn member(s: Set<Byte>, x: int): bool
  ensures result implies x >= 0 and x <= 255
{ x in s }
fn stored_ok(): int
  ensures result == 255
{ value(Map(1, 255), 1) }
fn stored_bad(): int
  ensures true
{ value(Map(1, 300), 1) }
fn member_bad(): bool
  ensures true
{ member(Set(1, 256), 1) }
fn value_too_tight(m: Map<int, Byte>, k: int): int
  requires k in m
  ensures result < 255
{ m[k] }
",
        &["value", "key", "member", "stored_ok"],
        &["stored_bad", "member_bad", "value_too_tight"],
    );
}

#[test]
fn record_fields_and_enum_payloads_carry_their_domains() {
    expect(
        r"fn red(p: Pixel): int
  ensures result >= 0 and result <= 255
{ p.r }
fn cell(row: Row, i: int): int
  requires i >= 0 and i < #row.cells
  ensures result <= 255 and row.width >= 0
{ row.cells[i] }
fn length(p: Packet): int
  ensures result >= 0 and result <= 255
{ match p { Data { len: n } => n  _ => 0 } }
fn red_too_tight(p: Pixel): int
  ensures result < 255
{ p.r }
",
        &["red", "cell", "length"],
        &["red_too_tight"],
    );
}

#[test]
fn constructors_must_establish_field_domains() {
    expect(
        r"fn boundary(): Pixel
  ensures result.r == 255 and result.g == 0
{ Pixel { r: 255, g: 0 } }
fn from_byte(n: Byte): Pixel
  ensures result.r == n
{ Pixel { r: n, g: n } }
fn guarded(n: int): Pixel
  ensures result.g == 0
{ if n >= 0 and n <= 255 { Pixel { r: n, g: 0 } } else { Pixel { r: 0, g: 0 } } }
fn literal_over(): Pixel
  ensures result.r == 256
{ Pixel { r: 256, g: 0 } }
fn from_int(n: int): Pixel
  ensures result.r == n
{ Pixel { r: n, g: 0 } }
fn internal_ok(n: Byte): int
  ensures result == n
{ var p = Pixel { r: n, g: 0 }; p.r }
fn internal_over(): int
  ensures result == 300
{ var p = Pixel { r: 300, g: 0 }; p.r }
fn internal_packet_over(n: int): int
  ensures result == 0
{ var p = @Data { len: n }; 0 }
fn expression_ok(n: Byte): int
  ensures result == n
{ Pixel { r: n, g: 0 }.r }
fn expression_over(): int
  ensures result == 300
{ Pixel { r: 300, g: 0 }.r }
fn expression_packet_over(n: int): int
  ensures true
{ match @Data { len: n } { Data { len: k } => k  _ => 0 } }
fn row_ok(): Row
  ensures #result.cells == 2
{ Row { cells: Seq(0, 255), width: 2 } }
fn row_bad_cell(): Row
  ensures #result.cells == 2
{ Row { cells: Seq(0, 256), width: 2 } }
fn row_bad_width(): Row
  ensures true
{ Row { cells: Seq(), width: 0 - 1 } }
fn packet_ok(n: Byte): Packet
  ensures true
{ @Data { len: n } }
fn packet_bad(n: int): Packet
  ensures true
{ @Data { len: n } }
",
        &[
            "boundary",
            "from_byte",
            "guarded",
            "internal_ok",
            "expression_ok",
            "row_ok",
            "packet_ok",
        ],
        &[
            "literal_over",
            "from_int",
            "internal_over",
            "internal_packet_over",
            "expression_over",
            "expression_packet_over",
            "row_bad_cell",
            "row_bad_width",
            "packet_bad",
        ],
    );
}

#[test]
fn a_return_type_domain_is_an_obligation_of_the_definition() {
    // Functions without an explicit `ensures` are checked too.
    expect(
        r"fn doubled(a: Byte): U16 { a * 2 }
fn top(): U16 { 65535 }
fn over(): U16 { 65536 }
fn add(a: U16, b: U16): U16 { a + b }
fn add_with_contract(a: U16, b: U16): U16
  ensures result == a + b
{ a + b }
fn wrapped(a: U16, b: U16): U16
  ensures result == (a + b) % 65536
{ (a + b) % 65536 }
fn bytes(n: Byte): Seq<Byte>
  ensures #result == 2
{ Seq(n, 255) }
fn bytes_over(n: Byte): Seq<Byte>
  ensures #result == 2
{ Seq(n, n + 1) }
",
        &["doubled", "top", "wrapped", "bytes"],
        &["over", "add", "add_with_contract", "bytes_over"],
    );
}

#[test]
fn callers_rely_on_a_return_domain_only_through_a_checked_producer() {
    expect(
        r"fn countdown(n: Natural): Natural
  decreases n
{ if n == 0 { 0 } else { countdown(n - 1) } }
fn uses_countdown(n: Natural): int
  ensures result >= 0
{ countdown(n) }
fn doubled(a: Byte): U16 { a * 2 }
fn uses_doubled(a: Byte): int
  ensures result <= 65535
{ doubled(a) }
fn uses_doubled_too_tight(a: Byte): int
  ensures result < 510
{ doubled(a) }
",
        &["countdown", "uses_countdown", "doubled", "uses_doubled"],
        &["uses_doubled_too_tight"],
    );
    // An unproved producer gives its callers nothing to rely on.
    expect(
        r"fn broken(a: U16): U16 { a + 1 }
fn relies_on_broken(a: U16): int
  ensures result <= 65535
{ broken(a) }
",
        &[],
        &["broken", "relies_on_broken"],
    );
}

#[test]
fn typed_locals_are_checked_at_initialization_and_reassignment() {
    expect(
        r"fn init_ok(a: Byte): int
  ensures result <= 65535
{ var x: U16 = a * 2; x }
fn init_boundary(): int
  ensures result == 65535
{ var x: U16 = 65535; x }
fn init_bad(a: U16): int
  ensures true
{ var x: U16 = a + 65535; x }
fn assign_ok(a: Byte): int
  ensures result <= 65535
{ var x: U16 = a; x = x * 2; x }
fn assign_bad(a: U16): int
  ensures true
{ var x: U16 = a; x = x + 65535; x }
fn branch_bad(a: U16, flag: bool): int
  ensures true
{ var x: U16 = a; if flag { x = 0 - 1; } x }
fn loop_ok(): int
  ensures result == 255
{
  var x: Byte = 0;
  while x < 255
    invariant x >= 0 and x <= 255
    decreases 255 - x
  { x = x + 1; }
  x
}
fn loop_bad(): int
  ensures true
{
  var x: Byte = 0;
  while x < 300
    invariant x >= 0 and x <= 300
    decreases 300 - x
  { x = x + 1; }
  x
}
fn untyped_local(a: U16): int
  ensures result == a + 65535
{ var x = a + 65535; x }
",
        &[
            "init_ok",
            "init_boundary",
            "assign_ok",
            "loop_ok",
            "untyped_local",
        ],
        &["init_bad", "assign_bad", "branch_bad", "loop_bad"],
    );
}

#[test]
fn existing_parameter_and_binder_domains_are_preserved() {
    expect(
        r"fn half(n: Natural): int
  ensures result >= 0
{ n / 2 }
fn call_ok(): int
  ensures result == 2
{ half(4) }
fn call_bad(): int
  ensures true
{ half(0 - 4) }
",
        &["half", "call_ok"],
        &["call_bad"],
    );
    for solver in ["z3", "cvc5"] {
        let report = report(
            "lemma all_bytes { all b: Byte | b >= 0 and b <= 255; }\nlemma no_big_byte { exists b: Byte | b > 255; }\n",
            solver,
        );
        let kinds: Vec<_> = report["results"]
            .as_array()
            .unwrap()
            .iter()
            .map(|r| (r["name"].as_str().unwrap(), r["kind"].as_str().unwrap()))
            .collect();
        assert!(kinds.contains(&("all_bytes", "proved")), "{report}");
        assert!(
            kinds.contains(&("no_big_byte", "counterexample")),
            "{report}"
        );
    }
}

#[test]
fn predicate_binders_do_not_capture_the_refined_value() {
    // `Small`'s predicate has its own binder `x`. Applying it to a value that
    // is also named `x` previously put that value under the binder, turned
    // the precondition false, and proved `result > 100`.
    let types = "type Small = int { (all x: int | x == x) and (all x: int | x >= 0 implies $ < 10 + x) };\n";
    expect(
        &format!(
            "{types}fn same_name(x: Small): int
  ensures result < 10
{{ x }}
fn same_name_wrong(x: Small): int
  ensures result > 100
{{ x }}
fn other_name(n: Small): int
  ensures result < 10
{{ n }}
fn other_name_wrong(n: Small): int
  ensures result > 100
{{ n }}
fn local_same_name(n: Small): int
  ensures result < 10
{{ var x: Small = n; x }}
fn local_same_name_wrong(n: int): int
  ensures true
{{ var x: Small = n; x }}
fn elements(x: Seq<Small>): int
  requires #x > 0
  ensures result < 10
{{ x[0] }}
fn elements_wrong(x: Seq<Small>): int
  requires #x > 0
  ensures result > 100
{{ x[0] }}
fn call_ok(): int
  ensures result == 9
{{ same_name(9) }}
fn call_bad(): int
  ensures true
{{ same_name(10) }}
"
        ),
        &[
            "same_name",
            "other_name",
            "local_same_name",
            "elements",
            "call_ok",
        ],
        &[
            "same_name_wrong",
            "other_name_wrong",
            "local_same_name_wrong",
            "elements_wrong",
            "call_bad",
        ],
    );
}

#[test]
fn function_refutations_require_finite_map_inputs() {
    let source = r"fn all_keys(m: Map<int,int>): bool
  requires all k: int | k in m
  ensures result
{ false }
fn raw_array(m: Map<int,int>): bool
  requires all k: int | (k in m and true)
  ensures result
{ false }
fn at_zero(m: Map<int,int>): bool
  requires 0 in m and m[0] == 7
  ensures result
{ false }
fn two(m: Map<int,int>): bool
  requires 0 in m and 1 in m and m[0] == 5 and m[1] == 7
  ensures result
{ false }
fn both(m: Map<bool,int>): bool
  requires false in m and true in m and m[false] == 4 and m[true] == 4
  ensures result
{ false }
fn same(m: Map<int,int>): bool ensures result { m == m }";
    for solver in ["z3", "cvc5"] {
        let actual = report(source, solver);
        let results = actual["results"].as_array().unwrap();
        let row = |name: &str| {
            results
                .iter()
                .find(|r| r["name"] == name || r["name"] == format!("fn_{name}"))
                .unwrap()
        };
        // Direct universal membership contradicts finite support. The
        // equivalent conjunction still exercises raw array model rejection.
        assert_eq!(
            row("all_keys")["kind"],
            "fn_contract_proved",
            "{solver}: {actual}"
        );
        assert!(row("all_keys")["counterexample"].is_null());
        assert_eq!(row("raw_array")["kind"], "unprovable", "{solver}: {actual}");
        assert!(row("raw_array")["counterexample"].is_null());
        assert_eq!(
            row("at_zero")["kind"],
            "fn_contract_failed",
            "{solver}: {actual}"
        );
        assert_eq!(
            row("at_zero")["counterexample"],
            serde_json::json!([["m", "{0 -> 7}"]]),
            "{solver}: {actual}"
        );
        assert_eq!(
            row("two")["kind"],
            "fn_contract_failed",
            "{solver}: {actual}"
        );
        let two = &row("two")["counterexample"][0];
        assert_eq!(two[0], "m");
        assert!(
            matches!(
                two[1].as_str(),
                Some("{0 -> 5, 1 -> 7}" | "{1 -> 7, 0 -> 5}")
            ),
            "{two}"
        );
        assert_eq!(
            row("both")["kind"],
            "fn_contract_failed",
            "{solver}: {actual}"
        );
        assert_eq!(
            row("both")["counterexample"],
            serde_json::json!([["m", "{false -> 4, true -> 4}"]])
        );
        assert_eq!(
            row("same")["kind"],
            "fn_contract_proved",
            "{solver}: {actual}"
        );
    }
}

#[test]
fn tuple_component_refinements_apply_to_inputs_locals_and_results() {
    let body = "type Pair = (Byte,int);
fn invalid(): int ensures result == 1 { var p: Pair = (256,3); 1 }
fn valid(): int ensures result == 1 { var p: Pair = (255,3); 1 }
fn bad_result(): Pair ensures true { (256,3) }
fn good_result(): Pair ensures true { (255,3) }
fn excludes(p: Pair): bool ensures result { not (p == (256,3)) }
fn endpoint(p: Pair): bool ensures result { not (p == (255,3)) }
fn bad_store(): bool ensures result { var p: Pair = (0,1); p = (256,3); true }
fn nested(): bool ensures result { var ps: Seq<Pair> = Seq((256,3)); true }";
    expect(
        body,
        &["valid", "good_result", "excludes"],
        &["invalid", "bad_store", "bad_result", "nested", "endpoint"],
    );
}

#[test]
fn checked_recursive_entry_predicates_constrain_reported_inputs() {
    let body = r"enum Bytes = Nil | Cons { head: int, tail: Bytes };
fn valid(xs: Bytes): bool decreases xs {
  match xs { Nil => true Cons { head: h, tail: t } => 0 <= h and h <= 255 and valid(t) }
}
fn second(xs: Bytes): int requires valid(xs) ensures 0 <= result and result <= 255 {
  match xs { Nil => 0 Cons { head: _, tail: t } => match t { Nil => 0 Cons { head: b, tail: _ } => b } }
}
fn too_small(xs: Bytes): int requires valid(xs) ensures result < 255 {
  match xs { Nil => 0 Cons { head: _, tail: t } => match t { Nil => 0 Cons { head: b, tail: _ } => b } }
}
";
    expect(body, &["valid", "second"], &["too_small"]);
    for solver in ["z3", "cvc5"] {
        let actual = report(body, solver);
        let row = actual["results"]
            .as_array()
            .unwrap()
            .iter()
            .find(|r| r["name"] == "too_small")
            .unwrap();
        assert_eq!(row["kind"], "fn_contract_failed", "{actual}");
        let xs = row["counterexample"][0][1].as_str().expect("concrete xs");
        assert!(
            xs.contains("tail: @Bytes::Cons { head: 255,") && xs.contains("@Bytes::Nil"),
            "{solver}: {xs}"
        );
    }
}

#[test]
fn recursive_byte_fields_keep_their_domain_at_every_depth() {
    let body = r"enum Bytes = Nil | Cons { head: Byte, tail: Bytes };
fn second(xs: Bytes): int ensures result >= 0 and result <= 255 {
  match xs { Nil => 0
    Cons { head: _, tail: t } => match t { Nil => 0 Cons { head: b, tail: _ } => b }
  }
}
fn too_small(xs: Bytes): int ensures result < 255 {
  match xs { Nil => 0
    Cons { head: _, tail: t } => match t { Nil => 0 Cons { head: b, tail: _ } => b }
  }
}
";
    expect(body, &["$domain_Bytes", "second"], &["too_small"]);
    for solver in ["z3", "cvc5"] {
        let actual = report(body, solver);
        let row = actual["results"]
            .as_array()
            .unwrap()
            .iter()
            .find(|r| r["name"] == "too_small")
            .unwrap();
        assert_eq!(row["kind"], "fn_contract_failed", "{actual}");
        let xs = row["counterexample"][0][1].as_str().expect("concrete xs");
        assert!(
            xs.contains("tail: @Bytes::Cons { head: 255,") && xs.contains("@Bytes::Nil"),
            "{solver}: {xs}"
        );
    }
}

#[test]
fn recursive_byte_traversal_proves_the_declared_range() {
    let body = r"enum Bytes = Nil | Cons { head: Byte, tail: Bytes };
fn every_byte(xs: Bytes): bool decreases xs ensures result {
  match xs { Nil => true Cons { head: h, tail: t } => h >= 0 and h <= 255 and every_byte(t) }
}
fn too_strict(xs: Bytes): bool decreases xs ensures result {
  match xs { Nil => true Cons { head: h, tail: t } => h >= 0 and h < 255 and too_strict(t) }
}
fn illegal(): Bytes ensures true {
  @Cons {head: 1, tail: @Cons {head: 256, tail: @Nil}}
}
fn legal(): Bytes ensures true {
  @Cons {head: 1, tail: @Cons {head: 255, tail: @Nil}}
}
";
    expect(
        body,
        &["$domain_Bytes", "every_byte", "legal"],
        &["too_strict", "illegal"],
    );
}

#[test]
fn quantified_recursive_byte_domains_exclude_negative_descendants() {
    let body = "enum Bytes = Nil | Cons {head: Byte, tail: Bytes};
fn every(): bool ensures result {
 all xs: Bytes | match xs { Nil => true Cons {head: _,tail: t} => match t { Nil => true Cons {head:b,tail:_} => b >= 0 } }
}
fn none_bad(): bool ensures not result {
 exists xs: Bytes | match xs { Nil => false Cons {head: _,tail: t} => match t { Nil => false Cons {head:b,tail:_} => b < 0 } }
}";
    expect(body, &["every", "none_bad"], &[]);
}

#[test]
fn quantified_maps_range_over_finite_support() {
    let body = r"fn impossible(): bool ensures result {
  exists m: Map<int,int> | all k: int | k in m
}
fn all_finite(): bool ensures result {
  all m: Map<int,int> | not (all k: int | k in m)
}
fn has_singleton(): bool ensures result { exists m: Map<int,int> | 0 in m }
fn booleans(): bool ensures result { exists m: Map<bool,int> | true in m and false in m }
fn excluded(): bool requires false ensures result { exists m: Map<int,int> | all k: int | k in m }
fn no_total(): bool ensures not result { exists m: Map<int,int> | all k: int | k in m }";
    for solver in ["z3", "cvc5"] {
        let actual = report(body, solver);
        let rows = actual["results"].as_array().unwrap();
        assert_eq!(rows.len(), 6, "{actual}");
        for row in rows {
            let name = row["name"].as_str().unwrap().trim_start_matches("fn_");
            let kind = row["kind"].as_str().unwrap();
            let expected = if name == "impossible" {
                "fn_contract_failed"
            } else {
                "fn_contract_proved"
            };
            if solver == "cvc5" && kind == "unprovable" {
                continue; // Quantified integer arrays can be inconclusive.
            }
            assert_eq!(kind, expected, "{solver}: {actual}");
        }
    }
}

#[test]
fn empty_enum_keyed_maps_are_equal() {
    expect(
        include_str!("fixtures/enum_map_domains/empty.ab"),
        &["unique_empty", "no_distinct_empty", "empty_nested"],
        &[],
    );
}

#[test]
fn a_real_difference_at_an_enum_key_refutes_equality() {
    for solver in ["z3", "cvc5"] {
        let actual = report(include_str!("fixtures/enum_map_domains/red-key.ab"), solver);
        let results = actual["results"].as_array().unwrap();
        assert_eq!(results.len(), 1, "{actual}");
        assert_eq!(
            results[0]["kind"], "fn_contract_failed",
            "{solver}: {actual}"
        );
        assert_eq!(
            results[0]["counterexample"],
            serde_json::json!([["a", "{@Color::Red -> 7}"], ["b", "{@Color::Red -> 8}"]]),
            "{solver}: {actual}"
        );
    }
}

#[test]
fn distinct_empty_enum_maps_have_no_existential_witness() {
    for solver in ["z3", "cvc5"] {
        let actual = report(
            include_str!("fixtures/enum_map_domains/distinct-empty.ab"),
            solver,
        );
        let row = &actual["results"][0];
        assert_eq!(row["name"], "distinct_empty", "{solver}: {actual}");
        assert_eq!(row["kind"], "fn_contract_failed", "{solver}: {actual}");
        assert_eq!(
            row["counterexample"],
            serde_json::json!([]),
            "{solver}: {actual}"
        );
    }
}

#[test]
fn quantified_enum_maps_admit_both_constructors_and_distinct_values() {
    for solver in ["z3", "cvc5"] {
        let actual = report(
            include_str!("fixtures/enum_map_domains/inhabited.ab"),
            solver,
        );
        let rows = actual["results"].as_array().unwrap();
        assert_eq!(rows.len(), 5, "{actual}");
        for (name, kind) in [
            ("both_keys", "fn_contract_proved"),
            ("two_maps_exist", "fn_contract_proved"),
            ("red_differs", "counterexample"),
            ("empty_tables", "checked"),
            ("differing_tables", "counterexample"),
        ] {
            assert!(
                rows.iter().any(|r| r["name"] == name && r["kind"] == kind),
                "{solver}: {actual}"
            );
        }
    }
}

#[test]
fn enum_keyed_entity_maps_exclude_hidden_keys_and_replay_valid_differences() {
    for solver in ["z3", "cvc5"] {
        let actual = report(include_str!("fixtures/enum_map_domains/fields.ab"), solver);
        let rows = actual["results"].as_array().unwrap();
        assert_eq!(rows.len(), 2, "{actual}");
        let named = |name| rows.iter().find(|r| r["name"] == name).unwrap();
        assert_eq!(
            named("empty_fields")["kind"],
            "checked",
            "{solver}: {actual}"
        );
        let difference = named("red_fields");
        assert_eq!(difference["kind"], "counterexample", "{actual}");
        assert_eq!(
            difference["replay"]["property_violated"], true,
            "{solver}: {difference}"
        );
    }
}

#[test]
fn enum_aggregates_count_only_the_declared_constructors() {
    let defs = "enum Color = Red | Blue; ";
    let functions = "fn count_blue(): int ensures result == 1 { count k: Color | k == @Blue }
        fn count_no_blue(): int ensures result == 0 { count k: Color | k == @Blue }";
    let bounded = "entity Lamp { id: identity; }
        system Lights(lamps: Store<Lamp>) { command tick() = {} }
        verify good [depth: 1] {
            assume { store lamps:Lamp[0..1]; let l = Lights {lamps:lamps}; }
            assert always ((count k: Color | k == @Blue) == 1);
            assert always (@Blue in { k | k: Color where k == @Blue });
        }
        verify bad [depth: 1] {
            assume { store lamps:Lamp[0..1]; let l = Lights {lamps:lamps}; }
            assert always ((count k: Color | k == @Blue) == 0);
        }";
    for solver in ["z3", "cvc5"] {
        for (body, names) in [
            (
                functions,
                [
                    ("count_blue", "fn_contract_proved"),
                    ("count_no_blue", "fn_contract_failed"),
                ],
            ),
            (bounded, [("good", "checked"), ("bad", "counterexample")]),
        ] {
            let actual = report(&format!("{defs}{body}"), solver);
            let rows = actual["results"].as_array().unwrap();
            assert_eq!(rows.len(), 2, "{actual}");
            for (name, kind) in names {
                assert!(
                    rows.iter().any(|r| r["name"] == name && r["kind"] == kind),
                    "{solver}: {actual}"
                );
            }
        }
    }
}

#[test]
fn recursive_command_inputs_never_exhaust_a_truncated_constructor_domain() {
    let source = r"enum List = End | Node { flag:bool, tail:List };
        entity Cell { marked:bool = false; }
        system S(cs:Store<Cell>) { command accept(xs:List) = { choose c:Cell where true {
            c.marked' = match xs { Node {tail:Node {flag:k, ..}, ..} => k _ => false };
        } } }
        verify safe [depth:1] { assume {store cs:Cell[1]; let s=S{cs:cs};}
            assert always all c:Cell | not c.marked; }";
    let symbolic = source.replace("accept(xs:List)", "accept(xs:List, arbitrary:int)");
    let colors = format!(
        "enum Color = Red | Blue;\n{}",
        symbolic.replace("flag:bool", "flag:Color")
    );
    let bytes = symbolic.replace("flag:bool", "flag:Byte");
    for solver in ["z3", "cvc5"] {
        for (input, expr, expected) in [
            (source, "k", Some("true")),
            (&colors, "k != @Red and k != @Blue", None),
            (&colors, "k == @Red", Some("Red")),
            (&bytes, "k < 0 or k > 255", None),
            (&bytes, "k == 255", Some("255")),
        ] {
            let actual = report(&input.replace("=> k _", &format!("=> {expr} _")), solver);
            let row = actual["results"]
                .as_array()
                .unwrap()
                .iter()
                .find(|r| r["name"] == "safe")
                .unwrap_or_else(|| panic!("{actual}"));
            if let Some(value) = expected {
                assert_eq!(row["kind"], "counterexample", "{solver}: {actual}");
                assert_eq!(row["replay"]["checked"], true, "{solver}: {row}");
                assert_eq!(row["replay"]["property_violated"], true, "{solver}: {row}");
                let xs = &row["evidence"]["payload"]["payload"]["payload"]["payload"]["behavior"]
                    ["transitions"][0]["atomic_steps"][0]["params"][0]["value"];
                let inner = &xs["value"]["fields"]["tail"]["value"];
                assert_eq!(inner["variant"], "Node", "{xs}");
                let flag = &inner["fields"]["flag"]["value"];
                if value == "Red" {
                    assert_eq!(flag["variant"], "Red", "{xs}");
                } else {
                    assert_eq!(flag.to_string(), value, "{xs}");
                }
            } else {
                assert_eq!(row["kind"], "checked", "{solver}: {actual}");
            }
        }
    }
}

#[test]
fn mutual_refinement_checks_descendants_through_other_constructors() {
    let source = r"enum A = Stop | Next { b:B };
enum B = ByteAndMore { byte:Byte, a:A };
fn second(a:A): int ensures result >= 0 and result <= 255 {
    match a { Next { b:ByteAndMore { a:Next { b:ByteAndMore { byte:v, .. } }, .. } } => v _ => 0 }
}
fn excludes_max(a:A): int ensures result < 255 {
    match a { Next { b:ByteAndMore { a:Next { b:ByteAndMore { byte:v, .. } }, .. } } => v _ => 0 }
}";
    for solver in ["z3", "cvc5"] {
        let r = report(source, solver);
        let rows = r["results"].as_array().unwrap();
        let row = |name: &str| {
            rows.iter()
                .find(|r| r["name"] == name || r["name"] == format!("fn_{name}"))
                .unwrap_or_else(|| panic!("{name}: {r}"))
        };
        for name in ["$domain_A", "second"] {
            assert_eq!(row(name)["kind"], "fn_contract_proved", "{solver}: {r}");
        }
        assert_eq!(row("excludes_max")["kind"], "fn_contract_failed", "{r}");
        let input = row("excludes_max")["counterexample"][0][1]
            .as_str()
            .unwrap();
        assert!(
            input.matches("ByteAndMore").count() >= 2 && input.contains("byte: 255"),
            "{input}"
        );
    }
}

#[test]
fn recursive_input_uses_the_observed_path_without_truncating_deeper_values() {
    let nested = format!(
        "{}Node {{ byte:k, .. }}{}",
        "Node { tail:".repeat(11),
        ", .. }".repeat(11)
    );
    let source = r"enum Chain = End | Node { byte:Byte, tail:Chain };
        entity Cell { marked:bool = false; }
        system S(cs:Store<Cell>) { command accept(xs:Chain) = { choose c:Cell where true {
            c.marked' = match xs { PATTERN => TEST _ => false };
        } } }
        verify safe [depth:1] { assume {store cs:Cell[1]; let s=S{cs:cs};}
            assert always all c:Cell | not c.marked; }"
        .replace("PATTERN", &nested);
    for solver in ["z3", "cvc5"] {
        for (expr, kind) in [("k == 255", "counterexample"), ("k > 255", "checked")] {
            let actual = report(&source.replace("TEST", expr), solver);
            let row = actual["results"]
                .as_array()
                .unwrap()
                .iter()
                .find(|r| r["name"] == "safe")
                .unwrap();
            assert_eq!(row["kind"], kind, "{solver}: {actual}");
            if kind == "counterexample" {
                assert_eq!(row["replay"]["checked"], true, "{solver}: {row}");
                assert_eq!(row["replay"]["property_violated"], true, "{solver}: {row}");
                let mut node = &row["evidence"]["payload"]["payload"]["payload"]["payload"]
                    ["behavior"]["transitions"][0]["atomic_steps"][0]["params"][0]["value"];
                for _ in 0..11 {
                    node = &node["value"]["fields"]["tail"];
                }
                assert_eq!(node["value"]["fields"]["byte"]["value"], 255, "{row}");
            }
        }
    }
}

#[test]
fn typed_local_diagnostics_name_the_store_and_domain_without_relabeling_assertions() {
    let body = r"fn init_bad(): int ensures true { var size: U16 = 65536; size }
fn assign_bad(): int ensures true { var level: Byte = 0; level = 256; level }
fn param_bad(cap: Byte): int ensures true { cap = 256; cap }
fn plain(): int ensures true { var limit: Byte = 0; assert limit > 0; limit }
fn seq_bad(): int ensures true { var data: Seq<Byte> = Seq(300); 0 }
fn bad_loop(): int ensures true {
  var x: Byte = 0;
  while x < 300 invariant x >= 0 and x <= 300 decreases 300 - x { x = x + 1; }
  x
}
fn valid(): int ensures result == 255 { var x: Byte = 0; x = 255; x }";
    let source = format!("{TYPES}{body}");
    for solver in ["z3", "cvc5"] {
        let report = report(body, solver);
        assert_eq!(report["diagnostics"], serde_json::json!([]));
        let results = report["results"].as_array().unwrap();
        assert_eq!(results.len(), 7, "{solver}: {report}");
        let result = |name: &str| results.iter().find(|r| r["name"] == name).unwrap();
        assert_eq!(result("valid")["kind"], "fn_contract_proved");
        assert_eq!(result("fn_plain")["kind"], "unprovable");
        assert_eq!(
            result("fn_plain")["hint"],
            "assertion may not hold at this point in the function body"
        );
        for (function, name, ty, store) in [
            ("fn_init_bad", "size", "U16", "var size: U16 = 65536"),
            ("fn_assign_bad", "level", "Byte", "level = 256"),
            ("fn_param_bad", "cap", "Byte", "cap = 256"),
            (
                "fn_seq_bad",
                "data",
                "Seq<Byte>",
                "var data: Seq<Byte> = Seq(300)",
            ),
            ("fn_bad_loop", "x", "Byte", "x = x + 1"),
        ] {
            let r = result(function);
            assert_eq!(r["kind"], "unprovable", "{solver}: {r}");
            let start = source.find(store).unwrap();
            assert_eq!(
                r["span"],
                serde_json::json!({"start":start,"end":start+store.len()})
            );
            assert_eq!(r["hint"], format!("cannot prove that the value stored in `{name}` satisfies its declared type `{ty}`"), "{solver}: {r}");
        }
    }
}

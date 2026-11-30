use abide::verify::context::VerifyContext;
use abide::verify::ic3::{self, Ic3Result};
use std::collections::HashMap;

#[test]
fn specialized_ic3_proves_and_refutes_exact_cross_entity_integer_properties() {
    for literal in [
        "18446744073709551616",
        "-18446744073709551616",
        "-9223372036854775808",
    ] {
        for comparison in ["==", "!="] {
            let source = format!(
                r"
module ExactIC3;
entity Cell {{
  value: int = {literal};
  action stay() = {{ value' = value; }}
}}
system Cells(cells: Store<Cell>) {{
  command stay() = {{ choose c: Cell where true {{ c.stay(); }} }}
}}
verify exact {{
  assume {{ store cells: Cell[2]; let model = Cells {{ cells: cells }}; stutter; }}
  assert always all a: Cell | all b: Cell | a.value {comparison} {literal} and b.value == {literal};
}}
"
            );
            let dir = tempfile::tempdir().unwrap();
            let path = dir.path().join("exact.ab");
            std::fs::write(&path, source).unwrap();
            let lowered = abide::driver::lower_files(&[path]).unwrap();
            assert!(
                lowered.diagnostics.iter().all(|d| !d.is_error()),
                "{:?}",
                lowered.diagnostics
            );
            let ir = &lowered.ir_program;
            let context = VerifyContext::try_from_ir(ir).expect("valid test context");
            let property = &ir.verifies[0].asserts[0];
            let multi = ic3::try_ic3_multi_slot(&ir.entities[0], &context, property, 2, 5_000);
            let system = ic3::try_ic3_system(
                ir,
                &context,
                &["Cells".to_owned()],
                property,
                &HashMap::from([("Cell".to_owned(), 2)]),
                5_000,
            );
            for (route, result) in [("multi_slot", multi), ("system", system)] {
                if comparison == "==" {
                    assert!(
                        matches!(result, Ic3Result::Proved),
                        "{route}, {literal}: {result:?}"
                    );
                } else {
                    assert!(
                        matches!(result, Ic3Result::Violated(_)),
                        "{route}, {literal}: {result:?}"
                    );
                }
            }
        }
    }
}

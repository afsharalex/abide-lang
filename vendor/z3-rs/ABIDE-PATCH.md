Vendored z3 0.25.0 from the published crates.io package. Local additions are listed below. Seq::extract uses the native Z3_mk_seq_extract wrapper, preserving symbolic tail without quantified array encodings. Sort::datatype_forward wraps Z3_mk_datatype_sort, the forward reference needed to declare a datatype that occurs inside a sequence field of itself. Solver::try_assert and Solver::try_push expose the existing checked native-error boundary for operations that mutate an incremental session. A canceled push invalidates the session. Upstream licenses are retained.

Upstream package SHA256: d47e45b1aab2843f823b1a89af6a30d0d0e94f17e10da6cd18bda4f5ba2c0e91.

Native Z3 is supplied statically by locked z3-src 504.1.0 (5.4.1) through the vendored feature. No ambient system Z3 is used. The historical vendor/z3 tree is retained for the separately tracked artifact/source audit and is no longer a build input.

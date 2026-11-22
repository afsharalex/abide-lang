Vendored z3 0.19.15 from the published crates.io package. The only source change exposes Seq::extract using the same typed native Z3_mk_seq_extract wrapper as ast::String::substr. Abide needs this operation for symbolic tail without quantified array encodings. Upstream license is retained.

Upstream package checksum (Cargo.lock): 107cca65ed27d28b11f7c492298a51383333fd48ba6ebe49a432aba96162f678.

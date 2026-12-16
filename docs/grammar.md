# Grammar and parser coverage

**Draft 3 — 16 December 2026.** Companion to the
[language definition](language-definition.md). This is a checked transcription
of the lexical classes, module/value/entity declarations, type grammar and expression
binding powers. It is **not yet a standalone grammar for every declaration and expression**.
The coverage table names the remaining production families and their current
executable definitions. Syntax acceptance does not imply type correctness,
execution support or proof support.

## Notation and lexical rules

Quoted strings are literal tokens. `?`, `*` and `+` mean optional, repetition
and nonempty repetition in this document, not Abide operators. `list(X)` is
empty or `X ("," X)*`; this helper does not accept a trailing comma.
`Expr` refers to the Pratt parser described below. Productions delegated to
Rust are explicitly identified rather than filled in with guessed syntax.

The [lexer](../crates/abide-syntax/src/lex.rs) defines:

```text
identifier-token = [a-zA-Z][a-zA-Z0-9_]*
integer-token    = [0-9]+
real-token       = [0-9]+ "." [0-9]+
float-token      = [0-9]+ "." [0-9]+ "f"
string-token     = '"' [^"]* '"'
whitespace       = [ \t\n\r]+
line-comment     = "//" [^\n]*
```

Keywords take their reserved token meanings. A negative number is parsed using
unary `-`; the sign is not part of a numeric token. Scientific notation is not
in these lexical classes. The current string token strips its delimiting quotes
and does not decode backslash escapes. `_` and `$` are separate tokens, not
ordinary identifiers. Whitespace and line comments are skipped; a newline is
not a statement delimiter token. This transcription does not add block comments.

`Name` means an identifier token, or `activate`/`store` where the parser calls
`expect_name`. A qualified name segment additionally accepts the aggregate
keywords `sum`, `product`, `min`, `max`, `count` where the parser calls
`expect_qualified_name_segment`. This does not make every keyword usable in
every name position.

## Program and declaration coverage

`Program` is a sequence of top-level declarations. The current dispatch is
exactly the following keyword set; aliases and newtypes share `type`:

```text
module include use const fn type enum struct entity interface extern
system proc program pred prop verify theorem lemma scene axiom under
```

There is no `pub` top-level production in the audited parser. `derived` is
explicitly rejected at top level. Parser recovery can retain partial ASTs for
diagnostics; a recovered error node is not an accepted declaration.

| Production family | Executable grammar source | Transcription status |
| --- | --- | --- |
| Module, include, use, const | [mod.rs](../crates/abide-syntax/src/parse/mod.rs): `module_decl`, `include_decl`, `use_decl`, `const_decl` | Transcribed below |
| Enum, struct, alias, newtype, type references | [types.rs](../crates/abide-syntax/src/parse/types.rs) | Transcribed below |
| Functions and contracts | [mod.rs](../crates/abide-syntax/src/parse/mod.rs): `fn_decl`, `contracts` | Skeleton below; expressions/blocks partly delegated |
| Entity fields, identity, actions, invariants, derived, FSM | [mod.rs](../crates/abide-syntax/src/parse/mod.rs): `entity_decl`, `entity_item` and callees | Transcribed below with dispatch/lookahead conditions |
| Systems, interfaces, externs, commands and queries | [system.rs](../crates/abide-syntax/src/parse/system.rs) | Transcribed below; event-item internals delegated |
| Programs, procs and dependencies | [system.rs](../crates/abide-syntax/src/parse/system.rs) | Delegated |
| Predicates, properties, proofs and verification | [mod.rs](../crates/abide-syntax/src/parse/mod.rs) | Transcribed below; expressions remain partly delegated |
| Scenes and under blocks | [mod.rs](../crates/abide-syntax/src/parse/mod.rs) | Delegated |
| Infix/prefix/postfix binding powers | [mod.rs](../crates/abide-syntax/src/parse/mod.rs): `BP_*`, `infix_bp`, `postfix_bp` | Transcribed below |
| Quantifiers, aggregates, comprehensions, lambdas, patterns, atoms, blocks and control flow | [expr.rs](../crates/abide-syntax/src/parse/expr.rs) | Binding boundary notes below; full productions delegated |
| QA scripts and REPL commands | [QA crate](../crates/abide-qa/src) | Separate grammar, not an Abide declaration extension |

## Modules and constants

```text
ModuleDecl  = "module" Name ";"
IncludeDecl = "include" string-token ";"
UseDecl     = "use" Name "::" ("*" | "{" list(UseItem) "}" | UseItem) ";"
UseItem     = Name ("as" Name)?
ConstDecl   = "const" Name "=" Expr ";"
```

Wildcard imports are supported: `use Commerce::*` imports the module names.
The parser returns immediately after `*`, so the additional namespace alias in
`use Commerce::* as C` is not yet accepted by the implementation. Its intended
meaning is a namespace alias: `C::X` refers to `Commerce::X`. This is an
implementation gap, not a decision to remove that form from the language. Aliases apply to selected imported names, for
example `use Commerce::Order as Purchase`. The module declaration consumes one
name; this production does not introduce nested module paths.

## Type declarations and references

```text
EnumDecl    = "enum" Name ("<" list(Name) ">")? "=" Variant ("|" Variant)* ";"
Variant     = Name ("{" list(RecField) "}"
                 | "(" list(TypeRef) ")"
                 | "<" list(TypeRef) ">")?
StructDecl  = "struct" Name "{" list(RecField) "}"
AliasDecl   = "type" Name "=" TypeRef ";"
NewtypeDecl = "type" Name "(" TypeRef ")" ";"
RecField    = Name ":" TypeRef

TypeRef     = TypeAtom ("->" TypeRef)?
TypeAtom    = "(" TypeRef ("," TypeRef)* ")"
            | "bv" "<" PositiveInteger ">"
            | Name ":" Name "{" Expr "}"
            | Name ("<" list(TypeRef) ">")? ("{" Expr "}")?
```

For [bitvectors](bitvectors.md), `PositiveInteger` is a single integer literal
from 1 through 65535. A width expression or symbolic name is rejected.

A parenthesized single type remains a parenthesized type; two or more form a
tuple. Function type arrows associate to the right. A generic-looking type
reference is not automatically a supported parameterized type: name resolution
and type checking follow parsing. Enum parameters here are names, not typed
value parameters. The current `struct` and alias declarations above do not
accept their own `<...>` parameter lists.

Function return types use a separate entry point:

```text
ReturnType = ReturnAtom ("->" ReturnType)?
ReturnAtom = "(" ReturnType ("," ReturnType)* ")"
           | "bv" "<" PositiveInteger ">"
           | Name ("<" list(TypeRef) ">")?
```

This accurately records that the parser suppresses a direct refinement suffix
on a return type, while generic arguments re-enter `TypeRef`. It is not a promise
that a nested refinement is meaningful or accepted by later phases. The language
uses `ensures` to specify return-value contracts.

```text
FnDecl    = "fn" Name "(" list(Param) ")" ":" ReturnType Contract*
            ("=" Expr ";" | Block)
Param     = Name ":" TypeRef
Contract  = "requires" Expr | "ensures" Expr | "invariant" Expr
          | "decreases" ("*" | Expr ("," Expr)*)
```

These are parser productions. Context-specific admissibility is a static
semantics question; for example, a wildcard decrease is not proof of termination.
`Block` and expression termination are delegated to the expression parser.

## Entity declarations

```text
EntityDecl = "entity" Name "{" EntityItem* "}"
EntityItem = IdentityField | FieldDecl | EntityAction
           | DerivedDecl | InvariantDecl | FsmDecl
IdentityField = "identity" Name ";"
FieldDecl  = Name ":" TypeRef FieldDefault? ";"
FieldDefault = "=" Expr | "where" Expr
             | "in" "{" Expr ("," Expr)* ","? "}"
DerivedDecl = "derived" Name "=" Expr ";"
InvariantDecl = "invariant" Name "{" Expr "}"
EntityAction = "action" Name ("[" list(ActionParam) "]")?
               "(" list(ActionParam) ")" OperationClause* "="? "{" ActionBody "}"
ActionParam = "mut"? Name ":" TypeRef
OperationClause = "when" Expr | Contract
ActionBody = (Expr ";" | CompleteControlBlock)*
FsmDecl    = "fsm" Name "{" FsmRow* "}"
FsmRow     = "@" Name "->" ("@" Name ("|" "@" Name)*)? ";"
```

The entity-item dispatcher enters an ordinary field only on an identifier token.
The identifier `field` is rejected with a diagnostic; it is not a field keyword.
The word `identity` introduces an owning identity field only when it is not
followed by `:`. Thus `identity id` and `id: identity` are distinct forms, not
interchangeable spellings. `mut` is accepted by the action-parameter parser;
ordinary function parameters use the separate `Param` production above.

FSM rows use lookahead: `@` followed by an identifier and `->` starts the next
row rather than the preceding row's targets. The first target requires an
identifier token after `@`; subsequent targets call `expect_name`. No newline
token separates rows. The optional target list permits a terminal source row.
These conditions are part of the current parser snapshot, not a new choice of
FSM semantics. A structural invariant declaration takes no parameter list.

## Systems and external interfaces

```text
StoreParam = Name ":" ("Store" | "store") "<" Name ">" StoreBounds?
SystemDecl = "system" Name ("(" list(StoreParam) ")")?
             ("implements" Name)? "{" SystemItem* "}"
SystemItem = "dep" Name ";" | SystemCommand | SystemAction | QueryDecl
           | PredDecl | ProcDecl | FsmDecl | DerivedDecl | InvariantDecl | FieldDecl
CommandSig = "command" Name "(" list(ActionParam) ")" ("->" ReturnType)?
SystemCommand = CommandSig OperationClause* (CommandBody | ";")
SystemAction = "action" Name "(" list(ActionParam) ")" OperationClause* CommandBody
CommandBody = "="? "{" EventItem* ("return" Expr? ";")? "}"
QueryDecl = "query" Name "(" list(ActionParam) ")" "=" Expr ";"

InterfaceDecl = "interface" Name "{" (CommandSig OperationClause* ";" | QuerySig)* "}"
QuerySig = "query" Name "(" list(ActionParam) ")" "->" TypeRef ";"
ExternDecl = "extern" Name ("implements" Name)? "{" ExternItem* "}"
ExternItem = CommandSig OperationClause* ";" | MayDecl | ExternAssume
MayDecl = "may" Name "{" ("return" Expr ";")* "}"
ExternAssume = "assume" "{" (ExternAssumeItem ";")* "}"
ExternAssumeItem = "fair" EventPath | "strong" "fair" EventPath | Expr
```

Constructor parameters here are store parameters, not arbitrary typed value or
type parameters. The system-body dispatcher rejects `use`, `uses`, and fairness
declarations. Ordinary system fields start with an identifier followed by `:`;
there is no entity-style owning `identity id` branch in this dispatcher.

A bodyless command signature denotes an abstract atomic operation. Operation
headers parse repeated `when` and `requires` clauses separately, with no clause
terminators. `when` is availability; `requires` is a caller contract, checked by
verification as an obligation at every reached call and never treated as a
guard. On the process route a reached precondition fault retains the already
committed prefix. Route-specific limits are listed in the [capability matrix](capabilities.md).
Defined commands, system actions and entity actions accept `ensures`. In an
operation `ensures`, a bare field denotes its value when the operation is
admitted and a primed field (`balance'`) its value at actual completion; the
rule is uniform, so `ensures balance >= 0` constrains admission and
`ensures balance' >= 0` completion. `result` denotes a returned value. Only
`field'` for a field of the operation's own owner may be primed. Operation
`invariant` and `decreases` clauses, and contracts on interface or extern
signatures, are not currently supported.

`= { ... }` marks an atomic body. A plain `{ ... }` marks an interleavable process body. The bounded process
checker schedules admission and subsequent steps separately. Interface and extern declarations have no
bodies. A command body's optional return must be final.

`EventItem` dispatches `choose`, `for`, `create`, `let`, and event `match` to
dedicated productions in `system.rs`. A statement `let` can bind a local value;
an unannotated binding of a qualified command call takes the call-result route.
The parser rejects `given` and `then` here. A direct `assert` item is accepted
in a process body and rejected in an atomic command body.
Simple event expressions and call-result bindings require `;`; complete
`choose`, `for`, `create` and event `match` blocks do not. Creation fields use
`name = value;`. These nested productions remain delegated. Likewise, extern
assumption prefixes take precedence over their expression alternative; this
production does not import verify setup declarations.

## Verification and proof declarations

```text
PredDecl = "pred" Name "(" list(ActionParam) ")" "=" Expr ";"
PropDecl = "prop" Name ("for" Name ("," Name)*)? "=" Expr ";"
VerifyDecl = "verify" Name ("[" "depth" ":" integer-token "]")?
             "{" AssumeBlock? (("assert" Expr ";")* | "assert" "returns" EventPath ";") "}"
TheoremDecl = "theorem" Name "=" Expr ("by" string-token)? ";"
            | "theorem" Name "for" Name ("," Name)*
              ("invariant" Expr)* "{" AssumeBlock? TheoremItem* "}"
TheoremItem = ("show" Expr | "by" LemmaPath ("," LemmaPath)*) ";"
LemmaPath  = Name ("::" Name)*
LemmaDecl  = "lemma" Name "{" AssumeBlock? (Expr ";")* "}"
AxiomDecl  = "axiom" Name "=" Expr ("by" string-token)? ";"

AssumeBlock = "assume" "{" (AssumeItem ";")* "}"
AssumeItem = "fair" "*"? EventPath | "strong" "fair" "*"? EventPath
           | "stutter" | "no" "stutter"
           | StoreDecl | ProcBound | SystemBinding | ActivateDecl | Expr
EventPath  = Name (("::" | ".") Name)*
StoreDecl  = "store" Name ":" Name StoreBounds
StoreBounds = "[" (Bound | Bound ".." Bound | ".." Bound) "]"
ProcBound  = "proc" EventPath "[" Bound ".." Bound "]"
SystemBinding = "let" Name "=" Name "{" list(StoreBinding) "}"
StoreBinding = Name ":" Name
ActivateDecl = "activate" "{" list(Name) "}" "in" Name
Bound = integer-token
```

`assert returns X;` is a return claim: `returns` is contextual and is read as a
claim only when an operation path follows it (`assert returns;` and
`assert returns == x;` are ordinary expressions over a name `returns`). A verify
block with a return claim holds only that claim.

`Bound` must fit the current bound parser's signed 64-bit storage; depth must fit
`usize`. These are implementation/resource restrictions on scopes, not limits
on mathematical integer values. `[N]` gives equal lower and upper bounds;
`[..hi]` uses lower bound zero. An open upper bound `[lo..]` is rejected.

`fair X` is start fairness; `fair* X` is start fairness together with step
fairness (the next enabled step of each live invocation of `X`), and equals
`fair X` for an atomic `X`. `*` directly after `fair` is this marker, not
multiplication. The retired `fair admit X` is rejected in favor of `fair X`, and
the continuation-only `fair continue X` is rejected with no exact replacement;
a path whose first segment is `admit` or `continue` (`fair admit::run`) is an
ordinary `EventPath`.

The setup and fairness prefixes in `AssumeItem` take precedence over its generic
expression alternative. In particular `no` at the start of an assumption item
is dispatched as `no stutter`; this grammar does not promise an unrestricted
bare `no` quantifier in that position. A block containing both `stutter` and
`no stutter` is rejected. The shared assumption parser also stops before a
theorem/lemma declaration for use by `under`; the enclosing ordinary assume block
still requires its closing brace there.

An optional assume block must occur first inside verify/theorem/lemma braces.
Legacy `verify name for System[...]` is rejected with a migration diagnostic.
The shared assumption grammar is broader than theorem checking. Explicit
theorem stores allow one store per entity type, shared across system
bindings. Use `verify` for named activations, extra initial predicates or
distinct stores of the same type. See [the induction example](../examples/task-scheduler/ambitions/unbounded.ab).
The theorem block form uses `show`, not `assert`; file-based `by` belongs to the
expression form, while block `by` takes lemma names. These productions do not
require a nonempty assertion/proof body by syntax alone; meaningfulness and
verification obligations belong to later phases. Every simple assertion, assumption, show item and lemma reference requires
its explicit `;`. QA statements retain their separate grammar.

## Statement termination and value blocks

`;` is mandatory for simple declarations, entity/system fields, simple body
statements, FSM rows, setup items, assertions, assumptions and explicit returns.
Newlines have no terminating meaning. An empty `;` or doubled `;;` is rejected.
Complete declarations/control blocks have no trailing `;`. Comma-separated record
fields, constructor arguments and record literals keep their existing separators.
Header contract/guard clauses have no terminator.

An initializer still belongs to its enclosing statement: `var x = Point { x: 1 };`
and `var x = if flag { 1 } else { 2 };` both need the final `;`.
A final value expression in a value-producing function block may omit `;`.
`{ 7 }` produces seven; `{ 7; }` discards seven and produces unit.
An empty block also produces unit. A standalone conditional used before another
statement discards both branch values while retaining their effects and checks;
a final exhaustive conditional can produce a value. Loop bodies and conditionals
without an `else` are statement contexts. A terminal
function `return 7;` is also accepted; early/nested function returns remain
unsupported. Pure function internals create no system scheduling boundaries.

## Expression binding powers

Bitvector conversion is an expression atom with exactly one operand.
Its width has the same literal restrictions as the corresponding type.

```text
WordConversion = ("bv" | "truncate" | "zero_extend" | "sign_extend")
                 "<" PositiveInteger ">" "(" Expr ")"
```

Ordinary comparisons such as `bv < 8` remain available.

The Pratt parser starts ordinary expressions at minimum binding power zero.
For an infix token with pair `(left, right)`, it continues when `left` is at
least the current minimum, then parses the right operand with minimum `right`.
Higher powers bind tighter. Parentheses restart a full expression.

| Tokens | Left / right power | Parsing |
| --- | --- | --- |
| `\|`, `^\|`, `\|>` | 1 / 2 | Left associative |
| `\|\|` | 3 / 4 | Left associative |
| `&` | 5 / 6 | Left associative |
| `->` | 7 / 7 | Right associative; temporal sequence, not implication |
| `implies` | 9 / 9 | Right associative |
| `until`, `since` | 10 / 9 | Right operand admits implication |
| `=` | 11 / 11 | Right associative |
| `or` | 13 / 14 | Left associative grouping; Boolean AST may be balanced |
| `and` | 15 / 16 | Left associative grouping; Boolean AST may be balanced |
| `==`, `!=`, `in`, `!*` | 19 / 20 | Left associative |
| `<`, `>`, `<=`, `>=` | 21 / 22 | Left associative |
| `+`, `-`, `<>` | 23 / 24 | Left associative |
| `*`, `/`, `%` | 25 / 26 | Left associative |
| Prime, `.`, call `(...)`, index/update/slice `[...]` | 29 | Postfix |

The same postfix prime appears in updates, operation postconditions and
bounded atomic transition assertions. See [prime by context](operators-by-context.md#reading-a-prime)
for the state pair each construct uses.

`not` and temporal/assert/assume prefixes parse their operand at power 17.
Unary `-` and `#` use power 27. Thus:

```text
always P and Q       => (always P) and Q
P until Q implies R  => P until (Q implies R)
a | b & c -> d       => a | (b & (c -> d))
-a * b               => (-a) * b
```

These are parse trees, not equations about verifier context or workflow
behavior. Named pairs use a separate colon form at power 1 with right operand
power 3. Quantifiers, aggregates, `let`, lambdas and `match` parse their own
bodies; they do not inherit the temporal-prefix operand boundary. Their exact
binder/domain/body productions remain in `expr.rs`.

A sequence slice is a postfix expression. At least one endpoint is required.

```ebnf
SlicePostfix = "[" (Expr ".." Expr? | ".." Expr) "]"
```

The upper endpoint is exclusive. The separate store and process bound
productions above retain their own rules.

The surface `a[x := v]` uses the update postfix production. Its AST's historical
`MapUpdate` name does not restrict the language to maps: type-directed checking
also supports sequences and records. The value pipe `|>` and workflow `|` share
precedence but do not share meaning. Type arrows and function/command return
arrows are parsed in their own contexts, independently of expression sequencing.

## Completion criteria

A standalone grammar requires transcription of every delegated family, including
context-sensitive expression boundaries, field/body ambiguities, optional
separators, soft keywords and error-recovery exclusions. A grammar checker alone
would not establish its equivalence to the Rust parser. That requires an accepted
and rejected conformance corpus plus differential parsing or a proved translation.
The language-definition work remains incomplete until those obligations and the
open semantic decisions are addressed.

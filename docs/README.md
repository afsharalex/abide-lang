# Abide Documentation

## Reading Paths

**Evaluating Abide?** Start with [Core Concepts](core-concepts.md) for the mental model, then skim [Syntax at a Glance](syntax-at-a-glance.md) and the [Roadmap](roadmap.md).

**Writing your first spec?** Follow [Getting Started](getting-started.md), then use [Syntax at a Glance](syntax-at-a-glance.md) as a reference while working through [Examples](examples.md).

**Running Abide from the CLI?** Read [CLI Reference](cli.md) for the current command surface, including `verify`, `simulate`, `qa`, and the REPL.

**Understanding the language?** Start with the [Language Definition](language-definition.md) and [Grammar](grammar.md) drafts for the semantic contracts, feature inventory, syntax coverage and open decisions. [Core Concepts](core-concepts.md) explains the modeling ladder.

## Pages

| Page | Description |
|------|-------------|
| [Getting Started](getting-started.md) | Build the compiler, write and check your first spec |
| [Language Definition](language-definition.md) | Versioned draft: semantic contracts, feature inventory, trust boundaries and conformance map |
| [Grammar](grammar.md) | Audited lexical/type/precedence grammar and explicit remaining production coverage |
| [Syntax at a Glance](syntax-at-a-glance.md) | One-page cheat sheet with compact examples |
| [Core Concepts](core-concepts.md) | The modeling ladder and how the main constructs fit together |
| [Keyword Reference](keywords.md) | Current reserved words, legal contexts, and context-sensitive meanings |
| [Keywords and Operators by Context](operators-by-context.md) | Abide declarations, keywords and symbols by role, including proc dependencies, scene operators and nondeterministic outcomes |
| [Fixed-width Bitvectors](bitvectors.md) | Word arithmetic, checked construction, truncation, extension and byte order |
| [Examples](examples.md) | Curated examples with commentary |
| [CLI Reference](cli.md) | Current command surface, flags, reporting modes, and file conventions |
| [REPL](repl.md) | Interactive specification authoring, verification, simulation, and artifact exploration |
| [QA Language](qa-language.md) | QA statements, query vocabulary, punctuation, block predicates and verification artifacts |
| [Editor Integration](editor-integration.md) | LSP verification policy, freshness guarantees, and editor status codes |
| [Roadmap](roadmap.md) | What works now, what's next, what's deferred |
| [Tested Capabilities](capabilities.md) | Execution and proof support by context, executable evidence, and limits |
| [Error Reference](errors.md) | Error codes (E001–E010), descriptions, and fix guidance |
| [FAQ](faq.md) | Common questions and clarifications |

## Maturity

Abide supports tested bounded checking, selected unbounded proofs and interactive
exploration. Support depends on the construct, execution route and backend;
consult [Tested Capabilities](capabilities.md) for evidence and limits. The
language definition and grammar are drafts with explicit coverage gaps. Accepted
syntax alone is not a maturity or soundness guarantee, and historical design
notes do not establish implemented support.

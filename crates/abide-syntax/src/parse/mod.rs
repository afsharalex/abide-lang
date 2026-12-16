//! Hand-rolled recursive-descent + Pratt parser for Abide.
//!
//! Three entry points:
//! - [`parse_string`] — convenience: fails on the first error.
//! - [`parse_expr_string`] — parse a single expression (for REPLs).
//! - [`parse_string_recovering`] — production entry: returns a
//!   [`ParseOutput`] with both the (possibly incomplete) AST and any
//!   collected diagnostics.
//!
//! Expression precedence is encoded by the `BP_*` binding-power
//! constants near the top of this file; see the surrounding block
//! comment for the full ladder.

mod expr;
mod system;
mod types;

use crate::ast::{
    ActivateDecl, AssumeBlock, AssumeItem, AxiomDecl, ByLemmaRef, ConstDecl, Contract, DerivedDecl,
    EntityAction, EntityDecl, EntityItem, EventPath, Expr, ExprKind, FieldDecl, FieldDefault,
    FnDecl, FsmDecl, FsmRow, GivenItem, IncludeDecl, InvariantDecl, InvocArg, LemmaDecl,
    LetBindingDecl, ModuleDecl, Param, PathSeparator, PredDecl, Program, PropDecl, ReturnClaim,
    SceneDecl, SceneItem, StoreBounds, StoreDecl, ThenItem, TheoremDecl, TopDecl, TypedParam,
    UnderBlock, UseDecl, UseItem, VerifyDecl, Visibility, WhenItem,
};
use crate::diagnostic::ParseError;
use crate::lex::Token;
use crate::span::Span;

type WhenCallParts = (String, String, Vec<InvocArg>, Option<String>, Span);

// ── Binding powers (Pratt parser) ────────────────────────────────────
// ── Binding power constants ──────────────────────────────────────────
//
// Pratt parser binding powers. Left/right bp encode precedence and
// associativity: left-assoc uses l < r, right-assoc uses l = r.
// Higher numbers bind tighter. Gaps between levels allow future insertion.
//
// Composition operators — four distinct levels ():
// |, ^|, |> → unordered composition, exclusive choice, value pipe (loosest)
// || → concurrent
// & → same-step
// -> → sequence (tightest composition)

/// Unordered composition, exclusive choice, and pipe (loosest, left-assoc).
pub(super) const BP_CHOICE: (u8, u8) = (1, 2);
/// Concurrent: || (left-assoc)
const BP_CONCURRENT: (u8, u8) = (3, 4);
/// Same-step: & (left-assoc)
const BP_SAME_STEP: (u8, u8) = (5, 6);
/// Sequence: -> (tightest composition, right-assoc)
const BP_SEQUENCE: (u8, u8) = (7, 7);
/// Named pair: name: expr (same level as choice)
pub(super) const BP_NAMED_PAIR: u8 = 1;
/// Named pair rhs starts above choice
pub(super) const BP_NAMED_PAIR_RHS: u8 = 3;

/// Implies (right-assoc)
const BP_IMPLIES: (u8, u8) = (9, 9);
/// Until/since: tighter left binding than implies, but an implication may
/// occur in the right operand: `P until Q implies R` = `P until (Q implies R)`.
const BP_UNTIL: (u8, u8) = (10, 9);
/// Admission threshold for prefix expressions; also the operand binding power
/// for temporal/assert/assume prefixes. It equals `not` and is above and/or/
/// implies, but below comparison/arithmetic/postfix. Quantifiers, aggregates,
/// let, lambda and match have separately parsed bodies; this threshold does
/// not make those bodies stop at the logical operators.
pub(super) const BP_PREFIX_EXPR: u8 = 17;
/// Assignment: = (right-assoc)
const BP_ASSIGN: (u8, u8) = (11, 11);
/// Or (left-assoc)
const BP_OR: (u8, u8) = (13, 14);
/// And (left-assoc)
const BP_AND: (u8, u8) = (15, 16);
/// Not (prefix)
pub(super) const BP_NOT: u8 = 17;
/// Not operand bp (binds tighter than and)
pub(super) const BP_NOT_RHS: u8 = 17;
/// Equality: ==, != (left-assoc)
const BP_EQUALITY: (u8, u8) = (19, 20);
// Membership `in` shares `BP_EQUALITY` level.
/// Comparison: <, >, <=, >= (left-assoc)
const BP_COMPARISON: (u8, u8) = (21, 22);
/// Additive: +, - (left-assoc)
const BP_ADDITIVE: (u8, u8) = (23, 24);
/// Multiplicative: *, /, % (left-assoc)
const BP_MULTIPLICATIVE: (u8, u8) = (25, 26);
/// Unary prefix: -, # (negation, cardinality)
pub(super) const BP_UNARY: u8 = 27;
/// Unary operand bp (binds at multiplicative level so -a*b = (-a)*b)
pub(super) const BP_UNARY_RHS: u8 = 27;
/// Postfix: ',., (), [] (prime, field, call, index)
const BP_POSTFIX: u8 = 29;

pub(super) fn infix_bp(op: &Token) -> Option<(u8, u8)> {
    match op {
        Token::Pipe | Token::CaretPipe | Token::PipeGt => Some(BP_CHOICE),
        Token::PipePipe => Some(BP_CONCURRENT),
        Token::Amp => Some(BP_SAME_STEP),
        Token::Arrow => Some(BP_SEQUENCE),
        Token::Implies => Some(BP_IMPLIES),
        Token::Until | Token::Since => Some(BP_UNTIL),
        Token::Eq => Some(BP_ASSIGN),
        Token::Or => Some(BP_OR),
        Token::And => Some(BP_AND),
        Token::EqEq | Token::BangEq | Token::In | Token::BangStar => Some(BP_EQUALITY),
        Token::Lt | Token::Gt | Token::LtEq | Token::GtEq => Some(BP_COMPARISON),
        Token::Plus | Token::Minus | Token::Diamond => Some(BP_ADDITIVE),
        Token::Star | Token::Slash | Token::Percent => Some(BP_MULTIPLICATIVE),
        _ => None,
    }
}

pub(super) fn postfix_bp(op: &Token) -> Option<u8> {
    match op {
        Token::Prime | Token::Dot | Token::LParen | Token::LBracket => Some(BP_POSTFIX),
        _ => None,
    }
}

fn is_top_level_starter(tok: &Token) -> bool {
    matches!(
        tok,
        Token::Module
            | Token::Include
            | Token::Use
            | Token::Const
            | Token::Fn
            | Token::Type
            | Token::Enum
            | Token::Struct
            | Token::Entity
            | Token::Interface
            | Token::Extern
            | Token::System
            | Token::Proc
            | Token::Program
            | Token::Pred
            | Token::Prop
            | Token::Verify
            | Token::Theorem
            | Token::Lemma
            | Token::Scene
            | Token::Axiom
            | Token::Under
    )
}

fn is_entity_item_starter(tok: &Token, _next: Option<&Token>) -> bool {
    matches!(
        tok,
        Token::Action | Token::Derived | Token::Invariant | Token::Fsm | Token::Name(_)
    )
}

fn is_system_item_starter(tok: &Token, next: Option<&Token>) -> bool {
    matches!(
        tok,
        Token::Dep
            | Token::Action
            | Token::Command
            | Token::Query
            | Token::Pred
            | Token::Proc
            | Token::Derived
            | Token::Invariant
    ) || matches!(tok, Token::Name(_)) && matches!(next, Some(Token::Colon))
}

fn is_interface_item_starter(tok: &Token, _next: Option<&Token>) -> bool {
    matches!(tok, Token::Command | Token::Query)
}

fn is_extern_item_starter(tok: &Token, _next: Option<&Token>) -> bool {
    matches!(tok, Token::Command | Token::May | Token::Assume)
}

fn is_program_item_starter(tok: &Token, _next: Option<&Token>) -> bool {
    matches!(
        tok,
        Token::Let | Token::Use | Token::Invariant | Token::Proc
    )
}

fn is_proc_item_starter(tok: &Token, _next: Option<&Token>) -> bool {
    matches!(tok, Token::Name(_) | Token::Match | Token::Use)
}

fn is_scene_item_starter(tok: &Token, _next: Option<&Token>) -> bool {
    matches!(tok, Token::Given | Token::When | Token::Then)
}

fn is_given_item_starter(tok: &Token, _next: Option<&Token>) -> bool {
    matches!(tok, Token::Store | Token::Activate | Token::Let)
}

fn is_when_item_starter(tok: &Token, _next: Option<&Token>) -> bool {
    matches!(tok, Token::Assume | Token::Let | Token::Name(_))
}

fn is_event_item_starter(tok: &Token) -> bool {
    matches!(tok, Token::Choose | Token::For | Token::Create)
        || !matches!(tok, Token::Semi | Token::RBrace | Token::Return)
}

/// Result of [`parse_string_recovering`]: the (possibly incomplete)
/// AST plus a list of any diagnostics raised during recovery. An empty
/// `errors` vector implies a clean parse.
pub struct ParseOutput {
    pub program: Program,
    pub errors: Vec<ParseError>,
}

/// Parse a string into a `Program`. Convenience wrapper for REPL use.
pub fn parse_string(input: &str) -> Result<crate::ast::Program, ParseError> {
    let output = parse_string_recovering(input).map_err(|errs| ParseError::General {
        msg: errs
            .into_iter()
            .map(|e| e.to_string())
            .collect::<Vec<_>>()
            .join("; "),
        span: (0..0).into(),
        help: None,
    })?;
    if let Some(err) = output.errors.into_iter().next() {
        return Err(err);
    }
    Ok(output.program)
}

/// Parse a string into a single expression.
pub fn parse_expr_string(input: &str) -> Result<crate::ast::Expr, ParseError> {
    let tokens = crate::lex::lex(input).map_err(|errs| ParseError::General {
        msg: errs
            .into_iter()
            .map(|e| e.to_string())
            .collect::<Vec<_>>()
            .join("; "),
        span: (0..0).into(),
        help: None,
    })?;
    let mut parser = Parser::new(tokens);
    let expr = parser.expr()?;
    if let Some((token, span)) = parser.tokens.get(parser.pos) {
        return Err(ParseError::General {
            msg: format!("unexpected token after expression: {token:?}"),
            span: (*span).into(),
            help: None,
        });
    }
    Ok(expr)
}

/// Parse a string into a partial `Program`, retaining parse diagnostics.
pub fn parse_string_recovering(
    input: &str,
) -> Result<ParseOutput, Vec<crate::diagnostic::LexError>> {
    let tokens = crate::lex::lex(input)?;
    let mut parser = Parser::new(tokens);
    Ok(parser.parse_program_output())
}

// ── Parser state ─────────────────────────────────────────────────────

/// The hand-rolled parser. Holds the token stream, current position,
/// and the diagnostic buffer used by recovery. Public so the language
/// server and tooling can drive it directly when they already have
/// tokens in hand.
/// Maximum structural nesting depth of a single expression. Beyond this the
/// parser emits a diagnostic instead of recursing further, so a pathologically
/// deep (usually machine-generated) expression yields an error rather than
/// overflowing the stack of this or any downstream pass. Real specs nest only
/// tens of levels deep, so this never trips for human-written input. It also
/// bounds the depth the verification worker thread must accommodate.
pub(crate) const MAX_EXPR_DEPTH: usize = 1000;

pub struct Parser {
    tokens: Vec<(Token, Span)>,
    pos: usize,
    errors: Vec<ParseError>,
    recovering: bool,
    /// Only an ungrouped `in` separates the binding value from the body.
    in_separator_depth: Option<usize>,
    delimiter_depth: usize,
    /// Current expression recursion depth, used to bound structural nesting
    /// (see [`MAX_EXPR_DEPTH`]).
    expr_depth: usize,
    /// At this depth a single equals ends a function contract.
    fn_body_depth: Option<usize>,
    operation_header: bool,
    process_body: bool,
}

impl Parser {
    /// Constructs a fresh parser from a lexed token stream.
    pub fn new(tokens: Vec<(Token, Span)>) -> Self {
        Self {
            tokens,
            pos: 0,
            errors: Vec::new(),
            recovering: false,
            in_separator_depth: None,
            delimiter_depth: 0,
            expr_depth: 0,
            fn_body_depth: None,
            operation_header: false,
            process_body: false,
        }
    }

    // ── Helpers ──────────────────────────────────────────────────────

    /// Required terminator; anchor a missing token at the insertion point.
    fn terminator(&mut self) -> Result<Span, ParseError> {
        if let Some(span) = self.eat(&Token::Semi) {
            return Ok(span);
        }
        let end = self.prev_span().end;
        let span = Span { start: end, end };
        let error = ParseError::expected_with_help(
            "`;`",
            &self
                .peek()
                .map_or("end of input".to_owned(), |t| format!("`{t}`")),
            span,
            "terminate this statement with `;`; complete blocks and value tails are the exceptions",
        );
        if self.recovering {
            // The statement was already consumed. Retain it and report the
            // missing delimiter without swallowing the next statement/token.
            self.push_recovery_error(error);
            Ok(span)
        } else {
            Err(error)
        }
    }

    fn operation_contracts(&mut self) -> Result<(Vec<Expr>, Vec<Contract>), ParseError> {
        let previous = self.operation_header;
        self.operation_header = true;
        let result = (|| {
            let mut guards = Vec::new();
            let mut contracts = Vec::new();
            loop {
                if self.eat(&Token::When).is_some() {
                    guards.push(self.expr()?);
                } else {
                    let clauses = self.contracts()?;
                    if clauses.is_empty() {
                        break;
                    }
                    contracts.extend(clauses);
                }
            }
            Ok((guards, contracts))
        })();
        self.operation_header = previous;
        result
    }

    fn operation_body_start(
        &mut self,
    ) -> Result<(crate::ast::OperationBodyKind, Span), ParseError> {
        let kind = if self.eat(&Token::Eq).is_some() {
            crate::ast::OperationBodyKind::Atomic
        } else {
            crate::ast::OperationBodyKind::Process
        };
        let span = self.expect(&Token::LBrace)?;
        Ok((kind, span))
    }

    fn peek(&self) -> Option<&Token> {
        self.tokens.get(self.pos).map(|(t, _)| t)
    }

    fn peek_at(&self, offset: usize) -> Option<&Token> {
        self.tokens.get(self.pos + offset).map(|(t, _)| t)
    }

    fn cur_span(&self) -> Span {
        if self.pos < self.tokens.len() {
            self.tokens[self.pos].1
        } else if let Some(last) = self.tokens.last() {
            Span {
                start: last.1.end,
                end: last.1.end,
            }
        } else {
            Span { start: 0, end: 0 }
        }
    }

    fn at_end(&self) -> bool {
        self.pos >= self.tokens.len()
    }

    fn ensure_progress(&self, pos_before: usize, context: &str) -> Result<(), ParseError> {
        if self.pos == pos_before {
            return Err(ParseError::expected(
                "parser to consume input",
                context,
                self.cur_span(),
            ));
        }
        Ok(())
    }

    fn advance(&mut self) -> (Token, Span) {
        let item = self.tokens[self.pos].clone();
        match item.0 {
            Token::LParen | Token::LBracket | Token::LBrace => self.delimiter_depth += 1,
            Token::RParen | Token::RBracket | Token::RBrace => {
                self.delimiter_depth = self.delimiter_depth.saturating_sub(1);
            }
            _ => {}
        }
        self.pos = self.pos.saturating_add(1);
        item
    }

    fn push_recovery_error(&mut self, err: ParseError) {
        if self.recovering {
            self.errors.push(err);
        }
    }

    fn recover_node(
        &mut self,
        mut should_stop: impl FnMut(&Token, Option<&Token>, usize, usize, usize) -> bool,
    ) -> crate::ast::ErrorNode {
        let start = self.cur_span();
        let mut skipped_tokens = Vec::new();
        let mut last_span = start;
        let mut brace_depth = 0usize;
        let mut paren_depth = 0usize;
        let mut bracket_depth = 0usize;
        let mut consumed_any = false;

        loop {
            if self.at_end() {
                break;
            }
            if consumed_any
                && should_stop(
                    self.peek().expect("not at end"),
                    self.peek_at(1),
                    brace_depth,
                    paren_depth,
                    bracket_depth,
                )
            {
                break;
            }
            let (tok, span) = self.advance();
            consumed_any = true;
            last_span = span;
            skipped_tokens.push(tok.to_string());
            match tok {
                Token::LBrace => brace_depth += 1,
                Token::RBrace => brace_depth = brace_depth.saturating_sub(1),
                Token::LParen => paren_depth += 1,
                Token::RParen => paren_depth = paren_depth.saturating_sub(1),
                Token::LBracket => bracket_depth += 1,
                Token::RBracket => bracket_depth = bracket_depth.saturating_sub(1),
                _ => {}
            }
        }

        crate::ast::ErrorNode {
            skipped_tokens,
            span: start.merge(last_span),
        }
    }

    fn recovery_at_outer_depth(braces: usize, parens: usize, brackets: usize) -> bool {
        matches!((braces, parens, brackets), (0, 0, 0))
    }

    fn recover_to_top_level(&mut self) -> crate::ast::ErrorNode {
        self.recover_node(|tok, _next, braces, parens, brackets| {
            Self::recovery_at_outer_depth(braces, parens, brackets) && is_top_level_starter(tok)
        })
    }

    fn consume_current_as_error_node(&mut self) -> crate::ast::ErrorNode {
        let start = self.cur_span();
        if self.at_end() {
            return crate::ast::ErrorNode {
                skipped_tokens: Vec::new(),
                span: start,
            };
        }
        let (tok, span) = self.advance();
        crate::ast::ErrorNode {
            skipped_tokens: vec![tok.to_string()],
            span: start.merge(span),
        }
    }

    fn recover_to_brace_item(
        &mut self,
        is_item_starter: fn(&Token, Option<&Token>) -> bool,
    ) -> crate::ast::ErrorNode {
        self.recover_node(|tok, next, braces, parens, brackets| {
            Self::recovery_at_outer_depth(braces, parens, brackets)
                && (matches!(tok, Token::RBrace) || is_item_starter(tok, next))
        })
    }

    fn recover_to_event_item(&mut self) -> crate::ast::ErrorNode {
        if matches!(self.peek(), Some(Token::Semi)) {
            return self.consume_current_as_error_node();
        }
        self.recover_node(|tok, _next, braces, parens, brackets| {
            Self::recovery_at_outer_depth(braces, parens, brackets)
                && (matches!(tok, Token::RBrace | Token::Semi | Token::Return)
                    || is_event_item_starter(tok))
        })
    }

    fn recover_to_block_item(&mut self) -> crate::ast::ErrorNode {
        if matches!(self.peek(), Some(Token::Semi)) {
            return self.consume_current_as_error_node();
        }
        self.recover_node(|tok, _next, braces, parens, brackets| {
            Self::recovery_at_outer_depth(braces, parens, brackets)
                && matches!(tok, Token::RBrace | Token::Semi)
        })
    }

    fn expect(&mut self, expected: &Token) -> Result<Span, ParseError> {
        match self.peek() {
            Some(tok) if tok == expected => Ok(self.advance().1),
            Some(tok) => Err(ParseError::expected(
                &format!("`{expected}`"),
                &format!("`{tok}`"),
                self.cur_span(),
            )),
            None => Err(ParseError::eof(self.cur_span())),
        }
    }

    fn eat(&mut self, expected: &Token) -> Option<Span> {
        if self.peek() == Some(expected) {
            Some(self.advance().1)
        } else {
            None
        }
    }

    fn expect_name(&mut self) -> Result<(String, Span), ParseError> {
        match self.peek() {
            Some(Token::Name(_)) => {
                let (tok, span) = self.advance();
                if let Token::Name(name) = tok {
                    Ok((name, span))
                } else {
                    unreachable!()
                }
            }
            // `activate` and `store` are soft keywords —
            // they are valid identifiers in name position (e.g., entity
            // action names, variable names).
            Some(Token::Activate) => {
                let span = self.advance().1;
                Ok(("activate".to_owned(), span))
            }
            Some(Token::Store) => {
                let span = self.advance().1;
                Ok(("store".to_owned(), span))
            }
            Some(tok) => Err(ParseError::expected(
                "identifier",
                &format!("`{tok}`"),
                self.cur_span(),
            )),
            None => Err(ParseError::eof(self.cur_span())),
        }
    }

    /// A reference to a top-level declaration, optionally module-qualified.
    fn declaration_ref(&mut self) -> Result<(String, Span), ParseError> {
        let (first, start) = self.expect_name()?;
        if self.eat(&Token::ColonColon).is_some() {
            let (item, end) = self.expect_name()?;
            Ok((format!("{first}::{item}"), start.merge(end)))
        } else {
            Ok((first, start))
        }
    }

    fn expect_qualified_name_segment(&mut self) -> Result<(String, Span), ParseError> {
        match self.peek() {
            Some(Token::Sum) => {
                let span = self.advance().1;
                Ok(("sum".to_owned(), span))
            }
            Some(Token::Product) => {
                let span = self.advance().1;
                Ok(("product".to_owned(), span))
            }
            Some(Token::Min) => {
                let span = self.advance().1;
                Ok(("min".to_owned(), span))
            }
            Some(Token::Max) => {
                let span = self.advance().1;
                Ok(("max".to_owned(), span))
            }
            Some(Token::Count) => {
                let span = self.advance().1;
                Ok(("count".to_owned(), span))
            }
            _ => self.expect_name(),
        }
    }

    fn expect_string(&mut self) -> Result<(String, Span), ParseError> {
        match self.peek() {
            Some(Token::StringLit(_)) => {
                let (tok, span) = self.advance();
                if let Token::StringLit(s) = tok {
                    Ok((s, span))
                } else {
                    unreachable!()
                }
            }
            Some(tok) => Err(ParseError::expected(
                "string literal",
                &format!("`{tok}`"),
                self.cur_span(),
            )),
            None => Err(ParseError::eof(self.cur_span())),
        }
    }

    fn expect_int(&mut self) -> Result<(i64, Span), ParseError> {
        match self.peek() {
            Some(Token::IntLit(_)) => {
                let (tok, span) = self.advance();
                if let Token::IntLit(n) = tok {
                    n.parse::<i64>().map(|n| (n, span)).map_err(|_| {
                        ParseError::expected(
                            "integer within supported bound range",
                            &format!("`{n}`"),
                            span,
                        )
                    })
                } else {
                    unreachable!()
                }
            }
            Some(tok) => Err(ParseError::expected(
                "integer literal",
                &format!("`{tok}`"),
                self.cur_span(),
            )),
            None => Err(ParseError::eof(self.cur_span())),
        }
    }

    // ── Program ──────────────────────────────────────────────────────

    /// Parse a program, stopping at the first error.
    pub fn parse_program(&mut self) -> Result<Program, ParseError> {
        self.errors.clear();
        self.recovering = false;
        let (program, errors) = self.parse_program_recovering();
        if let Some(err) = errors.into_iter().next() {
            return Err(err);
        }
        Ok(program)
    }

    /// Parse a program and retain all recoverable parse diagnostics.
    pub fn parse_program_output(&mut self) -> ParseOutput {
        let (program, errors) = self.parse_program_recovering();
        ParseOutput { program, errors }
    }

    /// Parse a program with error recovery.
    ///
    /// On parse error, skips tokens until the next top-level keyword
    /// and continues parsing. Returns a partial program with all
    /// successfully parsed declarations and all accumulated errors.
    pub fn parse_program_recovering(&mut self) -> (Program, Vec<ParseError>) {
        self.errors.clear();
        self.recovering = true;
        let start = self.cur_span();
        let mut decls = Vec::new();
        while !self.at_end() {
            let pos_before = self.pos;
            match self.top_decl() {
                Ok(decl) => decls.push(decl),
                Err(err) => {
                    self.push_recovery_error(err);
                    if self.pos == pos_before && self.at_end() {
                        break;
                    }
                    decls.push(TopDecl::Error(self.recover_to_top_level()));
                }
            }
        }
        let span = if decls.is_empty() {
            start
        } else {
            start.merge(self.cur_span())
        };
        self.recovering = false;
        (Program { decls, span }, std::mem::take(&mut self.errors))
    }

    fn top_decl(&mut self) -> Result<TopDecl, ParseError> {
        match self.peek() {
            Some(Token::Module) => Ok(TopDecl::Module(self.module_decl()?)),
            Some(Token::Include) => Ok(TopDecl::Include(self.include_decl()?)),
            Some(Token::Use) => Ok(TopDecl::Use(self.use_decl()?)),
            Some(Token::Const) => Ok(TopDecl::Const(self.const_decl()?)),
            Some(Token::Fn) => Ok(TopDecl::Fn(self.fn_decl()?)),
            Some(Token::Type) => self.alias_decl(),
            Some(Token::Enum) => self.enum_decl(),
            Some(Token::Struct) => self.struct_decl(),
            Some(Token::Entity) => Ok(TopDecl::Entity(self.entity_decl()?)),
            Some(Token::Interface) => Ok(TopDecl::Interface(self.interface_decl()?)),
            Some(Token::Extern) => Ok(TopDecl::Extern(self.extern_decl()?)),
            Some(Token::System) => Ok(TopDecl::System(self.system_decl()?)),
            Some(Token::Proc) => Ok(TopDecl::Proc(self.proc_decl()?)),
            Some(Token::Program) => Ok(TopDecl::Program(self.program_decl()?)),
            Some(Token::Pred) => Ok(TopDecl::Pred(self.pred_decl()?)),
            Some(Token::Prop) => Ok(TopDecl::Prop(self.prop_decl()?)),
            Some(Token::Verify) => Ok(TopDecl::Verify(self.verify_decl()?)),
            Some(Token::Theorem) => Ok(TopDecl::Theorem(self.theorem_decl()?)),
            Some(Token::Lemma) => Ok(TopDecl::Lemma(self.lemma_decl()?)),
            Some(Token::Scene) => Ok(TopDecl::Scene(self.scene_decl()?)),
            Some(Token::Axiom) => Ok(TopDecl::Axiom(self.axiom_decl()?)),
            Some(Token::Under) => Ok(TopDecl::Under(self.under_block()?)),
            // `derived` declarations only live
            // inside entity or system bodies. Reject at the top level
            // with a hint pointing the user at the correct context.
            Some(Token::Derived) => Err(ParseError::expected_with_help(
                "top-level declaration",
                "`derived`",
                self.cur_span(),
                crate::messages::DERIVED_INVALID_SCOPE,
            )),
            // Detect invalid keywords and suggest correct syntax
            Some(Token::Name(ref name)) if name == "import" => Err(ParseError::expected_with_help(
                "top-level declaration",
                "`import`",
                self.cur_span(),
                crate::messages::HINT_IMPORT_KEYWORD,
            )),
            Some(Token::Name(ref name)) if name == "proof" => Err(ParseError::expected_with_help(
                "top-level declaration",
                "`proof`",
                self.cur_span(),
                crate::messages::HINT_PROOF_KEYWORD,
            )),
            Some(Token::Name(ref name)) if name == "field" => Err(ParseError::expected_with_help(
                "top-level declaration",
                "`field`",
                self.cur_span(),
                crate::messages::HINT_FIELD_KEYWORD_TOP,
            )),
            Some(tok) => Err(ParseError::expected(
                "top-level declaration",
                &format!("`{tok}`"),
                self.cur_span(),
            )),
            None => Err(ParseError::eof(self.cur_span())),
        }
    }

    // ── Module / Include / Use ──────────────────────────────────────

    fn module_decl(&mut self) -> Result<ModuleDecl, ParseError> {
        let item = self.module_decl_contents()?;
        self.terminator()?;
        Ok(item)
    }

    fn module_decl_contents(&mut self) -> Result<ModuleDecl, ParseError> {
        let start = self.expect(&Token::Module)?;
        let (name, end) = self.expect_name()?;

        Ok(ModuleDecl {
            name,
            span: start.merge(end),
        })
    }

    fn include_decl(&mut self) -> Result<IncludeDecl, ParseError> {
        let item = self.include_decl_contents()?;
        self.terminator()?;
        Ok(item)
    }

    fn include_decl_contents(&mut self) -> Result<IncludeDecl, ParseError> {
        let start = self.expect(&Token::Include)?;
        let (path, end) = self.expect_string()?;
        Ok(IncludeDecl {
            path,
            span: start.merge(end),
        })
    }

    fn use_decl(&mut self) -> Result<UseDecl, ParseError> {
        let item = self.use_decl_contents()?;
        self.terminator()?;
        Ok(item)
    }

    fn use_decl_contents(&mut self) -> Result<UseDecl, ParseError> {
        let start = self.expect(&Token::Use)?;
        let (module, _) = self.expect_name()?;
        self.expect(&Token::ColonColon)?;

        if let Some(star_span) = self.eat(&Token::Star) {
            let (alias, end) = if self.eat(&Token::As).is_some() {
                let (name, end) = self.expect_name()?;
                (Some(name), end)
            } else {
                (None, star_span)
            };
            return Ok(UseDecl::All {
                module,
                alias,
                span: start.merge(end),
            });
        }

        if self.eat(&Token::LBrace).is_some() {
            let items = self.comma_sep(&Token::RBrace, Parser::use_item)?;
            let end = self.expect(&Token::RBrace)?;
            return Ok(UseDecl::Items {
                module,
                items,
                span: start.merge(end),
            });
        }

        let (name, name_span) = self.expect_name()?;
        if self.eat(&Token::As).is_some() {
            let (alias, end) = self.expect_name()?;
            Ok(UseDecl::Alias {
                module,
                name,
                alias,
                span: start.merge(end),
            })
        } else {
            Ok(UseDecl::Single {
                module,
                name,
                span: start.merge(name_span),
            })
        }
    }

    fn use_item(&mut self) -> Result<UseItem, ParseError> {
        let (name, span) = self.expect_name()?;
        if self.eat(&Token::As).is_some() {
            let (alias, end) = self.expect_name()?;
            Ok(UseItem::Alias {
                name,
                alias,
                span: span.merge(end),
            })
        } else {
            Ok(UseItem::Name { name, span })
        }
    }

    // ── Constants and Functions ───────────────────────────────────────

    fn const_decl(&mut self) -> Result<ConstDecl, ParseError> {
        let item = self.const_decl_contents()?;
        self.terminator()?;
        Ok(item)
    }

    fn const_decl_contents(&mut self) -> Result<ConstDecl, ParseError> {
        let start = self.expect(&Token::Const)?;
        let (name, _) = self.expect_name()?;
        self.expect(&Token::Eq)?;
        let value = self.expr()?;
        Ok(ConstDecl {
            span: start.merge(value.span),
            name,
            visibility: Visibility::Private,
            value,
        })
    }

    fn fn_decl(&mut self) -> Result<FnDecl, ParseError> {
        let start = self.expect(&Token::Fn)?;
        let (name, _) = self.expect_name()?;
        self.expect(&Token::LParen)?;
        let params = self.comma_sep(&Token::RParen, Parser::typed_param)?;
        self.expect(&Token::RParen)?;
        self.expect(&Token::Colon)?;
        // Return type: no refinement allowed (use ensures for return constraints)
        let ret_type = self.type_ref_no_refine()?;
        self.fn_body_depth = Some(self.delimiter_depth);
        let contracts = self.contracts();
        self.fn_body_depth = None;
        let contracts = contracts?;
        // Two body forms:
        // = expr (pure, no contracts or contracts allowed)
        // { body } (imperative form with blocks, consistent with action/event)
        let body = if matches!(self.peek(), Some(Token::LBrace)) {
            self.parse_value_block(true)?
        } else {
            self.expect(&Token::Eq)?;
            let expr = self.expr()?;
            self.terminator()?;
            expr
        };
        Ok(FnDecl {
            span: start.merge(body.span),
            name,
            visibility: Visibility::Private,
            params,
            ret_type,
            contracts,
            body,
        })
    }

    fn typed_param(&mut self) -> Result<TypedParam, ParseError> {
        let (name, start) = self.expect_name()?;
        self.expect(&Token::Colon)?;
        let ty = self.type_ref()?;
        Ok(TypedParam {
            span: start.merge(ty.span),
            name,
            ty,
        })
    }

    // ── Entity Declarations ──────────────────────────────────────────

    fn entity_decl(&mut self) -> Result<EntityDecl, ParseError> {
        let start = self.expect(&Token::Entity)?;
        let (name, _) = self.expect_name()?;
        self.expect(&Token::LBrace)?;
        let mut items = Vec::new();
        while !matches!(self.peek(), Some(Token::RBrace) | None) {
            match self.entity_item() {
                Ok(item) => items.push(item),
                Err(err) if self.recovering => {
                    self.push_recovery_error(err);
                    items.push(EntityItem::Error(
                        self.recover_to_brace_item(is_entity_item_starter),
                    ));
                }
                Err(err) => return Err(err),
            }
        }
        let end = self.expect(&Token::RBrace)?;
        Ok(EntityDecl {
            name,
            visibility: Visibility::Private,
            items,
            span: start.merge(end),
        })
    }

    fn entity_item(&mut self) -> Result<EntityItem, ParseError> {
        match self.peek() {
            Some(Token::Name(name))
                if name == "identity" && self.peek_at(1) != Some(&Token::Colon) =>
            {
                let start = self.cur_span();
                self.advance();
                let (name, end) = self.expect_name()?;
                self.terminator()?;
                Ok(EntityItem::Field(FieldDecl {
                    is_identity: true,
                    name,
                    ty: crate::ast::TypeRef {
                        kind: crate::ast::TypeRefKind::Simple("identity".to_owned()),
                        span: start,
                    },
                    default: None,
                    span: start.merge(end),
                }))
            }
            Some(Token::Action) => Ok(EntityItem::Action(self.entity_action()?)),
            // `derived NAME = EXPR` declarations
            // live alongside fields and actions in the entity body.
            Some(Token::Derived) => Ok(EntityItem::Derived(self.derived_decl()?)),
            // `invariant NAME { EXPR }` declarations
            // live alongside fields, derived fields, and actions in the
            // entity body.
            Some(Token::Invariant) => Ok(EntityItem::Invariant(self.invariant_decl()?)),
            // `fsm FIELD { ROWS }` declarations live
            // on entity fields. The fsm body is a transition table; see
            // `fsm_decl` for the row syntax.
            Some(Token::Fsm) => Ok(EntityItem::Fsm(self.fsm_decl()?)),
            Some(Token::Name(ref name)) if name == "field" => {
                // Detect invalid 'field' keyword inside entity body
                Err(ParseError::expected_with_help(
                    "field declaration or `action`",
                    "`field`",
                    self.cur_span(),
                    crate::messages::HINT_FIELD_KEYWORD_ENTITY,
                ))
            }
            Some(Token::Name(_)) => Ok(EntityItem::Field(self.field_decl()?)),
            Some(tok) => Err(ParseError::expected(
                "field declaration, `action`, `derived`, `invariant`, or `fsm`",
                &format!("`{tok}`"),
                self.cur_span(),
            )),
            None => Err(ParseError::eof(self.cur_span())),
        }
    }

    /// parse an `invariant NAME { EXPR }`
    /// declaration. Per invariants take no parameters; the
    /// parser rejects parameterized forms with `INVARIANT_PARAM_REJECTED`.
    fn invariant_decl(&mut self) -> Result<InvariantDecl, ParseError> {
        let start = self.expect(&Token::Invariant)?;
        let (name, _) = self.expect_name()?;
        // reject parameter lists. The next token after
        // the name must be `{` (the body), not `(`.
        if matches!(self.peek(), Some(Token::LParen)) {
            return Err(ParseError::expected_with_help(
                "invariant body `{ ... }`",
                "`(`",
                self.cur_span(),
                crate::messages::INVARIANT_PARAM_REJECTED,
            ));
        }
        self.expect(&Token::LBrace)?;
        let body = self.expr()?;
        let end = self.expect(&Token::RBrace)?;
        Ok(InvariantDecl {
            name,
            body,
            span: start.merge(end),
        })
    }

    /// parse a `derived NAME = EXPR` declaration.
    ///
    /// The body is an arbitrary expression, so the existing expression
    /// parser handles both single-expression form (`derived x = a + b`)
    /// and block form (`derived x = { let t = a; t + b }`) for free.
    /// `` permits both.
    fn derived_decl(&mut self) -> Result<DerivedDecl, ParseError> {
        let item = self.derived_decl_contents()?;
        self.terminator()?;
        Ok(item)
    }

    fn derived_decl_contents(&mut self) -> Result<DerivedDecl, ParseError> {
        let start = self.expect(&Token::Derived)?;
        let (name, _) = self.expect_name()?;
        self.expect(&Token::Eq)?;
        let body = self.expr()?;
        let span = start.merge(body.span);
        Ok(DerivedDecl { name, body, span })
    }

    /// parse an `fsm FIELD { ROWS }` declaration.
    ///
    /// Each row in the body has the shape `@from -> @to1 | @to2 |...`.
    /// A row with no targets (`@from ->`) declares the source state
    /// terminal. Rows are not separated by punctuation; the next row
    /// is detected by the leading `@` (and the body terminates at `}`).
    ///
    /// To distinguish a terminal row followed by another row from a
    /// row with one target, the parser uses three-token lookahead at
    /// the head of the targets list: if the upcoming sequence is
    /// `@ NAME ->`, the `@NAME` belongs to the *next* row's source,
    /// not the current row's targets.
    fn fsm_decl(&mut self) -> Result<FsmDecl, ParseError> {
        let start = self.expect(&Token::Fsm)?;
        let (field, _) = self.expect_name()?;
        self.expect(&Token::LBrace)?;
        let mut rows: Vec<FsmRow> = Vec::new();
        while !matches!(self.peek(), Some(Token::RBrace)) {
            let row_start = self.cur_span();
            // Source state: @name
            self.expect(&Token::At)?;
            let (from, _) = self.expect_name()?;
            let mut row_end = self.expect(&Token::Arrow)?;
            // Target states: optional `@name (| @name)*`. We must
            // disambiguate `@from1 -> \n @from2 ->` (terminal then
            // next row) from `@from -> @t \n @from2 ->` (single
            // target then next row). Three-token lookahead: if
            // `@ NAME ->`, the `@NAME` is the next row's source.
            let next_is_target = matches!(self.peek(), Some(Token::At))
                && matches!(self.peek_at(1), Some(Token::Name(_)))
                && !matches!(self.peek_at(2), Some(Token::Arrow));
            let mut targets: Vec<String> = Vec::new();
            if next_is_target {
                self.expect(&Token::At)?;
                let (first, first_span) = self.expect_name()?;
                targets.push(first);
                row_end = first_span;
                while self.eat(&Token::Pipe).is_some() {
                    self.expect(&Token::At)?;
                    let (next_name, next_span) = self.expect_name()?;
                    targets.push(next_name);
                    row_end = next_span;
                }
            }
            self.terminator()?;
            rows.push(FsmRow {
                from,
                targets,
                span: row_start.merge(row_end),
            });
        }
        let end = self.expect(&Token::RBrace)?;
        Ok(FsmDecl {
            field,
            rows,
            span: start.merge(end),
        })
    }

    fn field_decl(&mut self) -> Result<FieldDecl, ParseError> {
        let item = self.field_decl_contents()?;
        self.terminator()?;
        Ok(item)
    }

    fn field_decl_contents(&mut self) -> Result<FieldDecl, ParseError> {
        let start = self.cur_span();
        let (name, _) = self.expect_name()?;
        self.expect(&Token::Colon)?;
        let ty = self.type_ref()?;
        let default = if self.eat(&Token::Eq).is_some() {
            Some(FieldDefault::Value(self.expr()?))
        } else if self.eat(&Token::In).is_some() {
            // in { expr, expr,... }
            self.expect(&Token::LBrace)?;
            let mut exprs = vec![self.expr()?];
            while self.eat(&Token::Comma).is_some() {
                if self.peek() == Some(&Token::RBrace) {
                    break; // trailing comma
                }
                exprs.push(self.expr()?);
            }
            self.expect(&Token::RBrace)?;
            Some(FieldDefault::In(exprs))
        } else if self.eat(&Token::Where).is_some() {
            // where predicate
            Some(FieldDefault::Where(self.expr()?))
        } else {
            None
        };
        let end_span = match &default {
            Some(FieldDefault::Value(e)) => e.span,
            Some(FieldDefault::In(es)) => es.last().map_or(ty.span, |e| e.span),
            Some(FieldDefault::Where(e)) => e.span,
            None => ty.span,
        };
        Ok(FieldDecl {
            is_identity: false,
            name,
            ty,
            default,
            span: start.merge(end_span),
        })
    }

    fn entity_action(&mut self) -> Result<EntityAction, ParseError> {
        let start = self.expect(&Token::Action)?;
        let (name, _) = self.expect_name()?;

        // Optional ref params: [params]
        let ref_params = if self.eat(&Token::LBracket).is_some() {
            let params = self.comma_sep(&Token::RBracket, Parser::param)?;
            self.expect(&Token::RBracket)?;
            params
        } else {
            Vec::new()
        };

        // Value params: (params)
        self.expect(&Token::LParen)?;
        let params = self.comma_sep(&Token::RParen, Parser::param)?;
        self.expect(&Token::RParen)?;

        let (guards, contracts) = self.operation_contracts()?;
        for contract in &contracts {
            if let Contract::Decreases { span, .. } | Contract::Invariant { span, .. } = contract {
                return Err(ParseError::general(
                    "this entity action contract clause is not yet supported",
                    *span,
                ));
            }
        }

        let (body_kind, body_span) = self.operation_body_start()?;
        let previous = self.process_body;
        self.process_body = body_kind == crate::ast::OperationBodyKind::Process;
        let result = (|| {
            let mut body = Vec::new();
            while !matches!(self.peek(), Some(Token::RBrace)) {
                let expr = self.block_item()?;
                if !matches!(
                    expr.kind,
                    ExprKind::IfElse { .. } | ExprKind::Match(..) | ExprKind::While { .. }
                ) {
                    self.terminator()?;
                }
                body.push(expr);
            }
            let end = self.expect(&Token::RBrace)?;

            Ok(EntityAction {
                body_kind,
                body_span,
                guards,
                name,
                ref_params,
                params,
                contracts,
                body,
                span: start.merge(end),
            })
        })();
        self.process_body = previous;
        result
    }

    fn param(&mut self) -> Result<Param, ParseError> {
        let mutable = self.eat(&Token::Mut).is_some();
        let (name, start) = self.expect_name()?;
        self.expect(&Token::Colon)?;
        let ty = self.type_ref()?;
        Ok(Param {
            name,
            ty: ty.clone(),
            mutable,
            span: start.merge(ty.span),
        })
    }

    fn contracts(&mut self) -> Result<Vec<Contract>, ParseError> {
        let mut contracts = Vec::new();
        loop {
            match self.peek() {
                Some(Token::Requires) => {
                    let start = self.advance().1;
                    let expr = self.expr()?;
                    contracts.push(Contract::Requires {
                        span: start.merge(expr.span),
                        expr,
                    });
                }
                Some(Token::Ensures) => {
                    let start = self.advance().1;
                    let expr = self.expr()?;
                    contracts.push(Contract::Ensures {
                        span: start.merge(expr.span),
                        expr,
                    });
                }
                Some(Token::Decreases) => {
                    let start = self.advance().1;
                    // decreases * (escape hatch)
                    if matches!(self.peek(), Some(Token::Star)) {
                        let end = self.advance().1;
                        contracts.push(Contract::Decreases {
                            measures: vec![],
                            star: true,
                            span: start.merge(end),
                        });
                    } else {
                        // decreases expr, expr,... (comma-separated measures)
                        let first = self.expr()?;
                        let mut measures = vec![first];
                        while matches!(self.peek(), Some(Token::Comma)) {
                            self.advance();
                            measures.push(self.expr()?);
                        }
                        let end = measures.last().unwrap().span;
                        contracts.push(Contract::Decreases {
                            span: start.merge(end),
                            measures,
                            star: false,
                        });
                    }
                }
                Some(Token::Invariant) => {
                    let start = self.advance().1;
                    let expr = self.expr()?;
                    contracts.push(Contract::Invariant {
                        span: start.merge(expr.span),
                        expr,
                    });
                }
                _ => break,
            }
        }
        Ok(contracts)
    }

    // ── Imperative blocks (fn body) ─────────────────────────────────

    fn parse_block(&mut self) -> Result<Expr, ParseError> {
        self.parse_value_block(false)
    }

    fn parse_value_block(&mut self, terminal_return: bool) -> Result<Expr, ParseError> {
        let start = self.expect(&Token::LBrace)?;
        let mut items = Vec::new();
        let mut discarded = false;
        while !matches!(self.peek(), Some(Token::RBrace) | None) {
            if self.peek() == Some(&Token::Return) {
                if !terminal_return {
                    return Err(ParseError::general(
                        "early or nested function returns are not yet supported",
                        self.cur_span(),
                    ));
                }
                self.advance();
                items.push(self.expr()?);
                self.terminator()?;
                discarded = false;
                break;
            }
            let mut item = match self.block_item() {
                Ok(item) => item,
                Err(err) if self.recovering => {
                    self.push_recovery_error(err);
                    let node = self.recover_to_block_item();
                    items.push(Expr {
                        span: node.span,
                        kind: ExprKind::Error(node),
                    });
                    continue;
                }
                Err(err) => return Err(err),
            };
            let complete_block = matches!(
                item.kind,
                ExprKind::While { .. } | ExprKind::IfElse { .. } | ExprKind::Match(..)
            );
            let needs_terminator = matches!(item.kind, ExprKind::VarDecl { .. })
                || matches!(&item.kind, ExprKind::Assign(..))
                || (self.process_body
                    && matches!(&item.kind, ExprKind::Let(_, body)
                    if matches!(&body.kind, ExprKind::TupleLit(items) if items.is_empty())));
            discarded = false;
            if complete_block {
                // Complete controls used as statements discard their results.
                // A final exhaustive conditional/match may still produce a value.
                if !matches!(self.peek(), Some(Token::RBrace))
                    || matches!(
                        item.kind,
                        ExprKind::While { .. }
                            | ExprKind::IfElse {
                                else_body: None,
                                ..
                            }
                    )
                {
                    Self::discard_block_value(&mut item);
                }
            } else if self.eat(&Token::Semi).is_some() {
                discarded = true;
            } else if needs_terminator || !matches!(self.peek(), Some(Token::RBrace)) {
                self.terminator()?;
                discarded = true;
            }
            items.push(item);
        }
        let end = self.expect(&Token::RBrace)?;
        let span = start.merge(end);
        if discarded || items.is_empty() {
            // Unit is the empty tuple, not an admitted/sorry value. Keeping it
            // explicit prevents the discarded expression becoming the result.
            items.push(Expr {
                kind: ExprKind::TupleLit(Vec::new()),
                span: end,
            });
        }
        if items.len() == 1 && !matches!(items[0].kind, ExprKind::VarDecl { .. }) {
            return Ok(Expr {
                kind: items.remove(0).kind,
                span,
            });
        }
        Ok(Expr {
            kind: ExprKind::Block(items),
            span,
        })
    }

    /// Make an unused control/block result explicit without dropping any
    /// expression, side effect, definedness check, or contract obligation.
    fn discard_block_value(expr: &mut Expr) {
        let unit = || Expr {
            kind: ExprKind::TupleLit(Vec::new()),
            span: expr.span,
        };
        match &mut expr.kind {
            ExprKind::IfElse {
                then_body,
                else_body,
                ..
            } => {
                Self::discard_block_value(then_body);
                if let Some(body) = else_body {
                    Self::discard_block_value(body);
                } else {
                    *else_body = Some(Box::new(unit()));
                }
            }
            ExprKind::Match(_, arms) => {
                for arm in arms {
                    Self::discard_block_value(&mut arm.body);
                }
            }
            ExprKind::Block(items) => {
                if let Some(last) = items.last_mut() {
                    Self::discard_block_value(last);
                } else {
                    items.push(unit());
                }
            }
            ExprKind::TupleLit(items) if items.is_empty() => {}
            _ => {
                let unit = unit();
                let value = std::mem::replace(expr, unit.clone());
                expr.kind = ExprKind::Block(vec![value, unit]);
            }
        }
    }

    fn operation_let_statement(&mut self) -> Result<Expr, ParseError> {
        let start = self.expect(&Token::Let)?;
        let binding = self.let_bind()?;
        let span = start.merge(binding.span);
        Ok(Expr {
            kind: ExprKind::Let(
                vec![binding],
                Box::new(Expr {
                    kind: ExprKind::TupleLit(vec![]),
                    span,
                }),
            ),
            span,
        })
    }

    fn block_item(&mut self) -> Result<Expr, ParseError> {
        match self.peek() {
            Some(Token::Let) if self.process_body => self.operation_let_statement(),
            Some(Token::Var) => self.parse_var_decl(),
            Some(Token::While) => self.parse_while(),
            _ => self.expr(),
        }
    }

    fn parse_var_decl(&mut self) -> Result<Expr, ParseError> {
        let start = self.expect(&Token::Var)?;
        let (name, _) = self.expect_name()?;
        let ty = if self.eat(&Token::Colon).is_some() {
            Some(self.type_ref()?)
        } else {
            None
        };
        self.expect(&Token::Eq)?;
        let init = self.expr()?;
        let end = init.span;
        Ok(Expr {
            kind: ExprKind::VarDecl {
                name,
                ty,
                init: Box::new(init),
            },
            span: start.merge(end),
        })
    }

    fn parse_while(&mut self) -> Result<Expr, ParseError> {
        let start = self.expect(&Token::While)?;
        let cond = self.expr()?;
        let contracts = self.contracts()?;
        let mut body = self.parse_block()?;
        Self::discard_block_value(&mut body);
        let end = body.span;
        Ok(Expr {
            kind: ExprKind::While {
                cond: Box::new(cond),
                contracts,
                body: Box::new(body),
            },
            span: start.merge(end),
        })
    }

    fn parse_if_else(&mut self) -> Result<Expr, ParseError> {
        let start = self.expect(&Token::If)?;
        let cond = self.expr()?;
        let then_body = self.parse_block()?;
        let else_body = if self.eat(&Token::Else).is_some() {
            if matches!(self.peek(), Some(Token::If)) {
                // else if...
                Some(Box::new(self.parse_if_else()?))
            } else {
                Some(Box::new(self.parse_block()?))
            }
        } else {
            None
        };
        let end = else_body.as_ref().map_or(then_body.span, |e| e.span);
        Ok(Expr {
            kind: ExprKind::IfElse {
                cond: Box::new(cond),
                then_body: Box::new(then_body),
                else_body,
            },
            span: start.merge(end),
        })
    }

    // ── Predicates and Properties ────────────────────────────────────

    fn pred_decl(&mut self) -> Result<PredDecl, ParseError> {
        let item = self.pred_decl_contents()?;
        self.terminator()?;
        Ok(item)
    }

    fn pred_decl_contents(&mut self) -> Result<PredDecl, ParseError> {
        let start = self.expect(&Token::Pred)?;
        let (name, _) = self.expect_name()?;
        self.expect(&Token::LParen)?;
        let params = self.comma_sep(&Token::RParen, Parser::param)?;
        self.expect(&Token::RParen)?;
        self.expect(&Token::Eq)?;
        let body = self.expr()?;
        Ok(PredDecl {
            span: start.merge(body.span),
            name,
            visibility: Visibility::Private,
            params,
            body,
        })
    }

    fn prop_decl(&mut self) -> Result<PropDecl, ParseError> {
        let item = self.prop_decl_contents()?;
        self.terminator()?;
        Ok(item)
    }

    fn prop_decl_contents(&mut self) -> Result<PropDecl, ParseError> {
        let start = self.expect(&Token::Prop)?;
        let (name, _) = self.expect_name()?;

        let systems = if self.eat(&Token::For).is_some() {
            let mut names = vec![];
            let (n, _) = self.declaration_ref()?;
            names.push(n);
            while self.eat(&Token::Comma).is_some() {
                let (n, _) = self.declaration_ref()?;
                names.push(n);
            }
            names
        } else {
            Vec::new()
        };

        self.expect(&Token::Eq)?;
        let body = self.expr()?;
        Ok(PropDecl {
            span: start.merge(body.span),
            name,
            visibility: Visibility::Private,
            systems,
            body,
        })
    }

    // ── Verify / Theorem / Lemma ──────────────────────────────────────

    /// Parse an `assume {... }` block on a verify/theorem/lemma construct.
    /// Items inside the block are separated by newlines or `;`. Items can be
    /// setup declarations, fairness/stutter declarations, or bare Boolean
    /// expressions interpreted as initial-state predicates by verify blocks.
    ///
    /// only stores the parsed items; normalizes them into an
    /// `AssumptionSet`. wires them into the verifier.
    fn assume_block(&mut self) -> Result<AssumeBlock, ParseError> {
        let start = self.expect(&Token::Assume)?;
        self.expect(&Token::LBrace)?;
        let items = self.assume_items_until_rbrace(start)?;
        let end = self.expect(&Token::RBrace)?;
        Ok(AssumeBlock {
            items,
            span: start.merge(end),
        })
    }

    /// Parse one or more `AssumeItem`s up to (but not consuming) the
    /// closing `}`. Stops on RBrace; emits `ASSUME_STUTTER_CONFLICT`
    /// on a single block that contains both `stutter` and `no stutter`.
    /// `surrounding_start` is the span of the enclosing keyword (`assume`
    /// or `under`) used for the diagnostic anchor.
    fn assume_items_until_rbrace(
        &mut self,
        surrounding_start: Span,
    ) -> Result<Vec<AssumeItem>, ParseError> {
        let mut items: Vec<AssumeItem> = Vec::new();
        let mut saw_stutter = false;
        let mut saw_no_stutter = false;
        while !matches!(self.peek(), Some(Token::RBrace)) {
            // Skip optional `;` separators between items.
            if matches!(self.peek(), Some(Token::RBrace)) {
                break;
            }
            // Stop on tokens that begin under-block body items
            // (theorem/lemma) so the caller can resume parsing them.
            if matches!(self.peek(), Some(Token::Theorem | Token::Lemma)) {
                break;
            }
            let item = match self.peek() {
                Some(Token::Strong) => {
                    let s = self.advance().1;
                    self.expect(&Token::Fair)?;
                    let step = self.fair_step_target()?;
                    let path = self.event_path()?;
                    let span = s.merge(path.span);
                    if step {
                        AssumeItem::FairStar {
                            strong: true,
                            path,
                            span,
                        }
                    } else {
                        AssumeItem::StrongFair { path, span }
                    }
                }
                Some(Token::Fair) => {
                    let s = self.advance().1;
                    let step = self.fair_step_target()?;
                    let path = self.event_path()?;
                    let span = s.merge(path.span);
                    if step {
                        AssumeItem::FairStar {
                            strong: false,
                            path,
                            span,
                        }
                    } else {
                        AssumeItem::Fair { path, span }
                    }
                }
                Some(Token::Stutter) => {
                    let s = self.advance().1;
                    saw_stutter = true;
                    AssumeItem::Stutter { span: s }
                }
                Some(Token::No) => {
                    let s = self.advance().1;
                    let end = self.expect(&Token::Stutter)?;
                    saw_no_stutter = true;
                    AssumeItem::NoStutter { span: s.merge(end) }
                }
                // `store name: Type[lo..hi]`
                Some(Token::Store) => AssumeItem::Store(self.store_decl()?),
                // `proc shop.fulfill[0..3]`
                Some(Token::Proc) => AssumeItem::Proc(self.proc_bound_decl()?),
                // `let name = SystemType { field: store }`
                Some(Token::Let) => AssumeItem::Let(self.let_binding_decl()?),
                // `activate {a, b} in store`
                Some(Token::Activate) => AssumeItem::Activate(self.activate_decl()?),
                Some(_) => {
                    let expr = self.expr()?;
                    let span = expr.span;
                    AssumeItem::Constraint { expr, span }
                }
                None => return Err(ParseError::eof(self.cur_span())),
            };
            self.terminator()?;
            items.push(item);
            // Allow `;` after each item.
        }
        if saw_stutter && saw_no_stutter {
            return Err(ParseError::expected_with_help(
                crate::messages::ASSUME_STUTTER_CONFLICT,
                "both `stutter` and `no stutter`",
                surrounding_start.merge(self.cur_span()),
                crate::messages::HINT_ASSUME_STUTTER_CONFLICT,
            ));
        }
        Ok(items)
    }

    /// parse `store name: Type[lo..hi]`, `store name: Type[N]`, or
    /// `store name: Type[..hi]`.
    fn store_decl(&mut self) -> Result<StoreDecl, ParseError> {
        let start = self.expect(&Token::Store)?;
        let (name, _) = self.expect_name()?;
        self.expect(&Token::Colon)?;
        let (entity_type, _) = self.declaration_ref()?;
        let (bounds, end) = self.store_bounds()?;
        Ok(StoreDecl {
            name,
            entity_type,
            lo: bounds.lo,
            hi: bounds.hi,
            span: start.merge(end),
        })
    }

    pub(super) fn store_bounds(&mut self) -> Result<(StoreBounds, Span), ParseError> {
        self.expect(&Token::LBracket)?;
        let bounds = match self.peek() {
            Some(Token::DotDot) => {
                self.expect(&Token::DotDot)?;
                let (hi, _) = self.expect_int()?;
                StoreBounds { lo: 0, hi }
            }
            Some(Token::IntLit(_)) => {
                let (lo, _) = self.expect_int()?;
                if self.eat(&Token::DotDot).is_some() {
                    if matches!(self.peek(), Some(Token::RBracket)) {
                        return Err(ParseError::expected(
                            "finite upper store bound",
                            "`]`",
                            self.cur_span(),
                        ));
                    }
                    let (hi, _) = self.expect_int()?;
                    StoreBounds { lo, hi }
                } else {
                    StoreBounds { lo, hi: lo }
                }
            }
            Some(tok) => {
                return Err(ParseError::expected(
                    "store bound (`N`, `lo..hi`, or `..hi`)",
                    &format!("`{tok}`"),
                    self.cur_span(),
                ));
            }
            None => return Err(ParseError::eof(self.cur_span())),
        };
        let end = self.expect(&Token::RBracket)?;
        Ok((bounds, end))
    }

    /// parse `proc path[lo..hi]`.
    fn proc_bound_decl(&mut self) -> Result<crate::ast::ProcBoundDecl, ParseError> {
        let start = self.expect(&Token::Proc)?;
        let path = self.event_path()?;
        self.expect(&Token::LBracket)?;
        let (lo, _) = self.expect_int()?;
        self.expect(&Token::DotDot)?;
        let (hi, _) = self.expect_int()?;
        let end = self.expect(&Token::RBracket)?;
        Ok(crate::ast::ProcBoundDecl {
            path,
            lo,
            hi,
            span: start.merge(end),
        })
    }

    /// parse `let name = SystemType { field: store,... }`.
    fn let_binding_decl(&mut self) -> Result<LetBindingDecl, ParseError> {
        let start = self.expect(&Token::Let)?;
        let (name, _) = self.expect_name()?;
        self.expect(&Token::Eq)?;
        let (system_type, _) = self.declaration_ref()?;
        self.expect(&Token::LBrace)?;
        let fields = self.comma_sep(&Token::RBrace, |p| {
            let (field_name, _) = p.expect_name()?;
            p.expect(&Token::Colon)?;
            let (store_name, _) = p.expect_name()?;
            Ok((field_name, store_name))
        })?;
        let end = self.expect(&Token::RBrace)?;
        Ok(LetBindingDecl {
            name,
            system_type,
            fields,
            span: start.merge(end),
        })
    }

    /// After `fair` (or `strong fair`): `*` adds the step target, the next
    /// enabled step of each live invocation, to start fairness (`fair* X`);
    /// without it the assumption is start fairness alone (`fair X`). The retired selector words
    /// `admit` and `continue` before an operation path are rejected with
    /// their replacement; a path whose first segment is spelled that way
    /// (`fair admit::run`, `fair admit.run`) stays an ordinary path.
    fn fair_step_target(&mut self) -> Result<bool, ParseError> {
        if self.eat(&Token::Star).is_some() {
            return Ok(true);
        }
        if let Some(Token::Name(word)) = self.peek() {
            let help = match word.as_str() {
                "admit" => crate::messages::FAIR_ADMIT_RETIRED,
                "continue" => crate::messages::FAIR_CONTINUE_RETIRED,
                _ => return Ok(false),
            };
            if matches!(self.peek_at(1), Some(Token::Name(_))) {
                return Err(ParseError::expected_with_help(
                    "an operation path or `*`",
                    &format!("`{word}`"),
                    self.cur_span(),
                    help,
                ));
            }
        }
        Ok(false)
    }

    /// Parse an event path for use inside `assume { fair PATH }`. PATH is
    /// one or more identifiers separated by `::` (type-level) or `.`
    /// (instance-level). The separators are kept, so the resolver can tell
    /// `Billing::charge` (the `Billing` system's operation) from
    /// `billing.charge` (the bound instance's) even when one name denotes
    /// both a system type and an instance.
    fn event_path(&mut self) -> Result<EventPath, ParseError> {
        let (first, start) = self.expect_name()?;
        let mut segments = vec![first];
        let mut separators = Vec::new();
        let mut end = start;
        loop {
            let separator = if self.eat(&Token::ColonColon).is_some() {
                PathSeparator::Qualified
            } else if self.eat(&Token::Dot).is_some() {
                PathSeparator::Member
            } else {
                break;
            };
            let (seg, seg_span) = self.expect_name()?;
            segments.push(seg);
            separators.push(separator);
            end = seg_span;
        }
        Ok(EventPath {
            segments,
            separators,
            span: start.merge(end),
        })
    }

    /// parse a single `by L` lemma reference.
    /// Mirrors `event_path` — accepts a multi-segment path of one or
    /// more `::`-separated identifiers (`name`, `Mod::name`, etc.).
    /// The resolve pass routes the segments through `env.decls` for
    /// module-aware lookup.
    fn by_lemma_ref(&mut self) -> Result<ByLemmaRef, ParseError> {
        let (first, start) = self.expect_name()?;
        let mut segments = vec![first];
        let mut end = start;
        while self.eat(&Token::ColonColon).is_some() {
            let (seg, seg_span) = self.expect_name()?;
            segments.push(seg);
            end = seg_span;
        }
        Ok(ByLemmaRef {
            segments,
            span: start.merge(end),
        })
    }

    /// verify blocks no longer use `for System[0..N]`.
    /// Stores and let bindings live inside the assume block.
    fn verify_decl(&mut self) -> Result<VerifyDecl, ParseError> {
        let start = self.expect(&Token::Verify)?;
        let (name, _) = self.expect_name()?;

        // Optional depth: `verify name [depth: N] {... }`
        let depth = if self.eat(&Token::LBracket).is_some() {
            let (key, _) = self.expect_name()?;
            if key != "depth" {
                return Err(ParseError::expected(
                    "`depth`",
                    &format!("`{key}`"),
                    self.cur_span(),
                ));
            }
            self.expect(&Token::Colon)?;
            let val = match self.peek() {
                Some(Token::IntLit(_)) => {
                    let (Token::IntLit(n), span) = self.advance() else {
                        unreachable!()
                    };
                    n.parse::<usize>().map_err(|_| {
                        ParseError::expected("non-negative integer", &format!("`{n}`"), span)
                    })?
                }
                Some(tok) => {
                    return Err(ParseError::expected(
                        "non-negative integer",
                        &format!("`{tok}`"),
                        self.cur_span(),
                    ));
                }
                None => return Err(ParseError::eof(self.cur_span())),
            };
            self.expect(&Token::RBracket)?;
            Some(val)
        } else {
            None
        };

        // Reject legacy `for System[0..N]` with a migration diagnostic.
        if matches!(self.peek(), Some(Token::For)) {
            return Err(ParseError::expected_with_help(
                "`{`",
                "`for`",
                self.cur_span(),
                crate::messages::FOR_SYSTEM_REMOVED,
            ));
        }

        self.expect(&Token::LBrace)?;
        // Optional `assume {... }` block immediately after the body brace.
        let assume_block = if matches!(self.peek(), Some(Token::Assume)) {
            Some(self.assume_block()?)
        } else {
            None
        };
        let mut asserts = Vec::new();
        let mut returns = Vec::new();
        while !matches!(self.peek(), Some(Token::RBrace)) {
            match self.peek() {
                Some(Token::Assert) if self.at_return_claim() => {
                    let start = self.advance().1;
                    self.advance();
                    let path = self.event_path()?;
                    let span = start.merge(path.span);
                    returns.push(ReturnClaim { path, span });
                    self.terminator()?;
                }
                Some(Token::Assert) => {
                    self.advance();
                    asserts.push(self.expr()?);
                    self.terminator()?;
                }
                Some(tok) => {
                    return Err(ParseError::expected_with_help(
                        "`assert` or `}`",
                        &format!("`{tok}`"),
                        self.cur_span(),
                        crate::messages::HINT_VERIFY_BODY,
                    ));
                }
                None => return Err(ParseError::eof(self.cur_span())),
            }
        }
        let end = self.expect(&Token::RBrace)?;
        Ok(VerifyDecl {
            name,
            depth,
            assume_block,
            asserts,
            returns,
            span: start.merge(end),
        })
    }

    /// `assert returns P` where `P` starts with a name: a return claim. Any
    /// other use of `returns` after `assert` (`assert returns;`,
    /// `assert returns == x;`) is an ordinary expression naming `returns`.
    fn at_return_claim(&self) -> bool {
        matches!(self.peek_at(1), Some(Token::Name(word)) if word == "returns")
            && matches!(self.peek_at(2), Some(Token::Name(_)))
    }

    fn theorem_decl(&mut self) -> Result<TheoremDecl, ParseError> {
        let start = self.expect(&Token::Theorem)?;
        let (name, _) = self.expect_name()?;

        // Check for expression form: theorem name = expr [by "file"]
        if self.eat(&Token::Eq).is_some() {
            let body_expr = self.expr()?;
            let by_file = if self.eat(&Token::By).is_some() {
                let (file, _) = self.expect_string()?;
                Some(file)
            } else {
                None
            };
            let end = self.terminator()?;
            return Ok(TheoremDecl {
                name,
                systems: vec![],
                assume_block: None,
                invariants: vec![],
                shows: vec![body_expr],
                by_file,
                by_lemmas: vec![],
                span: start.merge(end),
            });
        }

        // Block form: theorem name for System, System2 [invariant...] { show... }
        self.expect(&Token::For)?;

        let mut systems = vec![];
        let (n, _) = self.declaration_ref()?;
        systems.push(n);
        while self.eat(&Token::Comma).is_some() {
            let (n, _) = self.declaration_ref()?;
            systems.push(n);
        }

        let mut invariants = Vec::new();
        while matches!(self.peek(), Some(Token::Invariant)) {
            self.advance();
            invariants.push(self.expr()?);
        }

        self.expect(&Token::LBrace)?;
        // Optional `assume {... }` block immediately after the body brace.
        let assume_block = if matches!(self.peek(), Some(Token::Assume)) {
            Some(self.assume_block()?)
        } else {
            None
        };
        let mut shows = Vec::new();
        let mut by_lemmas: Vec<ByLemmaRef> = Vec::new();
        while !matches!(self.peek(), Some(Token::RBrace)) {
            match self.peek() {
                Some(Token::Show) => {
                    self.advance();
                    shows.push(self.expr()?);
                    self.terminator()?;
                }
                Some(Token::By) => {
                    // `by L1, Mod::L2,...` lemma
                    // references. Each entry is a multi-segment path
                    // (qualified or bare). `by "file"` (external proof)
                    // is restricted to the expression form
                    // `theorem name = expr by "file"`.
                    self.advance();
                    by_lemmas.push(self.by_lemma_ref()?);
                    while self.eat(&Token::Comma).is_some() {
                        by_lemmas.push(self.by_lemma_ref()?);
                    }
                    self.terminator()?;
                }
                Some(Token::Assert) => {
                    return Err(ParseError::expected_with_help(
                        "`show` or `}`",
                        "`assert`",
                        self.cur_span(),
                        crate::messages::HINT_THEOREM_BODY,
                    ));
                }
                Some(tok) => {
                    return Err(ParseError::expected_with_help(
                        "`show` or `}`",
                        &format!("`{tok}`"),
                        self.cur_span(),
                        crate::messages::HINT_THEOREM_BODY_SHOW,
                    ));
                }
                None => return Err(ParseError::eof(self.cur_span())),
            }
        }
        let end = self.expect(&Token::RBrace)?;
        Ok(TheoremDecl {
            name,
            systems,
            assume_block,
            invariants,
            shows,
            by_file: None,
            by_lemmas,
            span: start.merge(end),
        })
    }

    fn axiom_decl(&mut self) -> Result<AxiomDecl, ParseError> {
        let item = self.axiom_decl_contents()?;
        self.terminator()?;
        Ok(item)
    }

    fn axiom_decl_contents(&mut self) -> Result<AxiomDecl, ParseError> {
        let start = self.expect(&Token::Axiom)?;
        let (name, _) = self.expect_name()?;
        self.expect(&Token::Eq)?;
        let body = self.expr()?;
        let by_file = if self.eat(&Token::By).is_some() {
            let (file, _) = self.expect_string()?;
            Some(file)
        } else {
            None
        };
        let end = body.span;
        Ok(AxiomDecl {
            name,
            body,
            by_file,
            span: start.merge(end),
        })
    }

    fn lemma_decl(&mut self) -> Result<LemmaDecl, ParseError> {
        let start = self.expect(&Token::Lemma)?;
        let (name, _) = self.expect_name()?;
        self.expect(&Token::LBrace)?;
        // Optional `assume {... }` block immediately after the body brace.
        let assume_block = if matches!(self.peek(), Some(Token::Assume)) {
            Some(self.assume_block()?)
        } else {
            None
        };
        let mut body = Vec::new();
        while !matches!(self.peek(), Some(Token::RBrace)) {
            body.push(self.expr()?);
            self.terminator()?;
        }
        let end = self.expect(&Token::RBrace)?;
        Ok(LemmaDecl {
            name,
            assume_block,
            body,
            span: start.merge(end),
        })
    }

    // ── Under Blocks ( / ) ─────────────────────────────

    /// / + (Variant A): parse an `under {... }`
    /// block. Body items: zero or more assumption items (`fair`,
    /// `strong fair`, `stutter`, `no stutter`) followed by zero or
    /// more theorem/lemma declarations. Order between assumption items
    /// and theorems/lemmas is parser-tolerant — the linter recommends
    /// assumption items first.
    ///
    /// Rejects `verify` blocks inside the under block () with
    /// `UNDER_VERIFY_NOT_ALLOWED`.
    fn under_block(&mut self) -> Result<UnderBlock, ParseError> {
        let start = self.expect(&Token::Under)?;
        self.expect(&Token::LBrace)?;
        let mut items: Vec<AssumeItem> = Vec::new();
        let mut theorems: Vec<TheoremDecl> = Vec::new();
        let mut lemmas: Vec<LemmaDecl> = Vec::new();
        loop {
            // Skip optional `;` separators between any items.
            match self.peek() {
                Some(Token::RBrace) => break,
                None => return Err(ParseError::eof(self.cur_span())),
                Some(Token::Theorem) => {
                    theorems.push(self.theorem_decl()?);
                }
                Some(Token::Lemma) => {
                    lemmas.push(self.lemma_decl()?);
                }
                Some(Token::Verify) => {
                    return Err(ParseError::expected_with_help(
                        crate::messages::UNDER_VERIFY_NOT_ALLOWED,
                        "`verify`",
                        self.cur_span(),
                        crate::messages::HINT_UNDER_VERIFY_NOT_ALLOWED,
                    ));
                }
                Some(Token::Fair | Token::Strong | Token::Stutter | Token::No) => {
                    let new_items = self.assume_items_until_rbrace(start)?;
                    items.extend(new_items);
                }
                Some(tok) => {
                    return Err(ParseError::expected(
                        "assumption item, `theorem`, `lemma`, or `}`",
                        &format!("`{tok}`"),
                        self.cur_span(),
                    ));
                }
            }
        }
        let end = self.expect(&Token::RBrace)?;
        Ok(UnderBlock {
            items,
            theorems,
            lemmas,
            span: start.merge(end),
        })
    }

    // ── Scene Declarations ───────────────────────────────────────────

    /// scene blocks no longer use `for System`.
    /// Stores and let bindings live inside given blocks.
    fn scene_decl(&mut self) -> Result<SceneDecl, ParseError> {
        let start = self.expect(&Token::Scene)?;
        let (name, _) = self.expect_name()?;

        // Reject legacy `for System` with migration diagnostic.
        if matches!(self.peek(), Some(Token::For)) {
            return Err(ParseError::expected_with_help(
                "`{`",
                "`for`",
                self.cur_span(),
                crate::messages::FOR_SYSTEM_REMOVED,
            ));
        }

        self.expect(&Token::LBrace)?;
        let mut items = Vec::new();
        while !matches!(self.peek(), Some(Token::RBrace) | None) {
            match self.scene_item() {
                Ok(item) => items.push(item),
                Err(err) if self.recovering => {
                    self.push_recovery_error(err);
                    items.push(SceneItem::Error(
                        self.recover_to_brace_item(is_scene_item_starter),
                    ));
                }
                Err(err) => return Err(err),
            }
        }
        let end = self.expect(&Token::RBrace)?;
        Ok(SceneDecl {
            name,
            items,
            span: start.merge(end),
        })
    }

    /// scene items support given/when/then blocks
    /// with the new store/let/activate/instance-qualified syntax.
    fn scene_item(&mut self) -> Result<SceneItem, ParseError> {
        match self.peek() {
            Some(Token::Given) => {
                let start = self.advance().1;
                if matches!(self.peek(), Some(Token::LBrace)) {
                    self.advance();
                    let mut items = Vec::new();
                    while !matches!(self.peek(), Some(Token::RBrace) | None) {
                        match self.given_item() {
                            Ok(item) => items.push(item),
                            Err(err) if self.recovering => {
                                self.push_recovery_error(err);
                                items.push(GivenItem::Error(
                                    self.recover_to_brace_item(is_given_item_starter),
                                ));
                            }
                            Err(err) => return Err(err),
                        }
                    }
                    let end = self.expect(&Token::RBrace)?;
                    Ok(SceneItem::GivenBlock {
                        items,
                        span: start.merge(end),
                    })
                } else {
                    // Inline given: given store/let/let x = one Entity
                    let item = self.given_item()?;
                    let end_span = match &item {
                        GivenItem::EntityBinding { span, .. }
                        | GivenItem::Store(StoreDecl { span, .. })
                        | GivenItem::Let(LetBindingDecl { span, .. })
                        | GivenItem::Activate(ActivateDecl { span, .. })
                        | GivenItem::Constraint { span, .. }
                        | GivenItem::Error(crate::ast::ErrorNode { span, .. }) => *span,
                    };
                    Ok(SceneItem::GivenBlock {
                        items: vec![item],
                        span: start.merge(end_span),
                    })
                }
            }
            Some(Token::When) => {
                let start = self.advance().1;
                if matches!(self.peek(), Some(Token::LBrace)) {
                    self.advance();
                    let mut items = Vec::new();
                    while !matches!(self.peek(), Some(Token::RBrace) | None) {
                        match self.when_item() {
                            Ok(item) => items.push(item),
                            Err(err) if self.recovering => {
                                self.push_recovery_error(err);
                                items.push(WhenItem::Error(
                                    self.recover_to_brace_item(is_when_item_starter),
                                ));
                            }
                            Err(err) => return Err(err),
                        }
                    }
                    let end = self.expect(&Token::RBrace)?;
                    Ok(SceneItem::WhenBlock {
                        items,
                        span: start.merge(end),
                    })
                } else {
                    // when assume expr
                    self.expect(&Token::Assume)?;
                    let expr = self.expr()?;
                    self.terminator()?;
                    Ok(SceneItem::WhenAssume {
                        span: start.merge(expr.span),
                        expr,
                    })
                }
            }
            Some(Token::Then) => {
                let start = self.advance().1;
                if matches!(self.peek(), Some(Token::LBrace)) {
                    self.advance();
                    let mut items = Vec::new();
                    while !matches!(self.peek(), Some(Token::RBrace) | None) {
                        match self.then_item() {
                            Ok(item) => items.push(item),
                            Err(err) if self.recovering => {
                                self.push_recovery_error(err);
                                let node = self.recover_to_block_item();
                                items.push(ThenItem {
                                    span: node.span,
                                    expr: Expr {
                                        span: node.span,
                                        kind: ExprKind::Error(node),
                                    },
                                });
                            }
                            Err(err) => return Err(err),
                        }
                    }
                    let end = self.expect(&Token::RBrace)?;
                    Ok(SceneItem::ThenBlock {
                        items,
                        span: start.merge(end),
                    })
                } else {
                    self.expect(&Token::Assert)?;
                    let expr = self.expr()?;
                    self.terminator()?;
                    Ok(SceneItem::ThenAssert {
                        span: start.merge(expr.span),
                        expr,
                    })
                }
            }
            Some(tok) => Err(ParseError::expected_with_help(
                "`given`, `when`, or `then`",
                &format!("`{tok}`"),
                self.cur_span(),
                crate::messages::HINT_SCENE_BODY_STRUCTURE,
            )),
            None => Err(ParseError::eof(self.cur_span())),
        }
    }

    /// parse a single given item. Supports:
    /// - `store name: Type[lo..hi]`
    /// - `let name = SystemType { field: store }` (system instantiation)
    /// - `let name = one Entity [in store] [where cond]` (entity binding)
    /// - `activate {instances} in store`
    /// - expression (constraint)
    fn given_item(&mut self) -> Result<GivenItem, ParseError> {
        let item = self.given_item_contents()?;
        self.terminator()?;
        Ok(item)
    }

    fn given_item_contents(&mut self) -> Result<GivenItem, ParseError> {
        match self.peek() {
            Some(Token::Store) => Ok(GivenItem::Store(self.store_decl()?)),
            Some(Token::Activate) => Ok(GivenItem::Activate(self.activate_decl()?)),
            Some(Token::Let) => {
                let start = self.cur_span();
                self.advance();
                let (name, _) = self.expect_name()?;
                self.expect(&Token::Eq)?;

                // Check if this is `one Entity` (entity binding) or
                // `SystemType {... }` (system instantiation).
                if matches!(self.peek(), Some(Token::One)) {
                    self.advance();
                    let (entity_type, _) = self.declaration_ref()?;
                    // Optional `in store_name`
                    let store_name = if self.eat(&Token::In).is_some() {
                        let (sn, _) = self.expect_name()?;
                        Some(sn)
                    } else {
                        None
                    };
                    let condition = if self.eat(&Token::Where).is_some() {
                        Some(self.expr()?)
                    } else {
                        None
                    };
                    let end_span = condition
                        .as_ref()
                        .map_or_else(|| self.cur_span(), |e| e.span);
                    Ok(GivenItem::EntityBinding {
                        name,
                        entity_type,
                        store_name,
                        condition,
                        span: start.merge(end_span),
                    })
                } else {
                    // System instantiation: `let name = SystemType { field: store }`
                    let (system_type, _) = self.declaration_ref()?;
                    self.expect(&Token::LBrace)?;
                    let fields = self.comma_sep(&Token::RBrace, |p| {
                        let (field_name, _) = p.expect_name()?;
                        p.expect(&Token::Colon)?;
                        let (store_name, _) = p.expect_name()?;
                        Ok((field_name, store_name))
                    })?;
                    let end = self.expect(&Token::RBrace)?;
                    Ok(GivenItem::Let(LetBindingDecl {
                        name,
                        system_type,
                        fields,
                        span: start.merge(end),
                    }))
                }
            }
            _ => {
                // Constraint expression
                let expr = self.expr()?;
                let span = expr.span;
                Ok(GivenItem::Constraint { expr, span })
            }
        }
    }

    /// parse `activate {instances} in store`.
    fn activate_decl(&mut self) -> Result<ActivateDecl, ParseError> {
        let start = match self.peek() {
            Some(Token::Activate) => self.advance().1,
            _ => {
                return Err(ParseError::expected(
                    "`activate`",
                    &format!(
                        "`{}`",
                        self.peek()
                            .map_or_else(|| "EOF".to_owned(), ToString::to_string)
                    ),
                    self.cur_span(),
                ))
            }
        };
        self.expect(&Token::LBrace)?;
        let instances = self.comma_sep(&Token::RBrace, |p| {
            let (name, _) = p.expect_name()?;
            Ok(name)
        })?;
        self.expect(&Token::RBrace)?;
        self.expect(&Token::In)?;
        let (store_name, end) = self.expect_name()?;
        Ok(ActivateDecl {
            instances,
            store_name,
            span: start.merge(end),
        })
    }

    fn parse_when_call_parts(&mut self) -> Result<WhenCallParts, ParseError> {
        let (instance, start) = self.expect_name()?;
        self.expect(&Token::Dot)?;
        let (command, _) = self.expect_name()?;
        self.expect(&Token::LParen)?;
        let args = self.comma_sep(&Token::RParen, Parser::invoc_arg)?;
        let mut end = self.expect(&Token::RParen)?;
        let card = if self.eat(&Token::LBrace).is_some() {
            let parsed = match self.peek() {
                Some(Token::One) => {
                    self.advance();
                    "one".to_owned()
                }
                Some(Token::Lone) => {
                    self.advance();
                    "lone".to_owned()
                }
                Some(Token::Some) => {
                    self.advance();
                    "some".to_owned()
                }
                Some(Token::No) => {
                    self.advance();
                    "no".to_owned()
                }
                Some(Token::IntLit(_)) => {
                    let (value, _) = self.expect_int()?;
                    value.to_string()
                }
                Some(tok) => {
                    return Err(ParseError::expected(
                        "scene action cardinality (`one`, `lone`, `some`, `no`, or integer)",
                        &format!("`{tok}`"),
                        self.cur_span(),
                    ));
                }
                None => return Err(ParseError::eof(self.cur_span())),
            };
            end = self.expect(&Token::RBrace)?;
            Some(parsed)
        } else {
            None
        };
        Ok((instance, command, args, card, start.merge(end)))
    }

    /// when items use instance-qualified calls.
    /// `instance.command(args)`, `let x = instance.command(args)`, or `assume expr`.
    fn when_item(&mut self) -> Result<WhenItem, ParseError> {
        let item = self.when_item_contents()?;
        self.terminator()?;
        Ok(item)
    }

    fn when_item_contents(&mut self) -> Result<WhenItem, ParseError> {
        match self.peek() {
            Some(Token::Assume) => {
                let start = self.advance().1;
                let expr = self.expr()?;
                Ok(WhenItem::Assume {
                    span: start.merge(expr.span),
                    expr,
                })
            }
            Some(Token::Let) => {
                let start = self.advance().1;
                let (name, _) = self.expect_name()?;
                self.expect(&Token::Eq)?;
                let (instance, command, args, card, span) = self.parse_when_call_parts()?;
                Ok(WhenItem::LetCall {
                    name,
                    instance,
                    command,
                    args,
                    card,
                    span: start.merge(span),
                })
            }
            Some(Token::Name(_)) => {
                let (instance, command, args, card, span) = self.parse_when_call_parts()?;
                Ok(WhenItem::InstanceCall {
                    instance,
                    command,
                    args,
                    card,
                    span,
                })
            }
            Some(tok) => Err(ParseError::expected(
                "instance-qualified call, `let` binding, or `assume`",
                &format!("`{tok}`"),
                self.cur_span(),
            )),
            None => Err(ParseError::eof(self.cur_span())),
        }
    }

    fn invoc_arg(&mut self) -> Result<InvocArg, ParseError> {
        match self.peek() {
            Some(Token::At) => {
                let start = self.advance().1;
                let (name, end) = self.expect_name()?;
                Ok(InvocArg::State {
                    name,
                    span: start.merge(end),
                })
            }
            Some(Token::DoubleLit(_)) => {
                let (tok, span) = self.advance();
                if let Token::DoubleLit(v) = tok {
                    Ok(InvocArg::Real { value: v, span })
                } else {
                    unreachable!()
                }
            }
            Some(Token::FloatLit(_)) => {
                let (tok, span) = self.advance();
                if let Token::FloatLit(v) = tok {
                    Ok(InvocArg::Float { value: v, span })
                } else {
                    unreachable!()
                }
            }
            Some(Token::StringLit(_)) => {
                let (value, span) = self.expect_string()?;
                Ok(InvocArg::Str { value, span })
            }
            Some(Token::Name(_)) => {
                let (first, start) = self.expect_name()?;
                if self.eat(&Token::Dot).is_some() {
                    let (field, end) = self.expect_name()?;
                    Ok(InvocArg::Field {
                        obj: first,
                        field,
                        span: start.merge(end),
                    })
                } else {
                    Ok(InvocArg::Simple {
                        name: first,
                        span: start,
                    })
                }
            }
            Some(
                Token::IntLit(_)
                | Token::True
                | Token::False
                | Token::Not
                | Token::Minus
                | Token::LParen
                | Token::Choose
                | Token::If
                | Token::Match
                | Token::Let,
            ) => {
                let expr = self.expr()?;
                Ok(InvocArg::Expr {
                    span: expr.span,
                    expr,
                })
            }
            Some(tok) => Err(ParseError::expected(
                "invocation argument",
                &format!("`{tok}`"),
                self.cur_span(),
            )),
            None => Err(ParseError::eof(self.cur_span())),
        }
    }

    fn then_item(&mut self) -> Result<ThenItem, ParseError> {
        let item = self.then_item_contents()?;
        self.terminator()?;
        Ok(item)
    }

    fn then_item_contents(&mut self) -> Result<ThenItem, ParseError> {
        let start = self.expect(&Token::Assert)?;
        let expr = self.expr()?;
        Ok(ThenItem {
            span: start.merge(expr.span),
            expr,
        })
    }

    // ── Generic helpers ──────────────────────────────────────────────

    pub(super) fn prev_span(&self) -> Span {
        if self.pos > 0 {
            self.tokens[self.pos - 1].1
        } else {
            Span { start: 0, end: 0 }
        }
    }

    pub(super) fn comma_sep<T>(
        &mut self,
        end: &Token,
        mut f: impl FnMut(&mut Self) -> Result<T, ParseError>,
    ) -> Result<Vec<T>, ParseError> {
        let mut items = Vec::new();
        if self.peek() == Some(end) {
            return Ok(items);
        }
        items.push(f(self)?);
        while self.eat(&Token::Comma).is_some() {
            items.push(f(self)?);
        }
        Ok(items)
    }
}

#[cfg(test)]
mod tests;

# Grammar and lexical pipeline

A language grammar is the single source for both productions and lexical
rules. `GrammarTokenizer` reads the notation, `GrammarParser` creates the
syntax tree and ordered `LexicalSpecification`, and `StandardNotation` lowers
the productions for parser engines.

```bnf
> Program

lexical {
    keyword BEGIN = insensitive("begin");
    token IDENTIFIER = /[A-Za-z_][A-Za-z0-9_]*/;
    symbol ASSIGN = ":=";
    trivia WHITESPACE = /\s+/;
    trivia LINE_COMMENT = lineComment("//");
    trivia BLOCK_COMMENT = blockComment("/*", "*/");
}

Program ::= BEGIN IDENTIFIER ASSIGN IDENTIFIER;
```

The four declarators establish stable priority and channel semantics:

- `keyword` is a significant literal with priority 0.
- `symbol` is a significant literal with priority 1.
- `token` is a significant pattern with priority 2.
- `trivia` is retained losslessly but omitted from parser input.

Maximal munch wins first; priority and declaration order resolve equal-length
matches. Structured comment rules avoid regex assertions and allow scanners to
report unterminated comments precisely.

`insensitive("...")` is an explicit literal matcher for languages such as
Pascal. It remains readable, participates in the same keyword priority rules,
and does not require a duplicated language-specific keyword table.

`Lexer.GrammarDrivenLexer` consumes the specification directly. It publishes
UTF-16 ranges, significant tokens, retained trivia, and diagnostics, and it
conforms to `RestartableLexer`. `GrammarIncrementalTokenizer` therefore adds
restart-and-converge reuse without a language-specific scanner adapter.

## Language-kit rule

A language kit should contain its grammar resource, typed projections,
semantics, formatting, and optional compiler services. It should not contain a
second grammar-definition parser, handwritten copies of declared lexical
rules, or its own restart-and-converge algorithm. A necessary exception must
be documented as a missing shared capability and covered by differential tests.

PL/0 is the reference conformance fixture for this rule. New kits, including
Pascal, should begin with the same pipeline.


## Compiling a language kit's grammar source

Use `try Grammar.compile(source: text)` for the shared grammar notation. This
runs `GrammarParser`, rejects its positioned diagnostics, and lowers EBNF once
through `StandardNotation`. The returned `Grammar` retains the syntax tree,
ordered productions, generated nonterminals, lexical declarations and matcher
map. The `gen`, `bnf`, `ebnf` and `wsn` import initializers delegate to this checked
path; malformed input now throws `GrammarSourceCompilationError` instead of
returning a recovered partial grammar. Compilation does not print diagnostics:
clients decide how to show the error's structured `diagnostics`.

When projecting terminals into a kit's token vocabulary, use
`grammar.significantTokenName(for: terminal)`. It excludes trivia and resolves
identical matcher aliases by lexical priority and then declaration order (the
lexer's precedence), rather than dictionary order. A literal without a significant
declaration returns `nil`; whether such literals are allowed is the consumer's policy.

PL/0 and Pascal use this pipeline. Each kit still owns its artifact identity,
production IDs and language-specific validation. PL/0 checks its typed token and
nonterminal bindings; Pascal checks that all significant token declarations are
used. Grammar does not import either kit or any editor/parser engine. This keeps
notation changes in one place without adding another language-tooling abstraction.

## Token-name parser configuration

After checked source compilation, `try grammar.tokenNameGrammar()` creates an
immutable `TokenNameGrammar`. Its terminal values are lexical rule **names**
(`IDENTIFIER`, `PLUS`), rather than matcher values (`/[a-z]+/`, `"+"`). Use it
when the parser consumes an already-classified token stream:

```swift
let compiled = try Grammar.compile(source: source)
let configuration = try compiled.tokenNameGrammar()
let runtime = configuration.runtimeGrammar()
```

The projection retains production order, duplicate productions, empty RHSs,
start symbol and generated nonterminal names. IDs use the existing kit convention
`p<zero-based ordinal>:<goal>`. Lexical aliases resolve through
`significantTokenName(for:)`: priority first, then declaration order. An unbound
terminal or an unlowered metasymbol throws `TokenNameProjectionError` carrying
the production and original symbol; the projection never invents token names.

`runtimeGrammar()` materializes a fresh mutable Grammar with token-name string
terminals and no matcher dictionary, matching the existing PL/0 and Pascal
runtime convention. It does not reparse the source or perform normalization.
Lexical specifications, generated-nonterminal metadata, source fingerprints and
language validation stay on their existing artifacts. This deliberately small
configuration is separate from matcher-based `GrammarNormalizedModel` analysis.

PL/0 retains typed binding validation and a computed typed production view.
Pascal retains unused-significant-token validation and exposes its production
and symbol spellings as aliases to `TokenNameProduction` and `TokenNameSymbol`.
Both kits store this configuration once and use its shared runtime conversion;
neither maintains its own reverse conversion from compatibility productions.

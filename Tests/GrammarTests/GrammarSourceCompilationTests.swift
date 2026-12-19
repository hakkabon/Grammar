import Testing
@testable import Grammar

@Suite("Checked grammar-source compilation")
struct GrammarSourceCompilationTests {
    private let source = #"""
    lexical {
        token NAME = /[a-z]+/;
        symbol COMMA = ",";
        trivia SPACE = /\s+/;
    }
    List ::= NAME { COMMA NAME };
    """#

    @Test func preservesLoweringOrderAndLexicalMetadata() throws {
        let parser = GrammarParser(grammar: source, reportsDiagnostics: false)
        let syntax = parser.parse()
        let lowered = StandardNotation().rewriteToStandardNotation(syntax: syntax)
        let compiled = try Grammar.compile(source: source)
        let imported = try Grammar(gen: source)
        #expect(compiled.productions == lowered.0)
        #expect(compiled.start.name == lowered.start)
        #expect(compiled.generatedNonTerminals == lowered.1)
        #expect(compiled.lexicalSpecification == parser.lexicalSpecification)
        #expect(compiled.lexicalTokens == lowered.lexical)
        #expect(imported.productions == compiled.productions)
        #expect(!compiled.generatedNonTerminals.isEmpty)
        for production in compiled.productions {
            for symbol in production.rule {
                if case .terminal(let terminal) = symbol {
                    #expect(compiled.significantTokenName(for: terminal) != nil)
                }
            }
        }
    }

    @Test func rejectsRecoveredSourceWithPositionedDiagnostics() throws {
        let malformed = "List ::= ( ;"
        do {
            _ = try Grammar.compile(source: malformed)
            Issue.record("Recovered grammar must not compile")
        } catch let error as GrammarSourceCompilationError {
            #expect(!error.diagnostics.isEmpty)
            #expect(error.diagnostics.first?.location.line == 1)
            #expect(!error.description.isEmpty)
        }
        #expect(throws: GrammarSourceCompilationError.self) {
            try Grammar(gen: malformed)
        }
    }

    @Test func aliasesResolveInLexicalDeclarationOrder() throws {
        let grammar = try Grammar.compile(source: #"""
        lexical {
            symbol FIRST = "+";
            symbol SECOND = "+";
            trivia SPACE = /\s+/;
        }
        Sum ::= FIRST;
        """#)
        let terminal = try #require(grammar.lexicalTokens["SECOND"])
        #expect(grammar.significantTokenName(for: terminal) == "FIRST")
        #expect(grammar.significantTokenName(for: Terminal(string: "unbound")) == nil)
    }

    @Test func aliasPriorityMatchesLexerPrecedence() throws {
        let grammar = try Grammar.compile(source: #"""
        lexical {
            symbol EARLIER = "+";
            keyword PREFERRED = "+";
        }
        Sum ::= EARLIER;
        """#)
        let terminal = try #require(grammar.lexicalTokens["EARLIER"])
        #expect(grammar.significantTokenName(for: terminal) == "PREFERRED")
    }

    @Test func notationImportsShareCompilationAndPreserveExplicitStart() throws {
        let source = "First ::= \"a\"; Second ::= \"b\";"
        let imports = [try Grammar(bnf: source, start: "Second"),
                       try Grammar(ebnf: source, start: "Second"),
                       try Grammar(wsn: source, start: "Second")]
        let compiled = try Grammar.compile(source: source, start: "Second")
        for grammar in imports {
            #expect(grammar.start.name == "Second")
            #expect(grammar.productions == compiled.productions)
        }
        #expect(throws: GrammarSourceCompilationError.self) {
            try Grammar(bnf: "First ::= ( ;", start: "First")
        }
    }
}

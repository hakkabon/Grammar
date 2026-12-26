import Foundation
import Grammar
import Testing

@Suite("Token-name parser configuration")
struct TokenNameGrammarTests {
    @Test func orderedProjectionAndRuntimeMatchTheLegacyConvention() throws {
        let grammar = try Grammar.compile(source: #"""
        lexical {
            token NAME = /[a-z]+/;
            symbol COMMA = ",";
            trivia SPACE = /\s+/;
        }
        List ::= NAME { COMMA NAME };
        Empty ::= ε;
        """#, start: "Empty")
        let view = try grammar.tokenNameGrammar()
        #expect(view.startSymbol == "Empty")
        #expect(view.productions.map(\.id) == grammar.productions.enumerated().map { "p\($0.offset):\($0.element.goal.name)" })
        #expect(view.productions.map(\.lhs) == grammar.productions.map { $0.goal.name })
        #expect(view.referencedTokenNames == ["NAME", "COMMA"])
        #expect(view.productions.contains { $0.rhs.isEmpty })
        let expected = try grammar.productions.map { production in
            Production(goal: production.goal, rule: try production.rule.map { symbol in
                switch symbol {
                case .terminal(let terminal):
                    return .terminal(Terminal(string: try #require(grammar.significantTokenName(for: terminal))))
                case .nonTerminal: return symbol
                case .metaSymbol: Issue.record("Compiler must lower metasymbols"); return symbol
                }
            })
        }
        var runtime = view.runtimeGrammar()
        #expect(runtime.productions == expected)
        #expect(runtime.start.name == "Empty")
        #expect(runtime.lexicalTokens.isEmpty)
        #expect(grammar.generatedNonTerminals.allSatisfy { generated in
            view.productions.contains { $0.lhs == generated.name }
        })
        // Parser-owned mutations cannot corrupt shared configuration.
        runtime.productions.removeAll()
        #expect(view.runtimeGrammar().productions == expected)
    }

    @Test func aliasesKeepPriorityAndDeclarationOrder() throws {
        for (declarations, expected) in [
            (#"symbol FIRST = "+"; symbol SECOND = "+";"#, "FIRST"),
            (#"symbol FIRST = "+"; keyword SECOND = "+";"#, "SECOND")
        ] {
            let grammar = try Grammar.compile(source: "lexical { \(declarations) } Sum ::= FIRST;")
            #expect(try grammar.tokenNameGrammar().productions.first?.rhs == [.terminal(expected)])
        }
    }

    @Test func unboundLiteralsAndMetasymbolsFailWithTheirProduction() throws {
        for symbol: Symbol in [.terminal(Terminal(string: "unbound")), .metaSymbol(.lbrace)] {
            let grammar = Grammar(productions: [Production(goal: "Root", rule: [symbol])],
                                  start: "Root", lexicalTokens: [:])
            do {
                _ = try grammar.tokenNameGrammar()
                Issue.record("Unsupported symbol must not acquire a token name")
            } catch let error as TokenNameProjectionError {
                #expect(error.production == "Root")
                #expect(error.symbol == symbol.description)
            }
        }
    }

    @Test func productionCodingKeepsTheKitsExistingWireShape() throws {
        let value = TokenNameProduction(id: "p0:S", lhs: "S", rhs: [.terminal("NAME"), .nonterminal("Tail")])
        let data = try JSONEncoder().encode(value)
        let object = try #require(JSONSerialization.jsonObject(with: data) as? NSDictionary)
        let expected = try JSONSerialization.jsonObject(with: Data(#"{"id":"p0:S","lhs":"S","rhs":[{"terminal":{"_0":"NAME"}},{"nonterminal":{"_0":"Tail"}}]}"#.utf8)) as? NSDictionary
        #expect(object == expected)
        #expect(try JSONDecoder().decode(TokenNameProduction.self, from: data) == value)
    }
}

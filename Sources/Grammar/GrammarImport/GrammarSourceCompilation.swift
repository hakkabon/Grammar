import Foundation

/// Source diagnostics remain structured so clients can choose their own presentation.
public struct GrammarSourceCompilationError: Error, CustomStringConvertible {
    public let diagnostics: [ParserDiagnostic]

    public var description: String {
        diagnostics.map(\.description).joined(separator: "; ")
    }
}

extension Grammar {
    /// Parses the shared grammar notation and lowers EBNF to ordered BNF productions.
    ///
    /// A recovered syntax tree is useful while editing a grammar, but must not silently
    /// become an executable language definition. Compilation therefore rejects parser
    /// diagnostics before lowering. An explicit start overrides the source start, as in
    /// the BNF/EBNF/WSN import initializers. Language-specific binding and token-usage policies
    /// belong to the caller, rather than this notation-level operation.
    public static func compile(source: String, start: String? = nil) throws -> Grammar {
        let parser = GrammarParser(grammar: source, reportsDiagnostics: false)
        let syntax = parser.parse()
        guard parser.diagnostics.isEmpty else {
            throw GrammarSourceCompilationError(diagnostics: parser.diagnostics)
        }
        let lowered = StandardNotation().rewriteToStandardNotation(syntax: syntax)
        var grammar = Grammar(productions: lowered.0,
                              start: NonTerminal(name: start ?? lowered.start),
                              lexicalTokens: lowered.lexical)
        grammar.syntaxTree = syntax
        grammar.generatedNonTerminals = lowered.1
        grammar.lexicalSpecification = parser.lexicalSpecification
        return grammar
    }

    /// Resolves a lowered terminal back to its significant lexical declaration.
    ///
    /// Lowering stores matcher values, which can be shared by multiple declarations.
    /// In that case lexical priority, then declaration order, determines the name.
    /// This matches lexer precedence and avoids dictionary iteration order in artifacts.
    /// Literal-only grammars need no lexical declarations and legitimately return nil.
    public func significantTokenName(for terminal: Terminal) -> String? {
        var selected: LexicalRuleDefinition?
        for rule in lexicalSpecification.rules
        where rule.channel == .significant && lexicalTokens[rule.name] == terminal {
            // Keep the earlier declaration when priorities tie.
            if let current = selected, current.priority <= rule.priority { continue }
            selected = rule
        }
        return selected?.name
    }
}

/// A parser terminal is a lexical rule name here, never that rule's matcher.
/// Keep this small interchange distinct from matcher-based normalized analysis.
public enum TokenNameSymbol: Codable, Hashable, Sendable {
    case terminal(String)
    case nonterminal(String)
}

public struct TokenNameProduction: Codable, Hashable, Sendable, Identifiable {
    public let id: String
    public let lhs: String
    public let rhs: [TokenNameSymbol]

    public init(id: String, lhs: String, rhs: [TokenNameSymbol]) {
        self.id = id
        self.lhs = lhs
        self.rhs = rhs
    }
}

public struct TokenNameProjectionError: Error, Equatable, Sendable {
    public let production: String
    public let symbol: String
}

/// Immutable, Sendable parser configuration. Language kits own binding and
/// token-usage validation; Grammar owns the conversion of terminal identities.
public struct TokenNameGrammar: Equatable, Sendable {
    public let startSymbol: String
    public let productions: [TokenNameProduction]

    public var referencedTokenNames: Set<String> {
        Set(productions.flatMap { $0.rhs.compactMap { symbol in
            if case .terminal(let name) = symbol { return name }
            return nil
        } })
    }

    /// Materialize a fresh runtime value: parser normalization may mutate it.
    /// Lexical matchers are intentionally absent because token streams already
    /// classify input. This preserves the kits' existing runtime convention.
    public func runtimeGrammar() -> Grammar {
        Grammar(productions: productions.map { production in
            Production(goal: NonTerminal(name: production.lhs), rule: production.rhs.map {
                switch $0 {
                case .terminal(let name): .terminal(Terminal(string: name))
                case .nonterminal(let name): .nonTerminal(NonTerminal(name: name))
                }
            })
        }, start: NonTerminal(name: startSymbol), lexicalTokens: [:])
    }

    fileprivate init(startSymbol: String, productions: [TokenNameProduction]) {
        self.startSymbol = startSymbol
        self.productions = productions
    }
}

extension Grammar {
    /// Project checked, lowered productions without sorting, deduplicating or
    /// renumbering them. Empty RHSs and generated nonterminal names survive.
    /// Unbound literals and unlowered metasymbols fail rather than inventing a
    /// lexical token name. Alias selection follows significantTokenName's
    /// lexical priority and declaration-order policy.
    public func tokenNameGrammar() throws -> TokenNameGrammar {
        let projected = try productions.enumerated().map { ordinal, production in
            let rhs = try production.rule.map { symbol -> TokenNameSymbol in
                switch symbol {
                case .nonTerminal(let name): return .nonterminal(name.name)
                case .terminal(let terminal):
                    guard let name = significantTokenName(for: terminal) else {
                        throw TokenNameProjectionError(production: production.goal.name,
                                                       symbol: terminal.description)
                    }
                    return .terminal(name)
                case .metaSymbol(let meta):
                    throw TokenNameProjectionError(production: production.goal.name,
                                                   symbol: meta.rawValue)
                }
            }
            return TokenNameProduction(id: "p\(ordinal):\(production.goal.name)",
                                       lhs: production.goal.name, rhs: rhs)
        }
        return TokenNameGrammar(startSymbol: start.name, productions: projected)
    }
}

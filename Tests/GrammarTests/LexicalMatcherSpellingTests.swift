import Grammar
import Testing

@Test func authoredSpellingPreservesLiteralCaseWithoutChoosingFromCategories() {
    #expect(LexicalMatcher.literal(":").authoredSpelling == ":")
    #expect(LexicalMatcher.caseInsensitiveLiteral("BeGiN").authoredSpelling == "BeGiN")
    for matcher: LexicalMatcher in [
        .regularExpression("[a-z]+"), .characterRange("a", "z"), .literals(["a"]),
        .lineComment("//"), .blockComment(open: "(*", close: "*)"),
    ] {
        #expect(matcher.authoredSpelling == nil)
    }
}

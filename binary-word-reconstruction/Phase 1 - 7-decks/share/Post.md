# The shortest binary words with identical 7-decks

Pick seven bits from a binary word, keeping their order and allowing gaps. Count how often each possible pattern appears. Can those 128 counts tell you exactly what the original word was?

From 7 through 47 bits, yes. At 48 bits, exactly six pairs become indistinguishable.

The proof in Lean 4 establishes **S(7) = 48** and identifies every shortest pair. Each word is paired with its reversal. All six pairs differ in exactly the same 24 positions, so reading just the first bit alongside the counts resolves every ambiguity.

The research note, Lean proof and a short Python check of the six pairs are included. Independent checks are welcome.

**More coming soon.**

@quantum_states

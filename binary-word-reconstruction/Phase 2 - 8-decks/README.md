# Phase 2 · Are these the only two 8-deck collisions at 67 bits?

**Can you prove in Lean that every 8-deck collision at length 67 is one of the two known pairs, up to swapping the words?** Lean verifies both pairs, giving the upper bound **S(8) ≤ 67**. The search found no shorter collision. Proving the list complete would also rule out all shorter collisions.

The Left to Solve proposal asking whether these are the only two pairs at 67 bits was pending review on 14 December 2026.

[Download the original results ZIP](downloads/deck-8-20261213T194915760436Z.zip) · [SHA-256](downloads/deck-8-20261213T194915760436Z.zip.sha256) · [See both pairs in Lean](../Phase%201%20-%207-decks/lean/Eight.lean)

## What the search found

Pick eight positions in a binary word, in order, allowing gaps. Count how many choices give each of the 256 possible eight-bit patterns. Those counts form the **8-deck**. Two different words of the same length with identical counts form a collision.

The two pairs at length 67 have a striking symmetry. All four words read the same backwards. Flipping every bit in one pair gives the other pair, with the words swapped. Both pairs share the same pattern of positions where their words differ.

| Question | Evidence |
| --- | --- |
| Do both pairs have matching 8-decks? | Yes. [Lean checks both](../Phase%201%20-%207-decks/lean/Eight.lean), establishing S(8) ≤ 67. |
| Is there a collision at any length from 8 to 66? | The search found none. Formal exclusion remains open. |
| Are there more pairs at 67? | Both solvers returned exactly the same two unordered pairs. Formal completeness remains open. |

## Why one theorem settles both questions

The target in [DeckThresholds.lean](../Phase%201%20-%207-decks/lean/DeckThresholds.lean) is

```lean
SevenDeck.Exhaustive 8 67 SevenDeck.eightPairs
```

Suppose a shorter collision existed. Add the same leading zeroes to both words until they reach length 67. Their 8-decks would still agree, and their first bits would now match. In each known pair, the first bits differ. So a shorter collision would force a **third** pair at length 67.

Lean already checks this implication in [`eight_of_exhaustive`](../Phase%201%20-%207-decks/lean/SingleLength.lean). A proof at length 67 must include words with matching ends. The alternative [trimmed formulation](../Phase%201%20-%207-decks/lean/Trimmed.lean) lets you require disagreements at both ends if you cover **every length from 9 through 67**.

## How to contribute

1. **Prove the search covered every possible difference.** In `primitive.txt`, `+` means the two bits are 1 and 0, `-` means 0 and 1, and `.` means they agree. Trim matching ends and swap the words if needed so the first sign is positive. Prove every collision then leads to one of the 13,155 rows. Checking each row individually would still let a missing row slip through. Start with [the necessary moment equations](../Phase%201%20-%207-decks/lean/Moments.lean) and [the order-7 coverage proof](../Phase%201%20-%207-decks/lean/Order7Census.lean).
2. **Account for every shared bit.** Each dot can stand for two zeroes or two ones. Prove that every assignment producing equal decks gives one of the listed pairs. The [two-position counts](../Phase%201%20-%207-decks/lean/Order7TwoSlot.lean) and [order-7 completion proof](../Phase%201%20-%207-decks/lean/Order7Completion.lean) give one approach.
3. **Make the checks practical.** A useful first contribution would split one large case into smaller Lean checks, prove the pieces cover the whole case, and report CPU model, elapsed time and peak RAM. The [order-7 splitting argument](../Phase%201%20-%207-decks/lean/Order7Run/Split.lean) gives an example. A shorter mathematical proof is equally welcome.

Open an issue with a counterexample, a proof idea or a reproducible benchmark, or send a pull request with Lean code. For a complete proof, use the existing definitions and [Lean 4.19.0 setup](../Phase%201%20-%207-decks/VERIFICATION.md). Include clean build commands and the output of `#print axioms` for the final theorem. Keep every computation checkable by the Lean kernel, with no `sorry`, new axioms or `native_decide`.

## Inside the ZIP

Start with `report.json` for the run summary and `witnesses.json` for the four words. The report’s “computational minimum” is the shortest length the search found. Proving minimality still requires a coverage argument.

The 13,155 rows in `primitive.txt` split into 7,989 below length 67 and 5,166 at length 67. Allowing both signs and every placement in 67 positions gives the 71,296 lines in `centre.txt`. Compare `binary-matches.json` with `pivot-matches.json` for the two solvers’ answers.

The ZIP contains outputs and logs only. The Colab and Windows runs used the same search sources. Their rows and solver results agree after normalising line endings. A shared omission could survive both runs, which is why the coverage proof matters.

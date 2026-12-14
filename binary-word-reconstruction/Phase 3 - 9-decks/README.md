# Phase 3 · How short can a 9-deck collision be?

**Two different 109-bit strings can agree on every one of the 512 nine-bit subsequence counts. Can it happen sooner?**

The search found no collision through 85 bits. Lean verifies two pairs at 109 bits. Together these give the **provisional computational interval 86 ≤ S(9) ≤ 109**. The exact minimum is open. The lower end still needs independent confirmation.

[See the pairs](examples/pairs.json) · [Check both in Lean](BothPairs.lean) · [Download the original run](downloads/deck-9-extend-20261213T205227903419Z.zip) · [SHA-256](downloads/deck-9-extend-20261213T205227903419Z.zip.sha256) · [Review the search](VERIFICATION.md)

## What counts as a match?

Pick nine positions in a binary string, keep them in order and read off the bits. Gaps are allowed. Count how many choices give each possible pattern, from `000000000` to `111111111`. Those 512 counts form the **9-deck**. Two distinct strings of the same length collide if every count agrees. We write **S(9)** for the shortest length of a collision, starting at length nine.

At length 109 there are **4,263,421,511,271** choices of nine positions per string. The four strings in [pairs.json](examples/pairs.json) give two different decks. Within each pair the words are reverses. Flipping every bit turns one pair into the other, with the words swapped.

| Pair in the file | Occurrences of `000000000` in either word | Counts that agree within the pair |
| --- | ---: | ---: |
| 1 | 6,358,402,050 | 512 of 512 |
| 2 | 5,317,936,260 | 512 of 512 |

A single count separates the two decks. The verifier compares all 512 counts **within** each pair. The [Lean file](BothPairs.lean) checks both pairs, their lengths, the four distinct words, the two symmetries and the difference between the decks. It reuses [the earlier Lean witness](../Phase%201%20-%207-decks/lean/Nine.lean). These examples establish **S(9) ≤ 109**. There may be other pairs at the same length.

## What the search found

First record where the two words disagree. At each remaining position they must both be zero or both be one. The search enumerates possible patterns of disagreement, then uses two different methods to test the shared bits.

| Length | Distinct trimmed difference rows | Candidates left by either solver |
| --- | ---: | ---: |
| 9 to 83 | 31,887 | 0 |
| 84 | 20,011 | 0 |
| 85 | 32,118 | 0 |
| **Total** | **84,016** | **0** |

Both solvers used the **same list**. Rebuilding them on a second platform reproduced every output record. A missing row could still escape both checks. The [verification guide](VERIFICATION.md) explains the separate checks of parts of the list and how to repeat the computation. No Lean proof of the exclusion through 85 is claimed.

## Check it yourself

From the repository root, use Python 3.9 or newer. The first command after changing directories checks the pairs. The second checks the recorded search and its source hashes. Both use only the standard library.

```sh
cd "binary-word-reconstruction/Phase 3 - 9-decks"
python3 verify.py --examples
python3 verify.py
```

To [rebuild both solvers or regenerate all 9,375 search partitions](VERIFICATION.md#repeat-the-computation), use the included C++17 sources and `reproduce.py`.

## Where a new result would help

- **Find a shorter example.** A pair at any length from 86 to 108 improves the upper bound. A pair at 85 or below would overturn the search result. Include both words with their leading zeroes.
- **Challenge the coverage.** Generate the difference list by a different method. If it differs, report the first missing or extra row, the length and the command used.
- **Prove the lower bound.** The target in the [existing Lean definitions](../Phase%201%20-%207-decks/lean/DeckThresholds.lean) is `SevenDeck.LowerBound 9 86`. A proof must cover every length from 9 through 85.

Please open an issue or pull request with the commit you tested and enough detail to reproduce the result.

## Context

Dudík and Schulman’s [2003 table of upper bounds, section 4](https://users.cms.caltech.edu/~schulman/Papers/reconstruction_subsequences.pdf#page=9) lists 131 for order nine. The examples here have length 109. This comparison is with that historical table. We make no claim of priority or peer review.

**@quantum_states** · 14 December 2026 · AI-assisted research, implementation and verification. [All binary word reconstruction phases](../)

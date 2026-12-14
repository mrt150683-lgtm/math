# The shortest binary words with identical 7-decks

**@quantum_states** · Research note 1.0 · 13 December 2026

[Read the paper (PDF)](paper/seven-deck.pdf) · [See all six pairs](examples/pairs.json) · [Inspect the Lean proof](lean/Order7Final.lean) · [Verify the result](VERIFICATION.md)

Choose seven positions in a binary word, keeping them in order. Read the bits at those positions. Do this for every choice of seven positions, counting repeated patterns each time. The resulting 128 counts form the **7-deck**.

How long can the word be before these counts leave two possible answers?

## The answer is 48

For every length from 7 through 47, the 7-deck determines the word uniquely. At length 48, **exactly six unordered pairs** have identical 7-decks. In each pair, one word is the reverse of the other. All twelve words are distinct, and the six pairs have six different decks.

Here is one pair. The 1s in the last line mark the positions where the words differ.

```text
Word      01100010 01101000 10101100 01001101 00100011 01010001
Reverse   10001010 11000100 10110010 00110101 00010110 01000110
Mask      11101000 10101100 00011110 01111000 00110101 00010111
```

All six pairs have this same mask. **Reading the first bit resolves every ambiguity at length 48.** So does reading any one of the other 23 marked positions. A position marked 0 cannot distinguish even the displayed pair.

The classification also gives the exact number of distinct 7-decks at length 48. Each pair reduces the total by one, giving $2^{48}-6=281{,}474{,}976{,}710{,}650$.

## What Lean proves

The proof covers every shorter length in the stated range and every collision at length 48. It splits the search into the positions where two words differ and the bits they share. Lean checks that the first search covers every possible difference and that the second can only produce the six listed pairs.

| Statement | Lean declaration |
| --- | --- |
| No collision at lengths 7 through 47 | [`SevenDeck.Order7P.lowerBound7`](lean/Order7Final.lean) |
| All collisions at length 48 appear in the list, up to swapping | [`SevenDeck.Order7P.exhaustive7`](lean/Order7Final.lean) |
| The first collision length is $S(7)=48$ | [`SevenDeck.Order7P.firstCollision7`](lean/Order7Final.lean) |
| All six examples are valid, disjoint reversal pairs with distinct decks | [`allValid`, `twelveDistinct` and `sixDifferentDecks`](lean/Witnesses.lean) |

The [one-bit criterion](lean/extras/OneBit.lean) is a separate corollary. It takes the classification proved by `exhaustive7` as its hypothesis.

## Check the result independently

[Review prompt for people and agents](REVIEW.md) · [Standalone ZIP](downloads/seven-deck-v1.0.zip) · [ZIP checksum](downloads/seven-deck-v1.0.zip.sha256) · [Share image](share/seven-deck-share.png)

The paper uses this folder as its project root. From the repository root, run `cd "binary-word-reconstruction/Phase 1 - 7-decks"`. If you unpacked the standalone ZIP, enter the extracted `seven-deck` folder.

Check all 128 counts for each pair in a few moments with Python 3.8 or newer. No third-party packages are needed.

```sh
python3 examples/check.py
```

For the complete proof, use Lean 4.19.0 and Lake. Starting in this folder, run

```sh
cd lean
lake build
lake env lean tests/Axioms.lean
lake env lean extras/OneBit.lean
```

The complete build is substantially more demanding than the example check. See the [verification guide](VERIFICATION.md) for resource estimates, tests, file integrity and the proof structure.

## Citation and credits

@quantum_states. *The shortest binary words with identical 7-decks*. Research note 1.0, 13 December 2026. [PDF](paper/seven-deck.pdf)

@quantum_states directed the investigation. Claude produced the order-seven formalisation. ChatGPT, Codex and Claude assisted with mathematical arguments, implementation and verification. Grok assisted with literature searches. The paper includes references and makes no claim of priority or external peer review.

**More coming soon.**

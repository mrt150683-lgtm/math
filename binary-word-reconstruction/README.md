# Binary word reconstruction

How much of the original order can you recover from counts alone?

Counting zeroes and ones gets you only so far. `001` and `010` have the same totals. Now count how often a zero appears **before** a one, allowing gaps. You get two occurrences in `001` and one in `010`. A count can carry information about order.

Even counting every two-bit pattern can leave two possible answers. Try it with `0110` and `1001`.

| Word | `00` | `01` | `10` | `11` |
| --- | ---: | ---: | ---: | ---: |
| `0110` | 1 | 2 | 2 | 1 |
| `1001` | 1 | 2 | 2 | 1 |

Those four counts form the **2-deck**. When two different words of the same length have identical decks, we call it a *collision*.

For a **k-deck**, count every pattern of length k in a word of at least k bits. Each phase asks the same question. **How short can a collision be, and which pairs achieve that length?**

## [Phase 1 · The shortest binary words with identical 7-decks](Phase%201%20-%207-decks/)

Choose seven positions in order, allowing gaps. Count how often each of the 128 possible seven-bit patterns occurs. Those counts form the **7-deck**.

**From 7 through 47 bits, the original word is uniquely determined. At 48 bits, exactly six pairs collide.** In each pair, one word is the reverse of the other. Knowing the first bit resolves every ambiguity at that length.

[Read the five-page paper](Phase%201%20-%207-decks/paper/seven-deck.pdf) · [Explore the six pairs](Phase%201%20-%207-decks/examples/pairs.json) · [Inspect the Lean proof](Phase%201%20-%207-decks/lean/Order7Final.lean)

## [Phase 2 · Are the two known 8-deck pairs the only ones at 67 bits?](Phase%202%20-%208-decks/)

[Lean verifies two pairs at 67 bits](Phase%201%20-%207-decks/lean/Eight.lean), giving **S(8) ≤ 67**. The search found no shorter collision. Whether 67 is the minimum and whether the list at 67 is complete remain open.

[Read the proof request](Phase%202%20-%208-decks/) · [Download the search results](Phase%202%20-%208-decks/downloads/deck-8-20261213T194915760436Z.zip)

## [Phase 3 · How short can a 9-deck collision be?](Phase%203%20-%209-decks/)

Lean verifies two pairs of 109-bit words with matching 9-decks, giving **S(9) ≤ 109**. Each word is paired with its reverse. The search aimed to cover all binary words of lengths 9–85. Both solvers found no collision on the same list of 84,016 difference rows. Whether that list covers every possible collision remains unproved.

[Read the findings](Phase%203%20-%209-decks/) · [Inspect the Lean proofs](Phase%203%20-%209-decks/BothPairs.lean) · [Reproduce the search](Phase%203%20-%209-decks/VERIFICATION.md)

## Related work

Kalashnik posed the general reconstruction problem in 1973. Dudík and Schulman’s [2003 table](https://users.cms.caltech.edu/~schulman/Papers/reconstruction_subsequences.pdf#page=9) lists S(7) ≤ 50, S(8) ≤ 81 and S(9) ≤ 131. They [credit the bound](https://users.cms.caltech.edu/~schulman/Papers/reconstruction_subsequences.pdf#page=2) for these orders to [Choffrut and Karhumäki (1997)](https://users.cms.caltech.edu/~schulman/Papers/reconstruction_subsequences.pdf#page=12).

Hohyeon Song’s [Zenodo preprint](https://doi.org/10.5281/zenodo.25191513), dated 14 December 2026, reports **S(7) = 48** and **S(8) ≤ 67**. The [13 December commit](https://github.com/mrt150683-lgtm/math/commit/bf6ffbd13f17807ba1052177104dbce03e533f85) already contains the 7-deck proof and both 8-deck pairs. Whether the two projects developed these results independently is unknown.

## Check the 7-deck result yourself

For a quick check of the six pairs, start at the repository root with Python 3.8 or newer.

```sh
cd "binary-word-reconstruction/Phase 1 - 7-decks"
python3 examples/check.py
```

The [verification guide](Phase%201%20-%207-decks/VERIFICATION.md) explains how Lean checks that no pair was missed. The [review guide](Phase%201%20-%207-decks/REVIEW.md) includes a prompt you can copy and questions worth challenging. If you find a counterexample or a gap, please include the commit and enough detail to reproduce it.

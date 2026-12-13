# Can you reconstruct a sequence from counts alone?

This project started with a simple question. If you lose the positions of the bits in a binary word, how much of the original order can you recover?

Counting zeroes and ones gets you only so far. `001` and `010` have the same totals. Now count how often a zero appears **before** a one, allowing gaps. You get two occurrences in `001` and one in `010`. A count can carry information about order.

We wanted to find the exact point where even a much richer set of counts leaves two possible answers. Finding an example shows that reconstruction can fail. Proving it is the *first* failure means ruling out every shorter case. That's why the proof and the data are here for anyone to check.

## [Phase 1 · The shortest binary words with identical 7-decks](Phase%201/)

Choose seven positions in order, allowing gaps. Count how often each of the 128 possible seven-bit patterns occurs. Those counts form the **7-deck**.

**From 7 through 47 bits, the original word is uniquely determined. At 48 bits, exactly six pairs collide.** In each pair, one word is the reverse of the other. Knowing the first bit resolves every ambiguity at that length.

[Read the five-page paper](Phase%201/paper/seven-deck.pdf) · [Explore the six pairs](Phase%201/examples/pairs.json) · [Inspect the Lean proof](Phase%201/lean/Order7Final.lean)

## Check the result yourself

Independent checks are welcome, by hand, with code or with an AI agent. The [review guide](Phase%201/REVIEW.md) includes a prompt you can copy, questions worth challenging and a way to report what you actually verified.

The paper and standalone instructions use the `Phase 1` folder as their project root. For a quick check of the examples, start at the top of this repository with Python 3.8 or newer.

```sh
cd "Phase 1"
python3 examples/check.py
```

The [full verification guide](Phase%201/VERIFICATION.md) explains how Lean checks that no pair was missed. If you find a counterexample or a gap, please include the commit and enough detail to reproduce it.

## [Phase 2 · The open 8-deck proof](Phase%202/)

The search found **two pairs at 67 bits** and no shorter collision. Lean verifies both examples. Can you prove that these are the only pairs at 67? That would also rule out every shorter collision.

[Read the proof request](Phase%202/) · [Download the search results](Phase%202/downloads/deck-8-20261213T194915760436Z.zip)

---

**@quantum_states** · Poke about. You might find something interesting.

"""Check the six binary seven-deck witnesses with Python 3.8+ and its standard library."""

import json
from collections import Counter
from itertools import combinations, product
from math import comb
from pathlib import Path


K, N = 7, 48
MASK = "111010001010110000011110011110000011010100010111"


def deck(word, k):
    """Count scattered subsequences in binary order, including leading zeroes."""
    # rows[j][p] counts the j-bit pattern of value p in the prefix read so far.
    rows = [[1]] + [[0] * (1 << j) for j in range(1, k + 1)]
    for bit in map(int, word):
        # Descending lengths prevent using this bit more than once.
        for j in range(k, 0, -1):
            for p, count in enumerate(rows[j - 1]):
                rows[j][2 * p + bit] += count
    return tuple(rows[k])


def require(condition, message):
    if not condition:
        raise ValueError(message)


def self_check():
    """Compare the recurrence with direct enumeration on all six-bit words."""
    for bits in product("01", repeat=6):
        word = "".join(bits)
        for k in range(1, 7):
            counts = Counter(combinations(word, k))
            direct = tuple(counts[p] for p in product("01", repeat=k))
            require(deck(word, k) == direct, f"Self-check failed for {word}, k={k}")


def verify(data):
    require((data["k"], data["n"]) == (K, N), "Expected order 7 and length 48")
    pairs = data["pairs"]
    require(isinstance(pairs, list) and len(pairs) == 6, "Expected six pairs")
    words, decks = set(), set()
    for i, pair in enumerate(pairs, 1):
        require(isinstance(pair, list) and len(pair) == 2, f"Invalid pair {i}")
        x, y = pair
        for w in pair:
            require(isinstance(w, str) and len(w) == N and set(w) <= {"0", "1"},
                    f"Pair {i} needs two 48-bit strings")
            require(w not in words, f"Repeated word in pair {i}")
            words.add(w)
        require(x == y[::-1], f"Pair {i} fails reversal")
        dx, dy = deck(x, K), deck(y, K)
        require(dx == dy, f"Pair {i} has different seven-decks")
        require(sum(dx) == comb(N, K), f"Wrong subsequence total in pair {i}")
        require(dx not in decks, f"Repeated deck in pair {i}")
        decks.add(dx)
        mask = "".join("1" if a != b else "0" for a, b in zip(x, y))
        require(mask == MASK and mask.count("1") == 24, f"Wrong mask in pair {i}")


if __name__ == "__main__":
    try:
        self_check()
        verify(json.loads(Path(__file__).with_name("pairs.json").read_text(encoding="utf-8")))
    except (KeyError, OSError, TypeError, ValueError) as exc:
        raise SystemExit(f"Check failed: {exc}")
    print("PASS. Six reversal pairs, 12 distinct words, six distinct seven-decks.")
    print(f"All 128 counts agree within each pair. Each deck totals {comb(N, K):,}.")
    print(f"All pairs differ in the same 24 positions. Mask: {MASK}")
    print("This checks the examples only. The Lean proof establishes minimality and completeness.")

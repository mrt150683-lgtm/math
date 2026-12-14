"""Independent checks for A392406, Python 3.9+ with the standard library.

Run with python -B crosscheck.py. This script reads lean/Tight.lean and
uses no generator code. It inspects the certificate's
structure. Lean establishes that the selected comparisons are impossible.

For seed lengths 1 through 24, keep all reachable states at each exact
length and extend them one term at a time. This avoids the three closure
cases, the affine extrapolation and the short-profile reduction.
"""

import ast
from functools import cache
from itertools import groupby
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parent
EXPECTED = (6, 5, 5, 7, 9, 13, 15, 17, 19, 21, 23, 25,
            27, 29, 31, 33, 35, 37, 39, 42, 45, 48, 51, 54)


def check_tree():
    """Parse the literal Lean data and follow every path in the tree."""
    source = (ROOT / "lean" / "Tight.lean").read_text(encoding="utf-8")
    entries, tree = source.split("def tightTree : Tree :=")
    entries = entries.split("def tightAtlas : List Obstruction :=")[1].strip()
    entries = ast.literal_eval(entries.replace("⟨", "(").replace("⟩", ")"))
    assert len(entries) == len({tuple(w) for w, _, _ in entries}) == 20
    for word, indices, depth in entries:
        assert word and all(v in (1, 2) for v in word)
        assert depth in (0, 1, 2)
        comparisons = sum(a*b for a,b in zip(word[1:],word[2:]+[1]))
        assert indices and all(0 <= i < comparisons for i in indices)

    tree = tree.split("def tightForbidden :=")[0]
    tokens = re.findall(r"\(|\)|\.fork|\.leaf|[0-9]+", tree)
    assert "".join(tokens) == "".join(tree.split())
    stream = iter(tokens)
    used = set()
    levels = [0] * 17
    largest = 0

    def visit(word):
        nonlocal largest
        assert next(stream) == "("
        kind = next(stream)
        if kind == ".fork":
            assert len(word) <= 16 and sum(word) <= 25
            text = "".join(map(str,word))
            assert (sum(word) <= 21 or text.startswith(("12112212112","2112212"))
                    or (sum(word) <= 22 and text.startswith("11")))
            levels[len(word)] += 1
            largest = max(largest, sum(word))
            leaves = visit(word + [1]) + visit(word + [2])
        else:
            assert kind == ".leaf"
            cut, index = int(next(stream)), int(next(stream))
            assert 0 <= index < len(entries) and 0 <= cut < len(word)
            assert word[cut:] == entries[index][0]
            assert cut == 0 or word[cut - 1] != word[cut]
            used.add(index)
            leaves = 1
        assert next(stream) == ")"
        return leaves

    leaves = visit([])
    assert next(stream, None) is None
    assert leaves == 151 and len(used) == len(entries)
    assert sum(levels) + 1 == leaves and levels[16] > 0 and largest == 25
    print("Forbidden words, leaves, maximum internal depth and weight:",
          len(used), leaves, 16, largest, flush=True)


def append_profile(h, same):
    """Update L(V) when a new entry is appended to V."""
    return h[:-1] + (h[-1] + 1,) if same else h + (1,)


@cache
def resistance(x):
    steps = 0
    while len(x) > 1:
        x = tuple(sum(1 for _ in group) for _, group in groupby(x))
        steps += 1
    return steps


def next_entry(profile, previous, width):
    # The current list has run lengths V followed by width. If V is
    # nonempty, both the list and its first transform are nonsingletons.
    # Here profile is the second transform, L(V followed by width).
    return 2 + resistance(profile) if previous else int(width > 1)


@cache
def trace(h, previous, width, last):
    """Return the first position of the final run, counting from here.

    V consists of the lengths preceding the open run. Store h = L(V)
    and previous = last(V), using zero for the empty V. The open run
    contains width copies of the integer last.
    """
    profile = append_profile(h, width == previous)
    value = next_entry(profile, previous, width)
    if value != last:
        return 1 + trace(profile, width, 1, value)
    if width > previous and previous + width > 1:
        return 0  # Faye's stopping test succeeds.
    remaining = trace(h, previous, width + 1, value)
    # If the longer run is already final, so is the current run.
    return remaining + int(remaining > 0)


def check_seeds():
    limit = len(EXPECTED)
    # Reachable pairs (L(V), last(V)) for each exact sum of V.
    layers = [set() for _ in range(limit)]
    layers[0].add(((), 0))
    best = [0] * (limit + 1)
    checked = 0
    for size in range(limit):
        for h, previous in layers[size]:
            for width in range(1, limit + 1 - size):
                n = size + width
                profile = append_profile(h, width == previous)
                if n < limit:
                    layers[n].add((profile, width))
                value = next_entry(profile, previous, width)
                # All last symbols except value start the same new run.
                # A negative integer is guaranteed to differ from value.
                best[n] = max(best[n], trace(h, previous, width, -1),
                              trace(h, previous, width, value))
                checked += 2
        layers[size].clear()
        trace.cache_clear()
    assert checked == 2_727_824
    assert tuple(best[1:]) == EXPECTED, best[1:]
    print("Seed state choices:", checked)
    print("Exact maxima for lengths 1 through 24:", *best[1:])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to check the assertions.")
    check_tree()
    check_seeds()

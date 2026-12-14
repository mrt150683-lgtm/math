"""Direct check for free translation orbits on the 8-by-4 torus.

Run with Python 3.10 or later. Use literal grid translations, independent
of the folded-signal construction. Rows are indexed modulo 8 and columns
modulo 4. Only the first four rows can be chosen independently.
"""

from collections import Counter, defaultdict
from itertools import combinations, product

GRID = tuple(product(range(8), range(4)))
ORIGIN = (0, 0)


def translations(word):
    return tuple(bytes(word[4 * ((i + a) % 8) + (j + b) % 4] for i, j in GRID)
                 for a, b in GRID)


def free_orbits():
    seen = set()
    periodic = 0
    for half in product((0, 1), repeat=16):
        word = bytes(half) + bytes(1 - bit for bit in half)
        if word in seen:
            continue
        orbit = set(translations(word))
        seen.update(orbit)
        if len(orbit) == len(GRID):
            yield word
        else:
            periodic += len(orbit)
    assert len(seen) == 65536
    assert periodic == 512
    print(f"Periodic colourings outside the free population = {periodic}")


def columns(word):
    # Each offset has a 32-bit column indexed by the starting site.
    # Intersections therefore count literal all-one occurrences.
    return {offset: sum(bit << i for i, bit in enumerate(shift))
            for offset, shift in zip(GRID, translations(word))}


def parity_signature(col, size):
    # Translating any nonempty probe to contain the origin preserves its
    # count. Retaining duplicates from other possible origins is harmless.
    root = col[ORIGIN]
    offsets = [col[p] for p in GRID[1:]]
    if size == 2:
        return bytes((root & a).bit_count() % 2 for a in offsets)
    if size == 3:
        return bytes((root & a & b).bit_count() % 2 for a, b in combinations(offsets, 2))
    if size == 4:
        return bytes((root & a & b & c).bit_count() % 2
                     for a, b, c in combinations(offsets, 3))
    if size == 5:
        return bytes((root & a & b & c & d).bit_count() % 2
                     for a, b, c, d in combinations(offsets, 4))
    if size == 6:
        return bytes((root & a & b & c & d & e).bit_count() % 2
                     for a, b, c, d, e in combinations(offsets, 5))
    raise ValueError(size)


def histogram(groups):
    return dict(sorted(Counter(map(len, groups)).items()))


def main():
    words = list(free_orbits())
    assert len(words) == 2032
    print(f"Free classes = {len(words)}")
    cols = list(map(columns, words))
    exact = defaultdict(list)
    for i, col in enumerate(cols):
        pairs = tuple((col[ORIGIN] & col[p]).bit_count() for p in GRID)
        assert pairs[0] == 16
        exact[pairs].append(i)
    assert histogram(exact.values()) == {1: 140, 2: 560, 4: 177, 8: 8}
    print("Exact pairs", histogram(exact.values()))

    # All order-one counts equal 16. Refinement preserves all the lower
    # orders, so after order four we can skip every existing singleton.
    expected = {
        2: {2032: 1},
        3: {112: 1, 128: 7, 256: 4},
        4: {1: 1792, 4: 48, 8: 6},
        5: {1: 2008, 2: 12},
        6: {1: 2032},
    }
    groups = [list(range(len(words)))]
    least = {}
    for size in range(2, 7):
        refined = []
        for group in groups:
            if size > 4 and len(group) == 1:
                refined.append(group)
                continue
            by_answer = defaultdict(list)
            for i in group:
                sig = parity_signature(cols[i], size)
                if size <= 4 and any(sig):
                    least.setdefault(i, size)
                by_answer[sig].append(i)
            refined.extend(by_answer.values())
        groups = refined
        assert histogram(groups) == expected[size]
        print(f"Parity through {size}", histogram(groups))
        if size == 4:
            assert Counter(least.values()) == {3: 1920, 4: 112}
            print("Least odd order", dict(sorted(Counter(least.values()).items())))
        if size >= 4:
            unique = Counter(least[g[0]] for g in groups if len(g) == 1)
            assert unique == {4: {3: 1792}, 5: {3: 1920, 4: 88},
                              6: {3: 1920, 4: 112}}[size]
            print("  Singletons by least odd order", dict(sorted(unique.items())))
        if size == 5:
            # Representatives are lexicographically first in their orbits.
            # Exhibit the first tie, with a six-site query breaking it.
            x, y = next(g for g in groups if len(g) == 2)
            assert words[y] not in translations(words[x])
            probe = ((0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0))
            hits = []
            for i in (x, y):
                word = words[i]
                print("  Row-major witness", "".join(map(str, word)))
                hits.append(sum(all(shift[4 * a + b] for a, b in probe)
                                for shift in translations(word)))
            assert hits == [1, 0]
            print(f"  {probe} gives {hits}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable assertion checks")
    main()

"""Direct count of the order-five fibres on 32-site abelian groups.

Run with Python 3.10 or later. Only translation identifies colourings.
No auxiliary files, precomputed answers, or third-party libraries are used.
"""

from collections import Counter, defaultdict
from itertools import combinations, product


def partitions(total, bound):
    if not total:
        yield ()
    for a in range(min(total, bound), 0, -1):
        for tail in partitions(total - a, a):
            yield (a,) + tail


def cases():
    """One marked half-turn per automorphism orbit for each abelian group."""
    # If the shortest factor supporting h has order 2^a, then h belongs
    # to 2^(a-1) G but not 2^a G. The corresponding factor generator can
    # absorb each other supported generator of order 2^b by adding 2^(b-a)
    # times that generator. This shear sends the chosen half-turn to h.
    for exponents in partitions(5, 5):
        sizes = tuple(2**a for a in exponents)
        for i, size in enumerate(sizes):
            if size not in sizes[:i]:
                yield sizes, i


def additions(sizes, h):
    """Rows and columns are indexed by the 16 chosen coset representatives."""
    def flip(p):
        return tuple((a+b) % m for a,b,m in zip(p,h,sizes))
    reps = [p for p in product(*map(range, sizes)) if p < flip(p)]
    opposite = list(map(flip,reps))
    assert len(reps) == 16 and reps[0] == (0,)*len(sizes)
    assert all(flip(q)==p for p,q in zip(reps,opposite))
    index = {p: i for i, p in enumerate(reps + opposite)}
    return [[index[tuple((a + b) % m for a, b, m in zip(p, q, sizes))]
             for q in reps] for p in reps]


def free_orbits(table):
    """Represent each translated word by its 32 bits, one bit per site."""
    seen = set()
    result = []
    for half in range(1 << 16):
        if half in seen:
            continue
        word = half | ((half ^ 65535) << 16)
        shifted = [sum(((word >> j) & 1) << i for i, j in enumerate(row))
                   for row in table]
        orbit = set(shifted) | {s ^ 65535 for s in shifted}
        seen.update(orbit)
        if len(orbit) == 32:
            result.append(tuple(s | ((s ^ 65535) << 16) for s in shifted))
    assert len(seen) == 65536
    return result


def signature(word, size):
    # Anchoring at 0 suffices by translation. Two opposite offsets make
    # the count zero. Moving an offset by h changes a parity by the parity
    # with that offset deleted, already known in the current group.
    # The reduction thus preserves equality of signatures within a group.
    start = word[0]
    others = word[1:]
    if size == 2:
        return bytes((start & a).bit_count() & 1 for a in others)
    if size == 3:
        return bytes((start & a & b).bit_count() & 1
                     for a, b in combinations(others, 2))
    if size == 4:
        return bytes((start & a & b & c).bit_count() & 1
                     for a, b, c in combinations(others, 3))
    if size == 5:
        return bytes((start & a & b & c & d).bit_count() & 1
                     for a, b, c, d in combinations(others, 4))
    if size == 6:
        return bytes((start & a & b & c & d & e).bit_count() & 1
                     for a, b, c, d, e in combinations(others, 5))
    raise ValueError(size)


def refine(orbits):
    # The empty probe and every singleton have even counts for all words.
    groups = [orbits]
    for size in range(2, 6):
        refined = []
        for group in groups:
            if len(group) == 1:
                refined.append(group)
                continue
            by_answer = defaultdict(list)
            for word in group:
                by_answer[signature(word, size)].append(word)
            refined.extend(by_answer.values())
        groups = refined
    return groups


def useful_masks(groups):
    """How many distinct nonempty separation masks on all remaining ties?"""
    pairs = []
    for group in groups:
        if len(group) > 1:
            sigs = [signature(word, 6) for word in group]
            assert len(set(sigs)) == len(group)
            pairs.extend(combinations(sigs, 2))
    if not pairs:
        return 0
    masks = {sum((a[j] ^ b[j]) << i for i, (a, b) in enumerate(pairs))
             for j in range(len(pairs[0][0]))}
    masks.discard(0)
    return len(masks)


def main():
    labels = list(cases())
    # In partition order and, within one partition, decreasing order of
    # marked factor size. The last column counts masks across all fibres.
    expected = [
        ({1: 2048}, 0),
        ({1: 2032}, 0),
        ({1: 2032}, 0),
        ({1: 2008, 2: 12}, 7),
        ({1: 2008, 2: 12}, 14),
        ({1: 1960, 2: 16, 4: 3}, 25),
        ({1: 1992, 2: 6}, 4),
        ({1: 1960, 2: 16, 4: 3}, 14),
        ({1: 1992, 2: 3, 6: 1}, 7),
        ({1: 1928, 28: 1}, 63),
        ({1: 1928, 4: 7}, 32),
        ({1: 1864, 28: 1}, 63),
    ]
    assert len(labels) == len(expected) == 12
    print("group | smallest marked factor | involutions tested | free orbits | size -> fibres | useful six-site masks")
    total = 0
    for (sizes, axis), target in zip(labels, expected):
        tested = 0
        # Work in the original coordinates for every h, including those
        # supported on several factors. Group only the printed summaries.
        for h in product(*[(0,m//2) for m in sizes]):
            least = min((m for m,v in zip(sizes,h) if v), default=0)
            if least != sizes[axis]:
                continue
            orbits = free_orbits(additions(sizes, h))
            groups = refine(orbits)
            hist = dict(sorted(Counter(map(len, groups)).items()))
            masks = useful_masks(groups)
            assert (hist, masks) == target, (sizes,h,hist,masks)
            assert sum(s*f for s,f in hist.items()) == len(orbits)
            tested += 1
        assert tested
        total += tested
        print(" x ".join(map(str, sizes)), sizes[axis], tested, len(orbits),
              hist, masks, sep=" | ", flush=True)
    assert total == 67
    print("All 67 involutions passed in 12 classes of marked groups.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable assertion checks")
    main()

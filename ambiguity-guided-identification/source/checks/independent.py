"""Independent, standard-library check of the two length-32 query optima.

Use Python 3.10 or later. Rebuild rings from odd-weight change patterns,
reduce probes to four sites modulo 16, and exhaust lists in two blocks.
No data files or imports from the other checker are needed.
"""

from collections import Counter, defaultdict
from itertools import accumulate, combinations
from math import comb
from operator import xor

COMMON = ((0, 3, 6, 11), (0, 1, 2, 9), (0, 2, 4, 10))
PAIR_LIST = COMMON + ((0, 1, 3, 8), (0, 1, 6, 9), (0, 2, 6, 8))
WINDOW_LIST = COMMON + ((0, 2, 5, 9),)
ADJ_PAIR = tuple((0, 1, a, b) for a, b in
                 ((2, 4), (2, 6), (2, 9), (3, 13), (4, 12), (6, 13), (7, 12)))
ADJ_WINDOW = tuple((0, 1, a, b) for a, b in
                   ((2, 6), (2, 9), (3, 6), (3, 9), (4, 10), (5, 11)))


def rings():
    """Yield equality masks and the six-window signature once per orbit."""
    for bits in range(1 << 16):
        if bits.bit_count() % 2 == 0:
            continue
        # A change pattern has odd weight, so it has period 16. Each pattern
        # integrates to two words interchanged by a half-turn.
        changes = tuple(map(int, f"{bits:016b}"))
        if any(changes[i:] + changes[:i] < changes for i in range(1, 16)):
            continue
        x = tuple(accumulate(changes * 2, xor, initial=0))
        assert x[16] == 1 and x[32] == 0
        # Each pair of opposite starts contributes 1 to the pair count
        # precisely when both bits agree at the first of the two starts.
        equal = tuple(sum((x[i] == x[i + a]) << i for i in range(16))
                      for a in range(16))
        # A five-change string determines a six-bit window up to complement.
        # The opposite start supplies exactly that complementary window.
        doubled = changes * 2
        windows = tuple(sorted(doubled[i:i+5] for i in range(16)))
        yield equal, windows


def partitions(data, windows):
    classes = defaultdict(list)
    for i, (equal, hist) in enumerate(data):
        # P(a+16) = 16-P(a).
        key = tuple(map(int.bit_count, equal))
        classes[(key, hist) if windows else key].append(i)
    return list(classes.values())


def probes(data, ties, adjacent):
    """Map each useful mask of unresolved ties to one actual probe."""
    # With exact pair counts all triple counts are known by complementation.
    # Shifting one site by 16 replaces the answer by its XOR with a known
    # triple parity. An antipodal pair makes the answer zero. Thus, for
    # separation, test four distinct residues mod 16 and translate one to 0.
    # If required, translate an adjacent pair to (0,1) before reducing.
    prefix = (0, 1) if adjacent else (0,)
    result = {}
    for rest in combinations(range(len(prefix), 16), 4 - len(prefix)):
        p = prefix + rest
        _, a, b, c = p
        # Exactly one of two opposite starts contributes iff the four
        # selected bits are all equal at the first start.
        val = [(e[a] & e[b] & e[c]).bit_count() % 2 for e, _ in data]
        tied = sum(1 << k for k, (i, j) in enumerate(ties) if val[i] == val[j])
        if tied != (1 << len(ties)) - 1:
            result.setdefault(tied, p)
    return result


def conditioned(groups, masks):
    """Check whether the information lower bound is attained in every group."""
    start = 0
    for group in groups:
        size = comb(len(group), 2)
        if not size:
            continue
        local = {(mask >> start) & ((1 << size) - 1) for mask in masks}
        k = (len(group) - 1).bit_length()
        if k == 1:
            assert 0 in local
        else:
            assert k == 2 and any(a & b == 0 for a, b in combinations(local, 2))
        start += size
    return (max(map(len, groups)) - 1).bit_length()


def check_list(data, groups, fixed, adjacent):
    for p in fixed:
        assert len(p) == 4 and p[0] == 0 and p[-1] < 16
        assert list(p) == sorted(set(p))
        assert not adjacent or p[1] == 1
    # Independently evaluate the *listed* quartets within each class,
    # even if other representatives were selected when coalescing probes.
    for group in groups:
        values = set()
        for i in group:
            e = data[i][0]
            values.add(tuple((e[a] & e[b] & e[c]).bit_count() % 2
                             for _, a, b, c in fixed))
        assert len(values) == len(group)


def count_covers(masks, rows, k):
    """Exhaust sorted k-subsets in two blocks using exact integer bitsets."""
    # A bit position denotes one possible suffix. To reduce work, store
    # incidence as bytearrays while building, then convert to integers.
    n = len(masks)
    length = max(2, k // 2)
    total = comb(n, length)
    incidence = [bytearray((total + 7) // 8) for _ in range(n)]
    starts = [0] * n
    for t, suffix in enumerate(combinations(range(n), length)):
        for j in suffix:
            incidence[j][t // 8] |= 1 << (t % 8)
        starts[suffix[0]] += 1
    positions = [int.from_bytes(bits, "little") for bits in incidence]
    # Suffixes occur in lexicographic order. later[j] keeps every suffix
    # starting strictly after j so no k-subset can be repeated or omitted.
    later = [(1 << total) - (1 << count) for count in accumulate(starts)]
    eligible = []
    for r in range(rows):
        hit = 0
        for j, mask in enumerate(masks):
            if not (mask >> r) & 1:
                hit |= positions[j]
        eligible.append(hit)
    # A prefix works with exactly the suffixes that separate every tie
    # it leaves unresolved. One bitwise AND tests all suffixes together.
    count = 0
    for prefix in combinations(range(n - length), k - length):
        left = masks[prefix[0]]
        for i in prefix[1:]:
            left &= masks[i]
        options = later[prefix[-1]]
        while left and options:
            bit = left & -left
            options &= eligible[bit.bit_length() - 1]
            left ^= bit
        count += options.bit_count()
    return count


def main():
    data = list(rings())
    assert len(data) == 2048
    for windows in (False, True):
        groups = partitions(data, windows)
        hist = Counter(map(len, groups))
        assert hist == ({1: 1464, 2: 292} if windows else {1: 120, 2: 872, 3: 8, 4: 40})
        ties = [pair for group in groups for pair in combinations(group, 2)]
        model = "Pairs plus windows" if windows else "Pairs"
        print(f"{model}, {len(groups)} groups, sizes {dict(sorted(hist.items()))}, "
              f"{len(ties)} ties")
        fixed = WINDOW_LIST if windows else PAIR_LIST
        local = ADJ_WINDOW if windows else ADJ_PAIR
        for adjacent, witness in ((False, fixed), (True, local)):
            masks = list(probes(data, ties, adjacent))
            expected = (85, 53) if windows else (111, 72)
            assert len(masks) == expected[adjacent]
            conditional = conditioned(groups, masks)
            assert conditional == (1 if windows else 2)
            check_list(data, groups, witness, adjacent)
            k = len(witness) - 1
            # A smaller cover would extend to one of size k. A positive
            # control on a tiny subfamily also checks suffix indexing.
            assert count_covers([0] * (k + 2), 1, k) == comb(k + 2, k)
            assert count_covers(masks, len(ties), k) == 0
            name = "adjacent" if adjacent else "unrestricted"
            print(f"  {name}, {len(masks)} useful masks, "
                  f"0 of {comb(len(masks), k)} size-{k} subsets cover, "
                  f"optima {conditional} conditional and {k + 1} fixed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable assertion checks")
    main()

"""Nonadaptive reconstruction from paired root distances and row sums, then
one selected parity per merge. Exact for clouds admitting rational coordinates.
Run directly to check the decoder. Only Python's standard library is required.
"""

from fractions import Fraction as F
from itertools import combinations, product
from random import Random

from recover import _dist, _sqrt, _rational, recover


def frame(pairs):
    """Return squared scale, fixed points and singleton slots in canonical order."""
    pairs = sorted((_rational(t), _rational(s)) for t, s in pairs)
    n = len(pairs)
    total = sum(t for t, _ in pairs)
    if not pairs or pairs[0] != (0, total) or (n > 1 and pairs[1][0] <= 0):
        raise ValueError("expected one root at zero with the correct row sum")
    us = [(total + n*t - s)/2 for t, s in pairs]
    k = sum(us)
    if k <= 0:
        raise ValueError("central root or inconsistent scale")
    slots = [(u, _sqrt(k*t - u*u)) for u, (t, _) in zip(us, pairs)]
    fixed, singles = [], []
    i = 0
    while i < n:
        p = slots[i]
        u, h = p
        j = i+1
        while j < n and slots[j] == p:
            j += 1
        if j-i == 2 and h:
            fixed.extend((p, (u, -h)))
        elif j-i == 1 and h:
            singles.append((i, p))
        elif j-i == 1:
            fixed.append(p)
        else:
            raise ValueError("impossible occupancy")
        i = j
    return k, fixed, singles


def _plan(upper):
    """Schedule the measurements without accessing a single observed count.

    Each instruction contains (row index, squared distance, toggling indices,
    first component, second component). Component labels are independent of bits.
    """
    n = len(upper)
    group = list(range(n))
    near = [[_dist(p, q) for q in upper] for p in upper]
    far = [[_dist(p, (u, -h)) for u, h in upper] for p in upper]
    edges = sorted(((far[i][j], upper[i][0]-upper[j][0], i, j)
                    for i in range(n) for j in range(n) if i != j), reverse=True)
    steps = []
    for d, _, i, j in edges:
        while group[i] != group[j]:
            # At a leaf, its row has just one unresolved neighbour. Otherwise
            # all other neighbours of either endpoint share a third component.
            def extra(a, b):
                return [z for z in range(n) if z != b and group[a] != group[z]
                        and far[a][z] == d]
            left, right = extra(i, j), extra(j, i)
            a = j if left and not right else i
            if left and right:
                c = group[left[0]]
                if c in (group[i], group[j]) or any(group[z] != c for z in left+right):
                    raise ArithmeticError("fourth-corner condition failed")
            toggle = [z for z in range(n) if z != a and d in (near[a][z], far[a][z])]
            # Symmetric difference after replacing signs by their component bits.
            odd = [False]*n
            for z in toggle:
                for vertex in (a, z):
                    g = group[vertex]
                    odd[g] = not odd[g]
            targets = [g for g in range(n) if odd[g]]
            if len(targets) != 2:
                raise ArithmeticError("row does not isolate two components")
            u, v = targets
            steps.append((a, d, toggle, u, v))
            group = [u if g == v else g for g in group]
    if len(steps) != max(n-1, 0):
        raise ArithmeticError("wrong number of merges")
    return steps


def _decode(upper, steps, deltas):
    group = list(range(len(upper)))
    bit = [0]*len(upper)
    for (i, _, toggle, u, v), delta in zip(steps, deltas, strict=True):
        if delta not in (0, 1):
            raise ValueError("expected a bit")
        for j in toggle:
            delta ^= bit[i] ^ bit[j]
        for z in range(len(upper)):
            if group[z] == v:
                bit[z] ^= delta
                group[z] = u
    return bit


def questions(pairs):
    """Pairs are (squared root distance, row sum of squares).

    Each query names the *unique* row by its pair and gives an unscaled squared
    distance. Supply the parity of that distance's multiplicity in this row.
    """
    pairs = sorted(pairs)
    k, _, singles = frame(pairs)
    return [(pairs[singles[i][0]], d/k)
            for i, d, *_ in _plan([p for _, p in singles])]


def reconstruct(pairs, answers):
    """Use only the sorted pairs and prescribed bits. Assumes realisable input."""
    k, fixed, singles = frame(pairs)
    upper = [p for _, p in singles]
    steps = _plan(upper)
    baseline = fixed + upper
    deltas = [b ^ (sum(_dist(upper[i], p) == d for p in baseline) % 2)
              for (i, d, *_), b in zip(steps, answers, strict=True)]
    bit = _decode(upper, steps, deltas)
    return sorted(fixed + [(u, -h if b else h)
                            for (u, h), b in zip(upper, bit, strict=True)]), k


def _test():
    rng = Random(448)
    counts = [0, 0, 0]
    def check(cloud, root):
        offsets = [(x-root[0], y-root[1]) for x, y in cloud]
        a, b = map(sum, zip(*offsets))
        rows = [(_dist(root, p), [_dist(p, q) for q in cloud]) for p in cloud]
        rng.shuffle(rows)
        pairs = [(t, sum(row)) for t, row in rows]
        if a == b == 0:
            try:
                questions(pairs)
            except ValueError as exc:
                assert "central" in str(exc)
                counts[1] += 1
                return
            raise AssertionError("central root")
        ask = questions(pairs)
        assert questions(reversed(pairs)) == ask
        assert len(set(ask)) == len(ask) == max(0, len(frame(pairs)[2])-1)
        bits = []
        for label, d in ask:
            row, = [r for t, r in rows if (t, sum(r)) == label]
            bits.append(row.count(d) % 2)
        result, k = reconstruct(pairs, bits)
        expect = sorted((a*x+b*y, a*y-b*x) for x, y in offsets)
        mirror = sorted((u, -v) for u, v in expect)
        assert k == a*a+b*b and result in (expect, mirror)
        assert recover(rows)[0] in (expect, mirror)
        counts[0] += 1
        counts[2] += len(bits)

    grid = list(product(range(3), repeat=2))
    for n in range(1, 10):
        for cloud in combinations(grid, n):
            for root in cloud:
                check(cloud, root)
    grid = list(product(range(-6, 7), repeat=2))
    for _ in range(100):
        cloud = rng.sample(grid, rng.randrange(4, 28))
        check(cloud, rng.choice(cloud))
    for cloud in [[(F(i, 7), F(j, 3)) for i, j in grid[:20]],
                  [(i, i*3) for i in range(11)],
                  [(i, j) for i, j in grid if i*i+j*j == 25],
                  [(0, 0), (2, 0), (1, 3), (1, -3), (4, 2), (5, 2), (6, -4)]]:
        for root in cloud:
            check(cloud, root)
    print("Rooted clouds: %d recovered, %d central, %d parity queries" % tuple(counts))

    # Independent sign tests need no centroid constraints. Each selected
    # bit string must occur exactly once after fixing the first sign.
    def delta(upper, signed, i, d):
        return (sum(_dist(signed[i], p) == d for p in signed)
                + sum(_dist(upper[i], p) == d for p in upper)) % 2
    cases = branches = 0
    pool = list(product(range(-2, 3), range(1, 4)))
    for upper in combinations(pool, 4):
        steps = _plan(upper)
        seen = set()
        for tail in product([0, 1], repeat=3):
            bits = (0, *tail)
            signed = [(x, -y if t else y) for (x, y), t in zip(upper, bits)]
            rhs = tuple(delta(upper, signed, i, d) for i, d, *_ in steps)
            got = _decode(upper, steps, rhs)
            assert all((x ^ got[0]) == y for x, y in zip(got, bits))
            seen.add(rhs)
            cases += 1
        assert len(seen) == 8
        group = list(range(len(upper)))
        for i, _, _, u, v in steps:
            branches += group[i] not in (u, v)
            group = [u if g == v else g for g in group]
    print(f"Arbitrary-slot sign cases: {cases} recovered, {branches} indirect merges")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    _test()

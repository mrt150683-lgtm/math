"""Reconstruct from a single noncentral, second-round geometric 1-WL colour.

Use recover([(squared_distance_to_root, row), ...]). A row contains all n
squared distances from that point, including its single zero. Both levels
are unordered. Input points must be distinct and admit rational coordinates.
The result (points, k) gives the cloud rooted at (0, 0) in a scaled frame.
Divide coordinates by sqrt(k) to restore the original distances. No floating
point calculations are used. Run this file directly for deterministic tests.
"""

from collections import defaultdict
from fractions import Fraction
from math import isqrt
from random import Random


def _rational(x):
    if not isinstance(x, (int, Fraction)):
        raise TypeError("use integers or fractions for exact squared distances")
    return Fraction(x)


def _sqrt(x):
    if x < 0:
        raise ValueError("negative squared height")
    y = Fraction(isqrt(x.numerator), isqrt(x.denominator))
    if y*y != x:
        raise ValueError("rational coordinates required in the scaled frame")
    return y


def _dist(p, q):
    return (p[0] - q[0])**2 + (p[1] - q[1])**2


def _solve(m, equations):
    """Unknowns occupy bits 0..m-1, the right side bit m."""
    pivots = {}
    mask = (1 << m) - 1
    for row in equations:
        while row & mask:
            i = (row & mask).bit_length() - 1
            if i not in pivots:
                pivots[i] = row
                break
            row ^= pivots[i]
        else:
            if row:
                raise ValueError("inconsistent distance parities")
    if len(pivots) != m:
        raise ValueError("unexpected ambiguity after fixing the reflection")
    solution = 1 << m
    for i in range(m):
        if (pivots[i] & solution).bit_count() % 2:
            solution |= 1 << i
    return solution & mask


def _equations(single, fixed, k):
    m = len(single)
    if m:
        yield 1  # set the first singleton's sign bit to zero
    for i, (p, row) in enumerate(single):
        # Work with distances multiplied by k. Start with all signs positive.
        eq = defaultdict(int)
        for t in row:
            eq[k*t] ^= 1 << m
        for q in fixed:
            eq[_dist(p, q)] ^= 1 << m
        for j, (q, _) in enumerate(single):
            near = _dist(p, q)
            eq[near] ^= 1 << m
            if i != j:
                far = _dist(p, (q[0], -q[1]))
                # Opposite signs toggle membership in both distance classes.
                change = (1 << i) ^ (1 << j)
                eq[near] ^= change
                eq[far] ^= change
        yield from eq.values()


def recover(colour):
    """Return (sorted scaled points, squared scale) or raise on invalid input."""
    data = sorted((_rational(t), tuple(sorted(map(_rational, row))))
                  for t, row in colour)
    n = len(data)
    if not n or any(len(row) != n or row[0] != 0 or row.count(0) != 1
                    for _, row in data):
        raise ValueError("each row must contain n distances and a single zero")
    root = tuple(t for t, _ in data)
    if data[0][1] != root:
        raise ValueError("root distances disagree with the root row")

    # With the root at zero and B the sum of the point vectors,
    # u_i = B dot x_i, k = B dot B, and v_i = det(B, x_i).
    total = sum(root)
    us = [(total + n*t - sum(row))/2 for t, row in data]
    k = sum(us)
    if k == 0:
        raise ValueError("central root")
    if k < 0:
        raise ValueError("negative squared scale")
    slots = defaultdict(list)
    for u, (t, row) in zip(us, data):
        slots[u, _sqrt(k*t - u*u)].append(row)

    fixed, single = [], []
    for p, rows in sorted(slots.items()):
        u, v = p
        if len(rows) == 1 and v:
            single.append((p, rows[0]))
        elif len(rows) == 1:
            fixed.append(p)
        elif len(rows) == 2 and v:
            fixed.extend([p, (u, -v)])
        else:
            raise ValueError("too many points at one position")

    signs = _solve(len(single), _equations(single, fixed, k))
    points = sorted(fixed + [(u, -v if signs >> i & 1 else v)
                             for i, ((u, v), _) in enumerate(single)])

    # Parity alone is not a validity check. Verify every exact row, including
    # the unordered rows at both members of each doubled slot.
    rebuilt = sorted(((u*u + v*v)/k,
                      tuple(sorted(_dist((u, v), q)/k for q in points)))
                     for u, v in points)
    if rebuilt != data:
        raise ValueError("reconstructed distances do not match the input")
    return points, k


def _test():
    rng = Random(20261214)
    checked = central = 0

    def check(points, a):
        nonlocal checked, central
        def distance(p, q):
            return sum((x-y)*(x-y) for x, y in zip(p, q))

        colour = []
        for p in points:
            row = [distance(p, q) for q in points]
            rng.shuffle(row)
            colour.append((distance(a, p), row))
        rng.shuffle(colour)
        offsets = [(x-a[0], y-a[1]) for x, y in points]
        bx, by = map(sum, zip(*offsets))
        if bx == by == 0:
            try:
                recover(colour)
            except ValueError as exc:
                if str(exc) != "central root":
                    raise
                central += 1
                return
            raise AssertionError("accepted central root")

        result, k = recover(colour)
        expected = [(bx*x+by*y, bx*y-by*x) for x, y in offsets]
        if k != bx*bx + by*by or result not in (
                sorted(expected), sorted((x, -y) for x, y in expected)):
            raise AssertionError((points, a, result))
        checked += 1

    grid = [(x,y) for x in range(3) for y in range(3)]
    for mask in range(1, 1 << len(grid)):
        points = [p for j, p in enumerate(grid) if mask >> j & 1]
        for a in points:
            check(points, a)
    print(f"All rooted subsets of a 3x3 grid: {checked} recovered, "
          f"{central} central roots rejected")

    examples = [
        [(i, 3*i-4) for i in range(-8, 9)],
        [(i, j) for i in range(5) for j in range(5)],
        [(i, j) for i in range(-5, 6) for j in range(-5, 6) if i*i+j*j == 25],
        [(0,0), (2,0), (1,-3), (1,3), (4,2), (5,2), (6,-4)],
        [(Fraction(x, 3), Fraction(y, 7)) for x, y in grid],
    ]
    for points in examples:
        for a in points:
            check(points, a)
    large = [(i,j) for i in range(-7, 8) for j in range(-7, 8)]
    for _ in range(100):
        points = rng.sample(large, rng.randint(4, 29))
        check(points, rng.choice(points))
    print(f"Total including special cases and random samples: {checked} recovered, "
          f"{central} central roots rejected")

    # A corrupted middle row on the line 0..4. All its parity counts and
    # its sum are unchanged, so this tests the final exact replay.
    bad = [(i*i, [(i-j)**2 for j in range(5)]) for i in range(5)]
    bad[2] = (4, [2, 3, 0, 2, 3])
    try:
        recover(bad)
    except ValueError as exc:
        if str(exc) != "reconstructed distances do not match the input":
            raise
    else:
        raise AssertionError("accepted corrupted data")
    print("Rejected a corrupted row with matching sum and parities")


if __name__ == "__main__":
    _test()

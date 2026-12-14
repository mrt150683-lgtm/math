"""Standalone supplementary checks for Section 7. Python 3.10+, standard library.
No files or network needed. Use python check_shapes.py with assertions enabled.
"""
from collections import Counter
from itertools import combinations
from math import isqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def motif(sign):
    return {x for x in range(84) if x % 12 in {0, 2, 6} or (sign*x) % 14 in {1, 3, 7}}


A, B = motif(1), motif(-1)
assert len(A) == len(B) == 39


def masks(U):
    # Bit x in entry d means that the target x+d is occupied.
    return [sum(1 << x for x in range(84) if (x+d) % 84 in U) for d in range(84)]


def all_counts():
    # A distinguished point is at offset 0. Repeated column residues impose
    # identical occupancy tests, regardless of the number of vertical lifts.
    a, b = masks(A), masks(B)
    checked = 0
    for size in range(1, 6):
        for offsets in combinations(range(1, 84), size-1):
            pos_a = neg_a = a[0]
            pos_b = neg_b = b[0]
            for d in offsets:
                pos_a &= a[d]
                neg_a &= a[-d]
                pos_b &= b[d]
                neg_b &= b[-d]
            left = pos_a.bit_count() + neg_a.bit_count()
            right = pos_b.bit_count() + neg_b.bit_count()
            assert left == right, (offsets, left, right)
            checked += 1
    assert checked == 1_932_988
    print(f"Orders 1 to 5: {checked:,} inversion-summed residue tests passed")


def copies(U, points, sign):
    return sorted(x for x in U if all((x+sign*d) % 84 in U and (t-4*d) % 14 == 0
                                       for d, t in points))


def counts(points):
    return [copies(u, points, s) for u in (A, B) for s in (1, -1)]


def ambient(limit):
    r = isqrt(limit)
    return [(d, t, d*d+t*t) for d in range(-r, r+1) for t in range(-r, r+1)
            if (t-4*d) % 14 == 0 and 0 < d*d+t*t <= limit]


def six():
    points = [(0, 0), (1, 4), (2, -6), (3, -2), (6, -4), (7, 0)]
    # Two nonorthogonal independent vectors fix the orthogonal part up to sign.
    for n, (d, t) in [(13, points[3]), (17, points[1])]:
        assert {(x, y) for x, y, r in ambient(n) if r == n} == {(d, t), (-d, -t)}
    u, v = points[3], points[1]
    assert u[0]*v[0]+u[1]*v[1] == -5 and u[0]*v[1]-u[1]*v[0] == 14
    assert counts(points) == [[0, 71], [], [], []]
    print("Six-site witness, roots in A+, A-, B+, B-:", counts(points))


def triangles(U):
    pooled, hist = Counter(), Counter()
    legs = ambient(400)
    for x in U:
        neighbours = [e for e in legs if (x+e[0]) % 84 in U]
        small = 0
        for (d, t, i), (e, u, j) in combinations(neighbours, 2):
            k = (d-e)**2 + (t-u)**2
            pooled[min(i, j), max(i, j), k] += 1
            if max(i, j, k) <= 40:
                small += 1
        hist[small] += 1
    return pooled, dict(sorted(hist.items()))


def six_site_predecessor(sign):
    # The six-site parameters in Section 7.1.
    # Root at the right angle. Each unordered leg pair counts once.
    cell = [(0, 5), (5, 0), (10, 5*sign), (20, -5), (25, 0), (30, -5*sign)]
    result = 0
    for x, y in cell:
        legs = [(a + i*40 - x, b + j*13 - y)
                for a, b in cell for i in (-1, 0, 1) for j in (-1, 0, 1)
                if (a+i*40-x)**2 + (b+j*13-y)**2 == 50]
        result += sum((a-c)**2 + (b-d)**2 == 100
                      for (a, b), (c, d) in combinations(legs, 2))
    return result


def orbit_check(U):
    # Independent comparison. Enumerate physical endpoints by translating
    # motif points. Compare with the finite definition in Tail.lean through 400.
    physical = Counter()
    for x in U:
        for y in U:
            for i in (0, 1):
                for j in range(-2, 3):
                    d, t = y+84*i-x, (4*y)%14 + 14*j - (4*x)%14
                    n = d*d + t*t
                    if d > 0 and 50 <= n <= 400:
                        physical[x, d, t, n] += 1
    # The quadratic equality forces d <= sqrt(n), t = +/-sqrt(n-d*d).
    selected = Counter()
    for n in range(50, 401):
        for d in range(1, isqrt(n)+1):
            h = isqrt(n-d*d)
            if h*h + d*d != n:
                continue
            for t in {-h, h}:
                k = t+n
                if 0 <= k <= 2*n and (k-n)%14 == 4*d%14:
                    for x in U:
                        if (x+d)%84 in U:
                            selected[x, d, t, n] += 1
    assert selected == physical and set(physical.values()) == {1}
    assert len(physical) == 694
    if U == A:
        assert physical[0, 1, -10, 101] == 1 and (0+1)//84 == 0
    return len(physical)


if __name__ == "__main__":
    all_counts()
    six()
    directional = counts([(0, 0), (-8, -4), (2, -6)])
    assert list(map(len, directional)) == [6, 0, 0, 6]
    print("Directional triangle, roots in A+, A-, B+, B-:", directional)
    pa, ha = triangles(A)
    pb, hb = triangles(B)
    assert pa == pb and len(pa) == 1920 and sum(pa.values()) == 33120
    assert ha == {0: 4, 1: 18, 2: 7, 4: 10}
    assert hb == {0: 6, 1: 10, 2: 13, 3: 8, 6: 2}
    print("Pooled triangle counts through leg square 400:", len(pa), "types,", sum(pa.values()), "incidences")
    print("Triangles per root (all sides squared <= 40), A and B:", ha, hb)
    earlier = [six_site_predecessor(s) for s in (1, -1)]
    assert earlier == [2, 0]
    print("Earlier six-site specialisation, pooled (50,50,100) triangles:", earlier)
    print("Geometric vs selected bond orbits, squares 50 to 400:", orbit_check(A), orbit_check(B))

"""Exact finite certificates for the comparisons in Section 7 and reference [4]. Python 3.9+ standard library.
Run with python check_predecessors.py (without -O). No network or data files.
See Section 7 for the interpretation of the six-site network.
"""
from collections import Counter
from itertools import combinations, product
from math import gcd, isqrt

if not __debug__:
    raise RuntimeError("Assertions are required. Run Python without -O.")


def vectors(motif, cell):
    w, h = cell
    return Counter(((x - a) % w, (y - b) % h)
                   for a, b in motif for x, y in motif)


def row(motif, point, cell):
    """Sign orbits of displacements. Includes the root once on both sides."""
    a, b = point
    w, h = cell
    return tuple(sorted((min((x-a) % w, (a-x) % w),
                         min((y-b) % h, (b-y) % h)) for x, y in motif))


def symmetries(motif, cell):
    """Signed-axis symmetries modulo the cell, including translations."""
    w, h = cell
    a, b = motif[0]
    for sx, sy in product((1, -1), repeat=2):
        for target_x, target_y in motif:
            u, v = (target_x - sx*a) % w, (target_y - sy*b) % h
            if {((sx*x + u) % w, (sy*y + v) % h) for x, y in motif} == set(motif):
                yield sx, sy, u, v


def edges(motif, cell, limit):
    """Exactly one representative per undirected nonloop bond up to limit.
    Translated copies of the same motif vertex are included.
    Each tuple is (source, target, x cell shift, y cell shift, length^2).
    """
    w, h = cell
    radius = isqrt(limit)
    ix = range(-(radius // w + 1), radius // w + 2)
    iy = range(-(radius // h + 1), radius // h + 2)
    for i, (a, b) in enumerate(motif):
        for j, (x, y) in enumerate(motif):
            for u, v in product(ix, iy):
                dx, dy = x - a + u*w, y - b + v*h
                d2 = dx*dx + dy*dy
                if (dx, dy) > (0, 0) and d2 <= limit:
                    yield i, j, u, v, d2


def connected(motif, bonds):
    """The quotient must be connected AND its cycle shifts span Z^2."""
    adj = [[] for _ in motif]
    for i, j, u, v, _ in bonds:
        adj[i].append((j, u, v))
        adj[j].append((i, -u, -v))
    lift = {0: (0, 0)}
    todo = [0]
    wind = set()
    while todo:
        i = todo.pop()
        a, b = lift[i]
        for j, u, v in adj[i]:
            if j not in lift:
                lift[j] = (a + u, b + v)
                todo.append(j)
            else:
                x, y = lift[j]
                wind.add((a + u - x, b + v - y))
    index = 0
    for (a, b), (c, d) in combinations(wind, 2):
        index = gcd(index, a*d - b*c)
    return len(lift) == len(motif) and index == 1


def check_pair(label, pair, cell, thresholds, signed=True):
    s, t = pair
    w, h = cell
    for motif, m in zip(pair, thresholds):
        assert len(set(motif)) == len(motif)
        assert all(0 <= x < w and 0 <= y < h for x, y in motif)
        all_edges = list(edges(motif, cell, m))
        assert connected(motif, all_edges)
        assert not connected(motif, (e for e in all_edges if e[-1] < m))
    assert Counter(row(s, p, cell) for p in s) == Counter(row(t, p, cell) for p in t)
    cs, ct = vectors(s, cell), vectors(t, cell)
    assert (cs == ct) == signed
    print(f"{label} | sites {len(s)} | folded rows equal | "
          f"vector counts equal {cs == ct} | bridge squares {thresholds}")
    return cs, ct


def pc(sign):
    # Eq. (2) of Pozdnyakov and Ceriotti, retaining the x and z coordinates.
    c, w, v = (10, 5 * sign), (20, -5), (5, 0)
    return sorted(((x + 20*k) % 40, ((-1)**k * z) % 13)
                  for x, z in (c, w, v) for k in (0, 1))


def gaussian_witness(motif, heights, m):
    # These are actual lifted points, not nearest-image distances on a torus.
    path = list(zip([0, 5, 10, 20, 25, 30, 40], heights))
    assert [(x, z % 13) for x, z in path[:-1]] == motif
    assert path[-1] == (40, path[0][1])
    lengths = Counter((x-a)**2 + (z-b)**2
                      for (a, b), (x, z) in zip(path, path[1:]))
    assert lengths == {50: 4, m: 2}
    # Distinct source vertices certify six different right-facing bond orbits.
    assert len(set(x for x, _ in path[:-1])) == 6
    twice_voltage = [int(x >= 20) for x, _ in motif]
    drops = []
    for i, j, u, v, n in edges(motif, (40, 13), m):
        twice_drop = twice_voltage[j] + 2*u - twice_voltage[i]
        if twice_drop:
            drops.append((i, j, twice_drop, n))
    assert sorted(drops) == [(2, 3, 1, m), (5, 0, 1, m)]
    print(f"  m={m}: four path bonds at 50, two at {m}, "
          "trial power through m = (1/2) q^m")


def main():
    s, q = pc(1), pc(-1)
    cell = (40, 13)
    check_pair("2022 family, chosen parameters", (s, q), cell, (109, 100))
    for motif in (s, q):
        assert (1, -1, 20, 0) in set(symmetries(motif, cell))
    for a, b in zip(s, q):
        assert a[0] == b[0] and row(s, a, cell) == row(q, b, cell)
    gaussian_witness(s, [5, 0, 5, 8, 13, 8, 5], 109)
    gaussian_witness(q, [5, 0, -5, -5, 0, 5, 5], 100)

    # Public manuscript in elazarg/fresh, Section 2, Figure 1.
    f = {(x, 5*y) for x, y in product(range(4), repeat=2) if x//2 == y//2}
    g = (f - {(0, 0), (2, 10)}) | {(2, 0), (0, 10)}
    cf, cg = check_pair("2026 public Fig. 1", (sorted(f), sorted(g)),
                        (4, 20), (26, 25), signed=False)
    assert (cf[1, 5], cg[1, 5]) == (4, 0)
    print("  directed multiplicity of (1,5) is 4 vs 0")

    # The 39-site control in Section 7.2. No transport approximation is used.
    def lift(sign):
        return [(x, (4*x) % 14) for x in range(84)
                if x % 12 in (0, 2, 6) or (sign*x) % 14 in (1, 3, 7)]
    a, b = lift(1), lift(-1)
    check_pair("Revision 1 control", (a, b), (84, 14), (49, 52))
    assert len(a) == len(b) == 39
    for motif in (a, b):
        assert set(symmetries(motif, (84, 14))) == {(1, 1, 0, 0)}
    print("  glide present for both six-site motifs, translations only for both controls")
    for p in a:
        x = (13*p[0]) % 84
        t = (x, (4*x) % 14)
        assert t in b and row(a, p, (84, 14)) == row(b, t, (84, 14))
    print("All finite checks passed.")


if __name__ == "__main__":
    main()

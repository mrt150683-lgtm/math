"""Exact finite certificates for the 144-site oblique pair. Python 3.9+.

Run 'python verify_seven.py' with assertions enabled. No third-party modules.
An optional --paths prints the cycles in actual planar coordinates.
The powers here describe only the finite critical network. Gaussian tails
and the passage to the asymptotic formula are justified in the manuscript.
"""
from collections import Counter, deque
from itertools import product
from math import isqrt
import sys

if not __debug__:
    raise RuntimeError("Assertions are required. Run without -O.")

A = {0, 1, 2, 4, 5, 9}
# Periods u=(24,12), v=(0,36). Record a voltage rise of one on u, zero on v.


def site(p, sign):
    """E = i(0,3) + j(2,7), i in A. O = (1,5) + i(0,3) + j(2,7), j in A."""
    x, y = p
    j = x//2
    if x % 2 == 0:
        return (y-7*j) % 36 in {3*i for i in A}
    return (y-5-7*j) % 3 == 0 and (j if sign == 1 else -j-1) % 12 in A


def lift(p, a, b):
    return p[0]+24*a, p[1]+12*a+36*b


def reduce_point(p):
    a, x = divmod(p[0], 24)
    b, y = divmod(p[1]-12*a, 36)
    assert lift((x, y), a, b) == p
    return (x, y), a, b


def trial(p, sign):
    """Values on motif representatives only."""
    x, y = p
    if sign == 1:
        return int(x >= 20 or (x == 14 and y in {25, 28})
                   or (x == 16 and y in {23, 26, 32, 35})
                   or (x == 18 and y in {3, 6, 27, 30, 33})
                   or (x == 19 and y not in {17, 20}))
    return int(x >= 12 or (x == 8 and y in {4, 7})
               or (x == 10 and y in {2, 5, 11, 14}))


def enumerate_edges(sign, m):
    """Positive lexicographic displacement chooses each undirected orbit once."""
    points = [p for p in product(range(24), range(36)) if site(p, sign)]
    assert len(points) == 144
    # Independent check by constructing the motif from the two layers.
    mask = {(0, 3*i) for i in A}
    direct = {reduce_point((x+2*j, y+7*j))[0]
              for x, y in mask for j in range(12)}
    direct |= {reduce_point((sign*(1+2*j), sign*(5+3*i+7*j)))[0]
               for j in A for i in range(12)}
    assert direct == set(points)
    R = isqrt(m)
    edges = []
    for p in points:
        for dx, dy in product(range(R+1), range(-R, R+1)):
            n = dx*dx+dy*dy
            if (dx, dy) <= (0, 0) or n > m:
                continue
            other = p[0]+dx, p[1]+dy
            q, a, b = reduce_point(other)
            assert site(other, sign) == (q in direct)
            if q in direct:
                edges.append((p, q, a, b, n))
    assert len(set(edges)) == len(edges)
    return points, edges


def adjacency(points, edges, m):
    adj = {p: [] for p in points}
    for i, (p, q, a, b, n) in enumerate(edges):
        if n <= m:
            adj[p].append((q, a, b, i, 1))
            adj[q].append((p, -a, -b, i, -1))
    return adj


def tree(adj, root):
    """A breadth-first tree, its paths, and the lifted periods at every vertex."""
    reached = {root: (0, 0, [])}
    queue = deque([root])
    while queue:
        p = queue.popleft()
        a, b, path = reached[p]
        for q, da, db, i, eps in adj[p]:
            if q not in reached:
                reached[q] = a+da, b+db, path+[(i, eps)]
                queue.append(q)
    return reached


def check_cycle(edges, path, root, expected_x, expected_y=None):
    p, a, b = root, 0, 0
    walk = [p]
    for i, eps in path:
        u, v, da, db, n = edges[i]
        assert eps in (-1, 1)
        if eps < 0:
            u, v = v, u
        assert u == p
        a, b = a+eps*da, b+eps*db
        p = v
        walk.append(lift(p, a, b))
        x, y = walk[-2]
        assert (walk[-1][0]-x)**2 + (walk[-1][1]-y)**2 == n
    assert p == root and a == expected_x
    if expected_y is not None:
        assert b == expected_y
    if "--paths" in sys.argv:
        print(f"  cycle ({a},{b})", walk)
    return a, b


def check(sign, m, h):
    points, edges = enumerate_edges(sign, m)
    short = adjacency(points, edges, m-1)
    full = adjacency(points, edges, m)
    root = (0, 0)
    at_m = tree(full, root)
    assert len(at_m) == 144
    counts = Counter(e[4] for e in edges)
    assert counts == ({2: 72, 5: 132, 8: 72, 9: 180} if sign == 1
                      else {2: 72, 5: 132, 8: 72}), counts
    print("S" if sign == 1 else "Q", "squared shell counts", dict(sorted(counts.items())))

    # A closed quotient walk with periods (0,1). Combine with any unit
    # horizontal cycle below to generate the full translation group.
    for i, (p, q, a, b, n) in enumerate(edges):
        x, y, left = at_m[p]
        u, v, right = at_m[q]
        if (x+a-u, y+b-v) == (0, 1):
            vertical = left+[(i, 1)]+[(j, -e) for j, e in reversed(right)]
            check_cycle(edges, vertical, root, 0, 1)
            break
    else:
        raise AssertionError("Missing vertical period")

    components = []
    unseen = set(points)
    while unseen:
        part = set(tree(short, min(unseen)))
        components.append(len(part))
        unseen -= part
    assert sorted(components) == ([144] if sign == 1 else [1]*9+[3, 132])

    # Trial drops vanish below m. Each exceptional bond at m closes
    # through the strictly shorter graph, yielding a unit horizontal cycle.
    currents = Counter()
    defects = []
    for i, (p, q, a, b, n) in enumerate(edges):
        delta = trial(q, sign)+a-trial(p, sign)
        if delta:
            assert n == m and abs(delta) == 1
            defects.append((p, lift(q, a, b), delta))
            _, _, back = tree(short, q)[p]
            path = [(i, 1)]+back
            check_cycle(edges, path, p, delta)
            for j, eps in path:
                currents[j] += eps*delta
    assert len(defects) == h
    # Check the total flow separately, for all possible voltage tables.
    balance = Counter()
    winding = 0
    energy = Counter()
    for i, (p, q, a, b, n) in enumerate(edges):
        f = currents[i]
        balance[p] -= f
        balance[q] += f
        winding += f*a
        energy[n] += f*f
    assert all(v == 0 for v in balance.values()) and winding == h
    assert energy[m] == h
    print("  shorter components", sorted(components))
    print("  nonzero trial drops", defects)
    print("  horizontal winding", winding, "squared current sums", dict(sorted(energy.items())))
    return energy


if __name__ == "__main__":
    S = check(1, 9, 8)
    Q = check(-1, 8, 1)
    assert S == {2: 84, 5: 202, 8: 168, 9: 8}
    assert Q == {2: 13, 5: 16, 8: 1}
    print("All finite cut, path, connectivity and flow certificates passed.")

"""Independent check of the oblique pair in a rectangular triple cell.

Run with Python 3.10+ and assertions enabled. No third-party dependencies.
The periods (72, 0) = 3u - v and (0, 36) = v avoid oblique edge reduction.
No trial voltages, currents, or paths from the original certificate are used.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import gcd

if not __debug__:
    raise RuntimeError("Run with assertions enabled, without -O or -OO.")

A = {0, 1, 2, 4, 5, 9}
W, H = 72, 36
OFFSETS = [(x, y) for x in range(W) for y in range(H) if (x+y) % 3 == 0]
OCTET = [(0, 0), (-1, 1), (1, 2), (-2, -4), (-4, -2), (-3, -3), (4, -1), (3, 3)]


def sites(sign):
    even = {(2*j, (3*i + 7*j) % H) for i in A for j in range(36)}
    odd = {((sign*(1 + 2*j)) % W, (sign*(5 + 3*i + 7*j)) % H)
           for i in range(12) for j in range(36) if j % 12 in A}
    assert len(even | odd) == 432
    return sorted(even | odd)


def masks(points):
    """A set bit marks a root from which the given displacement is occupied."""
    occupied = set(points)
    result = [sum(1 << i for i, (x, y) in enumerate(points)
                  if ((x+dx) % W, (y+dy) % H) in occupied) for dx, dy in OFFSETS]
    periods = [d for d, m in zip(OFFSETS, result) if m.bit_count() == len(points)]
    assert periods == [(0, 0), (24, 12), (48, 24)]
    return result


def dist2(a, b=(0, 0)):
    return (a[0]-b[0])**2 + (a[1]-b[1])**2


def octets(points):
    """Enumerate physical frames, then locate the other five points by distances."""
    occupied = set(points)
    # All points are within sqrt(20) of the root. Work in the plane before wrapping.
    vectors = list(product(range(-4, 5), repeat=2))
    assert max(map(dist2, OCTET)) == 20
    for x, y in points:
        by_norm = defaultdict(list)
        for a, b in vectors:
            if ((x+a) % W, (y+b) % H) in occupied:
                by_norm[a*a+b*b].append((a, b))
        for u, v in product(by_norm[2], by_norm[5]):
            if dist2(u, v) != 5:
                continue
            if all(any(dist2(p, u) == dist2(t, OCTET[1]) and dist2(p, v) == dist2(t, OCTET[2])
                       for p in by_norm[dist2(t)]) for t in OCTET[3:]):
                yield (x, y), u, v


def bonds(points):
    """Each unordered pair has at most one image within sqrt(17) < H/2."""
    for p, r in combinations(points, 2):
        dx, dy = r[0]-p[0], r[1]-p[1]
        i, j = -((dx+W//2)//W), -((dy+H//2)//H)
        n = (dx+i*W)**2 + (dy+j*H)**2
        if n <= 17:
            yield p, r, i, j, n


def components(points, edges, cutoff):
    """Propagate offsets in a spanning forest and measure remaining windings."""
    adj = defaultdict(list)
    for p, r, i, j, n in edges:
        if n <= cutoff:
            adj[p].append((r, i, j))
            adj[r].append((p, -i, -j))
    root, h, k, cycles = {}, {}, {}, set()
    for start in points:
        if start in root:
            continue
        root[start] = start
        h[start] = k[start] = 0
        stack = [start]
        while stack:
            p = stack.pop()
            for r, i, j in adj[p]:
                if r in root:
                    cycles.add((h[r]+i-h[p], k[r]+j-k[p]))
                else:
                    root[r] = start
                    h[r], k[r] = h[p]-i, k[p]-j
                    stack.append(r)
    return root, h, cycles


def critical_energy(root, h, edges, m):
    """Pin one component, then solve the critical-shell Kirchhoff equations.

    A voltage constant on lifted shorter components has representative values
    V[root[p]] + h[p]. An edge connecting two copies of the same component
    keeps its winding term even though its incidence row vanishes.
    """
    critical = [(root[p], root[r], h[r]+i-h[p]) for p, r, i, j, n in edges if n == m]
    reps = sorted(set(root.values()))
    size = len(reps)-1
    system = [[Fraction(0)]*(size+1) for _ in range(size)]
    for p, r, wind in critical:
        row = [int(x == r)-int(x == p) for x in reps[:-1]]
        for i, a in enumerate(row):
            if a:
                for j, b in enumerate(row + [-wind]):
                    system[i][j] += a*b
    # The pinned matrix is positive definite by critical connectivity.
    for i in range(size):
        pivot = system[i][i]
        assert pivot > 0
        system[i] = [a/pivot for a in system[i]]
        for j in range(size):
            if i != j:
                factor = system[j][i]
                system[j] = [x-factor*y for x, y in zip(system[j], system[i])]
    voltage = dict(zip(reps, [row[-1] for row in system] + [Fraction(0)]))
    balance = Counter()
    energy = Fraction(0)
    for p, r, wind in critical:
        drop = voltage[r] + wind - voltage[p]
        balance[p] -= drop
        balance[r] += drop
        energy += drop**2
    assert not any(balance.values())
    return energy


def check(name, points, m, expected_sizes, expected_coeff):
    edges = list(bonds(points))
    counts = Counter(e[-1] for e in edges)
    assert counts == {2: 216, 5: 396, 8: 216, 9: 540, 17: 396}
    root, h, cycles = components(points, edges, m-1)
    sizes = Counter(Counter(root.values()).values())
    assert sizes == expected_sizes
    assert all(i == 0 for i, j in cycles)
    full, _, winds = components(points, edges, m)
    assert len(set(full.values())) == 1
    # The gcd of all two-by-two minors is the index of the winding subgroup.
    index = gcd(*(i*v-j*u for (i, j), (u, v) in combinations(winds, 2)))
    assert index == 1
    energy = critical_energy(root, h, edges, m)
    # Unit rectangular rise corresponds to rise 1/3 under u. Three cells give
    # 3*(1/3)^2 of the primitive energy by periodicity and convex averaging.
    assert 3*energy == expected_coeff
    print(name, "shells", dict(sorted(counts.items())), "shorter size multiplicities", dict(sizes))
    print(name, "critical square", m, "winding index", index,
          "rectangular coefficient", energy, "primitive coefficient", 3*energy)


def main():
    s, q = sites(1), sites(-1)
    pairs = list(zip(masks(s), masks(q)))
    assert len(pairs) == 864
    for a, b in pairs:
        for c, d in pairs:
            assert (a & c).bit_count() == (b & d).bit_count()
    print("Directed triple counts agree for", len(pairs)**2, "admissible offset pairs.")
    origins = [(5, 25), (29, 1), (53, 13)]
    assert list(octets(s)) == [(p, (-1, 1), (1, 2)) for p in origins]
    assert not list(octets(q))
    print("Octet origins in S", origins, "and none in Q.")
    check("S", s, 9, {144: 3}, 8)
    check("Q", q, 8, {1: 27, 3: 3, 132: 3}, 1)


if __name__ == "__main__":
    main()

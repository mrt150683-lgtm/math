"""Exact, finite checks of the higher-dimensional argument in HIGHER_CHECK.md.

No external packages. Run python higher.py with assertions enabled. All input
clouds have integer coordinates and full affine dimension. The decoder sees
literal nested tuple colours, without coordinates or identifiers. Exhaustive
sign search is only for checking small examples, not a runtime claim.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import isqrt


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def dist2(x, y):
    return sum((a-b)**2 for a, b in zip(x, y))


def solve(rows, rhs):
    """Exact square solve, returning None on a singular system."""
    a = [list(map(Q, row)) + [Q(c)] for row, c in zip(rows, rhs)]
    for j in range(len(a)):
        i = next((i for i in range(j, len(a)) if a[i][j]), None)
        if i is None:
            return None
        a[i], a[j] = a[j], a[i]
        a[j] = [x/a[j][j] for x in a[j]]
        for i in range(len(a)):
            if i != j and a[i][j]:
                a[i] = [x-a[i][j]*y for x, y in zip(a[i], a[j])]
    return tuple(row[-1] for row in a)


def polar(points):
    """Enumerate the proof's vertex and direction by their tight constraints."""
    d = len(points[0])
    vertices = set()
    for rows in combinations(points, d):
        u = solve(rows, [1]*d)
        if u and all(dot(u, p) <= 1 for p in points):
            vertices.add(u)
    u = min(vertices, key=lambda v: (dot(v, v), v))
    active = [i for i, p in enumerate(points) if dot(u, p) == 1]
    for indices in combinations(active, d-1):
        anchors = [points[i] for i in indices]
        w = solve(anchors + [u], [0]*(d-1) + [-1])
        if not w or any(dot(w, points[i]) > 0 for i in active):
            continue
        step = min((1-dot(u, p))/dot(w, p) for p in points if dot(w, p) > 0)
        v = tuple(x + step*t for x, t in zip(u, w))
        assert v in vertices and step*dot(w, w) >= 2
        z = tuple(x + t/dot(w, w) for x, t in zip(u, w))
        assert dot(w, z) == 0
        assert all(dot(z, a) == 1 and dot(w, a) == 0 for a in anchors)
        assert all(dot(z, p) <= 1 for p in points)
        assert all(dot(z, p) < 1 for p in points if dot(w, p))
        return indices, w
    raise AssertionError("no polar direction found")


def colour(points, anchors):
    """Build two literal joint updates, retaining the previous colour."""
    dist = [[dist2(x, y) for y in points] for x in points]

    def wl(a, rounds):
        if not rounds:
            return tuple(tuple(dist[i][j] for j in a) for i in a)
        # A single replacement p is shared by every coordinate in this list.
        bag = [tuple(wl(a[:i] + (p,) + a[i+1:], rounds-1)
                     for i in range(len(a))) for p in range(len(points))]
        return wl(a, rounds-1), tuple(sorted(bag))

    return wl(anchors, 2)


def decode(second):
    """Extract anchor matrix and triples (anchor distances, norm^2, row)."""
    def vector(matrices):
        k = len(matrices)
        assert k >= 2
        # Moving slot i exposes the distance from the replacement to slot j.
        return tuple(matrices[(j+1) % k][(j+1) % k][j] for j in range(k))

    old, outer = second
    n = len(outer)
    entries = []
    for joint in outer:
        distances = vector([first[0] for first in joint])
        row = tuple(sorted(vector(matrices) for matrices in joint[-1][1]))
        entries.append((distances, sum(r[-1] for r in row), row))
    total = sum(s for _, s, _ in entries)
    triples = [(a, Q(2*n*s-total, 2*n*n), row) for a, s, row in entries]
    return old[0], sorted(triples)


def root(x):
    """Products of squared heights are rational squares in these examples."""
    y = Q(isqrt(x.numerator), isqrt(x.denominator))
    assert y*y == x
    return y


def recover(matrix, triples):
    """Enumerate all relative signs using only the decoded information."""
    k = len(matrix)
    norms = [next(r for a, r, _ in triples if a[i] == 0) for i in range(k)]
    gram = [[(norms[i]+norms[j]-matrix[i][j])/2 for j in range(k)]
            for i in range(k)]
    slots = Counter((a, r) for a, r, _ in triples)
    projections = []
    variable, signs = [], []
    for (a, r), count in sorted(slots.items()):
        b = [(r+t-s)/2 for t, s in zip(norms, a)]
        u = solve(gram, b)
        height2 = r-dot(u, b)
        assert height2 >= 0 and (count == 1 or (count == 2 and height2 > 0))
        if height2 and count == 1:
            variable.append(len(signs))
        signs.extend([1, -1][:count])
        projections.extend([(b, u, height2)]*count)

    # Each pair has two candidate distances, indexed by "opposite signs".
    pairs = []
    for i, (b, _, h) in enumerate(projections):
        row = []
        for j, (_, u, g) in enumerate(projections):
            c = triples[i][1] + triples[j][1] - 2*dot(b, u)
            delta = 2*root(h*g)
            row.append((c-delta, c+delta))
        pairs.append(row)

    # Fix the first variable's sign to quotient out simultaneous reflection.
    solutions = []
    for bits in product((1, -1), repeat=len(variable[1:])):
        for i, bit in zip(variable[1:], bits):
            signs[i] = bit
        distances = tuple(tuple(pair[signs[i] != signs[j]]
                                for j, pair in enumerate(row))
                          for i, row in enumerate(pairs))
        candidate = []
        for i, (a, r, _) in enumerate(triples):
            row = tuple(sorted(q[:-1] + (distances[i][j],)
                               for j, (q, _, _) in enumerate(triples)))
            candidate.append((a, r, row))
        # Sorting allows the two rows of a doubled slot to exchange places.
        if sorted(candidate) == triples:
            solutions.append(distances)
    assert len(solutions) == 1
    return solutions[0], 2**len(variable[1:])


def check_cloud(cloud):
    n, d = len(cloud), len(cloud[0])
    mean = tuple(Q(sum(col), n) for col in zip(*cloud))
    centred = [tuple(x-y for x, y in zip(p, mean)) for p in cloud]
    anchors, normal = polar(centred)
    # Extra tuples stress the profile extraction even with repeated anchors.
    tuples = [anchors, anchors[::-1], (anchors[0],)*(d-1)]
    for indices in tuples:
        matrix, triples = decode(colour(cloud, indices))
        a = [cloud[i] for i in indices]
        assert matrix == tuple(tuple(dist2(x, y) for y in a) for x in a)
        expected = []
        for p in cloud:
            first = tuple(dist2(p, x) for x in a)
            row = tuple(sorted(tuple(dist2(z, x) for x in a[:-1]+[p])
                               for z in cloud))
            expected.append((first, dist2(p, mean), row))
        assert triples == sorted(expected)
        if indices != anchors:
            continue
        rebuilt, trials = recover(matrix, triples)
        # Independently compare the full matrix to the true positions. The
        # only ordering freedom left is which half-space counts as positive.
        def ordered(orientation):
            order = sorted(range(n), key=lambda i: (
                expected[i][:2], orientation*dot(normal, centred[i])))
            return tuple(tuple(dist2(cloud[i], cloud[j]) for j in order)
                         for i in order)
        assert rebuilt in (ordered(1), ordered(-1))
    return trials


def spherical():
    """Check both extreme crossings on a finite set of deliberately tied rays."""
    left = [(1, -3, 4), (1, 0, 4), (1, 3, 4), (2, -3, 2),
            (2, 3, 2), (2, 0, 1), (1, 0, 1)]
    right = [(-x, y, z) for x, y, z in left]

    def score(u, v):
        # Signed square preserves the order of unit dot products.
        t = dot(u, v)
        return Q(t*abs(t), dot(u, u)*dot(v, v))

    def crossing(u, v):
        # y-coordinate at x=0 after projection to z=1.
        return Q(u[0]*v[1]-v[0]*u[1], u[0]*v[2]-v[0]*u[2])

    def subsets(points):
        return [s for k in range(1, len(points)+1) for s in combinations(points, k)]

    table = {(x, y): (score(x, y), crossing(x, y)) for x in left for y in right}
    cases = tied = interior = 0
    for a, b in product(subsets(left), subsets(right)):
        cases += 1
        q = max(table[e][0] for e in product(a, b))
        edges = [e for e in product(a, b) if table[e][0] == q]
        if len(edges) == 1:
            continue
        tied += 1
        degree = Counter(v for e in edges for v in e)
        crossings = [table[e][1] for e in edges]
        lo, hi = min(crossings), max(crossings)
        for (x, y), c in zip(edges, crossings):
            if degree[x] > 1 and degree[y] > 1:
                assert lo < c < hi
                interior += 1

    # Without a strict separator, then without a common open hemisphere:
    # all four cross edges tie, so none of their endpoints has degree one.
    for a, b in [([(1, 0, 1), (-1, 0, 1)], [(0, 1, 1), (0, -1, 1)]),
                 ([(1, 1, 0), (1, -1, 0)], [(-1, 0, 1), (-1, 0, -1)])]:
        assert len({score(x, y) for x, y in product(a, b)}) == 1
    assert interior > 0
    print(f"Spherical lemma: {cases} pairs of subsets, {tied} tied maxima, "
          f"{interior} non-leaf edges strictly interior, 2 negative controls")


def parity_plan(slots):
    """Preselect queries for singleton slots (foot, x, y, z), x,z positive.

    In residual 3-space the reflection negates z and x is the separator.
    The score is the unit dot product with the negated reflection. The
    crossing is measured on x=0 in the projection plane z=1.
    """
    ids = range(len(slots))
    tags = [(p[0], root(dot(p[1:], p[1:]))) for p in slots]
    near = [[dist2(p, q) for q in slots] for p in slots]
    far = [[dist2(p, (*q[:-1], -q[-1])) for q in slots] for p in slots]

    def edge(i, j):
        _, a, b, c = slots[i]
        _, x, y, z = slots[j]
        score = (c*z-a*x-b*y)/(tags[i][1]*tags[j][1])
        crossing = Q(b*x-a*y, a*z+c*x)
        return score, crossing, i, j

    edges = sorted((edge(i, j) for i in ids for j in ids if i != j), reverse=True)
    group = list(ids)
    plan = []
    indirect = 0
    for score, _, i, j in edges:
        while group[i] != group[j]:
            d = far[i][j]

            def toggles(a, b):
                return [k for k in ids if k != a and tags[k] == tags[b]
                        and d in (near[a][k], far[a][k])]

            def extras(a, b):
                rest = [k for k in toggles(a, b) if k != b and group[k] != group[a]]
                assert all(far[a][k] == d and edge(a, k)[0] == score for k in rest)
                return rest

            left, right = extras(i, j), extras(j, i)
            if left and right:
                for k, l in product(left, right):
                    assert edge(l, k)[0] > score
                    assert group[k] == group[l] and group[k] not in (group[i], group[j])
            a, b = (j, i) if left and not right else (i, j)
            toggle = toggles(a, b)
            odd = set()
            for k in toggle:
                # A pair within one group cancels, even if its near distance ties.
                odd.symmetric_difference_update([group[a]])
                odd.symmetric_difference_update([group[k]])
            u, v = sorted(odd)
            indirect += group[a] not in odd
            plan.append((a, tags[b], d, toggle, u, v))
            group = [u if g == v else g for g in group]
    assert len({step[:3] for step in plan}) == len(plan) == len(slots)-1
    return plan, tags, indirect


def sparse_signs():
    """Exercise every nonempty subset, then every sign pattern up to reflection."""
    # The first four directions on the radius-15 sphere force an indirect
    # merge. Repeated rays in other tags test conditioning on foot and radius.
    pool = [(0, 5, -10, 10), (0, 10, 10, 5), (0, 10, 5, 10), (0, 2, -5, 14),
            (3, 5, -10, 10), (0, 20, 20, 10), (3, 10, 5, 10), (0, 4, -10, 28)]
    schedules = trials = indirect = 0
    for m in range(1, len(pool)+1):
        for slots in combinations(pool, m):
            plan, tags, count = parity_plan(slots)
            schedules += 1
            indirect += count

            def answers(points):
                return tuple(sum(t == tag and dist2(points[a], q) == d
                                 for t, q in zip(tags, points)) % 2
                             for a, tag, d, *_ in plan)

            baseline = answers(slots)
            seen = set()
            for tail in product((0, 1), repeat=m-1):
                signs = (0, *tail)
                points = [(*p[:-1], -p[-1] if bit else p[-1])
                          for p, bit in zip(slots, signs)]
                observed = answers(points)
                seen.add(observed)
                group, offsets = list(range(m)), [0]*m
                for step, bit, base in zip(plan, observed, baseline):
                    a, _, _, toggle, u, v = step
                    delta = bit ^ base
                    for k in toggle:
                        delta ^= offsets[a] ^ offsets[k]
                    for k in range(m):
                        if group[k] == v:
                            offsets[k] ^= delta
                            group[k] = u
                assert tuple(b ^ offsets[0] for b in offsets) == signs
                trials += 1
            assert len(seen) == 2**(m-1)
    assert indirect > 0
    print(f"Tagged parity: {schedules} schedules, {trials} sign patterns recovered, "
          f"{indirect} indirect merges")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    for d in (3, 4):
        cube = list(product((-1, 1), repeat=d))
        cross = [tuple(s if i == j else 0 for i in range(d))
                 for j in range(d) for s in (-1, 1)]
        asymmetric = [tuple((i**j + 2*i*j) % 17 for j in range(1, d+1))
                      for i in range(9)]
        trials = sum(check_cloud(p) for p in (cube, cross, asymmetric))
        print(f"{d}D: 3 polar separators, 9 decoded tuple colours, "
              f"3 exact reconstructions over {trials} sign assignments")
    spherical()
    sparse_signs()

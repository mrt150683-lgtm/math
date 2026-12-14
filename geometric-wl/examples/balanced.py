"""Exact checks of the parity query bound and of the worked 3D example."""
from itertools import product
from fractions import Fraction as Q

from sparse import _plan, _dist


def check_heights(heights):
    """Find a dispensable measurement without any observed signs."""
    m = len(heights)
    upper = [(i+1, h) for i, h in enumerate(heights)]
    plan = _plan(upper)
    patterns = []
    answers = []
    for tail in product((0, 1), repeat=m-1):
        bits = (0, *tail)
        cloud = [(x, -h if t else h) for (x, h), t in zip(upper, bits)]
        if sum(y for x, y in cloud):
            continue
        observed = tuple(sum(_dist(cloud[i], p) == d for p in cloud) % 2
                         for i, d, *_ in plan)
        patterns.append(bits)
        answers.append(observed)
    if not patterns:
        return 0
    assert len(plan) == m-1
    assert any(len({a[:i]+a[i+1:] for a in answers}) == len(patterns)
               for i in range(m-1))
    if len(set(heights)) == 1:
        # Restore complementary sign choices and check that every even
        # difference on m bits occurs, as in the lower bound.
        codes = [sum(t << j for j, t in enumerate(b)) for b in patterns]
        codes += [((1 << m)-1) ^ x for x in codes]
        assert len({x ^ y for x in codes for y in codes}) == 2**(m-1)
    return len(patterns)


def worked():
    from higher import dist2
    a = (5, 0, 0)
    pts = [a, (5, 1, 0), (-8, -1, 0), (2, 4, 5), (2, -4, 5), (4, 0, -7), (-10, 0, -3)]
    assert tuple(map(sum, zip(*pts))) == (0, 0, 0)
    positions = [(x-5, y, abs(z)) for x, y, z in pts[3:]]
    assert [dist2(p, a) for p in pts[3:]] == [50, 50, 50, 234]
    def far(i, j):
        x, y, z = positions[j]
        return dist2(positions[i], (x, y, -z))
    def projection(i, j):
        x, y, z = positions[i]
        u, v, w = positions[j]
        # Weighted average of y/z and -v/w at the crossing in height one.
        return Q(u*y-x*v, u*z+x*w)
    edges = [(i, j) for i in range(3) for j in range(3) if i != j]
    assert all(far(i, j) == 164 for i, j in edges)
    assert max(edges, key=lambda p: projection(*p)) == (0, 1)
    for x, y, z in positions[:3]:
        p, q, r = positions[-1]
        raw = -x*p-y*q+z*r
        assert raw < 0 or raw**2 * 50**2 < 32**2 * 50*234
    assert sum(dist2(a, p) == 50 and dist2(pts[3], p) == 164 for p in pts) == 1
    print("Worked 3D example: centroid, tags, extremal pivot and first parity checked")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    from itertools import combinations_with_replacement
    n = tests = 0
    for m in range(2, 11):
        for h in combinations_with_replacement((1, 2, 3), m):
            k = check_heights(h)
            n += (k > 0)
            tests += k
    print(f"Height balance: {n} feasible lists, {tests} assignments up to reflection")
    print("Every even difference attained on equal heights at sizes 2, 4, 6, 8 and 10")
    worked()

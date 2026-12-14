"""Direct translation checks for the second family, n = 4 through 7.

Run with Python 3.10+. Each site's binary digits, from least significant
upwards, are p_1,...,p_k,b,r,t. A word is an integer with one bit per
site. The family is x = t + br + b(u.p) + Q_A(p) over F2.
"""

from itertools import combinations
from math import comb


def span(generators):
    values = [0]
    for g in generators:
        values += [v ^ g for v in values]
    return values


def shifted_columns(k):
    """Pack each coordinate of i+g over all starting sites i."""
    b, r, t = 1 << k, 2 << k, 4 << k
    sites = range(2 * t)
    for g in sites:
        # Addition in C4 carries b into r. For odd k there is a second
        # C4 factor whose low digit p_1 carries into t.
        row = [i ^ g ^ (r if i & g & b else 0)
               ^ (t if k % 2 and i & g & 1 else 0) for i in sites]
        yield tuple(sum(1 << i for i, j in enumerate(row) if j >> a & 1)
                    for a in range(k + 3))


def nonsingular(k, edges, a):
    """Independently check whether A + E maps onto the full k-space."""
    columns = [k % 2] + [0] * (k - 1)
    for j, (s, v) in enumerate(edges):
        if a >> j & 1:
            columns[s] ^= 1 << v
            columns[v] ^= 1 << s
    return len(set(span(columns))) == 1 << k


def six_class_example():
    # Compare all labelled translates in C4 x C4 x C2 against the cosets.
    sites = [(i,j,t) for i in range(4) for j in range(4) for t in range(2)]
    def field(function):
        return sum(function(i & 1, i >> 1, j & 1, j >> 1, t) << h
                   for h,(i,j,t) in enumerate(sites))
    direction = set(span([field(fn) for fn in (
        lambda x,r,y,s,t: 1, lambda x,r,y,s,t: x, lambda x,r,y,s,t: y,
        lambda x,r,y,s,t: r ^ (x & y), lambda x,r,y,s,t: s ^ (x & y))]))
    assert len(direction) == 32
    seen = set()
    for p,q in ((0,1),(1,0),(1,1)):
        for u in (0,1):
            word = field(lambda x,r,y,s,t: t ^ (r & ((p & x) ^ ((p ^ q) & y)))
                         ^ (s & ((q & x) ^ (p & y))) ^ (u & x & y))
            orbit = {sum(((word >> (8*((i+a)%4) + 2*((j+b)%4) + (t^c))) & 1) << h
                         for h,(i,j,t) in enumerate(sites)) for a,b,c in sites}
            assert {word ^ z for z in orbit} == direction
            assert not seen.intersection(orbit)
            seen.update(orbit)
    assert len(seen)==192
    print("n=4, d=5, six parallel classes, 192 distinct translates")


def check(n, expected_forms):
    k, d = n - 2, n + 1
    edges = list(combinations(range(k), 2))
    # For k=3 the carry makes det(A+E) equal to A_23, the last
    # coefficient in combinations order. Test this on all eight forms.
    fixed = 0
    tested_edges = edges
    if k == 3:
        assert edges[-1] == (1, 2)
        fixed = 1 << (len(edges) - 1)
        tested_edges = edges[:-1]
    cost = k + comb(k, 2) - (k == 3)
    size = 1 << d
    ones = (1 << size) - 1
    # Precompute actual translates of b(u.p) and t+br+Q_A separately.
    # Combining these two tables evaluates every word at every shift.
    linear = [[] for _ in range(1 << k)]
    quadratic = [[] for _ in range(1 << len(edges))]
    shifted = list(shifted_columns(k))
    for *p, b, r, t in shifted:
        for u, value in enumerate(span(b & bit for bit in p)):
            linear[u].append(value)
        for a, value in enumerate(span(p[i] & p[j] for i, j in edges)):
            quadratic[a].append(t ^ (b & r) ^ value)

    # L consists of affine functions of p,b,r. Parallel d-dimensional
    # cosets have equal parities through order d. The coefficient of the
    # top-degree monomial of a product of d evaluations depends only on L.
    direction = set(span([ones, *shifted[0][:-1]]))
    assert len(direction) == size
    # The origin and p,b,r unit sites are pivots with t=0. Appending
    # one mixed site reads one complemented parameter bit.
    pivots = 1 | sum(1 << (1 << i) for i in range(d - 1))
    extra = [(1 << k) | (1 << i) for i in range(k)]
    extra += [(1 << i) | (1 << j) for i, j in tested_edges]
    assert pivots.bit_count() == d and len(set(extra)) == cost
    assert all(not (pivots >> j & 1) for j in extra)

    forms = set()
    recovered = set()
    for a, q in enumerate(quadratic):
        feasible = nonsingular(k, edges, a)
        if k == 3:
            assert feasible == bool(a & fixed)
        for u, line in enumerate(linear):
            word = q[0] ^ line[0]
            orbit = {v ^ w for v, w in zip(q, line)}
            assert (len(orbit) == size) == feasible
            if not feasible:
                continue
            forms.add(a)
            assert {v ^ word for v in orbit} == direction
            occupied = [v for v in orbit if v & pivots == pivots]
            assert occupied == [ones ^ word]
            decoded = sum((1 ^ (occupied[0] >> j & 1)) << i
                          for i, j in enumerate(extra))
            assert decoded | (fixed << k) == (a << k) | u
            recovered.add(decoded)

    assert len(forms) == expected_forms
    assert len(recovered) == len(forms) * (1 << k)
    if k == 3:
        assert cost == 5 and len(recovered) == 32
    # All u occur for every feasible A. It suffices to use u'=0 in the
    # second summand. Each (d+1)-site test is affine in the parameters
    # since the restriction of L either has a kernel or hyperplane image.
    form_sums = {a ^ b for a in forms for b in forms}
    differences = {(s << k) | u for s in form_sums for u in range(1 << k)}
    assert differences == set(range(1 << cost))
    print(f"n={n}, d={d}, {len(forms)} feasible forms, {len(recovered)} orbits, "
          f"{size} translates each, {len(differences)} differences, "
          f"{cost} fixed probes")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable assertion checks")
    six_class_example()
    check(5, 4)
    check(6, 28)
    check(7, 448)

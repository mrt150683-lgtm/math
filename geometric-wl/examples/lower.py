"""Exact lower bounds for geometric 1-WL on complete planar distance graphs.

The 154-gon example is from elazarg/fresh, commit 73fbb22f2eadf926e08cdfb51cc2103c5c1b1256,
sources/tool-proposals/pilots-08/welded-circles-single-sheet-collision.md.
The 84-gon variant follows the same split into two parity classes.
"""

from collections import Counter


def distance_label(n, x, y):
    # Folded grid steps 0..n/2 correspond to strictly increasing chord
    # lengths 2 sin(pi*step/n) on the unit circle. Multiply the steps by
    # six so the radius has label n. This is the same as step 14 when
    # n=84, but is distinct from every chord label when n=154.
    if x is None or y is None:  # None represents the centre
        return 0 if x is y else n
    return 6 * min((x-y) % n, (y-x) % n)


def colours(n, points):
    # Include the unique self-distance and retain every multiplicity.
    first = {x: tuple(sorted(distance_label(n, x, y) for y in points))
             for x in points}
    second = {x: (first[x], tuple(sorted((distance_label(n, x, y), first[y])
                                         for y in points))) for x in points}
    return first, second


def check(n, size, a, b, multiplier, periods):
    assert len(a) == len(b) == size
    assert {multiplier*x % n for x in a} == b
    # Each parity layer splits into complete orbits of a nonidentity
    # rotation. Each orbit is a regular polygon whose vector sum is zero.
    # Thus the centre is the centroid, including after we adjoin it.
    for points in (a, b):
        for parity, step in enumerate(periods):
            layer = {x for x in points if x % 2 == parity}
            assert layer and 0 < step < n and n % step == 0
            assert {(x + step) % n for x in layer} == layer

    # The centroid forces any isometry to fix the centre. Its action on
    # the circle must be a rotation or reflection. A single matched
    # vertex forces the angular shift to be a whole number of grid steps.
    for direction in (1, -1):
        for shift in range(n):
            assert {(shift + direction*x) % n for x in a} != b

    a1, a2 = colours(n, a)
    b1, b2 = colours(n, b)
    assert all(a1[x] == b1[multiplier*x % n] for x in a)
    assert Counter(a1.values()) == Counter(b1.values())
    assert set(a2.values()).isdisjoint(b2.values())
    print(f"{n}-gon, {size} sites: no congruence among {2*n} maps, "
          f"{size} matching first rows ({len(set(a1.values()))} distinct), "
          "no shared second colour")

    # The centroid restriction on the single-root theorem matters. Adding
    # the centre gives it one common distance to every old point, so its
    # second colour remembers only the multiset of the augmented first rows.
    c1, c2 = colours(n, a | {None})
    d1, d2 = colours(n, b | {None})
    assert Counter(c1.values()) == Counter(d1.values())
    assert c2[None] == d2[None]
    assert Counter(c2.values()) & Counter(d2.values()) == Counter([c2[None]])
    print(f"  With centre, {size+1} sites: only the centroid's second colour matches")


def ten():
    # Integer coordinates in the basis (1,0), (0,sqrt(3)).
    s = [(2,0), (-2,0), (3,1), (-3,-1), (6,0), (-3,3), (-3,-3), (6,2), (-6,2), (0,-4)]
    t = [(2,0), (-2,0), (-3,1), (3,-1), (6,0), (-3,-3), (-3,3), (-6,2), (6,2), (0,-4)]
    def sq(p, q):
        return (p[0]-q[0])**2 + 3*(p[1]-q[1])**2
    def rows(c):
        return [tuple(sorted(sq(x,y) for y in c)) for x in c]
    def two(c):
        r = rows(c)
        return [(r[i], tuple(sorted((sq(p,q), row) for q, row in zip(c,r))))
                for i, p in enumerate(c)]
    def witnesses(c):
        return [(i,j) for i,p in enumerate(c) for j,q in enumerate(c)
                if sq(p,q) == 4 and {16,28} <= {sq(p,z) for z in c if sq(q,z) == 12}]
    assert rows(s) == rows(t) and witnesses(s) and not witnesses(t)
    assert set(two(s)).isdisjoint(two(t))
    for cloud in s,t:
        assert len(set(cloud)) == 10 and tuple(map(sum,zip(*cloud))) == (0,0)
        cloud.append((0,0))
    assert rows(s) == rows(t) and two(s)[-1] == two(t)[-1]
    assert set(two(s)) & set(two(t)) == {two(s)[-1]}
    print("10 sites: identical first rows, incompatible triangles, disjoint second colours")
    print("11 sites: adjoining the centroid gives exactly one shared second colour")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    ten()
    residues = {0, 1, 3}
    check(154, 54,
          {x for x in range(154) if (x % 7 if x % 2 == 0 else x % 11) in residues},
          {x for x in range(154) if (-x % 7 if x % 2 == 0 else x % 11) in residues},
          111, (14, 22))
    even = {x for x in range(84) if x % 12 in {0, 2, 6}}
    odd = {x for x in range(84) if x % 14 in {1, 3, 7}}
    check(84, 39, even | odd, even | {-x % 84 for x in odd}, 13, (12, 14))

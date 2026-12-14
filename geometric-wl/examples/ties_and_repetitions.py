"""Exact regression checks for Sections 5 and 9. Standard library only.

Each list entry is an occurrence. No index labels are visible to refinement.
The independent congruence test minimises the upper triangle of the full
distance matrix over every permutation of the occurrence indices.
"""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product


def sq(p, q):
    return sum((x-y)**2 for x, y in zip(p, q))


def ordered_ties():
    # The first anchor is the origin of the residual coordinates. Heights
    # use the third coordinate. The separator normal is (1/5,0,0).
    o, a = (5, 0, 0), (5, 1, 0)
    i, j, k = (4, 1, 1), (4, -1, 1), (3, -2, -2)
    points = [o, a, (-21, 1, 0), i, j, k]
    assert tuple(map(sum, zip(*points))) == (0, 0, 0)
    assert all(p[0] < 5 for p in points if p[2])
    assert (sq(j, o), sq(k, o)) == (3, 12)

    def key(p, q):
        # u_p is proportional to (x,y,z), lifted to the upper side.
        # The opposite endpoint is proportional to (-r,-s,t).
        x, y, z = p[0]-5, p[1], abs(p[2])
        r, s, t = q[0]-5, q[1], abs(q[2])
        delta = z*t-x*r-y*s
        # Squaring with sign retained preserves the ordering of scores.
        score = Fraction(delta*abs(delta), sq(p, o)*sq(q, o))
        crossing = Fraction(r*y-x*s, r*z+x*t)
        return score, crossing

    scores = {(p,q): key(p,q) for p,q in permutations([i,j,k], 2)}
    best = max(scores.values())
    assert best == (Fraction(1,9), 1)
    assert {e for e, v in scores.items() if v == best} == {(i,j),(i,k)}
    assert all(scores[q,p] == (u,-v) for (p,q),(u,v) in scores.items())

    # Equal tags need the shared index in the same ordered position.
    plane = [(2,0), (-2,0), (0,-2), (-1,1), (1,1)]
    assert tuple(map(sum, zip(*plane))) == (0,0)
    pairs = {(p,q): ((p[0]-q[0])**2+(abs(p[1])+abs(q[1]))**2, p[0]-q[0])
             for p,q in permutations(plane[2:], 2)}
    u,v,w = plane[2:]
    assert pairs[u,v] == pairs[w,u] == max(pairs.values()) == (10, 1)
    print("Ordered ties: different tags in 3D and opposite index roles in 2D checked")


def matrix_signature(d):
    ids = range(len(d))
    edges = list(combinations(ids,2))
    return min(tuple(d[p[i]][p[j]] for i,j in edges) for p in permutations(ids))


def vertex_signature(d):
    rows = [tuple(sorted(row)) for row in d]
    return tuple(sorted((rows[i], tuple(sorted(zip(row,rows)))) for i,row in enumerate(d)))


def pair_signature(d):
    # The initial ordered 2x2 matrix is determined by d[i][j]. Position
    # replacement for the same p gives the pair (colour[p,j], colour[i,p]).
    ids = range(len(d))
    colours = d
    for _ in range(2):
        colours = [[(colours[i][j], tuple(sorted((colours[p][j], colours[i][p])
                    for p in ids))) for j in ids] for i in ids]
    return tuple(sorted(c for row in colours for c in row))


def compare(space, largest, signature):
    total = repeats = classes = 0
    for n in range(1, largest+1):
        forward, reverse = {}, {}
        for points in combinations_with_replacement(space, n):
            d = [[sq(p,q) for q in points] for p in points]
            key = signature(d)
            canonical = matrix_signature(d)
            assert forward.setdefault(key, canonical) == canonical
            assert reverse.setdefault(canonical, key) == key
            total += 1
            repeats += len(set(points)) < n
        classes += len(forward)
    print(f"{len(space[0])}D: {total} multisets, {repeats} with repeats, "
          f"{classes} congruence classes, exact two-round agreement")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    ordered_ties()
    compare(list(product(range(3),range(2))), 6, vertex_signature)
    compare(list(product(range(2),repeat=3)), 5, pair_signature)

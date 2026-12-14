"""Direct checks on the oblique cell, independent of the Lean definitions.
Standard library, Python 3.10+. Run with assertions enabled.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Assertions required.")

A = {0, 1, 2, 4, 5, 9}
X = [(x,y) for x in range(24) for y in range(36) if (x+y)%3 == 0]
origin = (0,0)


def add(p, q):
    x, y = p[0]+q[0], p[1]+q[1]
    return x%24, (y - 12*(x//24))%36


def neg(p):
    return add(origin, (-p[0],-p[1]))


def pos(u, v):
    assert u%2 == v%2
    return add(origin, (v, (3*u+7*v)//2))


E = {pos(2*i, 2*j) for i in A for j in range(12)}
O = {pos(2*i+1, 2*j+1) for j in A for i in range(12)}
S, Q = E | O, E | {neg(p) for p in O}
assert len(S) == len(Q) == 144 and len(X) == 288
assert {x for x in range(12) if (x+6)%12 not in A} == A


def count(offsets):
    return sum(all((a+d)%12 in A for d in offsets) for a in range(12))


for a, b in product(range(12), repeat=2):
    assert count([0,a,b]) == count([0,-a,-b])

mate = {pos(u,v):pos(u,-v) for u,v in product(range(24), repeat=2) if u%2 == v%2}
assert {mate[p] for p in S} == Q
for p in S:
    for d in X:
        assert sum(add(p,t) in S for t in (d,neg(d))) == sum(
            add(mate[p],t) in Q for t in (d,neg(d)))
print("144 matched sites, all 288 offset classes paired with their negatives.")


def masks(U):
    return {d:sum(1 << i for i,p in enumerate(X) if p in U and add(p,d) in U) for d in X}


s, q = masks(S), masks(Q)
for d, t in product(X, repeat=2):
    assert (s[d]&s[t]).bit_count() == (q[d]&q[t]).bit_count()
print("Directed triple counts equal in all 82,944 displacement pairs.")

D = [(0,0),(-1,1),(1,2),(-2,-4),(-4,-2),(-3,-3),(4,-1),(3,3)]
def squared(a,b):
    return sum((x-y)**2 for x,y in zip(a,b))


# Enumerate all isometric embeddings with first point at zero by matching
# distances successively. No assumption about the allowed orientations.
def embed(prefix):
    k = len(prefix)
    if k == len(D):
        yield prefix
        return
    for x,y in product(range(-5,6), repeat=2):
        if (x+y)%3 == 0 and all(squared((x,y),p) == squared(D[k],D[j])
                               for j,p in enumerate(prefix)):
            yield from embed(prefix+[(x,y)])


assert max(squared(origin,p) for p in D) < 36
assert len(set(sum(squared(d,t) for t in D) for d in D)) == 8
frames = list(embed([origin]))
assert len(frames) == 4
copies = [[(p,F) for p in U for F in frames if all(add(p,d) in U for d in F)]
          for U in (S,Q)]
assert copies == [[((5,25), D)], []]
print("Octet: four possible frames, one occurrence in S at (5,25), none in Q.")


# A rooted triangle statistic can distinguish the sets even though the
# pooled statistics match. Search small squared side cutoffs exactly.
def triangles(U,n):
    offsets = [(d,t) for d,t in product(range(-10,11),repeat=2)
               if 0 < d*d+t*t <= n and (d+t)%3 == 0]
    return Counter(sum(squared(a,b) <= n for a,b in
                       combinations([d for d in offsets if add(p,d) in U],2)) for p in U)


for n in range(2,101):
    a,b = triangles(S,n),triangles(Q,n)
    if a != b:
        assert n == 17 and (a[8], b[8]) == (4,6)
        print("At squared cutoff 17, sites incident to exactly 8 triangles:",a[8],b[8])
        break
else:
    raise AssertionError("Check triangle statistic")

# The explicit corollary uses only the uniform leading-ratio error estimate.
r = Fraction(1,2**34)
lower = Fraction(1,8)/r - 10**7
assert lower == 2_137_483_648 and lower > 2*10**9
print("At q=2^(-34), the lower ratio bound from the error estimate is",lower)

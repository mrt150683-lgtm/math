"""Small cases of sharpness, including a complete d=5 search. Python 3.10+."""
from itertools import combinations
from math import comb


def rank(vec):
    pivots = {}
    for v in vec:
        while v:
            i = v.bit_length() - 1
            if i not in pivots:
                pivots[i] = v
                break
            v ^= pivots[i]
    return len(pivots)


def case(a, d):
    n = d - 1
    N = 1 << n
    pairs = list(combinations(range(n), 2))
    D = len(pairs)
    # Site index = p + N*t. For a=2, p bit zero is the low bit in C4.
    def add(i,j):
        return i ^ j ^ (N if a == 2 and (i & j & 1) else 0)
    moves = [[add(i,j) for j in range(2*N)] for i in range(2*N)]
    linear = [sum(((i & j).bit_count() % 2) << j for j in range(N)) for i in range(N)]
    L = {v for x in linear for v in (x, x ^ ((1 << N)-1))}
    assert len(L) == 1 << d
    def orbit(base):
        # Store only the t=0 half. The t=1 half is always its complement.
        return {sum((((base >> (j % N)) ^ (j // N)) & 1) << i
                    for i,j in enumerate(row[:N])) for row in moves}
    def matrix(code):
        rows = [int(i == 0 and a == 2) for i in range(n)]
        for l,(i,j) in enumerate(pairs):
            if code >> l & 1:
                rows[i] |= 1 << j
                rows[j] |= 1 << i
        return rows
    def quadratic(code):
        return sum((sum((code >> l) & (p >> i) & (p >> j) & 1
                        for l,(i,j) in enumerate(pairs)) % 2) << p for p in range(N))
    feasible = set()
    members = set()
    for code in range(1 << D):
        q = quadratic(code)
        match = orbit(q)
        assert (len(match) == 2*N) == (rank(matrix(code)) == n)
        if len(match) < 2*N:
            continue
        feasible.add(code)
        assert match == {q ^ v for v in L}
        assert not members.intersection(match)
        members.update(match)
        pivot = 1 | sum(1 << (1 << j) for j in range(n))
        assert sum((v & pivot) == pivot for v in match) == 1
        for b,(i,j) in enumerate(pairs):
            probe = pivot | (1 << ((1 << i) + (1 << j)))
            hits = sum((v & probe) == probe for v in match)
            assert hits == 1 - ((code >> b) & 1)
    assert {c ^ e for c in feasible for e in feasible} == set(range(1 << D))
    assert len(feasible) == (28 if d == 5 else 448)
    print(f"d={d}, a={a}, {len(feasible)} classes, {1<<D} differences, {D} separating probes")
    if d == 5 and a == 1:
        # Check all complementary rows against the affine coset criterion.
        seen = set()
        count = 0
        for q in range(1 << N):
            if q in seen:
                continue
            O = orbit(q)
            seen.update(O)
            if len(O) == 2*N:
                count += 1
                assert ({v ^ q for v in O} == L) == (q in members)
        # Subspace inclusion-exclusion on the four low bits. A stabilizer
        # of dimension r disjoint from the top axis has 2^r graph lifts.
        free_words = 65536 - 15*2*256 + 35*4*2*16 - 15*8*8*4 + 16*64*2
        assert count * (2*N) == free_words and len(seen) == 65536
        print(f"d=5, all {count} free classes tested for this direction space")


def staircases():
    # All monomial staircases of the required size for each group type up to n=7.
    def types(n, low=1):
        if n == 0:
            yield ()
        for j in range(low,n+1):
            for tail in types(n-j,j):
                yield (j,)+tail
    for n in range(4,8):
        tested = best = exceptional = other = 0
        for powers in types(n):
            s = len(powers)
            def outside(D):
                boundary = set()
                for v in D:
                    for i,a in enumerate(powers):
                        if v[i]+1 < (1 << a):
                            w = v[:i]+(v[i]+1,)+v[i+1:]
                            if w not in D and all(w[:j]+(b-1,)+w[j+1:] in D
                                                  for j,b in enumerate(w) if b):
                                boundary.add(w)
                return boundary
            level = {frozenset([(0,)*s])}
            for _ in range(n):
                level = {D | {w} for D in level for w in outside(D)}
            tested += len(level)
            for D in level:
                num = len(outside(D))
                best = max(best, num)
                composites = sum(sum(v)>=2 for v in D)
                if composites >= 2:
                    assert num <= comb(n-2,2) + 2
                if composites == 0:
                    assert powers == (1,)*n and num == comb(n,2)
                    exceptional += 1
                else:
                    assert num <= comb(n,2)-(n-2)
                    other = max(num,other)
        assert exceptional == 1 and best == comb(n,2)
        print(f"n={n}, {tested} staircases, unique maximum {best}, next largest {other}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    case(1,5)
    case(2,5)
    case(2,6)
    staircases()

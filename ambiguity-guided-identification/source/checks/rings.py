"""Finite checks for cyclic reconstruction. Python 3.10+."""
from collections import Counter, defaultdict
from itertools import combinations
from functools import lru_cache


def shifts(w):
    # Bit i of row a equals x[i+a]. Indices are cyclic.
    n = len(w)
    v = int(w[::-1], 2)
    return tuple(((v | (v << n)) >> i) & ((1 << n) - 1) for i in range(n))


def necklaces(m):
    seen = set()
    for h in range(1 << m):
        w = f"{h:0{m}b}{(h ^ ((1 << m) - 1)):0{m}b}"
        if w in seen:
            continue
        rotations = {(w + w)[i:i+2*m] for i in range(2*m)}
        assert not seen.intersection(rotations)
        seen.update(rotations)
        yield w
    assert len(seen) == 1 << m


def check_family(m):
    words = list(necklaces(m))
    assert len(words) * (2*m) == 1 << m
    probes = [(a, b) for a, b in combinations(range(2, m), 2)]
    probes += [(a, m + (3 if a == 2 else 2)) for a in range(2, m)]
    assert len(probes) == (m-1)*(m-2)//2
    results = set()
    for w in words:
        x = shifts(w)
        q = x[0] & x[1]
        assert q.bit_count() % 2 == 1
        ans = bytes((q & x[a] & x[b]).bit_count() % 2 for a, b in probes)
        assert ans not in results
        results.add(ans)
        # Reconstruct all anchored counts (including repeated offsets) from
        # just the queried bits using the complement rule in the note.
        values = dict(zip(probes, ans))
        single = {0: 1, 1: 1}
        for a in range(2, m):
            b = 3 if a == 2 else 2
            single[a] = values[tuple(sorted((a, b)))] ^ values[a, m+b]
        for a in range(m):
            for b in range(a, m):
                base = single[b] if a < 2 or a == b else values[a, b]
                for u, v in ((0, 0), (0, 1), (1, 0), (1, 1)):
                    predicted = base ^ (u & single[b]) ^ (v & single[a]) ^ (u & v)
                    assert predicted == (q & x[a+u*m] & x[b+v*m]).bit_count() % 2
        # Check the proof identity against the direct triple count on C_m.
        z = [x[a] ^ x[a+1] ^ ((1 << (2*m))-1) for a in range(m)]
        mask = (1 << m)-1
        assert (z[0] & mask).bit_count() % 2 == 1
        for a in range(m):
            for b in range(a, m):
                assert ((q & z[a] & z[b]).bit_count() -
                        (mask & z[0] & z[a] & z[b]).bit_count()) % 2 == 0
    print(f"Length {2*m}: {len(words)} rotation classes, {len(probes)} prescribed bits, all distinct")
    return words


def check_exception():
    x, y = "0100101000111110110101110000", "0111010110111110001010010000"
    assert len(x) == len(y) == 28 and y not in x+x
    assert all(y[i] == x[(24-i) % 28] for i in range(28))
    for w in (x, y):
        assert all(w[i] != w[i+14] for i in range(14))
    a, b = shifts(x), shifts(y)
    for i, j in combinations(range(28), 2):
        assert (a[i] & a[j]).bit_count() == (b[i] & b[j]).bit_count()
    for i, j, k in combinations(range(28), 3):
        assert (a[i] & a[j] & a[k]).bit_count() == (b[i] & b[j] & b[k]).bit_count()
    diff = 0
    for i, j, k, l in combinations(range(28), 4):
        u = (a[i] & a[j] & a[k] & a[l]).bit_count()
        v = (b[i] & b[j] & b[k] & b[l]).bit_count()
        assert (u-v) % 2 == 0
        diff += u != v
    assert diff == 1792
    witness = [(v[0] & v[1] & v[2] & v[3] & v[5]).bit_count() for v in (a,b)]
    assert witness == [1,0]
    print("Length 28: y[i]=x[24-i] modulo 28, no rotation, equal pair and triple counts, "
          "all 20,475 quartet parities match, (0,1,2,3,5) counts 1 and 0")


def can_cover(masks, full, budget):
    # Any cover must use a test that resolves a particular outstanding tie.
    # Sort ties by the number of such tests. This affects only search order.
    branches = []
    for i in range(full.bit_length()):
        bit = 1 << i
        options = [mask for mask in masks if mask & bit]
        branches.append((len(options), bit, options))
    branches.sort()

    @lru_cache(None)
    def search(left, k):
        if not left:
            return True
        if not k:
            return False
        options = next(opts for _, bit, opts in branches if bit & left)
        return any(search(left & ~mask, k-1) for mask in options)
    return search(full, budget)


def check_cost(words, use_windows, fixed, histogram, budget):
    rows = list(map(shifts, words))
    groups = defaultdict(list)
    for i, (w, r) in enumerate(zip(words, rows)):
        pairs = tuple((r[0] & v).bit_count() for v in r)
        windows = tuple(sorted((w+w)[j:j+6] for j in range(32))) if use_windows else ()
        groups[pairs, windows].append(i)
    assert Counter(map(len, groups.values())) == histogram
    ties = [p for group in groups.values() for p in combinations(group, 2)]
    full = (1 << len(ties))-1

    def separation(p):
        _, a, b, c = p
        vals = [(r[0] & r[a] & r[b] & r[c]).bit_count() % 2 for r in rows]
        return sum((vals[i] ^ vals[j]) << k for k, (i, j) in enumerate(ties))

    # All distinct four-offset probes up to translation. No reduction by
    # reflection, no restriction to the adjacent family or to half a period.
    masks = {separation((0,)+p) for p in combinations(range(1, 32), 3)}
    masks.discard(0)
    hit = 0
    for p in fixed:
        hit |= separation(p)
    assert hit == full
    assert not can_cover(masks, full, len(fixed)-1)
    # For a known class, choose the entire list before any probe is answered.
    assert 2**(budget-1) < max(histogram) <= 2**budget
    start = 0
    for group in groups.values():
        n = len(group)*(len(group)-1)//2
        local = (1 << n)-1
        if n:
            choices = {(mask >> start) & local for mask in masks}
            assert local in choices or (budget == 2 and
                any(a | b == local for a, b in combinations(choices, 2)))
        start += n
    assert start == len(ties)
    print(f"Length 32, six-window histogram {use_windows}: {len(groups)} groups,"
          f" {len(ties)} ties, {len(masks)} useful masks,"
          f" optima {budget} after seeing data and {len(fixed)} fixed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    check_exception()
    for half in (4, 8, 16):
        words = check_family(half)
    common = [(0, 3, 6, 11), (0, 1, 2, 9), (0, 2, 4, 10)]
    check_cost(words, False, common + [(0, 1, 3, 8), (0, 1, 6, 9), (0, 2, 6, 8)],
               {1: 120, 2: 872, 3: 8, 4: 40}, 2)
    check_cost(words, True, common + [(0, 2, 5, 9)], {1: 1464, 2: 292}, 1)

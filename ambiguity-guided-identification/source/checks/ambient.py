"""Compatibility spaces for the small nonextremal examples, Python 3.10+.

One explicit seed fixes each fibre. Solve the translation constraints on
H by binary row reduction, enumerate W/L and count literal translates on G.
No matrix-feasibility test or parameterisation generates the candidates.
"""

from itertools import combinations


def echelon(vectors):
    """XOR elimination with the highest nonzero bit as pivot."""
    rows = {}
    for v in vectors:
        while v:
            p = v.bit_length() - 1
            if p not in rows:
                rows[p] = v
                break
            v ^= rows[p]
    return rows


def kernel(rows, width):
    pivots = echelon(rows)
    basis = []
    for j in range(width):
        if j in pivots:
            continue
        v = 1 << j
        for p, row in sorted(pivots.items()):
            if (row & v).bit_count() % 2:
                v |= 1 << p
        basis.append(v)
    return basis


def span(basis):
    values = [0]
    for row in basis:
        values += [v ^ row for v in values]
    return set(values)


def translate(v, perm):
    return sum(((v >> j) & 1) << i for i, j in enumerate(perm))


def additions(d, carries):
    # All digits add by XOR. Each listed (low, high) is one C4 factor.
    table = []
    for g in range(1 << d):
        row = []
        for i in range(1 << d):
            site = i ^ g
            for low, high in carries:
                if i & g & (1 << low):
                    site ^= 1 << high
            row.append(site)
        table.append(row)
    return table


def spaces(table, seed, pivots):
    h = len(table) // 2
    low_digits = h - 1
    orbit = {translate(seed, perm) for perm in table}
    assert len(orbit) == 2 * h
    assert seed ^ translate(seed, table[h]) == (1 << (2 * h)) - 1
    deltas = {word ^ seed for word in orbit}
    assert all((v >> h) == (v & ((1 << h) - 1)) for v in deltas)
    direction = {v >> h for v in deltas}
    assert span(echelon(direction).values()) == direction
    assert len({v & pivots for v in direction}) == 2**pivots.bit_count()

    # Delta_g w belongs to L iff it pairs to zero with every vector in
    # L^perp. The transpose of translation by g translates by -g, and
    # both sets of translations range over all H.
    perp = kernel(direction, h)
    conditions = []
    for perm in table[:h]:
        shift = [j & low_digits for j in perm[:h]]
        conditions.extend(v ^ translate(v, shift) for v in perp)
    w = kernel(conditions, h)
    conditions.extend(1 << j for j in range(h) if pivots >> j & 1)
    w0 = kernel(conditions, h)
    assert len(w) == len(w0) + pivots.bit_count()
    assert len(echelon([*direction, *w0])) == len(w)
    assert len(echelon([*direction, *w0, *w])) == len(w)
    return direction, w, w0


def translates(table, seed, w0):
    """Enumerate every coset in Gray order, retaining all labelled shifts."""
    h = len(table) // 2
    current = [translate(seed, perm) for perm in table]
    changes = [[translate(v | (v << h), perm) for perm in table] for v in w0]
    rep = 0
    yield rep, set(current)
    for i in range(1, 1 << len(w0)):
        # Exactly one basis vector changes. Translation commutes with XOR,
        # so update every shifted truth table by its literal permutation.
        j = (i & -i).bit_length() - 1
        rep ^= w0[j]
        current = [x ^ delta for x, delta in zip(current, changes[j])]
        assert current[0] == seed ^ rep ^ (rep << h)
        yield rep, set(current)


def check(d, tag, carries, products, read, frozen, expected):
    # The highest digit t is toggled by h. Products here specify a single
    # seed's truth table using the indicated pairs of lower digit indices.
    table = additions(d, carries)
    h = 1 << (d - 1)
    seed = 0
    for i in range(2 * h):
        value = i >> (d - 1)
        for a, b in products:
            value ^= (i >> a) & (i >> b) & 1
        seed |= value << i
    pivots = 1 | sum(1 << (1 << j) for j in range(d - 1))
    assert not (seed & pivots)
    direction, w, w0 = spaces(table, seed, pivots)
    reps = span(w0)
    lifted = {v | (v << h) for v in direction}
    # These distinct nonpivot sites coordinatise W0. Only the first list
    # is queried on feasible representatives. The remaining bits are fixed.
    extra = read + frozen
    assert len(set(extra)) == len(extra)
    assert all(j < h and not (pivots >> j & 1) for j in extra)
    codes = {tuple(v >> j & 1 for j in extra) for v in reps}
    assert len(codes) == 2**len(extra) == len(reps)

    feasible = set()
    answers = set()
    visited = set()
    for rep, orbit in translates(table, seed, w0):
        visited.add(rep)
        candidate = seed ^ rep ^ (rep << h)
        # Count distinct full-grid translates. W only guarantees containment
        # in the candidate coset. Freeness is checked for each lift.
        if len(orbit) != 2 * h:
            continue
        assert {v ^ candidate for v in orbit} == lifted
        feasible.add(rep)
        occupied = [v for v in orbit if v & pivots == pivots]
        assert occupied == [candidate ^ ((1 << (2 * h)) - 1)]
        # Actual (d+1)-site parity counts, retaining the pivot condition.
        bits = tuple(sum((v >> j) & 1 for v in occupied) % 2 for j in read)
        assert bits == tuple(1 ^ ((candidate >> j) & 1) for j in read)
        answers.add(bits)
        assert all(candidate >> j & 1 for j in frozen)

    assert visited == reps
    sums = {a ^ b for a in feasible for b in feasible}
    rank = len(echelon(sums))
    assert len(sums) == 2**rank
    assert len(answers) == len(feasible) and len(read) == rank
    assert (len(w) - d, len(feasible), rank) == expected
    print(f"d={d} {tag}  dim(L,W,W0,W/L)=({d},{len(w)},{len(w0)},{len(w)-d})  "
          f"free={len(feasible)}/{len(reps)} differences={len(sums)} "
          f"span={rank} probes={len(read)}")


def main():
    # Digits b,r,z1,...,zk,t with b,r forming C4. A second carry, when
    # present, goes from z1 to t. Sites b+zi and zi+zj use t=r=0.
    for d, products, expected in [
        (5, [(0, 1), (2, 3)], (4, 4, 2)),
        (6, [(0, 1), (3, 4)], (7, 32, 5)),
        (7, [(0, 1), (2, 3), (4, 5)], (11, 448, 10)),
    ]:
        z = [1 << j for j in range(2, d - 1)]
        read = [1 | i for i in z] + [i | j for i, j in combinations(z, 2)]
        frozen = [3]  # br
        if d <= 6:
            frozen.append(read.pop())  # z1*z2 for d=5, z2*z3 for d=6
        for carry in ([True] if d == 6 else [False, True]):
            factors = [(0, 1)] + ([(2, d - 1)] if carry else [])
            check(d, f"single E11={int(carry)}", factors, products, read, frozen, expected)

    # Separate six-class example. Digits x,r,y,s,t, seed t+rx+ry+sy.
    # The three mixed sites read rx, sx and xy.
    check(5, "six-class", [(0, 1), (2, 3)], [(0, 1), (1, 2), (3, 2)],
          [3, 9, 5], [], (3, 6, 3))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable assertion checks")
    main()

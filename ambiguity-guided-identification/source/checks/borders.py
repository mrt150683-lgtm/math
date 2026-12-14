"""Enumerate monomial borders for every abelian 2-group of order 2^n, n=4..9.

Run with Python 3.10+ and assertions enabled. Equal cyclic factors have
distinct variable positions, as in sharp.py. No symmetry quotient is used.
"""
from math import comb


def partitions(n, lower=1):
    """Cyclic factors of orders 2^a for one nondecreasing partition of n."""
    if n == 0:
        yield ()
    for a in range(lower, n + 1):
        for rest in partitions(n - a, a):
            yield (a,) + rest


def count_borders(powers, hist):
    """Update border-size histograms, indexed by the number of composites."""
    n = sum(powers)
    size = 1 << n
    # A mixed-radix index m encodes one surviving monomial. Each divisor
    # has smaller index, even though this enumeration order is not by degree.
    # Subsets are bit masks. The bit at index 0 is the constant monomial.
    parents = [0] * size
    children = [[] for _ in range(size)]
    axes = []
    variables = 0
    step = 1
    for power in powers:
        radix = 1 << power
        variables |= 1 << step
        # The exponents along this axis start at zero for the first
        # 'step' indices in each block of length radix * step.
        zeroes = sum(((1 << step) - 1) << start
                     for start in range(0, size, radix * step))
        axes.append((step, zeroes))
        for m in range(size):
            if (m // step) % radix:
                parent = m - step
                parents[m] |= 1 << parent
                children[parent].append(m)
        step *= radix
    # An immediate multiple enters the border precisely when all its
    # other immediate divisors are already in the chosen set.
    unlock = [
        [(1 << child, parents[child] ^ (1 << m)) for child in row]
        for m, row in enumerate(children)
    ]

    def extend(chosen, border, eligible, left):
        # Always add in increasing order. Skipped border elements still
        # count in |B|, but cannot be chosen later on this branch.
        while eligible:
            bit = eligible & -eligible
            eligible ^= bit
            added = 0
            for child, others in unlock[bit.bit_length() - 1]:
                if chosen & others == others:
                    added |= child
            new_set = chosen | bit
            new_border = (border ^ bit) | added
            if left > 1:
                extend(new_set, new_border, eligible | added, left - 1)
            else:
                # Independent bit-parallel check from the definition.
                # For each variable, a monomial must have exponent zero
                # or divide by that variable to an element of the set.
                admissible = (1 << size) - 1
                for stride, zero_mask in axes:
                    admissible &= zero_mask | (new_set << stride)
                assert admissible & new_set == new_set
                assert admissible ^ new_set == new_border
                c = n - (new_set & variables).bit_count()
                hist[c][new_border.bit_count()] += 1

    # Every divisor-closed set of the prescribed size contains 1. Its
    # increasing listing is legal, and uniqueness of that listing means
    # that every such set has exactly one path through the search.
    extend(1, variables, variables, n)


def check(n):
    # The histogram allows the full ring as a border, independent of
    # the proposed bounds. All inequalities are checked after enumeration.
    hist = [[0] * ((1 << n) + 1) for _ in range(n + 1)]
    groups = 0
    for powers in partitions(n):
        groups += 1
        count_borders(powers, hist)
    many = [sum(column) for column in zip(*hist[2:])]
    rows = (hist[0], hist[1], many)
    counts = [sum(row) for row in rows]
    maxima = [max(i for i, count in enumerate(row) if count) for row in rows]
    assert counts[0] == 1
    assert maxima == [comb(n, 2), comb(n - 1, 2) + 1, comb(n - 2, 2) + 2]
    # Independent level-by-level enumeration in sharp.py, n=4..7.
    overlap = {4: 30, 5: 149, 6: 796, 7: 4693}
    if n in overlap:
        assert sum(counts) == overlap[n]
    print(f"n={n}, {groups} partitions, {sum(counts)} staircases, "
          f"counts={counts}, maxima={maxima}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("Categories in order: c=0, c=1, c>=2")
    for exponent in range(4, 10):
        check(exponent)

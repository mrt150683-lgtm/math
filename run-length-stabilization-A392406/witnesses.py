"""Run python -B witnesses.py. Standard library only. No project imports or files."""

from itertools import groupby, product


def L(x):
    return tuple(len(tuple(g)) for _, g in groupby(x))


def R(x):
    n = 0
    while len(x) > 1:
        x = L(x)
        n += 1
    return n


def simulate(seed, extra=4):
    """Track the last observed change and the first successful test separately."""
    x = list(seed)
    last_change = 0
    for k in range(1000):
        r, runs = R(x), L(x)
        if len(x) > 1 and x[-1] == r and (len(runs) == 1 or runs[-2] < runs[-1]):
            assert last_change == max(0, k - runs[-1] + 1)
            for _ in range(extra):
                x.append(R(x))
                assert x[-1] == r
            return last_change, k, tuple(x[len(seed):])
        if x[-1] != r:
            last_change = k + 1
        x.append(r)
    raise RuntimeError(("no stopping test within 1000 positions", seed))


def F(n):
    return (0, 6, 5, 5, 7, 9)[n] if n <= 5 else max(2*n + 1, 3*n - 18)


def witnesses():
    x = (1, 0, 0)
    assert L(()) == () and R(x) == 3
    assert (L(x), L(L(x)), L(L(L(x)))) == ((1, 2), (1, 1), (2,))
    top = tuple(2 + R((1, 3, j)) for j in range(1, 6))
    bottom = tuple(2 + R((1, 3, j, 1)) for j in range(1, 6))
    assert top == (4, 4, 5, 4, 4) and bottom == (6, 4, 5, 4, 4)
    print("R(1,0,0) = 3. Table rows:", top, bottom)
    small = [(1,), (1, 3), (1, 1, 3), (1, 1, 2, 4), (1, 2, 1, 1, 5)]
    print("n  family     cost  first_test  test_run_length")
    for n in range(1, 21):
        families = ([("small", small[n-1])] if n <= 5 else
                    [("linear2", (7, 8, 9) + (10,)*(n-4) + (5,))])
        m = n - 6
        if n >= 18:
            families.append(("linear3", (7, 7, 8, 9, 10) + (11,)*m + (6,)))
        costs = []
        for tag, seed in families:
            assert len(seed) == n
            cost, k, ext = simulate(seed, 50)
            d = L(seed + ext[:k])[-1]
            print(f"{n:2} {tag:9} {cost:5} {k:10} {d:16}")
            costs.append(cost)
            if n == 1:
                assert ext[:7] == (0, 2, 2, 4, 5, 4, 4)
            if tag == "linear3":
                assert L(seed) == (2, 1, 1, 1, m, 1)
                assert ext == (6,)*(m-1) + (4,)*m + (5,)*m + (4,)*(len(ext)-3*m+1)
                assert (cost, k) == (3*m, 4*m)
            else:
                assert cost == (F(n) if n <= 5 else 2*n+1) and k == cost+1
        assert max(costs) == F(n)
    assert simulate((1, 1))[:2] == (0, 0)
    assert F(19) == 39 and F(1_000_000) == 2_999_982


def patterns(x):
    return tuple(a != b for a, b in zip(x, x[1:])) + (x[-1] == R(x),)


def exhaust():
    print("n  patterns  literal_seeds  max_cost  max_first_test")
    for n in range(1, 13):
        outcomes = {}
        for bits in product((False, True), repeat=n):
            x = [-1]
            for cut in bits[:-1]:
                x.append(x[-1] - int(cut))
            if bits[-1]:
                x[-L(x)[-1]:] = [R(x)] * L(x)[-1]
            assert patterns(x) == bits
            outcomes[bits] = simulate(x)
        maximum = max(c for c, _, _ in outcomes.values())
        stop = max(k for _, k, _ in outcomes.values())
        assert maximum == F(n) and len(outcomes) == 2**n
        count = 0
        if n <= 5:
            seen = set()
            for x in product(range(-2, 7), repeat=n):
                result = simulate(x)
                bits = patterns(x)
                assert result == outcomes[bits]
                seen.add(bits)
                count += 1
            assert count == 9**n and seen == outcomes.keys()
        print(f"{n:2} {len(outcomes):9} {count:14} {maximum:9} {stop:15}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled")
    witnesses()
    exhaust()
    print("All checks passed. Follow-up after first test: 50 steps per witness, 4 per exhaustive trial.")

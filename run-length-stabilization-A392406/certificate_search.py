"""Optional search routines for tight.py. The proof imports no Python output."""
from functools import cache
from itertools import groupby


def L(x):
    return tuple(len(list(group)) for _, group in groupby(x))


@cache
def R(x):
    assert x
    return 0 if len(x) == 1 else 1 + R(L(x))


def forced_equal(x, y):
    """Prove equality after EVERY nonempty common prefix, or return False."""
    while x != y:
        if not x or not y or x[0] != y[0]:
            return False
        a, b = L(x), L(y)
        if a[0] != b[0]:
            return False
        x, y = a[1:], b[1:]
    return True


def possible(pairs, depth):
    """If some nonempty prefix separates every pair by R, must return True."""
    if any(forced_equal(x, y) for x, y in pairs):
        return False
    words = {x for pair in pairs for x in pair}
    ends = {x[0] for x in words} | {0}  # 0 means a different final symbol.
    for x, y in pairs:
        if len(x) == len(y) == 1:
            ends &= {x[0], y[0]}
    if depth == 0:
        return bool(ends)  # retain every unresolved case

    for p in ends:
        if p == 0:
            if possible([(L(x), L(y)) for x, y in pairs], depth - 1):
                return True
            continue
        parts = {}
        for x in words:
            h = L(x)
            parts[x] = (h[0], h[1:]) if x[0] == p else (0, h)
        bound = max((v for _, tail in parts.values() for v in tail), default=0)
        for b in range(1, bound + 2):
            nxt = {x: (b+r,) + tail for x, (r, tail) in parts.items()}
            new = [(nxt[x], nxt[y]) for x, y in pairs]
            if all(R(x) != R(y) for x, y in new):  # empty residual prefix
                return True
            if possible(new, depth - 1):
                return True
    return False


def minimal(ps):
    use=list(range(len(ps)))
    for i in use[:]:
        if not possible([ps[j] for j in use if i!=j],2):use.remove(i)
    sel=[ps[i] for i in use]
    return use,next(i for i in range(3) if not possible(sel,i))


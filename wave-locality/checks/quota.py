"""Prescribed material quotas. Use Python 3.10+ and NumPy with assertions.

Window counts, quotas, switches and phase coefficients use exact integers.
The separate illustrative matrix calculations use floating point.
"""
from collections import Counter
from math import exp, isqrt, log, pi, sqrt

import numpy as np


def decks(word, L):
    for width in range(1, L+1):
        for cyclic in (False, True):
            padded = word+word[:width-1] if cyclic else word
            yield Counter(padded[i:i+width] for i in range(len(padded)-width+1))


def check_family(N, n, L, W, p, J):
    assert 0 < n < N and 1 <= L <= N and W.endswith("0")
    assert set(W) == {"0", "1"} and 1 <= J < p
    assert all(p % i for i in range(2, isqrt(p)+1))
    r = W.count("1")
    B = n*L//N
    S = "1"*B+"0"*(L-B)
    high, low = B+r, L-B+len(W)-r+p
    K = min((n-B)//high, (N-n-1-(L-B))//low)//p*p
    v, u = n-B-K*high, N-n-(L-B)-K*low
    assert K >= p and u >= 1 and v >= 0
    assert v < p*high or u-1 < p*low
    tail = "1"*v+"0"*u
    markers = ["0"*i+W+"0"*(p-i) for i in range(p)]
    ref = None
    distinct = set()
    wrap_totals = []
    switches = []
    for j in range(1, J+1):
        ids = [(t*j) % p for t in range(K)]
        assert Counter(ids) == Counter({i: K//p for i in range(p)})
        word = S+"".join(markers[i]+S for i in ids)+tail
        assert len(word) == N and word.count("1") == n
        assert word.startswith(S) and word.endswith(S+tail)
        assert word[-1] == "0"
        distinct.add(word)
        switches.append(sum(a != b for a, b in zip(word, word[1:]+word[0])))
        assert switches[-1] <= 2*K*r+2*(K+1)+2
        # Locate the scheduled W blocks by index, not by substring search.
        starts = [L+t*(L+p+len(W))+i for t, i in enumerate(ids)]
        assert all(word[s:s+len(W)] == W for s in starts)
        wraps = 0
        for t in range(K-1):
            i, k = ids[t:t+2]
            gap = word[starts[t]+len(W):starts[t+1]]
            assert gap == "0"*(p-i)+S+"0"*k
            wrapped = int(k < i)
            wraps += wrapped
            # Coefficients of x,y in the phase of the rotation-only gap.
            assert (gap.count("0"), gap.count("1")) == (L-B+p+j-p*wrapped, B)
        assert wraps == K*j//p-1
        wrap_totals.append(wraps)
        if ref is None:
            ref = list(decks(word, L))
        else:
            assert all(a == b for a, b in zip(ref, decks(word, L), strict=True))
    assert len(distinct) == J
    print(f"{N:5d} {n:5d} {L:3d} {W:7s} {p:2d} {J:2d} {B:2d} {K:3d}"
          f" {v:5d} {u:5d} {max(switches):4d}/{2*K*r+2*(K+1)+2:<4d}"
          f" {wrap_totals[0]:3d}..{wrap_totals[-1]}")


def exact_checks():
    print("Exact linear and cyclic decks at all widths 1 to L.")
    print("v,u count trailing ones and zeros. Switches include cyclic closure.")
    print("    N     n   L W        p  J  B   K     v     u  max/bound wraps j=1..J")
    for case in [
        (1200, 600, 8, "1010", 5, 4),
        (303, 150, 1, "1100", 3, 2),
        (7000, 40, 16, "10", 5, 4),
        (7000, 6800, 16, "1110", 5, 4),
        (2300, 1471, 7, "110100", 11, 7),
        (333, 100, 13, "1000", 2, 1),
        (163, 35, 10, "1010", 7, 6),
        (32, 3, 4, "10", 3, 2),
    ]:
        check_family(*case)
    print("All quota, maximal K, deck, switch, wrap and phase checks passed.")


def rotation(t):
    return np.diag([np.exp(1j*t), 1.])


def matrix_demo():
    # One sample per contrast in the independent-phase model. Choose a
    # nearly quarter-wave word that stays reflective as q decreases.
    print("Illustrative joins with W=(10)^r, P=W G W, G=0^2 1^3 0^3.")
    print("q=exp(sqrt(2)/d), x=pi+0.4 log q, y=pi. No phase integration.")
    print("   d     r     b(W)   ratio error   |join - rotation model|")
    errors = []
    for d in (8, 32, 128, 512):
        theta = sqrt(2)/d
        q = exp(theta)
        x, y = pi+.4*theta, pi
        s = log(q)/2
        c, h = np.cosh(s), np.sinh(s)
        H = np.array([[c, h], [h, c]])
        A = H @ rotation(y) @ np.linalg.inv(H)
        r = round(8/theta)
        W = np.linalg.matrix_power(A @ rotation(x), r)
        G = rotation(2*x) @ np.linalg.matrix_power(A, 3) @ rotation(3*x)
        P = W @ G @ W
        u, v = P[1, 0]/P[1, 1], W[0, 1]/W[1, 1]
        ratio = (P @ G @ W)[1, 1]/(P[1, 1]*W[1, 1])
        formula = G[1, 1]+u*G[0, 1]+G[1, 0]*v+u*G[0, 0]*v
        discrepancy = abs(ratio-formula)
        assert discrepancy < 1e-12
        model = 1+(W[0, 0]/W[1, 1])*np.exp(1j*(5*x+3*y))
        errors.append(abs(log(abs(ratio))-log(abs(model))))
        print(f"{d:4d} {r:5d} {log(abs(W[1, 1])):8.4f} {discrepancy:13.3g}"
              f" {errors[-1]:24.9g}")
    assert all(b < a for a, b in zip(errors, errors[1:]))
    print("Matrix ratio checks passed. The approximation is a sample only.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    exact_checks()
    matrix_demo()

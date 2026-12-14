"""Deterministic numerical diagnostics for the binary RMS scaling argument.

Run with Python 3.10+ and NumPy, assertions enabled. Samples are not proofs.
The flux matrices below keep R(x) = diag(exp(ix), 1) without removing its
determinant phase. Each matrix is stored as four scalars or arrays, row first.
"""
from math import ceil, exp, log, pi, sqrt, tanh

import numpy as np


SIGMA2 = pi**2/12
ID = (1., 0., 0., 1.)


def mul(p, q):
    a, b, c, d = p
    e, f, g, h = q
    return a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h


def rot(x):
    return np.exp(1j*x), 0., 0., 1.


def boost(q, change):
    s = change*log(q)/2
    return np.cosh(s), np.sinh(s), np.sinh(s), np.cosh(s)


def high(q, y):
    return mul(mul(boost(q, 1), rot(y)), boost(q, -1))


def phase_grids():
    t = (np.arange(16384)+.314159)*(2*pi/16384)
    for a, b in [(101, 100), (3, 2), (2, 1)]:
        yield f"{a}/{b}", a/b, b*t, a*t
    # Test a conditional circle for irrational q. All these checks apply
    # separately at each fixed y-x before averaging over that parameter.
    yield "sqrt2", sqrt(2), t, t+1.731


def transitions(q, x, y, labels):
    steps = {(i, j): mul(boost(q, j-i), rot((x, y)[j]))
             for i in range(2) for j in range(2)}
    p = ID
    for i, j in zip(labels, labels[1:]):
        p = mul(p, steps[int(i), int(j)])
    return p


def check_joins():
    print("Join tests on 16384 shifted nodes. Rational x=bt,y=at or sqrt2 at y-x=1.731.")
    print("q          k       mean(H^2)           2ka     sigma^2-exp(-2ka)/8")
    for name, q, x, y in phase_grids():
        a = .5*np.log1p(np.sinh(.5*log(q))**2)
        p = transitions(q, x, y, "101101010001010")
        for k in (1, 5, 16, 32):
            suffix = ("10"*k)[:k]
            right = transitions(q, x, y, "0"+suffix)
            w = (p[2]/p[3])*(right[1]/right[3])
            h = np.log(abs(1+w))
            direct = (np.log(abs(mul(p, right)[3])) - np.log(abs(p[3]))
                      - np.log(abs(right[3])))
            assert np.max(abs(direct-h)) < 1e-10
            assert abs(h.mean()) < 1e-9
            # All k transitions here change material.
            assert abs(np.log(abs(right[3])).mean()-k*a) < 1e-9
            second = np.mean(h*h)
            bound1, bound2 = 2*k*a, SIGMA2-exp(-2*k*a)/8
            assert second < min(bound1, bound2)
            print(f"{name:8s} {k:3d} {second:15.8g} {bound1:13.7g} {bound2:22.9f}")


def check_fourier():
    m, word = 6, "1011001"
    print(f"Degree-{m} real Fourier sums, L=m^2, W={word}.")
    target = sum(.5/n**2 for n in range(1, m+1))
    print(f"Target diagonal {target:.10f}. Last column uses L=1 as a control.")
    print("q        max unit defect    max Gram error    control off-diagonal")
    for name, q, x, y in phase_grids():
        letters = {"0": rot(x), "1": high(q, y)}
        w = ID
        for bit in word:
            w = mul(w, letters[bit])
        inner = w[0]/w[3]
        unit = np.max(abs(abs(inner)-1))
        assert unit < 1e-12

        def gram(L):
            values = []
            for j in range(1, m+1):
                z = inner*np.exp(1j*(L+j)*x)
                term = z
                total = np.zeros_like(x)
                for n in range(1, m+1):
                    total += term.real/n
                    term = -term*z
                values.append(total)
            u = np.array(values)
            return (u@u.T)/x.size

        err = np.max(abs(gram(m*m)-target*np.eye(m)))
        control = np.max(abs(np.triu(gram(1), 1)))
        assert err < 1e-9
        print(f"{name:8s} {unit:15.3g} {err:17.3g} {control:23.4g}")


def check_drift():
    G = 64
    x = (np.arange(401)+.347)*(2*pi/401)
    z = np.exp(1j*x[:, None]*np.arange(G))
    # Evaluate the gap characteristic functions directly. Bound all terms
    # after degree 96 by a geometric tail, so uncertain nodes are excluded.
    powers = z.copy()
    nu = []
    for n in range(1, 97):
        nu.append(powers.mean(axis=1))
        powers *= z
    rng = np.random.default_rng(7945)
    # Allow arbitrary y and reflection r. This is a pointwise inequality.
    y = rng.uniform(.15, 2*pi-.15, size=x.size)
    rs = rng.uniform(-pi, pi, size=(x.size, 8))
    refl = np.exp(1j*rs)*[0., .1, .5, .9, .99, .99999, 1., 1.]
    print(f"Corrected drift, G={G}, 401 x nodes, 8 r samples per accepted node.")
    print("Minima in units of |v|^2. Corrected drift must be at least 0.25.")
    print("q-1           accepted x    uncorrected      corrected    max r' error")
    for dq in (1e-10, 1e-6, .001, .1, 1., 2.):
        q = 1+dq
        eta = tanh(log(q))
        good_sum = abs(nu[0]) + sum(eta**(n-2)*abs(nu[n-1])/n
                                   for n in range(2, 97))
        good_sum += eta**95/(97*(1-eta))
        good = good_sum < 1/16-1e-12
        assert good.sum() > 100
        t = refl[good, :, None]*z[good, None, :]
        r = refl[good]
        a, b, c, d = high(q, y[good, None, None])
        v, alpha = b/d, a/d
        u = nu[0][good, None, None]
        after = alpha*(t+v.conj())/(1+v*t)
        err = np.max(abs(after-(a*t+c)/(b*t+d)))
        assert err < 3e-14
        # log1p retains terms of order |v|^2 for extremely weak contrast.
        sq = abs(v)**2
        vt = v*t
        loss = -.5*np.log1p(-sq)+.5*np.log1p(2*vt.real+abs(vt)**2)
        f = v*u/(1-alpha*u)
        adjusted = loss+(f*(after-r[:, :, None])).real
        plain = np.min(loss.mean(axis=2)/sq[:, :, 0])
        fixed = np.min(adjusted.mean(axis=2)/sq[:, :, 0])
        assert fixed > .25
        if dq <= .001:
            assert plain < 0
        print(f"{dq:<12g} {good.sum():10d} {plain:14.6g} {fixed:14.8f} {err:15.3g}")


def weak_words():
    # A single deterministic realization of the gap experiment. Evaluate
    # its prefix losses without ever forming a long transfer matrix. The
    # scale here counts high slices, not all slices or the window length.
    rng = np.random.default_rng(20261214)
    t = rng.uniform(0., 2*pi, 2048)
    print("Weak contrast illustration, one gap sequence per q, 2048 random phases.")
    print("q=(d+1)/d, G=64. Fractions with b(W)<1, not estimates of minimax risk.")
    print("d    high slices r    width    r*eta^2    median b(W)    fraction")
    for d in (2, 4, 8, 16):
        q = (d+1)/d
        eta = tanh(log(q))
        stops = [ceil(h/eta**2) for h in (.125, 2., 32.)]
        a, b, c, e = high(q, (d+1)*t)
        shifts = np.exp(1j*np.arange(64)[:, None]*d*t)
        gaps = rng.integers(0, 64, size=stops[-1])
        gaps[0] = 0
        ratio, loss, width = 0., 0., 0
        for r, g in enumerate(gaps, start=1):
            v = ratio*shifts[g]
            step = v*b+e
            ratio = (v*a+c)/step
            loss = loss+np.log(abs(step))
            width += 1+g
            if r in stops:
                assert np.isfinite(loss).all() and loss.min() > -1e-10
                print(f"{d:2d} {r:15d} {width:8d} {r*eta**2:10.5f}"
                      f" {np.median(loss):14.7f} {np.mean(loss<1):11.6f}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check_joins()
    check_fourier()
    check_drift()
    weak_words()
    print("All numerical diagnostics passed.")

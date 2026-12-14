"""Finite binary optics and a Monte Carlo illustration. Python 3.10+ and NumPy.

Window checks use integers. Numerical integrals are diagnostics, not proofs.
Low and high propagation phases are x/2 and y/2. Unit scalars are removed.
"""
from collections import Counter
from math import log1p, pi, sqrt
import numpy as np

SIGMA = pi / sqrt(12)


def windows(word, n, circular):
    padded = word + word[:n-1] if circular else word
    return Counter(padded[i:i+n] for i in range(len(padded)-n+1))


def family(N, L, W, m):
    K = (N-L)//(len(W)+L+m)
    assert K >= 1
    words = []
    for j in range(1, m+1):
        cell = W + "0"*(L+j)
        tail = N-L-K*len(cell)
        assert tail >= 0
        word = "0"*L + cell*K + "0"*tail
        assert len(word) == N
        words.append((word, cell))
    # With K=1 the different trailing gaps merge into identical padding.
    assert len(set(w for w, _ in words)) == (1 if K == 1 else m)
    for n in range(1, L+1):
        for circular in (False, True):
            reference = windows(words[0][0], n, circular)
            assert all(windows(w, n, circular) == reference for w, _ in words)
    return K, words


def log_radius(log_abs_half_trace):
    # acosh(max(1,exp(x))) without exponentiating a large positive x.
    x = np.maximum(0., log_abs_half_trace)
    return x + np.log1p(np.sqrt(-np.expm1(-2*x)))


def logabs(x):
    with np.errstate(divide="ignore"):
        return np.log(np.abs(x))


def real_optics(word, q, low, high):
    # Direct (E, E'/k0) propagation, scaled at every slice. Only positive
    # rescalings are used, preserving both phase information and signs.
    z = np.zeros_like(low)
    a, b, c, d = z+1, z, z, z+1
    scale = z
    layers = {}
    for bit, n, theta in (("0", 1, low), ("1", q, high)):
        s = np.sin(theta/2)
        layers[bit] = np.cos(theta/2), s/n, -n*s
    for bit in word:
        x, y, v = layers[bit]
        a, b, c, d = x*a+y*c, x*b+y*d, v*a+x*c, v*b+x*d
        k = np.maximum(np.maximum(abs(a), abs(b)), np.maximum(abs(c), abs(d)))
        a, b, c, d = a/k, b/k, c/k, d/k
        scale = scale + np.log(k)
    loss = scale + .5*np.log((a*a+b*b+c*c+d*d+2*np.exp(-2*scale))/4)
    return loss, log_radius(scale+logabs((a+d)/2))


def boost_word(q, x, y, gaps):
    # Entry alpha and ratio beta/alpha of [[alpha,beta],[beta*,alpha*]].
    # Input is a sequence of high slices with gaps of low slices between.
    # Each high slice is H R(y) H^-1 in determinant-one coordinates.
    a = np.cos(y/2) + .5j*(q+1/q)*np.sin(y/2)
    b = -.5j*(q-1/q)*np.sin(y/2)
    r = b/a
    phase, loss = np.angle(a), logabs(a)
    for gap in gaps:
        r = r*np.exp(-1j*gap*x)
        delta = a + r*b.conj()
        r = (b+r*a.conj())/delta
        phase = phase + gap*x/2 + np.angle(delta)
        loss = loss + logabs(delta)
    return phase, loss


def cell_growth(phase, loss, x, blanks):
    return log_radius(loss + logabs(np.cos(phase+blanks*x/2)))


def rms(x):
    return np.sqrt(np.mean(x*x))


def phase_laws(samples):
    t = (np.arange(samples)+.381966)*2*pi/samples
    for a, b in ((2, 1), (3, 1), (3, 2)):
        yield (str(a) if b == 1 else f"{a}/{b}"), a/b, b*t, a*t
    # Independent Haar phases, not a single finite physical frequency interval.
    x, y = np.random.default_rng(18027).uniform(0., 2*pi, size=(2, samples))
    yield "sqrt2", sqrt(2), x, y


def check_stacks():
    L, m, W = 5, 5, "101"
    groups = [family(L+k*(len(W)+L+m)+3, L, W, m) for k in (1, 4, 12)]
    for L0, W0, N0, m0 in [(1, "1", 38, 4), (9, "0110010", 143, 7),
                           (3, "1110100101", 80, 3)]:
        family(N0, L0, W0, m0)
    # The different gap lengths are visible at higher order.
    first, second = groups[-1][1][:2]
    assert windows(first[0], L+3, False) != windows(second[0], L+3, False)
    print("Six exact families passed all linear and cyclic window checks through L.")
    samples = 2**14
    print("Phase diagnostics:", samples, "samples. Maxima over j, L=5, m=5, W=101.")
    print("Rational q=a/b: x=bt,y=at on shifted grid. sqrt2: independent Haar samples.")
    print("q      K  K*rms(b/K-cell)  K*rms(logrho/K-cell)  max cell cross-check error")
    for name, q, x, y in phase_laws(samples):
        phase, loss = boost_word(q, x, y, [1])
        for K, group in groups:
            err_b = err_r = cross = 0.
            for word, cell in group:
                cell_r = cell_growth(phase, loss, x, len(cell)-len(W))
                rb, rr = real_optics(cell, q, x, y)
                cross = max(cross, np.max(abs(rb-loss)), np.max(abs(rr-cell_r)))
                whole_b, whole_r = real_optics(word, q, x, y)
                err_b = max(err_b, rms(whole_b-K*cell_r))
                err_r = max(err_r, rms(whole_r-K*cell_r))
            print(f"{name:5s} {K:2d}  {err_b:15.9f}  {err_r:21.9f}  {cross:12.3g}")
            assert cross < 2e-10
            assert err_b < SIGMA and err_r < 2*SIGMA
    print(f"Scaled bounds: {SIGMA:.9f}, {2*SIGMA:.9f}")


def check_strong_words():
    # Test particular words generated without looking at the phase samples.
    # The analytic lemma is existential. It does not cover every gap list.
    rng = np.random.default_rng(81232)
    words = {r: rng.integers(0, r, size=r-1) for r in (16, 64, 256)}
    print("Reflecting words: deterministic seed, 8192 phase samples per q.")
    print("q       r  width  rms(b(W)/r-b(A))    2beta_eta/sqrt(r)")
    for name, q, x, y in phase_laws(8192):
        eta = (q*q-1)/(q*q+1)
        beta_eta = -log1p(-eta)
        single = .5*np.log1p((.5*(q-1/q)*np.sin(y/2))**2)
        for r, gaps in words.items():
            width = r+int(sum(gaps))
            assert len(gaps) == r-1 and 0 <= min(gaps) <= max(gaps) < r
            assert width <= r*r
            _, loss = boost_word(q, x, y, gaps)
            error = rms(loss/r-single)
            print(f"{name:5s} {r:3d}  {width:5d}  {error:16.9f}  {2*beta_eta/sqrt(r):12.9f}")
            assert error < 2*beta_eta/sqrt(r)


def bayes_demo():
    # For each deterministic W evaluate the K -> infinity single-cell
    # surrogate. This is the scaled RMS for a uniform prior on j in that
    # limit, not the minimax risk of any particular finite stack.
    rng = np.random.default_rng(20261214)
    L, m, n = 10**8, 256, 8192
    t = rng.uniform(0., 2*pi, n)
    all_gaps = rng.integers(1, 1001, size=511)
    print("Monte Carlo, fixed seed, 8192 phases, q=2, L=10^8, m=256.")
    print("K -> infinity surrogate: high slices, width w, L-scaled Bayes RMS")
    values = []
    for r in (4, 32, 512):
        gaps = all_gaps[:r-1]
        w = r + int(sum(gaps))
        phase, loss = boost_word(2, t, 2*t, gaps)
        residuals = np.array([cell_growth(phase, loss, t, L+j)-loss
                              for j in range(1, m+1)])
        risk = L/(w+L+m)*np.sqrt(np.mean(np.var(residuals, axis=0)))
        values.append(risk)
        print(f"{r:4d}  {w:7d}  {risk:.7f}")
    assert .8 < values[-1] < SIGMA+.01 and values[-1] > values[0]
    print(f"Asymptotic target {SIGMA:.7f}. Simulation only.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check_stacks()
    check_strong_words()
    bayes_demo()

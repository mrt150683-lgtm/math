"""Run local transfer test 01. No dependencies. Python 3.10 or later."""
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations
from pathlib import Path

PLAN = "81685a967389a3ffd7741df8a2891a8d553caaf28da2ba5fe2e1a2c782358420"
FULL = (1 << 32)-1
HALF = (1 << 16)-1


def shift(w, g):
    # Bit 4*i+j is x(i,j). The result at (i,j) reads x((i,j)+g).
    a, b = divmod(g, 4)
    u = (w | (w << 32)) >> (4*a) & FULL
    low = 0x11111111 * ((1 << b)-1)
    return ((u & ~low) >> b) | ((u & low) << (4-b))


def orbits():
    seen = set()
    for h in range(1 << 16):
        w = h | ((HALF ^ h) << 16)
        if w in seen:
            continue
        rows = tuple(shift(w, a) for a in range(32))
        orbit = set(rows)
        assert all((v & HALF) ^ (v >> 16) == HALF for v in orbit)
        assert not seen.intersection(orbit)
        assert shift(w, 16) == FULL ^ w
        seen.update(orbit)
        yield rows, len(orbit)
    assert len(seen) == 65536


def hist(keys):
    return dict(sorted(Counter(Counter(keys).values()).items()))


def all_counts(x, k):
    for offsets in combinations(range(1, 32), k-1):
        p = x[0]
        for j in offsets:
            p &= x[j]
        yield p.bit_count()


def first_odd(x, k):
    for d in range(2, k+1):
        for off in combinations(range(1, 32), d-1):
            p = x[0]
            for j in off:
                p &= x[j]
            if p.bit_count() & 1:
                return (0,)+off
    return ()


def fold_test(x, anchor):
    # Quotient rows 0..3, columns 0..3. Compare both sides of the
    # folding identities, including two generators and all triple parities.
    f = FULL
    for j in anchor:
        f &= x[j]
    z = f ^ shift(f, 16)
    assert shift(z,16) == z and (z & HALF).bit_count() % 2
    rows = [shift(z,a) for a in range(16)]
    for u in rows:
        for v in rows:
            assert ((f & u & v).bit_count() ^ (HALF & z & u & v).bit_count()) % 2 == 0
    # Solve the two systems for the unknown edge differences on the quotient.
    rhs = []
    for i,u in enumerate(rows):
        val = 0
        for j in (1,4):
            d = x[0] ^ x[j]
            reading = (shift(f, i) & d).bit_count() % 2
            assert (u & d & HALF).bit_count() % 2 == reading
            val = 2*val + reading
        rhs.append(val)
    aug = [(v & HALF) | (b << 16) for v, b in zip(rows, rhs)]
    for j in range(16):
        k = next(i for i in range(j,16) if (aug[i] >> j) & 1)
        aug[k],aug[j] = aug[j],aug[k]
        for i in range(16):
            if i != j and (aug[i] >> j) & 1:
                aug[i] ^= aug[j]
    for bit, g in enumerate((4,1)):
        rec = sum(((a >> (16+bit)) & 1) << j for j,a in enumerate(aug))
        assert (rec | (rec << 16)) == (x[0] ^ x[g])


def display(w):
    return "/".join(f"{w:032b}"[::-1][i:i+4] for i in range(0,32,4))


def main():
    plan = Path(__file__).resolve().parents[1] / "study" / "torus-plan.md"
    assert sha256(plan.read_bytes().replace(b"\r\n", b"\n")).hexdigest() == PLAN
    print("Plan SHA-256 (LF)",PLAN)
    cases = list(orbits())
    print("Orbit sizes",sorted(Counter(n for x,n in cases).items()))
    keys = defaultdict(list)
    counts = Counter()
    examples = {}
    grouped = defaultdict(list)
    for x,n in cases:
        a = first_odd(x, 4)
        counts[n,len(a)] += 1
        examples.setdefault((n,len(a)), (display(x[0]),a))
        if a:
            assert n == 32
            fold_test(x,a)
        p = bytes(all_counts(x, 2))
        vals = b"".join(bytes(v & 1 for v in all_counts(x,k)) for k in range(2,5))
        for kind in ("total","free" if n==32 else "periodic"):
            keys[kind,"pairs"].append(p)
            keys[kind,"parity"].append(vals)
        grouped[n,vals].append(x[0])
    print("First odd order by orbit size (0 = none through four)",sorted(counts.items()))
    for key in sorted(keys):
        print(key,hist(keys[key]))
    print("Examples",examples)
    for n in sorted({n for x,n in cases}):
        pair = next((v[:2] for (k,z),v in grouped.items() if k == n and len(v)>1),None)
        if pair:
            print("Parity collision, orbit size",n,*map(display,pair))
    free = sum(n==32 for x,n in cases)
    hit = counts[32,2]+counts[32,3]
    print("Forecast at least half",hit,free,2*hit>=free)
    assert counts == {(8,0):8,(16,0):28,(32,3):1920,(32,4):112}
    assert hist(keys['free','pairs']) == {1:140,2:560,4:177,8:8}
    assert hist(keys['free','parity']) == {1:1792,4:48,8:6}
    assert hist(keys['periodic','parity']) == {36:1}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()

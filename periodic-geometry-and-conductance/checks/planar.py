"""Check the lifted planar sets, threshold graphs and horizontal conductance.

Run python -B audit/planar.py from crystal-pdd. Standard library only.
Conductances use voltage increments 1 along (84,0) and 0 along (0,14).
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product


W, H = 84, 14
EPS = F(1, 15000)
PATH = (0, 7, 14, 21, 24, 31, 38, 45, 49, 50, 57, 59, 66, 73, 77, 84)


def motif(sign, start):
    return {x: 4*x % H for x in range(start, start+W)
            if x % 12 in (0, 2, 6) or (sign*x) % 14 in (1, 3, 7)}


def check_geometry(a, b):
    def differences(points):
        return Counter(((v-u) % W, (points[v]-points[u]) % H)
                       for u, v in product(points, repeat=2))

    assert len(a) == len(b) == 39
    assert differences(a) == differences(b)
    assert sum(differences(a).values()) == 39**2
    # Each signed horizontal displacement d admits precisely the vertical
    # displacements 4d + 14Z when the target column is occupied. Reversing
    # d negates this progression and leaves the squared lengths unchanged.
    A, B = ({x % W for x in points} for points in (a, b))
    assert {13*x % W for x in A} == B
    for x, d in product(A, range(1, W+1)):
        y = 13*x % W
        assert sum((x+t) % W in A for t in (-d, d)) == sum(
            (y+t) % W in B for t in (-d, d))
    print("All cyclic vector counts and 39 x 84 rooted column counts agree.")


def edges(points):
    # Enumerate the adjacent cells directly. Both periods exceed sqrt(52),
    # so omitted cells are too far away. Orient every short bond rightward.
    for (x, y), (u, v) in product(points.items(), repeat=2):
        for q, t in product((-1, 0, 1), repeat=2):
            dx, dy = u+q*W-x, v+t*H-y
            rr = dx*dx + dy*dy
            if 0 < rr <= 52:
                assert dx != 0
                if dx > 0:
                    yield x, u, q, dy, rr


def check_winding(bonds, path, drift):
    steps = {}
    for x, u, q, dy, rr in bonds:
        if rr <= 49:
            dx = u+q*W-x
            for p, d, h in ((x, dx, dy), (u, -dx, -dy)):
                assert (p % W, d) not in steps
                steps[p % W, d] = h
    increments = [steps[x % W, y-x] for x, y in zip(path, path[1:])]
    assert (path[-1]-path[0], sum(increments)) == drift
    assert len(set(x % W for x in path[:-1])) == len(path)-1


def conductance(nodes, weighted):
    # Pin the first node. The final unknown stands for the horizontal
    # voltage increment, held at 1 after eliminating all free voltages.
    nodes = sorted(nodes)
    idx = {x: i for i, x in enumerate(nodes[1:])}
    n = len(nodes)
    gram = [[F(0) for _ in nodes] for _ in nodes]
    for x, u, q, weight in weighted:
        row = [(n-1, q)]
        if x in idx:
            row.append((idx[x], -1))
        if u in idx:
            row.append((idx[u], 1))
        for (i, a), (j, b) in product(row, repeat=2):
            gram[i][j] += weight*a*b
    for k in range(n-1):
        assert gram[k][k] > 0
        for i in range(k+1, n):
            if gram[i][k]:
                factor = gram[i][k] / gram[k][k]
                for j in range(k+1, n):
                    gram[i][j] -= factor*gram[k][j]
    K = gram[-1][-1]
    # Back-substitute and check Kirchhoff balance and the total current.
    v = [F(0)]*(n-1) + [F(1)]
    for i in reversed(range(n-1)):
        v[i] = -sum(gram[i][j]*v[j] for j in range(i+1, n))/gram[i][i]
    voltage = dict(zip(nodes, [F(0)]+v[:-1]))
    balance = Counter()
    total = F(0)
    for x, u, q, weight in weighted:
        current = weight*(voltage[u]+q-voltage[x])
        balance[x] -= current
        balance[u] += current
        total += q*current
    assert not any(balance.values()) and K == total
    return K


def contraction(points, bonds, critical):
    # In the vertical quotient, contract components of strictly shorter
    # edges. These cell origins ensure every shorter edge is internal.
    adj = {x: set() for x in points}
    for x, u, q, _, rr in bonds:
        if rr < critical:
            assert q == 0
            adj[x].add(u)
            adj[u].add(x)
    block = {}
    for root in sorted(points):
        if root not in block:
            todo = [root]
            block[root] = root
            for x in todo:
                for u in adj[x]:
                    if u not in block:
                        block[u] = root
                        todo.append(u)
    bridges = [(x, u, q) for x, u, q, _, rr in bonds
               if rr == critical and (q or block[x] != block[u])]
    reduced = [(block[x], block[u], q, 1) for x, u, q in bridges]
    prefactor = conductance(set(block.values()), reduced)
    cuts = sorted((x, u+q*W) for x, u, q in bridges)
    sizes = Counter(block.values())
    if critical == 49:
        assert sizes == {0: 6, 12: 27, 71: 6}
        assert cuts == [(7, 14), (66, 73), (77, 84), (78, 85)]
        assert prefactor == F(2, 5)
    else:
        assert sizes == {-49: 39} and cuts == [(30, 36)]
        assert prefactor == 1
    print("  Block sizes", dict(sizes), "bridges", cuts, "prefactor", prefactor)


def main():
    a, b = motif(1, 0), motif(-1, -53)
    check_geometry(a, b)
    results = {}
    for label, points, critical, root in (("A", a, 49, 0), ("B", b, 52, 11)):
        bonds = list(edges(points))
        counts = Counter(e[-1] for e in bonds)
        assert counts == {13: 18, 17: 18, 20: 13, 40: 13, 49: 18, 52: 20}
        assert {(u+q*W-x, dy, rr) for x, u, q, dy, rr in bonds} == {
            (1, 4, 17), (2, -6, 40), (3, -2, 13), (4, 2, 20),
            (6, -4, 52), (7, 0, 49)}
        assert sum(rr <= 49 for *_, rr in bonds) == 80
        check_winding(bonds, (root, root+1, root+2, root), (0, H))
        if label == "A":
            assert len(PATH) == 16
            check_winding(bonds, PATH, (W, 0))
        else:
            assert [(x, u+q*W, dy, rr) for x, u, q, dy, rr in bonds if q] == [
                (30, 36, -4, 52)]
        print(label, "squared length counts", sorted(counts.items()))
        contraction(points, bonds, critical)
        weighted = [(x, u, q, 1 if rr <= 49 else EPS) for x, u, q, _, rr in bonds]
        K = results[label] = conductance(points, weighted)
        print("  K at epsilon", EPS, "=", K, "approximately", float(K))
    assert results["A"] >= F(1, 15) and 0 < results["B"] <= EPS
    ratio = results["A"]/results["B"]
    assert F("1994.55202456") < ratio < F("1994.55202457")
    print("K_A/K_B lies strictly between 1994.55202456 and 1994.55202457.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    main()

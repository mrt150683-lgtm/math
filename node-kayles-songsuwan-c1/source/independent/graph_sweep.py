"""Recheck the padded Node-Kayles table using graph-derived moves and NumPy.

Run with Python 3.9+ and NumPy. Pass the path to table.bin. Its directory
must also contain lean/Paths.lean. No project code is imported or executed.
"""
import argparse
from functools import lru_cache
from pathlib import Path
import re
from time import perf_counter

import numpy as np


def mex(values):
    k = 0
    while k in values:
        k += 1
    return k


def arm(parents):
    """Label the attachment vertex 1. Parents list the neighbours towards
    the hub of vertices 2, 3, ... on an isolated arm.
    """
    adj = {v: set() for v in range(1, len(parents) + 2)}
    for i, parent in enumerate(parents, 2):
        adj[parent].add(i)
        adj[i].add(parent)
    vertices = frozenset(adj)

    def delete(active, v):
        return active - adj[v] - {v}

    @lru_cache(None)
    def graph(active):
        return mex({graph(delete(active, v)) for v in active})

    # For moves away from the hub, identify the component still joined to 1.
    moves = set()
    for v in sorted(vertices - {1}):
        left = delete(vertices, v)
        reach = left & {1}
        while True:
            extended = left & reach.union(*(adj[k] for k in reach))
            if extended == reach:
                break
            reach = extended
        if len(reach) > 3 or reach != set(range(1, len(reach) + 1)):
            raise ValueError("Remaining arm is not an ordinary path of length 0..3")
        moves.add((len(reach), graph(left - reach)))
    return (graph(vertices), graph(vertices - {1}), graph(delete(vertices, 1)),
            sorted(moves))


def paths(source):
    p = [0]
    for n in range(1, 120):
        p.append(mex({p[max(0, i - 1)] ^ p[max(0, n - 2 - i)]
                      for i in range(n)}))
    body = source.read_text(encoding="utf8").split("#[", 1)[1].split("]", 1)[0]
    if p != list(map(int, re.findall(r"\d+", body))) or max(p) >= 16:
        raise ValueError("The Lean path array or its low-value bound failed")
    return p


def cap(x, threshold, period):
    return np.where(x < threshold, x, threshold + (x - threshold) % period)


def sweep(table):
    arms = [arm(p) for p in [(), (1,), (1, 2), (1, 2, 3, 4, 4)]]
    print("Detached values and replacements from graphs", arms)
    p = paths(table.parent / "lean" / "Paths.lean")
    print("Path array matches. Maximum", max(p))
    data = np.fromfile(table, dtype=np.uint8).reshape(22, 40, 9, 3, 120)
    if data.max() > 16:
        raise ValueError("Table entry outside 0..16")

    # Enumerate raw b and d. The inequalities imply b <= 22+6 and d <= 22+37.
    args = np.array([(a, b, c, d)
                     for a in range(4) for c in range(10)
                     for b in range(29) for d in range(60)
                     if min(b, d) <= 22 and -37 <= b - d <= 6],
                    dtype=np.int32).T
    if args.shape != (4, 40480):
        raise ValueError("Incorrect padded row count")

    def select(counts):
        a, b, c, d = counts
        u = cap(np.minimum(b, d), 14, 8)
        w = 35 + cap(np.maximum(b - d, 0), 3, 2) - cap(np.maximum(d - b, 0), 24, 12)
        return data[u, w, cap(c, 7, 2), cap(a, 1, 2), :].T.copy()

    clipped = select(args)
    # A high entry XOR a low tail stays high. Reserve bit 16 for all of them.
    bits = np.array([1 << min(16, i) for i in range(32)], np.uint32)
    masks = np.zeros_like(clipped, dtype=np.uint32)
    intact_sum = np.zeros(args.shape[1], dtype=np.uint8)
    trimmed_sum = intact_sum.copy()
    for row, (intact, trimmed, _, _) in zip(args, arms):
        intact_sum ^= ((row & 1) * intact).astype("uint8")
        trimmed_sum ^= ((row & 1) * trimmed).astype("uint8")

    # Hub and handle choices. Each column corresponds to one count vector.
    for h in range(120):
        masks[h] |= bits[trimmed_sum ^ p[max(0, h - 1)]]
        if h:
            masks[h] |= bits[intact_sum ^ p[max(0, h - 2)]]
        for r in range(h - 1):
            masks[h] |= bits[clipped[r] ^ p[max(0, h - r - 3)]]

    # Selecting the first vertex detaches the other intact arms. For deeper
    # moves use only the replacements and detached nimbers found by arm().
    for k, (intact, _, chosen, moves) in enumerate(arms):
        exists = args[k] > 0
        detached_sum = intact_sum[exists][None, :] ^ intact ^ chosen
        masks[:, exists] |= bits[detached_sum ^ np.array(p, dtype="uint8")[:, None]]
        for new, detached in moves:
            counts = args[:, exists].copy()
            counts[k] -= 1
            if new:
                counts[new - 1] += 1
            masks[:, exists] |= bits[select(counts) ^ detached]

    # The clipped mex counts the nonempty initial blocks of 0..15 present.
    computed = np.zeros_like(clipped)
    for i in range(16):
        prefix = (1 << (i + 1)) - 1
        computed += (masks & prefix) == prefix
    if not np.array_equal(computed, clipped):
        h, col = np.argwhere(computed != clipped)[0]
        raise ValueError(f"Counts {args[:, col].tolist()}, h={h}, "
                         f"table {clipped[h, col]}, computed {computed[h, col]}")
    return masks.size


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table", type=Path, help="path to table.bin")
    start = perf_counter()
    total = sweep(parser.parse_args().table)
    print("PASS. Verified", total, "local identities in", round(perf_counter() - start, 2), "s")

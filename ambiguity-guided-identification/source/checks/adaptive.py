"""Exhaustive matrix check of the two-batch readout, Python 3.10+.

One question returns a single upper-triangular entry of A. Complementing
the bit from the corresponding pivot-site test gives that entry. The site
measurements themselves are checked separately in sharp.py.
"""

from itertools import combinations, product


def rows(indices, entries):
    """Pack a symmetric zero-diagonal submatrix into integer rows."""
    return [
        sum(entries[min(i, j), max(i, j)] << k
            for k, j in enumerate(indices) if j != i)
        for i in indices
    ]


def invertible(matrix):
    """Test column rank over F2 by row elimination."""
    a = matrix.copy()
    for col in range(len(a)):
        bit = 1 << col
        pivot = next((j for j in range(col, len(a)) if a[j] & bit), None)
        if pivot is None:
            return False
        a[col], a[pivot] = a[pivot], a[col]
        for j in range(col + 1, len(a)):
            if a[j] & bit:
                a[j] ^= a[col]
    return True


def second_batch(core, first_answers):
    """Choose all remaining questions from the first transcript alone."""
    i, *tail = core
    minor = rows(tail, first_answers)
    # Find a nonzero kernel vector by literal enumeration, independently
    # of the rank check. Nonsingularity of the core forces w dot v = 1,
    # where w is the unread row. Omit the first entry in the support.
    for v in range(1, 1 << len(tail)):
        if all((row & v).bit_count() % 2 == 0 for row in minor):
            support = [(i, j) for k, j in enumerate(tail) if v >> k & 1]
            omitted = support[0]
            questions = [(i, j) for j in tail if (i, j) != omitted]
            return questions, omitted, support[1:]
    raise AssertionError("Odd alternating minor has no nonzero null vector")


def check(q, extra, expected):
    # With an extra first row, feasibility is nonsingularity after toggling
    # the first diagonal entry. All other diagonal entries are zero.
    n = q + extra
    core = tuple(range(extra, n))
    entries = tuple(combinations(range(n), 2))
    unread = {(core[0], j) for j in core[1:]}
    first = [e for e in entries if e not in unread]
    successes = 0
    skipped = set()
    for values in product((0, 1), repeat=len(entries)):
        actual = dict(zip(entries, values))
        feasible = invertible(rows(core, actual))
        if extra:
            full = rows(range(n), actual)
            full[0] ^= 1
            assert feasible == invertible(full)
        if not feasible:
            continue

        answers = {e: actual[e] for e in first}
        second, omitted, summands = second_batch(core, answers)
        assert len(first) + len(second) == len(entries) - 1
        assert set(second) == unread - {omitted}
        answers.update((e, actual[e]) for e in second)
        answers[omitted] = 1 ^ (sum(answers[e] for e in summands) % 2)
        assert answers == actual

        # Negative control. Flip just the inferred bit. The observed
        # answers stay unchanged but the resulting core must be singular.
        answers[omitted] ^= 1
        assert not invertible(rows(core, answers))
        skipped.add(omitted)
        successes += 1

    assert successes == expected
    assert skipped == unread
    print(f"d={n + 1}, core={q}, extra rows={extra}, "
          f"{successes}/{1 << len(entries)} feasible, "
          f"{len(first)}+{q - 2} questions, all recovered, all flips singular")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable assertion checks")
    check(4, 0, 28)
    check(4, 1, 448)
    check(6, 0, 13888)

"""Check the published order-nine evidence with Python 3.9+ and its standard library.

This reads data without extracting or running the archive. It checks the recorded
search and its witnesses. It does not rerun the search or prove completeness.
"""
import argparse
from collections import Counter
from hashlib import sha256
import json
from math import comb
from pathlib import Path
from zipfile import BadZipFile, ZipFile

ROOT = Path(__file__).resolve().parent
ARCHIVE = ROOT / "downloads" / "deck-9-extend-20261213T205227903419Z.zip"
ZIP_HASH = "016f6cf9c0e59115bedb44d05efdbf462870d637893335c93d5d3b7f75d2aad7"
PRIOR_HASH = "a60f361d3fec5d78ead6231e22dd54ba53078067866d4a9b1495b6c8f136f119"
SEEDS = 3 * 5**5
SIGN = {"-": -1, ".": 0, "+": 1}
FLIP = str.maketrans("+-", "-+")


def check(ok, message):
    if not ok:
        raise ValueError(message)


def deck(word):
    # Prefix counts indexed by pattern length and its value, retaining leading zeroes.
    counts = [[1]] + [[0] * (1 << length) for length in range(1, 10)]
    for bit in map(int, word):
        for length in range(9, 0, -1):
            for prefix, multiplicity in enumerate(counts[length - 1]):
                counts[length][2 * prefix + bit] += multiplicity
    check(sum(counts[9]) == comb(109, 9), "Incorrect subsequence total")
    return counts[9]


def examples():
    pairs = json.loads((ROOT / "examples" / "pairs.json").read_text(encoding="utf-8"))
    check(isinstance(pairs, list) and len(pairs) == 2, "Expected two example pairs")
    words = set()
    for pair in pairs:
        check(isinstance(pair, list) and len(pair) == 2, "Expected a pair of words")
        for word in pair:
            check(isinstance(word, str) and len(word) == 109 and set(word) <= {"0", "1"},
                  "Expected a binary word of length 109")
            check(word not in words, "Repeated word")
            words.add(word)
        check(deck(pair[0]) == deck(pair[1]), "Unequal nine-decks")
    print("Both pairs agree on all 512 counts at length 109. This gives S(9) <= 109.")
    return pairs


def owner(row):
    # The outermost sum has three choices. Each of the next five has five.
    s = row.ljust(85, ".")
    seed = SIGN[s[0]] + SIGN[s[-1]]
    for i in range(1, 6):
        seed += 3 * 5**(i - 1) * (2 + SIGN[s[i]] + SIGN[s[-i - 1]])
    return seed


def census(z, report):
    scheduled = sorted(map(int, z.read("seeds.txt").split()))
    check(scheduled == list(range(SEEDS)) and report["covered_seeds"] == SEEDS, "Seed coverage")
    visited, emitted, totals = set(), [], [0, 0, 0]
    for line in z.read("seeds-journal.txt").decode("ascii").splitlines():
        fields = line.split()
        check(len(fields) >= 6 and fields[-1] == "ok", "Incomplete journal record")
        seed, nodes, leaves, odd, size = map(int, fields[:5])
        batch = fields[5:-1]
        check(seed not in visited and 0 <= seed < SEEDS, "Repeated or invalid seed")
        check(nodes >= leaves >= 0 and odd >= leaves and size == len(batch), f"Seed {seed} counts")
        visited.add(seed)
        totals = [a + b for a, b in zip(totals, (nodes, leaves, odd))]
        for row in batch:
            check(9 < len(row) <= 85 and row[0] == "+" and row[-1] != "." and set(row) <= SIGN.keys(),
                  f"Invalid difference at seed {seed}")
            check(owner(row) == seed, f"Row assigned to the wrong seed {seed}")
        emitted.extend(batch)
    check(visited == set(scheduled) and totals == report["search_counts"], "Journal coverage or totals")
    raw = z.read("primitive.txt")
    rows = raw.decode("ascii").splitlines()
    unique = set(rows)
    check(sha256(raw).hexdigest() == report["row_sha256"], "Primitive digest")
    check(rows == sorted(emitted) and len(unique) == len(rows) == report["row_count"], "Row coverage")
    check(Counter(str(len(s)) for s in rows) == report["by_length"], "Length histogram")
    check(sum(1 << s.count(".") for s in rows) == report["fillings"], "Represented fillings")
    prior = b"".join(line for line in raw.splitlines(keepends=True) if len(line.rstrip()) <= 83)
    check(sha256(prior).hexdigest() == PRIOR_HASH, "Disagreement with the census through 83")
    weights = [[comb(i, j) for i in range(85)] for j in range(9)]
    for s in rows:
        reverse = s[::-1] if s[-1] == "+" else s[::-1].translate(FLIP)
        check(reverse in unique, "Missing normalised reversal")
        pos = [i for i, c in enumerate(s) if c == "+"]
        neg = [i for i, c in enumerate(s) if c == "-"]
        for w in weights:
            check(sum(w[i] for i in pos) == sum(w[i] for i in neg), "Nonzero binomial moment")
    print(f"{len(visited):,} seeds and {len(rows):,} unique rows through 85 agree with the journal.")
    print("All nine moments, normalised reversals and the previous census through 83 agree.")
    return rows


def solver(z, name, rows, report):
    lines = z.read(name + ".txt").decode("ascii").splitlines()
    check(len(lines) == len(rows), f"{name} record count")
    entries = ties = 0
    for s, line in zip(rows, lines):
        fields = line.split()
        check(fields and fields[0] == s, f"{name} row order")
        if name == "pivot":
            holes, rank, masks, hits, lifts, candidates = map(int, fields[1:])
            check(holes == s.count(".") and 0 <= rank <= min(16, holes), "Pivot dimension")
            free = holes - max(0, rank - 1)
            check(masks == (1 << (free // 2)) + (1 << ((free + 1) // 2)), "Pivot table size")
            check(lifts == 0, "Unexpected binary lift")
        else:
            masks, hits, candidates = map(int, fields[1:])
        check(masks >= 0 and hits >= 0 and candidates == 0, f"Unexpected {name} record")
        entries += masks
        ties += hits
    expected = dict(rows=len(rows), half_table_entries=entries, key_matches=ties,
                    candidates=0, full_matches=0)
    check(report["solvers"][name] == expected, f"{name} totals")
    check(json.loads(z.read(name + "-matches.json")) == [], f"Unexpected {name} matches")
    print(f"{name} recorded {entries:,} half-table entries, {ties:,} key matches and zero candidates.")


def verify(path):
    with path.open("rb") as archive:
        check(sha256(archive.read()).hexdigest() == ZIP_HASH, "Archive SHA-256 mismatch")
        with ZipFile(archive) as z:
            report = json.loads(z.read("report.json"))
            check(report["status"] == "PASS" and report["order"] == 9 and report["through"] == 85
                  and report["matches"] == [] and not report.get("error"), "Unexpected run status")
            for name in ("checkpoint", "pivot", "binary"):
                check(not z.read(name + ".log"), f"Unexpected {name} diagnostics")
            for name in ("checkpoint.cpp", "roots.inc", "pivot.cpp", "binary.cpp"):
                digest = sha256((ROOT / "source" / name).read_bytes()).hexdigest()
                check(digest == report["source_sha256"][name], f"{name} SHA-256 mismatch")
            check(examples() == json.loads(z.read("witnesses.json"))["9"], "Witness list differs")
            rows = census(z, report)
            for name in ("pivot", "binary"):
                solver(z, name, rows, report)
    print("PASS. The recorded search supports 86 <= S(9) <= 109.")
    print("This checks the saved evidence. It does not rerun the search or certify completeness in Lean.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--examples", action="store_true", help="Check only the two upper-bound witnesses")
    mode.add_argument("--zip", type=Path, default=ARCHIVE, help="Path to the unchanged evidence ZIP")
    args = parser.parse_args()
    try:
        if args.examples:
            examples()
        else:
            verify(args.zip)
    except (OSError, BadZipFile, ValueError, KeyError, TypeError, IndexError) as error:
        raise SystemExit(f"FAIL. {error}") from None

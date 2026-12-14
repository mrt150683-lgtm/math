"""Rebuild the order-nine search tools and compare their output with the published run.

Python 3.9+ and g++ with OpenMP, or an x64 MSVC Developer Prompt.
By default the two completion solvers use the archived rows. Add --from-scratch
to regenerate the entire census first. All build and run files are temporary.
"""
import argparse
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time
import zipfile

ROOT = Path(__file__).resolve().parent
ZIP = ROOT / "downloads" / "deck-9-extend-20261213T205227903419Z.zip"
ZIP_HASH = "016f6cf9c0e59115bedb44d05efdbf462870d637893335c93d5d3b7f75d2aad7"
SOURCES = {
    "checkpoint.cpp": "23d98dd75da0ba947de144e058d39c68290a413e22cab3fb00ae167f1dafad70",
    "roots.inc": "66c370addddd9e381172a19ae4d1045413987e77269060811e0708ab7712297c",
    "pivot.cpp": "78264fb34e598c9a215f48b5d57e68d30e3ca08a99038e99eed4d77d8c471ab2",
    "binary.cpp": "0ae4e6a88a70599a0bd1a3e98c21923cc0ba807af90857e8375ddd7cc5dce336",
}
TRANSCRIPTS = {
    "pivot": "6ea9dcb784013e5d18eb809789c0b8769d17a9931b7b85d7b90bbb7bfaca64ea",
    "binary": "ff7ef7b50f962a801747fa56b358879602aa56b70208373ab657c63ede749b4c",
}
ROW_HASH = "2950893054243bdbab55c8befd943349a4abbf210d9f65012e964034f269914e"
SEEDS = 3 * 5**5


def require(ok, message):
    if not ok:
        raise ValueError(message)


def checked(data, expected, name):
    actual = hashlib.sha256(data).hexdigest()
    require(actual == expected, f"SHA-256 mismatch for {name}: {actual}")
    return data


def build(directory):
    """Compile only verified source copies. No program from the ZIP is executed."""
    for name, digest in SOURCES.items():
        data = (ROOT / "source" / name).read_bytes().replace(b"\r\n", b"\n")
        (directory / name).write_bytes(checked(data, digest, name))
    msvc = os.name == "nt" and shutil.which("cl.exe")
    compiler = msvc or shutil.which("g++")
    require(compiler, "Install g++ with OpenMP or open an x64 MSVC Developer Prompt.")
    tools = {}
    for name in ("checkpoint", "pivot", "binary"):
        exe = name + (".exe" if os.name == "nt" else "")
        if msvc:
            flags = ["/nologo", "/O2", "/openmp", "/EHsc", "/utf-8", "/std:c++17", "/Fe:" + exe]
        else:
            flags = ["-O3", "-std=c++17", "-fopenmp", "-o", exe]
        subprocess.run([compiler, *flags, name + ".cpp"], cwd=directory, check=True)
        tools[name] = directory / exe
    return tools


def parse_journal(data):
    """Index records by seed so OpenMP scheduling does not affect the comparison."""
    require(data.endswith(b"\n"), "Incomplete journal")
    result = {}
    for line in data.splitlines():
        fields = line.split()
        require(len(fields) >= 6 and fields[-1] == b"ok", "Invalid journal line")
        seed, nodes, leaves, odd, count = map(int, fields[:5])
        rows = fields[5:-1]
        require(0 <= seed < SEEDS and seed not in result, "Duplicate or invalid seed")
        require(nodes >= 1 and 0 <= leaves <= nodes and odd >= leaves and count == len(rows),
                f"Invalid counters for seed {seed}")
        result[seed] = (nodes, leaves, odd, sorted(rows))
    require(len(result) == SEEDS, "Missing seeds")
    return result


def regenerate(directory, exe, env, archive, expected):
    print(f"Running all {SEEDS:,} seeds at radius 42. This may take hours.", flush=True)
    start = time.monotonic()
    seeds = archive.read("seeds.txt")
    require(sorted(map(int, seeds.split())) == list(range(SEEDS)), "Invalid seed list")
    (directory / "seeds.txt").write_bytes(seeds)
    subprocess.run([exe, "42", "seeds.txt", "journal.txt"], cwd=directory, env=env, check=True)
    fresh = parse_journal((directory / "journal.txt").read_bytes())
    saved = parse_journal(archive.read("seeds-journal.txt"))
    for seed in range(SEEDS):
        require(fresh[seed] == saved[seed], f"Census mismatch for seed {seed}")
    rows = sorted(row for entry in fresh.values() for row in entry[3])
    raw = b"\n".join(rows) + b"\n"
    require(raw == expected, "Regenerated rows differ from the published census")
    print(f"Census matched all seeds and rows in {time.monotonic() - start:.1f} s.", flush=True)
    return raw


def replay(directory, tools, env, archive, rows):
    for name, digest in TRANSCRIPTS.items():
        print(f"Running {name} on 84,016 rows...", flush=True)
        start = time.monotonic()
        run = subprocess.run([tools[name], "9"], cwd=directory, env=env, input=rows,
                             capture_output=True, check=True)
        output = run.stdout.replace(b"\r\n", b"\n")
        checked(output, digest, name)
        require(output == archive.read(name + ".txt"), f"{name} transcript mismatch")
        records = output.splitlines()
        require(len(records) == 84016 and all(line.endswith(b" 0") for line in records),
                f"Unexpected {name} record count or surviving candidate")
        print(f"{name} matched in {time.monotonic() - start:.1f} s. SHA-256 {digest}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--threads", type=int, default=2, help="OpenMP threads (default 2)")
    parser.add_argument("--from-scratch", action="store_true", help="Regenerate all 9,375 seeds")
    args = parser.parse_args()
    if args.threads < 1:
        parser.error("--threads must be positive")
    env = dict(os.environ, OMP_NUM_THREADS=str(args.threads), OMP_DYNAMIC="FALSE")
    data = checked(ZIP.read_bytes(), ZIP_HASH, ZIP.name)
    with zipfile.ZipFile(io.BytesIO(data)) as archive, tempfile.TemporaryDirectory() as tmp:
        require(json.loads(archive.read("report.json"))["source_sha256"] == SOURCES,
                "Source pins disagree with the published report")
        rows = checked(archive.read("primitive.txt"), ROW_HASH, "primitive.txt")
        require(len(set(rows.splitlines())) == len(rows.splitlines()) == 84016, "Bad row count")
        directory = Path(tmp)
        tools = build(directory)
        if args.from_scratch:
            rows = regenerate(directory, tools["checkpoint"], env, archive, rows)
        else:
            print("Using the archived census. Add --from-scratch to regenerate it.", flush=True)
        replay(directory, tools, env, archive, rows)
    print("PASS. Both completion transcripts match. Zero survivors. Computational evidence only.")


if __name__ == "__main__":
    main()

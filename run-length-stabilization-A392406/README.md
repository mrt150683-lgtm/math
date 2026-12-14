# The exact maximum for runs-resistance extensions

**@quantum_states · Revision 4 · 14 December 2026**

[Paper](paper/A392406.pdf) · [Lean result](lean/Exact.lean) · [Proof guide](proof.md) · [Earlier work](RELATED_WORK.md)

This package formalizes the exact maximum in [Frederik G. Faye's OEIS A392406](https://oeis.org/A392406). The proof covers both the universal upper bound and the existence of a maximizing seed for every positive length. The [earlier work](RELATED_WORK.md) includes a Lean proof of stopping by jarik1999 and a computer-assisted proof of the same maximum by sunmy0619.

## What has been proved

For a seed of n integers, repeatedly append the number of run-length transforms needed to obtain a singleton. Index zero denotes the last seed entry. Index k ≥ 1 denotes the kth appended entry. For every positive n and every k ≥ 0, **all seeds of length n stay constant from k onward if and only if k ≥ F(n)**.

| Seed length n | Exact maximum F(n) |
| --- | --- |
| 1, 2, 3, 4, 5 | 6, 5, 5, 7, 9 respectively |
| 6 through 18 | 2n + 1 |
| 19 and above | 3n − 18 |

The two linear expressions agree at 19. Both seeds in §7 of the paper give cost 39 there. The stopping test first succeeds at 40 for one and 52 for the other. This difference matters because the sequence counts through the first term of the infinite run. If that run includes the last seed entry, the cost is zero.

| Lean declaration | Result |
| --- | --- |
| `Runs.A392406_stopping` | Every nonempty integer seed eventually passes Faye's stopping test. |
| `Runs.stopped_forever` | After a successful test all subsequent tests succeed with the same resistance. |
| `Runs.tight_limits` | A binary block at a fresh boundary has at most 16 completed runs occupying at most 25 original entries. |
| `Runs.universal_upper` | Every seed stays constant from F(n). |
| `Runs.attainment` | At each length one seed has cost exactly F(n). |
| `Runs.exact_maximum` and `Runs.A392406_formula` | The sharp uniform index, with the full formula expanded in the latter. |
| `Runs.A392406_linear_tail` | For every n ≥ 19 the sharp index is 3n − 18. |
| `Runs.one_less_fails` and `Runs.million` | Lowering the index by one always fails for some seed. The exact maximum at one million is 2,999,982. |

The [proof guide](proof.md) traces the stopping theorem and sharp upper bound through the source. An additional comparison gives 20 forbidden words and a tree with 151 leaves. A separate profile argument reduces the short-prefix case to 465 profiles. Neither reduction restricts the size of the seed or its entries.

## Rebuild independently

Use Lean **4.19.0** and Python 3.9 or later with their standard libraries. No Mathlib, precompiled project modules or generators are needed. From the extracted directory run

```sh
python -B verify.py
```

For a compiler outside PATH use `--lean "/path/to/lean"` or the path to `lean.exe`. Use `--jobs 1` to reduce peak memory. The default is two Lean threads. Allow several minutes for a clean build. Run one build at a time if memory is limited.

On Windows x64 a clean `--jobs 1` build took 418 seconds. [Table.lean](lean/Table.lean) had the largest observed peak working set (7.46 GiB) and a maximum sampled private allocation of 12.84 GiB. These measure different aspects of one process and should not be added. They describe [one observed run](logs/memory.txt). Actual memory use varies by platform and workload.

[verify.py](verify.py) checks the source list, toolchain pin and restricted tokens, then builds all 31 modules from source in a new temporary directory. It rejects unexpected warnings. A separate Lean process queries 22 declarations. Four Boolean checks of certificate data require no axioms. The combined profile table uses only `propext`. The final formula reports only `propext`, `Classical.choice` and `Quot.sound`. The proof uses neither postulated results nor native computation as an oracle.

Six intentionally false propositions must fail for the expected reason. They understate two budgets, reduce the tree's weight and depth limits separately, use an invalid leaf and assert equality one extension too early. The [clean build log](logs/lean.txt) records the local run. The lexical checks are a review aid. Inspect the files before running software from an archive.

## Optional numerical checks

Use Python without `-O` or `PYTHONOPTIMIZE`. None of these checks is a premise of the Lean proof.

| Command from the extracted directory | What it checks |
| --- | --- |
| `python -B witnesses.py` | [Direct trajectories](logs/witnesses.txt) for 23 witnesses, 8,190 seed patterns through length 12 and 66,429 literal seeds of lengths 1–5 over {−2, …, 6}. |
| `python -B crosscheck.py` | [Certificate structure and maxima](logs/crosscheck.txt) for lengths 1 through 24 using 2,727,824 state choices. |

## Reproduce the files

* `SHA256SUMS` lists every distributed file except the manifest itself. On a system with GNU coreutils run `sha256sum -c SHA256SUMS` from the extracted directory.
* In a scratch copy run `python -B tight.py` and `python -B table.py`. They overwrite `lean/Tight.lean` and `lean/Table.lean`. Both generated files were reproduced byte for byte.
* The [LaTeX source](paper/A392406.tex) builds with `tectonic paper/A392406.tex`. The eight-page PDF is included.

## Credit and status

Faye proposed the stopping conjecture and gave the two linear seed families. Sean A. Irvine added terms 33–35 to the OEIS entry. @quantum_states directed the investigation. OpenAI Codex assisted with reasoning, formalization, verification and writing. Revision 4 updates the presentation and attribution. The 31 Lean files, toolchain pin and verifier are byte-identical to revision 3. No claim of priority is made for the result or its formalization.

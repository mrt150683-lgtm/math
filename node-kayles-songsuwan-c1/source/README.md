# A period-four counterexample to Songsuwan's first Node-Kayles conjecture

**@quantum_states · 14 December 2026 · Preprint 1.3**

[Seven-page paper](paper/Songsuwan-Conjecture-1.pdf) · [Detailed proof](proof.md) · [Addendum](proof119.md) · [Lean conclusions](lean/Result.lean)

## Main results

[Definition 1](https://arxiv.org/pdf/2512.24221v2#page=5) permits positive branching numbers including one. [Conjecture 1](https://arxiv.org/pdf/2512.24221v2#page=14) asks for eventual invariance under adding two to a single branching number. In this construction a path of h edges ends at a hub. Attach n identical branches, each made of four stem vertices followed by two leaves at the tip. The rooted tree is T(1^h,n,1,1,1,2) of depth h+5, with n in coordinate h+1.

| Claim | Manuscript | Recurrence proof in Lean |
| --- | --- | --- |
| At h=110, every k≥3 gives 7 at 4k and 3 at 4k+2. The least eventual period is four, starting at 11. | Theorem 1, pages 1–5 | [formula, periods_iff and no_period_two](lean/Result.lean) |
| For this fixed fork the only exceptions to eventual shift two among 0≤h≤119 are 110 and 119. | Page 5 | [exceptions_iff](lean/Result.lean) |
| At h=119 the least eventual period is four, starting at 12 with 1, 17, 1, 10. | Proposition 2, page 6 | [exact119 and periods119_iff](lean/Exact119.lean) |

The first claim suffices to refute the conjecture. The addendum recovers the exact values at 119 by looking at the high options at two positions. The main proof does not require it. Minimality concerns only the stated fork.

## Where the proofs meet

1. On pages 2 and 3, deleting a vertex and its neighbours gives [the recurrence](lean/Core.lean). This derivation covers every graph in the family. The graph interpretation, the disjoint-sum rule and the leaf-pair argument are written mathematics.
2. [Components.lean](lean/Components.lean) computes the four branch types directly from their edges. The new theorem `Fork.Components.opts_eq_local` proves equality with the actual `Fork.opts` list for every continuation, count and handle length. It uses only `propext` and `Quot.sound`. This checks the local data and their use in the recurrence. It still takes the hub and handle rules and XOR decomposition as given.
3. Lemma 2 transfers the checked equations to all branch counts at each handle length from 0 to 119. Induction on the number of non-hub vertices then identifies the table with the recurrence clipped at 16. For the second example the addendum determines the value hidden by the cutoff.

## Reproduce the results

Run commands in this directory after extraction. The large one-line file lean/Data.lean is machine data. You can skip it during manual source review. Python 3.9+ and Node.js 18+ suffice for the standard computational replay. No npm dependencies are required.

```sh
python -B replay.py
```

The replay checks the manifest and encoding, regenerates the table in a temporary directory, compares every byte, reruns the alternative verifier and its negative control, uses `independent/literal.js` for 1,454 small graphs, and checks the addendum. The two separate programs `graphs/witness.cjs` and `graphs/test.cjs` run only with `--graphs`. This adds the fourteen large examples and the full first-move checks. Add `--numpy` to run the separate graph-derived sweep if NumPy is installed. The two flags can be combined. The replay leaves the supplied files unchanged.

| Individual command | Evidence |
| --- | --- |
| `node certificate.js` | Builds the 2,851,200-entry table from scratch and checks 4,857,600 equations. |
| `node independent/induction.js` | Alternative indexing, 55,296 boundary shifts, all equations and a deliberately damaged entry. |
| `node independent/literal.js` | Literal graph play against the recurrence for 1,454 small positions, including distinct option values. |
| `node graphs/witness.cjs 110` | Generic tree solver from the full adjacency lists at n=10 through 16. Repeat with 119. |
| `node graphs/test.cjs 110` | Small-tree comparisons and direct replay of each first move on seven graphs. Repeat with 119. |
| `python -B independent/graph_sweep.py table.bin` | NumPy checker deriving detached values and replacements from four arm graphs. Validates paths and all local equations. |
| `node verify119.js` | Checks the high-option argument for the second handle. |
| `node independent/forks.js 42 119` | 19,582,200 uncompressed recurrence positions. Mismatch indices describe the tested prefix only. |
| `node branches.js --witness` | Reproduces the 17 versus 19 example on page 3. This illustration is outside the proof. |

Read [the direct graph method](graphs/README.md) and [recorded outputs](logs/). The graph solver uses no proposed branch formula or compressed table. Its first-move test uses independent deletion on whole graphs and the same solver to value the remaining components. All implementations are part of the same AI-assisted investigation. Claude reviewed versions 1.1 and 1.2. These were AI reviews. This preprint has not undergone human peer review.

## Lean 4.19.0

Use the installed Lean 4.19.0 executable and standard library. No Lake project or Mathlib is required. The script copies Lean sources into a new temporary directory. If Lean is provided by a version manager, pass `--lean` with the path of the actual 4.19.0 executable, because the working directory changes.

```sh
python -B verify.py --fast
```

- The command above checks both results on Windows and Linux. It calls the matching leanc to build Low, Paths, Bounds and Core as a temporary library from source. The Linux build uses `-fPIC -fvisibility=default` and loads Core.so, and the Windows build loads Core.dll. The ZIP contains no compiled library. The two clean full runs took about [144 seconds on Windows](logs/lean.txt) and [117 seconds on Ubuntu 24.04 under WSL](logs/lean-linux.txt), excluding toolchain setup. Actual time varies.
- The portable default `python -B verify.py` skips the shared library. Allow substantially longer. An earlier interpreted Linux run was stopped after about 11 CPU-minutes in Verify.lean. We have no measured full default-mode time.
- `python verify.py --structural` checks the reduction, the paths and the conditional induction. It omits the large sweep and both final results. This is a partial check.
- `--through-check` includes the large certificate and omits the final results. `--main-only` checks all main claims and omits only the exact 119 addendum. The flags are alternatives.

The three finite evaluations by the compiler in [Verify](lean/Verify.lean), [Result](lean/Result.lean) and [Exact119](lean/Exact119.lean) use `native_decide`. The printed dependencies include `Lean.ofReduceBool`, propext, Classical.choice and Quot.sound. This entails trust in the Lean compiler and runtime, plus the C compiler used by leanc in fast mode. The finite check is performed in Lean on the proposed data. No correctness assumption on the generator is needed.

[Low](lean/Low.lean) handles mex and XOR below 16. [Bounds](lean/Bounds.lean) and [Transfer](lean/Transfer.lean) justify all unbounded counts. [Induction](lean/Induction.lean) uses actual decreasing positions. [High](lean/High.lean) proves the exact recurrence and the steps that force values 16 and 17. [Audit](lean/Audit.lean) displays the main statements and dependencies. The lemma [path_recurrence](lean/Paths.lean) is proved for every path length, with a kernel-checked cache through 119 and a computed extension. The regression `firstUncached` checks p(120) = 3. The 0 to 119 restriction still applies to the certificate, its table lookups and the handle classification.

### Regression checks for the branch formulas

Run `python -B independent/check_components.py` with the same Lean 4.19.0 installation. The script accepts `--lean` and uses a temporary copy. Each of four edits to Core must compile on its own and then fail at the proof of `opts_eq_local`. The unchanged source must pass before and after the edits. See [the test record](logs/components-controls.txt). The tests exercise one fork XOR, one replacement length, the first-vertex XOR for the three-vertex arm and the hub coefficient for forks.

## Integrity and rebuilding

The companion SHA-256 file identifies the ZIP. Inside the extracted package `python -B integrity.py` verifies each listed file, rejects additional files and compares the complete Data.lean module with the binary table. Run it in a fresh extraction. Save any new files outside that folder. To regenerate the stored table and module in a working copy, run `node certificate.js --write-table` and `python lean/generate.py`. Each entry t uses the ASCII byte 48+t. The paper is included. To typeset it again, use ReportLab 4, Cambria, Calibri and Consolas in the Windows Fonts directory or set NK_FONTS.

## Earlier work and open checks

Songsuwan's [v2 paper](https://arxiv.org/abs/2512.24221v2) is the source. For those same exceptional handles the path host also provides examples for Conjecture 2. [Correia, §3.3](https://doi.org/10.5281/zenodo.24844179) refuted that conjecture with a cyclic host and used a capped minimum and signed difference with enlarged checking thresholds. [Schubr](https://doi.org/10.5281/zenodo.25135474) subsequently gave a tree-host example. The move derivation specialises [Schubr’s repeated-branch recurrence in §2.1](https://doi.org/10.5281/zenodo.25136840), treating the handle as a distinguished path arm when present. Table 2.1 gives the fork data. See also [signed reductions](https://doi.org/10.5281/zenodo.24767371) and [repeated forks](https://doi.org/10.5281/zenodo.25137898). Schubr’s Theorem 8.1 includes h=0. The [Left to Solve submission](https://github.com/lefttosolve2/open-math-agents/pull/156458) describes Theorems 2.1 and 2.2 at depths one and two. We know of no earlier public refutation of Conjecture 1.

OpenAI Codex assisted with exploration, proof development, software and drafting. We make no claim of priority for the certificate method or the refutation of Conjecture 2.

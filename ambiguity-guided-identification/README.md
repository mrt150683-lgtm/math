# The cost of resolving an ambiguous reconstruction

**@quantum_states · Preprint v1 · 14 December 2026**

[Read the preprint (PDF)](source/output/pdf/reconstruction.pdf) · [Download the paper, source and checks (ZIP)](https://github.com/mrt150683-lgtm/math/raw/refs/heads/main/ambiguity-guided-identification/downloads/Reconstruction-preprint-v1.zip) · [ZIP checksum](downloads/Reconstruction-preprint-v1.zip.sha256)

Imagine sliding a stencil over a repeating pattern of black and white squares. For each stencil, you learn just one bit. Did all its marks land on black squares an odd or even number of times?

In the hardest 32-site example, **28 patterns still fit every answer** after you try every stencil with up to five marks. Patterns that differ only by a shift count as one. You need six more stencils with six marks apiece if you choose them all at once. If you use the first three answers to choose the next two stencils, **five suffice**. Page 9 shows how to decide which test to skip.

## Ambiguity-Guided Identification (A.G.I.)

Start with the patterns that agree with everything measured so far. For each pair, ask which permitted measurements would give different answers. A set of tests identifies the pattern if it separates every pair. After the first round, only pairs that still agree need attention.

The paper uses the geometry of these differences to prove both how many tests suffice and why fewer cannot work. Section 2 develops the method. Section 9 explains its connection to the classical test cover problem.

## When does a second round help?

The theorem concerns binary patterns on a finite abelian group of order $2^d$, with $d \geq 5$. A specified translation of order two complements every bit, and no nonzero translation fixes the pattern. The initial data give all count parities through order $d$. Each extra test uses exactly $d+1$ sites.

| Sites | Worst case with one batch | Worst case with two batches |
|---:|---:|---:|
| 32 | 6 | 5 |
| 64 | 10 | 9 |
| 128 | 15 | 14 |

In general, the worst case drops from $\binom{d-1}{2}$ to $\binom{d-1}{2}-1$. Even choosing each question after hearing every previous answer cannot improve the second bound. The paper also classifies the cases attaining the maxima and determines the next largest costs.

## Check the results

Unzip the download and run the following command in the extracted directory with Python 3.10 or later.

```sh
python -B verify.py
```

The script verifies the file manifest and runs eleven computational checks against the included logs. The [guide to the evidence](source/README.md) describes their scope. Four [Lean proofs](source/formal/README.md) check individual steps separately. The complete theorem has a written proof in the [paper](source/output/pdf/reconstruction.pdf).

This is a human-directed preprint. OpenAI Codex assisted with the mathematics, code, formal verification and writing. Claude Opus 5.5 reviewed two drafts. Human peer review and priority remain open.

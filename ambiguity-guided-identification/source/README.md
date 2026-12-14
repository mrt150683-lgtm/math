# The cost of resolving an ambiguous reconstruction

**@quantum_states · Preprint v1 · 14 December 2026**

[Read the paper](output/pdf/reconstruction.pdf) · [LaTeX source](paper/reconstruction.tex) · [Formal proof guide](formal/README.md)

A periodic binary pattern is known only through the parity of its translated all-one counts. How many further counts identify it up to translation? For the hardest 32-site examples, six tests chosen together are necessary. With the same data, the answers to three tests allow two more to finish the job.

## Ambiguity-Guided Identification (A.G.I.)

Which patterns still fit everything we have measured? Which differences between them can an allowed test detect? We use **Ambiguity-Guided Identification** for the approach of answering those questions and proving the minimum cost of telling the remaining candidates apart.

At 32 sites, once three answers are known, a constraint on the surviving patterns determines which of the remaining three tests we can skip. Page 9 works through an example. Section 9 relates the method to classical test cover.

## Main result

An observer sees all parities of all-one counts through order d on a finite abelian group of order 2^d. A specified order-two translation complements the pattern. The translation stabiliser is trivial. For d ≥ 5 put M = (d−1)(d−2)/2. Every further question asks for one parity on exactly d+1 sites.

- In the worst case a list chosen after the initial data needs M questions.
- Two batches need M−1. Even a decision tree using arbitrary binary questions cannot improve that worst-case guarantee.
- The paper classifies all instances attaining these maxima. The next largest distinct one-batch cost is (d−2)(d−3)/2 except at d = 6, where it is five.

The second largest distinct costs for two batches and for fully adaptive trees agree. They are 3 at 32 sites, 5 at 64 sites and (d−2)(d−3)/2 minus one from 128 sites onwards. Each cost is ranked separately.

| Sites | Largest fixed | Largest adaptive | Second fixed | Second adaptive |
|---|---:|---:|---:|---:|
| 32 | 6 | 5 | 3 | 3 |
| 64 | 10 | 9 | 5 | 5 |
| 128 | 15 | 14 | 10 | 9 |
| 256 | 21 | 20 | 15 | 14 |

Pages 1–11 give the proofs. Page 9 illustrates the adaptive procedure. Pages 12–16 treat lower-order reconstruction, enumerate all marked abelian groups at 32 sites and compare two different times for choosing tests on rings. Pages 17–18 discuss prior work and verification.

## Check the evidence

Inspect the files and run `python -B verify.py` from the root of an unchanged extraction with Python 3.10 or later and assertions enabled. This verifies the SHA-256 manifest and runs the eleven standard-library checkers, matching outputs to the saved logs. `python -B verify.py --integrity-only` checks file integrity alone. The manifest detects changed files, without authenticating their publisher. The archive checksum is supplied separately.

| Evidence | What is checked | Scope |
|---|---|---|
| [Moments](formal/Moments.lean) | Minimum support bound and affine equality structure | Arbitrary finite sets of binary vectors |
| [Triple parity](formal/TripleParity.lean) | Translation uniqueness, including odd weight on abelian 2-groups | All offset pairs including repeats |
| [Cyclic fold](formal/Fold.lean) | Opposite sums, odd weight, weighted triple and lift | Natural indices with complementary half-period |
| [Omitted entry](formal/Pivot.lean) | A single choice from the first block works for every nonsingular alternating completion | The matrix step of Section 5.1 |
| [Adaptive strategy](checks/adaptive.py) | All feasible matrices recovered and flipped entries rejected | d = 5, 6, 7 |
| [Next largest costs](checks/runnerup.py) | Actual translates for the six-class construction and all parameters of the product examples | d = 5 through 8 |
| [Direct counts](checks/direct32.py) | Parity refinements and order-six separation | Every one of the 67 involutions across the seven abelian groups of order 32 |
| [Affine classification](checks/affine32.py) | Independent histograms by affine hulls, fixed and adaptive costs | One representative of each of the twelve equivalence classes |
| [Compatibility spaces](checks/ambient.py) | Solve for L and W, enumerate the quotient, test actual translations and explicit probes | Six examples including the gaps 7 to 5 and 11 to 10 |
| [Generator counts](checks/borders.py) | Check the stronger bound by enumeration of 241,104 divisor-closed sets and independent border recomputation | All 90 partitions for n from 4 to 9 |
| [Sharp examples](checks/sharp.py) | Translates, feasible matrices, difference coverage, pivot readouts and monomial counts | d = 5,6 for matrices, n = 4 through 7 for monomial sets |
| [Rings](checks/rings.py) | Fixed query construction at 8,16,32, length-28 reflection and separating offsets, both unrestricted optima | Branching on uncovered pairs |
| [Independent ring implementation](checks/independent.py) | Unrestricted and adjacent-only optima at 32 | Odd change patterns and exhaustive list checks |
| [Torus](checks/torus.py) | Frozen plan hash, all stabiliser sizes, first odd tests, folding, two difference systems | All 65,536 labelled choices including periodic cases |
| [Literal grid translations](checks/torus_direct.py) | Free-class census through order six and Figure 1 example | A separate implementation in the same project |

The [Lean instructions](formal/README.md) describe a **separate** check. The four files build individually. The [axiom report](formal/axioms.txt) lists nineteen declarations. The full cost theorem is outside Lean. Fresh dependency retrieval was not tested. Two Python implementations of the same mathematical problem do not count as human peer review.

## Build the documents

The main [LaTeX source](paper/reconstruction.tex) uses the two included vector figures. Run `tectonic reconstruction.tex` inside `paper`, or use an equivalent LaTeX installation. The optional `python figures.py` regenerates the two plates with ReportLab 4. Work on a copy because the generators replace their own outputs.

The [transfer plan](study/torus-plan.md) records the forecast made before the 8-by-4 enumeration. It has no external timestamp. The results on worst-case cost arose after that enumeration.

## Research disclosure

This human-directed investigation used OpenAI Codex in mathematical development, implementation, formal verification and drafting. Claude Opus 5.5 reviewed two drafts and reported a separate calculation of all eight ring optima in Figure 2. This package contains the project’s own checks. The general cost theorems have written proofs and the formal files cover individual steps. Human peer review and priority remain open.

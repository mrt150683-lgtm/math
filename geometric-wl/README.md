# Two rounds of geometric (d−1)-WL suffice in dimension d

**@quantum_states** · Preprint · 14 December 2026

[Read the paper](paper/two-rounds.pdf) · [Inspect the planar proof](formal/Complete.lean) · [See the ten-point example](formal/Ten.lean) · [Verify the results](#verify-the-formal-development)

Give every point in a cloud a list of distances to all the points, without their names. Two different ten-point patterns in the plane can produce exactly the same collection of lists. Now attach each destination’s list to its distance. **That second round determines every finite planar point set up to translation, rotation and reflection.**

In dimension $d \ge 3$, the paper proves a two-round bound using ordered tuples of $d-1$ points. Each replacement point is shared across all the coordinate changes in an update. The graph contains all pairwise distances. No assumptions about generic position, distinct rows or distinct positive distances are required.

The [manuscript](paper/main.tex) discusses prior work and discloses the use of AI in the research, formalisation, writing and review.

[Download the complete bundle](https://github.com/mrt150683-lgtm/math/raw/refs/heads/main/geometric-wl/downloads/two-rounds.zip) · [ZIP checksum](https://github.com/mrt150683-lgtm/math/blob/main/geometric-wl/downloads/two-rounds.zip.sha256) · [LaTeX source and figures](https://github.com/mrt150683-lgtm/math/raw/refs/heads/main/geometric-wl/downloads/two-rounds-source.tar.gz)

## What the evidence establishes

| Claim | Evidence |
|---|---|
| Two vertex rounds characterise congruence in the plane | Lean `Planar.two_rounds_iff` in [Complete.lean](formal/Complete.lean) |
| One round can fail on ten distinct planar sites | Lean `Planar.one_round_collision` in [Ten.lean](formal/Ten.lean), with real coordinates and an integer certificate |
| A single noncentral second colour suffices, even with row sums and parity histograms | Lean `Planar.rooted`, `Planar.parity_rooted_iff` and `Planar.parity_rounds_iff` |
| The extreme planar edge forces a longer fourth edge if both endpoints branch | Lean `Planar.extreme` in [Extreme.lean](formal/Extreme.lean) |
| Two joint (d−1)-WL rounds suffice in every dimension d ≥ 3 | Mathematical proof, Sections 2–6 and 8. [A second presentation](HIGHER_CHECK.md) gives the direct uniqueness argument. Lean `Planar.spherical_corner` verifies only the scalar last step of Lemma 5 |
| Three rounds with d−2 individually marked vertices, all markings pooled as specified | Mathematical proof, Corollary 9 |
| Repeated locations, counting all occurrences and using full rows | Mathematical proof, Corollary 10 |
| Selection of m−1 parity queries in the fast decoder and m−2 with unrestricted preprocessing, tight for every even m ≥ 2 in this query model | Mathematical proofs, Theorem 6 and Proposition 11, with finite executable checks |

The planar formalisation indexes both sets by one arbitrary finite type. Equality of the outer multisets implies equal cardinality, so the same index type can be used for each. `d` encodes squared Euclidean distance. `Congruent` means that one permutation preserves the entire distance matrix. Extension to a motion of the ambient space follows by the Gram argument in Section 3. Axis positivity is precisely the noncentral root hypothesis. The exact marked and tuple results are statements about information available to refinement. They do not imply that a trained network realises these updates or tolerates measurement noise.

## Verify the formal development

Use Lean 4.19.0, Python 3.10 or newer, and [Mathlib v4.19.0, commit c44e0c8ee63ca166450922a373c7409c5d26b00b](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b). For a fresh environment with Lean installed via elan, the preparation commands below fetch dependencies. They are unnecessary with an existing built checkout.

~~~sh
git clone --depth 1 --branch v4.19.0 https://github.com/leanprover-community/mathlib4.git mathlib4
cd mathlib4
git rev-parse HEAD
lake exe cache get
cd ..
~~~

Run from the directory containing this README with the built Mathlib checkout at the path supplied. Use the absolute path of the 4.19.0 executable after `--lean` if it is not the active toolchain.

~~~sh
python -X utf8 -B formal/verify.py mathlib4 --lean lean
python -X utf8 -B formal/verify.py mathlib4 --lean lean --modules
~~~

The first command checks a single concatenated proof. The second compiles the eleven source files separately in dependency order using a fresh temporary output directory. The checker invokes Lean offline, overrides LEAN_PATH, rejects proof placeholders and inspects axiom reports. Verify the checkout revision independently. The checker validates the compiler version but does not authenticate third-party libraries. Both modes were tested with the pinned toolchain. The audited declarations report only `propext`, `Classical.choice` and `Quot.sound`.

The same proof is also provided as [Combined.lean](formal/Combined.lean) for inspection. To check that file directly, copy it into the root of a built Mathlib checkout, then run `lake env lean Combined.lean` there. It is generated from the modules by `verify.merge()`. The module files are authoritative.

## Run the finite checks

Only the Python standard library is needed. Use assertions enabled.

~~~sh
python -B examples/lower.py
python -B examples/recover.py
python -B examples/sparse.py
python -B examples/higher.py
python -B examples/balanced.py
python -B examples/ties_and_repetitions.py
~~~

* **lower.py** checks the integer realisation of the ten-point example and the common root colour after adjoining the centre. It also checks two single-circle examples using exact chord classes. The [earlier 54-site construction](https://github.com/elazarg/fresh/blob/73fbb22f2eadf926e08cdfb51cc2103c5c1b1256/sources/tool-proposals/pilots-08/welded-circles-single-sheet-collision.md) is prior work.
* **recover.py** accepts a single noncentral second colour of a planar set with rational coordinates, solves the binary system and replays all rows. Its input is a list of pairs of squared root distance and full row of squared distances, with no point identifiers. It tests a deliberately corrupted input as well.
* **sparse.py** preselects queries from only the unordered root-distance and row-sum pairs. Its decoder assumes realisable data. Tests compare reconstructed coordinates up to a common reflection and compare against the full-row decoder.
* **higher.py** extracts tagged profiles from literal joint tuple colours and checks small exact 3D and 4D examples, spherical ties and repeated directions in distinct tags. Its small-cloud search enumerates signs independently of the efficient proof.
* **balanced.py** checks the deletion of a measurement on height-balanced sign assignments, the even-difference property in the lower bound and the worked 3D example on page 11.
* **ties_and_repetitions.py** checks two different ways ordered pairs sharing an index can tie. It compares two-round signatures against the distance matrix minimised over all permutations, for finite grids in the plane and in three dimensions. It counts every occurrence at a repeated site.

These programs test constructions and edge cases. They do not prove the universal conclusions. The several test sets overlap and their counts should not be added together.

## Rebuild the paper

Compile [main.tex](paper/main.tex) with the two supplied PDF figures in the same directory. A bibliography is included in the source. No shell escape, external fonts, bibliography processor or Python step is required to compile the article. Tectonic was used for the local PDF. Alternatively use a standard PDF LaTeX distribution and run twice for references.

~~~sh
cd paper
tectonic main.tex
~~~

The optional script `figures.py` regenerates both vector drawings with ReportLab. See [the verification record](CHECKS.txt) for the tool versions and observed results, and SHA256SUMS for the included files.

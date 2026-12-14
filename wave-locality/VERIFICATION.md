# Verification guide

[Paper](paper/locality.pdf) · [Results and scope](README.md) · [Source](paper/locality.tex) · [File digests](SHA256SUMS)

## Run the checks

Unzip the download and run these commands from the directory containing `verify.py`. Use Python 3.10 or later with assertions enabled. The first command uses only the standard library. The second adds four numerical checks with NumPy and tests the Lean file with Lean 4.19.0 and its standard library.

~~~sh
python -B verify.py
python -B verify.py --numpy --lean lean
~~~

If Lean is outside your search path, replace the final `lean` with the full path to its executable. The Python and Lean switches may be used separately. The programs require no external data. The verifier checks the listed SHA-256 digests before running the selected checks in a temporary directory. The manifest covers the files in the archive except the manifest itself.

The full run also deliberately reverses one equality in a temporary copy of the Lean source and checks that Lean rejects the change. Recorded outputs for the original examples are in [logs](logs/). Floating-point results can vary slightly by platform.

## The 32-layer example

Write 0 for a layer of index 1 and 1 for a layer of index 2. Both words start with four zeros. In A, append four copies of `10000` followed by eight more zeros. In B, append four copies of `1000000`.

| Length-four pattern | A | B |
| --- | ---: | ---: |
| 0000 | 13 | 13 |
| 1000 | 4 | 4 |
| 0100 | 4 | 4 |
| 0010 | 4 | 4 |
| 0001 | 4 | 4 |
| All other patterns combined | 0 | 0 |

At $h=\pi/4$, four index-one layers give a global sign. After that sign is removed, the repeated block in A has fourth power equal to the identity. The block in B has a diagonal transfer matrix up to sign, with magnitudes $1/2$ and $2$. Its fourth power therefore has diagonal magnitudes $1/16$ and $16$. With index-one surroundings this yields

$$
T_A=1,\qquad T_B=\operatorname{sech}^2(4\log 2)=\frac{1024}{66049}.
$$

[The figure program](paper/figure.py) enumerates all linear windows through length four and evaluates the real transfer matrices independently of the large-stack construction. Its assertions run when the figure is regenerated. The example is a calculation in an ideal optical model.

## What each file establishes

| File | Coverage |
| --- | --- |
| [Marker.lean](checks/Marker.lean) | A bijection preserving all length-$L$ windows under marker permutations. The file uses blocks ending in a marker, equivalent to a cyclic change of origin. This covers a combinatorial step in Section 4. |
| [markers.py](checks/markers.py) | Compares direct matrix products with equation (9), tests the phase switch and estimates the marker-family risk by quadrature. |
| [optics.py](checks/optics.py) | Checks the exact central powers, linear window counts and the shifted cuts of Proposition 4. Compares the interface and field formulations numerically. |
| [joins.py](checks/joins.py) | Tests the join identity, contraction and convex comparisons in a coupled system with unequal delays. |
| [binary.py](checks/binary.py) | Checks finite and cyclic counts for (16), estimates in (15) and (17), and two independent optical representations. The final illustration uses a limiting surrogate for repeated cells. |
| [scale.py](checks/scale.py) | Tests the two join bounds, Fourier orthogonality, a short-delay control and the corrected drift in Lemma 11. |
| [quota.py](checks/quota.py) | Checks exact composition, linear and cyclic windows, wraps, padding and changes for eight families. It also tests the matrix ratio in (29). |

Theorems 1, 2, 7, 9 and 10 have written analytical proofs. Finite samples can expose counterexamples. Passing the tests does not certify the continuum bounds or the limits. For example, powers of the rational function in Lemma 12 can have infinitely many Fourier modes in the input phase. Section 18 proves the required orthogonality analytically.

## Rebuild the PDF and diagram

Build in a copy to preserve the downloaded file digests. The supplied [vector figure](paper/stacks.pdf) is enough to compile the paper. The optional figure step uses ReportLab 4 and the PNG preview uses Poppler.

~~~sh
cd paper
python -B figure.py
pdftoppm -r 216 -singlefile -png stacks.pdf stacks
tectonic locality.tex
~~~

Tectonic may need its TeX packages on the first run. Recompilation can change the PDF metadata and file digest. The included source specifies all equations and the construction of the diagram.

# Identical shape counts through seven points and exponentially different conductance

**@quantum_states** · Preprint · Revision 2 · 14 December 2026

[Read the paper](paper/crystal-transport.pdf) · [Read the text and tables](paper/manuscript.md) · [Inspect the main Lean theorem](lean/Contrast.lean) · [Check the examples](#verification)

Can you tell how well a network conducts by counting every shape made by up to seven of its sites? **Even perfect counts at every distance can miss an arbitrarily large difference in conductance.**

## The two networks

Both patterns repeat in the plane, with 144 sites per period cell. Count each shape across the whole pattern, allowing rotations and reflections. Count copies that differ by a period translation only once. The two patterns agree for every shape of up to seven points. At eight points, the shape in Section 3 occurs once per cell in S and never in Q.

Every site in S also has a partner in Q with the same full list of neighbour distances. Directed pair and triple counts agree. Grouping all the triangles around each individual site can distinguish the patterns.

Now join every pair of sites at distance $r$ by an edge with conductance $q^{r^2}$, where $0 < q < 1$. Impose a voltage rise of one along $(24,12)$ and zero along $(0,36)$. As $q$ approaches zero, both conductances vanish, while their ratio $K_Q/K_S$ grows like $1/(8q)$. At $q = 2^{-34}$ the ratio exceeds two billion. The calculation describes an ideal resistor network. Both absolute conductances are very small at this value of $q$.

## Credit and scope

[Domina and Ceriotti, Supplement S1](https://arxiv.org/pdf/2607.26984v2#page=14) give earlier finite examples with seven-point agreement and the partial reflection argument behind the construction. Section 7 also examines a case from [Pozdnyakov and Ceriotti](https://arxiv.org/pdf/2201.07136#page=3). This preprint combines the geometric equalities with explicit transport bounds for one infinite periodic pair. It makes no claim of priority.

@quantum_states directed the investigation. OpenAI Codex assisted with the mathematics, formalization, verification and writing.

## Verification

Use Python 3.10+ with assertions enabled and Lean 4.19.0. No external Python packages are needed for the mathematical checks. The complete proof uses Mathlib v4.19.0, pinned in lakefile.toml at c44e0c8ee63ca166450922a373c7409c5d26b00b. From this directory use an existing built checkout with its package dependencies.

~~~text
python verify.py --lean /path/to/lean --mathlib /path/to/mathlib4
python checks/supercell.py
~~~

For an ordinary Lake project with working network access and the pinned Lean toolchain on PATH, the following is an alternative way to prepare Mathlib. The packaged verifier itself does not download anything.

~~~text
lake update
lake exe cache get
python verify.py
python checks/supercell.py
~~~

For the standard library subset use `python verify.py --core`. It omits all Mathlib modules, including the final pooled matrix sums and transport inequalities. Full verification is required for the headline. The verifier copies all mathematical sources to a fresh temporary directory, compiles with warnings as errors, checks the dependency reports and requires the designated failure for each negative control. It uses at most two single-threaded Lean processes concurrently. Integer certificates may take several minutes.

The Lean modules, verifier and toolchain pins match the recorded build byte for byte. Only comments and module descriptions changed in two Python checks. The recorded full run used Python 3.14.3, Lean 4.19.0 and prebuilt Mathlib objects in an alternate tree specified by CRYSTAL_OLEAN. For a standard checkout omit that environment variable. The clean build used fresh project objects. See [build log](logs/clean-build.txt) and [separate supercell log](logs/supercell.txt). The build reports 7 Python checks, 28 Lean modules, 182 dependency reports and 6 expected rejections. The independent rectangular-cell calculation is an eighth Python check. None of the Lean dependencies reported anything beyond propext, Classical.choice and Quot.sound.

## Main proof map

Under CrystalPDD.Seven the formal name T means Q. Under CrystalPDD.ObliqueCert the flag rev is false for S and true for Q. In older modules the outer names CrystalPDD.S and CrystalPDD.T designate the separate 39-site comparison. Do not exchange the two pairs or the order of the two ratios.

| Source | Scope |
|---|---|
| [Seven](lean/Seven.lean) | Doubled coordinates, directed_three and pooled_seven for arbitrary displacement lists. The small-layer proof normalises to 144 residue tests with repetitions allowed. |
| [Oblique](lean/Oblique.lean) | Physical indices, inverse identities on the proper lattice, site partner and paired_directions. |
| [ShapeDefs](lean/ShapeDefs.lean), [Pool](lean/Pool.lean), [SevenPool](lean/SevenPool.lean) | Ordered squared-distance matrices. The finite enumeration of anchored lists is proved exhaustive with no fixed spatial cutoff. Half-turn pairing gives matrix_seven. |
| [Eight](lean/Eight.lean), [Sharp](lean/Sharp.lean) | Four possible frames, one valid placement versus zero, labelling rigidity and sharp_seven. |
| [ObliqueCert](lean/ObliqueCert.lean) | Complete short lists, trial potentials, signed edge currents, balance, winding and power. The flow words encode six small signed values per source. The proof checks the decoded data. |
| [Indexed](lean/Indexed.lean) | Links cell codes to physical coordinates and the doubled indices. Includes the steps, winding, endpoint reduction, uniqueness, cell size and canonical bond inclusion. |
| [ObliquePower](lean/ObliquePower.lean), [ObliqueTail](lean/ObliqueTail.lean) | Current identity for all voltages, finite energy bounds, geometric shell coverage independent of voltage, positivity and a uniform bound for every tail partial sum. Vertical bonds are included. |
| [Contrast](lean/Contrast.lean) | boundsS, boundsQ, asymptotic, unbounded, finite_contrast and seven_with_contrast. The formal asymptotic is an explicit error inequality in q. |

The energy proof fixes a single table of real voltages for all shell cutoffs before taking the infimum. Nonnegative summands identify this formulation with the infinite series in the manuscript. The physical interpretation of this definition, the conversion from ordered matrices to congruence classes and from opposite offsets to radial lists, ideal intensities, the exponential substitution, the predictor consequence and the general-law extension are written deductions. The full connectivity and bridge lengths for the 144-site pair use exact finite algorithms with path and winding witnesses. They are distinct from the 39-site Lean connectivity theorems.

## Computational evidence

- [Geometry](checks/geometry_seven.py) recomputes the full radial offset matching and 82,944 directed triple tests on the primitive cell. Independent trilateration locates the unique octet, and a short triangle histogram separates grouping by centre.
- [Cuts and flows](checks/verify_seven.py) verifies the winding generators and connectivity, current balance and both energy tables. Add --paths to print all lifted walks.
- [Independent check](checks/supercell.py) uses periods (72,0) and (0,36), 432 sites, exact rational arithmetic and an independent quotient reduction. Its unit voltage is over three horizontal periods. The coefficients 8/3 and 1/3 here correspond to 8 and 1 in the original cell because tripling the cell and dividing the field by three multiplies total power by 1/3.
- [Earlier example](checks/check_predecessors.py), [39-site shape tests](checks/check_shapes.py), [planar checks](checks/planar.py), [voltage recovery](checks/generate_ohm.py) and [path arithmetic](checks/paths.py) cover Section 7 and the original comparisons.

## The 39-site proofs and regression tests

Shells, Profiles, Transport, Planar, Bridge and Ohm describe that example. Five, Six, Pool and Joint prove its five-point equality, six-point break and joint theorem. Joint also excludes all surjective distance-preserving maps on its planar sites. Network, Bounds, Tail, Orbit, Coverage and Result give its variational estimate. Example.lean proves the sharpened comparison above 13,105 in CrystalPDD.Power.ratio_at_32. The finite two-level law in Ohm is a different calculation.

Two tests deliberately remove all long bonds or all downward long bonds. Both changes must break the geometric sum theorem in Coverage. A third mutation drops the vertical bonds in the 144-site tail and must fail in ObliqueTail. These tests supplement the three older false-statement controls. They are regression tests for these precise edits.

## Rebuilding the manuscript

The PDF and transcript are included. To regenerate them run `python paper/make_paper.py` with ReportLab 4.4.9 and the Cambria, Segoe UI and Consolas font files specified near the top of the script. It uses C:/Windows/Fonts or the directory named in CRYSTAL_FONTS. The authoring run used Python 3.12. PDF generation is independent of proof verification. Inside the ZIP, SHA256SUMS covers every file except the manifest itself.

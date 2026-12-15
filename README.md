# Ten questions in mathematics

## Seven answered · Three open · [8-deck](binary-word-reconstruction/Phase%202%20-%208-decks/), [9-deck](binary-word-reconstruction/Phase%203%20-%209-decks/) and [Erdős #982](erdos-982/)

| Question | How long? | Status and result |
| --- | --- | --- |
| [**7-deck**](binary-word-reconstruction/Phase%201%20-%207-decks/) · What is the shortest length at which two binary strings can agree on every seven-bit subsequence count? | 23 years since the [2003 table](https://users.cms.caltech.edu/~schulman/Papers/reconstruction_subsequences.pdf#page=9) | **Solved.** The answer is **48 bits**. Lean verifies all six pairs and rules out shorter ones. |
| [**8-deck**](binary-word-reconstruction/Phase%202%20-%208-decks/) · Are there any collisions below 67 bits or any other pairs at 67? | 23 years since the [2003 table](https://users.cms.caltech.edu/~schulman/Papers/reconstruction_subsequences.pdf#page=9) | **Open.** Lean verifies two pairs at 67 bits, giving **S(8) ≤ 67**. |
| [**9-deck**](binary-word-reconstruction/Phase%203%20-%209-decks/) · How short can two distinct binary strings be if they agree on all 512 nine-bit subsequence counts? | 23 years since the [2003 table](https://users.cms.caltech.edu/~schulman/Papers/reconstruction_subsequences.pdf#page=9) | **Open.** Lean verifies two pairs at 109 bits, giving **S(9) ≤ 109**. |
| [**Run lengths**](run-length-stabilization-A392406/) · How long can a run-length sequence keep changing? | 11 months from [January 2026](https://oeis.org/A392406) | **Solved earlier.** [sunmy0619](https://github.com/sunmy0619/open-math-agents/blob/eaafab6cba7053e83111baafb62544cb495dd5df/research/A392406/README.md) gave the exact maximum. Lean verifies it here for every seed length. |
| [**Conductance**](periodic-geometry-and-conductance/) · Can you predict conductance by counting every shape of up to seven points? | Posed here in Dec 2026 | **Solved by counterexample.** Two periodic networks have identical counts, yet their conductance ratio can grow without bound. |
| [**Point clouds**](geometric-wl/) · Can two rounds of distance comparisons identify a point cloud? | About 3 years 9 months since [March 2023](https://arxiv.org/pdf/2303.12853v1#page=2) | **Solved.** Geometric (d−1)-WL needs at most two rounds for d ≥ 2. The exact minimum is proved here only in the plane. |
| [**Node-Kayles**](node-kayles-songsuwan-c1/) · On a level-regular tree, must adding two branches eventually preserve the game value? | 27 days from [17 November 2026](https://arxiv.org/pdf/2512.24221v2#page=14) | **Songsuwan’s Conjecture 1 disproved.** Two families repeat every four branches. One cycles through **4, 7, 4, 3**. |
| [**A.G.I.**](ambiguity-guided-identification/) · Can we identify a pattern with fewer parity tests by using the first answers to choose the rest? | Preprint, Dec 2026 | **Written proof.** In this model a second round saves one test in the worst case, from six to five at 32 sites. Four Lean files prove supporting lemmas. |
| [**Wave prediction**](wave-locality/) · How accurately can counts of short layer patterns predict light transmission? | Posed here in Dec 2026 | **Sharp limit in the model.** For two fixed materials in a long stack, doubling the pattern length asymptotically halves the best worst-case RMS error in log transmission per layer. |
| [**Erdős #982**](erdos-982/) · Must some vertex of a strictly convex $n$-gon see at least $\lfloor n/2\rfloor$ distinct distances? | 80 years since [1946](https://jocg.org/index.php/jocg/article/view/2937) | **Work in progress.** The proposed bound is eleven distances for every strictly convex polygon with at least 24 vertices. The target at 24 is twelve. |

Times run from the linked source to the answer, or to **14 December 2026** for open work. Kalashnik posed the [general word reconstruction problem](https://oeis.org/A335892) in 1973. Dudík and Schulman’s [2003 table](https://users.cms.caltech.edu/~schulman/Papers/reconstruction_subsequences.pdf#page=9) lists S(7) ≤ 50. See [related work](binary-word-reconstruction/#related-work) for the source of that bound and later results.

**Solved** applies to the question in that row. These research notes and preprints make no claim of priority or peer review.

---

## [Can you reconstruct a binary word from subsequence counts?](binary-word-reconstruction/)

Pick a fixed number of bits from a binary word, keeping their order and allowing gaps. Count how often each possible pattern occurs. When can two different words give exactly the same counts?

| Phase | What we found | Proof status |
| --- | --- | --- |
| [Phase 1 · 7-decks](binary-word-reconstruction/Phase%201%20-%207-decks/) | Six pairs at 48 bits | Lean proves these are all the shortest pairs. |
| [Phase 2 · 8-decks](binary-word-reconstruction/Phase%202%20-%208-decks/) | Two known pairs at 67 bits | Lean verifies both pairs. Minimality and completeness remain open. |
| [Phase 3 · 9-decks](binary-word-reconstruction/Phase%203%20-%209-decks/) | Two pairs at 109 bits | Lean verifies both pairs. A search at lengths 9–85 found no collision among 84,016 difference rows. Coverage remains unproved. |

[Read the 7-deck paper](binary-word-reconstruction/Phase%201%20-%207-decks/paper/seven-deck.pdf) · [Check the examples](binary-word-reconstruction/Phase%201%20-%207-decks/VERIFICATION.md) · [Explore the open 8-deck problem](binary-word-reconstruction/Phase%202%20-%208-decks/) · [Check the 9-deck search](binary-word-reconstruction/Phase%203%20-%209-decks/VERIFICATION.md)

## [How long can a run-length sequence keep changing?](run-length-stabilization-A392406/)

Start with a nonempty list of integers. Replace each group of equal neighbours by its length and repeat until one number remains. Count how many steps that takes. Append this count to the **original** list and start again.

The appended values eventually settle. **For a seed of one million integers, the final constant run can start as late as extension 2,999,982.** The [Lean proof](run-length-stabilization-A392406/lean/Exact.lean) gives the exact worst case at every positive length. It proves both that the bound holds and that some seed reaches it.

This formalization of [OEIS A392406](https://oeis.org/A392406) credits [earlier work](run-length-stabilization-A392406/RELATED_WORK.md) on stopping and the exact formula.

[Read the paper](run-length-stabilization-A392406/paper/A392406.pdf) · [Explore the proof](run-length-stabilization-A392406/proof.md) · [Download revision 4](run-length-stabilization-A392406/downloads/A392406-r4.zip) · [ZIP checksum](run-length-stabilization-A392406/downloads/A392406-r4.zip.sha256)

## [Do seven-point shape counts determine conductance?](periodic-geometry-and-conductance/)

Two periodic networks have exactly the same counts of every shape of up to seven points, at all distances. Yet under the same distance law their conductance ratio can grow without bound. An eight-point shape tells the networks apart.

The [preprint](periodic-geometry-and-conductance/paper/crystal-transport.pdf) describes the mathematical model and credits earlier seven-point examples. The [Lean proofs](periodic-geometry-and-conductance/lean/Contrast.lean) and [Python checks](periodic-geometry-and-conductance/#verification) cover the geometry and transport bounds.

[Download the paper, proofs and checks](periodic-geometry-and-conductance/downloads/crystal-transport-r2.zip) · [ZIP checksum](periodic-geometry-and-conductance/downloads/crystal-transport-r2.zip.sha256)

## [How many rounds of distance comparisons determine a point cloud?](geometric-wl/)

Two different ten-point patterns in the plane can give exactly the same collection of distance lists. Attach each destination’s list to its distance and the ambiguity disappears. **Two rounds suffice for every finite planar point set**, up to translation, rotation and reflection.

The [preprint](geometric-wl/paper/two-rounds.pdf) proves a two-round bound in every dimension $d \ge 2$ using geometric $(d-1)$-WL. [Lean verifies both planar bounds](geometric-wl/#what-the-evidence-establishes). The higher-dimensional result has a [written proof](geometric-wl/HIGHER_CHECK.md).

[Download the paper, proofs and checks](geometric-wl/downloads/two-rounds.zip) · [ZIP checksum](geometric-wl/downloads/two-rounds.zip.sha256)

## [Does adding two branches eventually leave the game unchanged?](node-kayles-songsuwan-c1/)

In Node-Kayles, a move deletes a vertex and its neighbours. Songsuwan’s first conjecture predicts that, on a level-regular tree, increasing one branching number by two eventually leaves the game’s Grundy value unchanged.

**Two families of trees have least eventual period four.** In one, the values repeat **4, 7, 4, 3** from branch count 11. Adding two branches changes 7 to 3 infinitely often.

[Read the preprint](node-kayles-songsuwan-c1/source/paper/Songsuwan-Conjecture-1.pdf) · [Check the recurrence in Lean](node-kayles-songsuwan-c1/source/lean/Result.lean) · [Download version 1.3](node-kayles-songsuwan-c1/downloads/Songsuwan-C1-v1.3.zip) · [ZIP checksum](node-kayles-songsuwan-c1/downloads/Songsuwan-C1-v1.3.zip.sha256)

## [How many extra measurements identify a pattern?](ambiguity-guided-identification/)

Even after testing every set of up to five sites, 28 different patterns on 32 sites can give the same parity counts. **Choosing the extra tests all at once takes six. Using the first three answers to choose the next two brings the total down to five.**

The preprint calls this approach **Ambiguity-Guided Identification (A.G.I.)**. It uses the classical test cover problem and the binary minimum-weight theorem. The [cost theorems](ambiguity-guided-identification/source/paper/reconstruction.tex) have written proofs. The [Lean files](ambiguity-guided-identification/source/formal/) cover supporting lemmas.

[Read the preprint](ambiguity-guided-identification/source/output/pdf/reconstruction.pdf) · [Explore A.G.I.](ambiguity-guided-identification/) · [Download version 1](ambiguity-guided-identification/downloads/Reconstruction-preprint-v1.zip) · [ZIP checksum](ambiguity-guided-identification/downloads/Reconstruction-preprint-v1.zip.sha256)

## [How much can local patterns tell us about a wave?](wave-locality/)

Two stacks of 32 layers have identical counts of every consecutive pattern up to four layers long. At the same wavelength, **one transmits 100% of the incident power and the other about 1.55%** in the lossless model.

What changes if you can count longer patterns? For two fixed materials, the paper gives a prediction rule and proves the best possible worst-case error over phase. It also shows what happens as the materials become harder to distinguish, even when each must occupy exactly half the stack.

[Read the preprint](wave-locality/paper/locality.pdf) · [See the two stacks](wave-locality/#two-stacks-with-the-same-counts) · [Check the results](wave-locality/VERIFICATION.md) · [Download version 3.1](wave-locality/downloads/wave-locality-v3.1.zip) · [ZIP checksum](wave-locality/downloads/wave-locality-v3.1.zip.sha256)

## [How many different distances can one vertex see?](erdos-982/)

**Erdős #982 is a work in progress.** Pick one vertex and count how many different distances it sees to all the others. A regular 24-gon gives twelve at every vertex. Could a strictly convex 24-gon give ten or fewer at every vertex?

The proposed lower bound of eleven rests on seven computer-checked cases. The geometry connecting those cases to actual polygons is open for independent review. Work continues on the 22- and 23-vertex cases and the general conjecture.

[Read the argument](erdos-982/result24.md) · [Review the geometry](erdos-982/geometry24.md) · [Download the seven certificates and checker](erdos-982/downloads/erdos-982-24-v1.zip) · [ZIP checksum](erdos-982/downloads/erdos-982-24-v1.zip.sha256)

---

**@quantum_states** · Poke about. You might find something interesting.

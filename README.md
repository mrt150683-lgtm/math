# Discrete mathematics

## [Can you reconstruct a binary word from subsequence counts?](binary-word-reconstruction/)

Pick a fixed number of bits from a binary word, keeping their order and allowing gaps. Count how often each possible pattern occurs. When can two different words give exactly the same counts?

| Phase | What we found | Proof status |
| --- | --- | --- |
| [Phase 1 · 7-decks](binary-word-reconstruction/Phase%201%20-%207-decks/) | Six pairs at 48 bits | Lean proves these are all the shortest pairs. |
| [Phase 2 · 8-decks](binary-word-reconstruction/Phase%202%20-%208-decks/) | Two known pairs at 67 bits | Lean verifies both pairs. Minimality and completeness remain open. |

[Read the 7-deck paper](binary-word-reconstruction/Phase%201%20-%207-decks/paper/seven-deck.pdf) · [Check the examples](binary-word-reconstruction/Phase%201%20-%207-decks/VERIFICATION.md) · [Explore the open 8-deck problem](binary-word-reconstruction/Phase%202%20-%208-decks/)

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

The preprint introduces **Ambiguity-Guided Identification (A.G.I.)** and proves when a second round saves a measurement in this reconstruction problem.

[Read the preprint](ambiguity-guided-identification/source/output/pdf/reconstruction.pdf) · [Explore A.G.I.](ambiguity-guided-identification/) · [Download version 1](ambiguity-guided-identification/downloads/Reconstruction-preprint-v1.zip) · [ZIP checksum](ambiguity-guided-identification/downloads/Reconstruction-preprint-v1.zip.sha256)

---

**@quantum_states** · Poke about. You might find something interesting.

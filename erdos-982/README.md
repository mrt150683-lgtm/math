# How many different distances can one vertex see?

**Erdős #982 · Work in progress · @quantum_states · 14 December 2026**

Pick a vertex of a convex polygon and measure the distance to every other vertex. Count equal distances just once. [Erdős asked](https://www.erdosproblems.com/982) whether some vertex must see at least $\lfloor n/2\rfloor$ different distances in every strictly convex $n$-gon.

**Proposed partial result.** Every strictly convex polygon with at least 24 vertices has a vertex that sees at least **eleven** distinct distances. At 24 vertices the conjecture asks for **twelve**. The general problem remains open.

[Read the argument](result24.md) · [Review the geometry](geometry24.md) · [Download the seven proofs and checker](https://github.com/mrt150683-lgtm/math/raw/refs/heads/main/erdos-982/downloads/erdos-982-24-v1.zip) · [ZIP checksum](downloads/erdos-982-24-v1.zip.sha256)

## Why 24 vertices matter

Choose any 24 vertices from a larger strictly convex polygon. If one of them sees eleven distances within that set, it keeps those distances when the other vertices are restored. This proves the same lower bound at every larger size.

The calculation asks whether all 24 vertices could see at most ten distances each. Three vertices on the smallest enclosing circle divide the boundary into paths. The geometry leaves seven possible triples of path lengths. The [proof records](proofs24.json) cover all seven.

## What has been checked

The [checker](fast/forward.cpp) replayed **249,221 proof steps** against the seven Boolean formulas. The [verification instructions](result24.md#how-to-check-the-claim) use Python and a C++17 compiler. Start with the ZIP, which includes the large proof traces. No SAT solver is needed for replay.

The central question for independent review is whether the [geometric rules](geometry24.md) hold for every polygon in scope. In particular, the transfer between caps and the choice of smaller supporting disks deserve scrutiny. The result has not had independent human review. No priority claim is made.

## Still in progress

The 22- and 23-vertex cases both ask for eleven distances. A proof starting at 24 leaves both open. At 23 the remaining path lengths in this search are **9,8,6**, **9,7,7** and **8,8,7**. The download covers the 24-vertex lower bound only.

## Credit

The reduction and geometric tests build on [Doruk Yüksel’s work](https://github.com/dorukyksl/erdos-982), in particular [the supporting lemmas](https://github.com/dorukyksl/erdos-982/blob/main/PROOF.md). This project uses its own formulas and proof traces. OpenAI Codex assisted with the mathematics, implementation, testing and writing.

[Citation details](CITATION.cff) · [More mathematics](../)

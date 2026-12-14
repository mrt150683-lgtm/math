# Eleven distances from one vertex of a strictly convex 24-gon

**Work in progress · Computer-assisted partial result for review**

@quantum_states · 14 December 2026 · Version 1 · AI-assisted

**Claim.** In every strictly convex polygon with at least 24 vertices there is a vertex whose distances to the other vertices take at least eleven distinct positive values.

For [Erdős problem 982](https://www.erdosproblems.com/982), write $f(n)$ for the smallest possible maximum number of such distances at a vertex, over strictly convex $n$-gons. The claim is $f(24)\ge11$. A regular 24-gon has twelve distinct distances at every vertex. Thus the unresolved distinction at 24 is between eleven and twelve. This work makes no assertion of priority.

## Reduction

It suffices to consider 24 vertices. Any 24 vertices in a larger strictly convex polygon remain in strictly convex position, and restoring deleted vertices preserves every distance already observed from a retained vertex.

Suppose all 24 vertices see at most ten distances each. Take the smallest enclosing disk. Its centre is in the convex hull of the vertices on the circle, called contacts. Otherwise moving the centre a small distance toward that hull decreases the maximum distance. Antipodal contacts are impossible. A path between them containing at least half the edges has at least twelve edges, and distances from one endpoint increase strictly along that path by the cap argument below.

The centre must therefore be interior to the convex hull of the contacts. Triangulate that hull. No diagonal can pass through the centre without producing antipodes. The centre is strictly inside some triangle of contacts, which is consequently acute. Write the contacts $A,B,C$ in cyclic order. They divide the polygon into three paths called caps.

For a cap with endpoints $U=(-s,0)$ and $V=(s,0)$, take the positive side of the chord to contain the intermediate vertices. The centre is $(0,-t)$ with $t>0$. Every point $(x,y)$ on the cap satisfies $x^2+y^2+2ty\le s^2$. It therefore lies in the disk with diameter $UV$. At a middle vertex of any ordered triple of the cap its angle to the other two vertices contains its angle to the endpoints, so it is at least a right angle. The side opposite that angle is strictly longest. In particular distances from either endpoint strictly increase moving along the cap. The same argument applies with $t=0$ in the antipodal case.

Every cap has at most ten edges. By rotation and reversal we can sort their three edge counts. All positive triples summing to 24 with that bound appear below. In the last row the counts are identical, so every permutation of the contact labels preserves the profile. Name the sides so that $AB\ge BC\ge CA$. Ties are allowed and no isometry of the polygon is assumed.

## Seven refutations

| Edge counts | Variables | Input clauses | Checked additions |
|---|---:|---:|---:|
| 10,10,4 | 24,749 | 590,606 | 547 |
| 10,9,5 | 24,709 | 581,896 | 1,904 |
| 10,8,6 | 24,685 | 576,714 | 2,018 |
| 10,7,7 | 24,677 | 574,994 | 3,146 |
| 9,9,6 | 24,675 | 574,152 | 13,944 |
| 9,8,7 | 24,658 | 570,297 | 58,194 |
| 8,8,8 with sorted sides | 24,649 | 568,164 | 169,468 |

In the hypothetical counterexample, rank each vertex’s distinct distances from zero upwards. Every rank then lies in $\{0,\ldots,9\}$. The Boolean variables record rank thresholds, strict comparisons, angular sectors, diameter disks and choices of recursively supporting disks. The [geometric rules](geometry24.md) explain how an actual polygon supplies a satisfying assignment. The construction builds on [Doruk Yüksel's reduction and additional geometric tests](https://github.com/dorukyksl/erdos-982/blob/main/PROOF.md). It assumes no earlier finite-case theorem. The only extra restriction is the choice of labels in the last row.

Each supplied trace derives a contradiction from its own ordered list of clauses. A proposed clause is checked by assuming its negation and following the specified earlier clauses through forced assignments to a conflict. The last addition is the empty clause. There are **249,221 additions** and **19,968,091 propagation hints** in total. Subject to the geometric translation, this rules out the posited polygon in every case.

## How to check the claim

[Download and extract the verification kit](https://github.com/mrt150683-lgtm/math/raw/refs/heads/main/erdos-982/downloads/erdos-982-24-v1.zip). It contains [the seven proof records](proofs24.json), the LRAT traces, [the encoder](ranks.py), [the C++ checker](fast/forward.cpp), and [a replay script](check24.py). No solver, network access or previous proof package is needed. Use Python 3.10 or later with assertions enabled and a C++17 compiler. Run in the extracted directory.

On Windows in a Visual Studio developer prompt use

~~~text
cl /O2 /EHsc /std:c++17 /D_CRT_SECURE_NO_WARNINGS /Fe:forward.exe fast\forward.cpp
python -B check24.py .\forward.exe
~~~

On Linux or macOS use

~~~sh
c++ -O3 -std=c++17 fast/forward.cpp -o forward
python3 -B check24.py ./forward
~~~

The script enumerates the profiles independently, rebuilds the seven formulas with the ten-rank budget set explicitly, checks their hashes and the trace hashes, then passes each pair to the checker. A separate implementation of the base clause rules can be run with

~~~text
python -B audit24.py
~~~

This audit ignores duplicates, order and tautologies. The two ordering units on the last input are separately visible in check24.py. The checker's output certifies propositional contradictions. The main outstanding mathematical review is to scrutinise the geometric rules, especially the transfer between caps and the recursive supporting disks. Neither checker nor translation has been formally verified or independently reviewed by a mathematician.

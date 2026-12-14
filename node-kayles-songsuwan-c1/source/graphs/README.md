# Fourteen direct Node-Kayles checks

Run in this directory with Node.js. The scripts need no packages or other files.

```sh
node --max-old-space-size=320 witness.cjs 110
node --max-old-space-size=320 test.cjs 110
node --max-old-space-size=320 witness.cjs 119
node --max-old-space-size=320 test.cjs 119
```

Each input is the full tree with successive branching numbers given by 110 or 119 ones followed by `n,1,1,1,2`. The solver uses the hub as the computational root. The root choice affects the amount of reuse and leaves the legal moves unchanged.

## Handle length 110

| n | Vertices | Grundy value | Moves to zero |
|---:|---:|---:|---:|
| 10 | 171 | 7 | 16 |
| 11 | 177 | 4 | 1 |
| 12 | 183 | 7 | 16 |
| 13 | 189 | 4 | 1 |
| 14 | 195 | 3 | 16 |
| 15 | 201 | 4 | 1 |
| 16 | 207 | 7 | 16 |

The witness prints the number of moves to each value in ascending order starting with zero. The first missing value gives the mex. The seven computations together evaluated 519,558 distinct rooted trees on Node.js 24.14.0.

## Handle length 119

| n | Vertices | Grundy value | Moves to zero |
|---:|---:|---:|---:|
| 10 | 180 | 1 | 20 |
| 11 | 186 | 17 | 19 |
| 12 | 192 | 1 | 20 |
| 13 | 198 | 17 | 21 |
| 14 | 204 | 1 | 20 |
| 15 | 210 | 10 | 23 |
| 16 | 216 | 1 | 20 |

A separate execution with this handle evaluated 563,163 distinct rooted trees.

## Why it works

Each rooted tree is uniquely represented by the sorted multiset of its rooted child trees. Equal child trees have interchangeable moves, and the program retains their multiplicities. Playing the root leaves exactly its grandchildren's subtrees. For a move in a child tree, the program deletes the chosen vertex and its neighbours in that child's adjacency list. Playing the child root also deletes the parent and detaches the siblings. Otherwise the parent survives, with its other children unchanged. At most one surviving component of the child tree can still attach to the parent, through the original child root. All detached components contribute by XOR. Every recursive call that determines a game value concerns a smaller tree.

## Checks and scope

The test script compares values and full move counts with an independent live-vertex search that never splits positions into components. It tries every computational root of 5,914 increasing trees through eight vertices and 33 smaller instances of this family through 30 vertices, giving 46,857 comparisons. It also checks each large tree's levels and plays all 1,323 first moves at handle 110 and all 1,386 at handle 119 directly on the full adjacency lists. This last check extracts the resulting components by breadth-first search and reuses the tree solver to value them.

These finite checks establish the displayed cases only. They cannot determine eventual periodicity.

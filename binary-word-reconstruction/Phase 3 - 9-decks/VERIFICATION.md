# Checking the order-9 result

A single verified pair at length 109 establishes **S(9) ≤ 109**. The main search aimed to cover every binary word pair at lengths 9 through 85. Neither solver found a collision among the 84,016 difference rows they shared. The completeness of that list and the proposed lower bound of 86 remain unproved.

## Repeat the computation

Start in `binary-word-reconstruction/Phase 3 - 9-decks`. Python 3.9 or later suffices for the first two commands. For compilation, use g++ with C++17 and OpenMP, or run from an x64 MSVC Developer Prompt. On Windows, `python` can replace `python3`.

| Command | What it checks |
| --- | --- |
| `python3 verify.py --examples` | Counts all 512 patterns in each of four 109-bit words using Python integers. |
| `python3 verify.py` | Checks the ZIP and source hashes, every seed record, each row's nine moments, reversal closure, the previous row digest through 83 and both solver transcripts. The lower end of the printed interval assumes the search missed no collision. |
| `python3 checks/reflected.py` | Generates the antisymmetric differences at 84 and 85 by a separate search. Compares the actual rows, including multiplicities. |
| `python3 reproduce.py --threads 4` | Rebuilds the C++ programs and runs both completion methods on the archived rows. |
| `python3 reproduce.py --from-scratch --threads 2` | Also regenerates every partition at radius 42. Compares each partition with the journal, then compares the sorted rows and both transcripts. |

The last command can take hours. It uses the full list of seed numbers from the ZIP after checking that each integer from 0 through 9,374 occurs once. It supplies no saved difference rows to the enumerator. It uses temporary files, so a stopped run has to start again. The original two-thread Colab run took **1 h 54 min 25 s** including compilation and checks. Times depend on the host.

The recorded search used GCC 13.3 on Linux. A local MSVC rebuild on Windows reproduced both complete solver outputs after line-ending normalisation. We tested the fresh enumeration path on a subset of seeds. A complete second enumeration by a different method is still needed. Repeating the same code can reproduce the same omission.

## Check the formal upper bound

From the **repository root**, with Lean 4.19.0 available, run

```sh
cd "binary-word-reconstruction/Phase 1 - 7-decks/lean"
lake build Nine
lake env lean "../../Phase 3 - 9-decks/BothPairs.lean"
```

This builds only the dependencies needed for the examples. [Nine.lean](../Phase%201%20-%207-decks/lean/Nine.lean) supplies `SevenDeck.upperBound9` and the second pair in the JSON. [BothPairs.lean](BothPairs.lean) adds the first pair. Lean reported no axiom dependencies for `upperBound9`, `bothPairs9`, `lengths9`, `fourDistinct9`, `reversals9`, `complements9` and `twoDifferentDecks9`. The proofs use the [definition of subsequence count](../Phase%201%20-%207-decks/lean/SevenDeck.lean) directly. They read no search results.

## How to check the search through 85

### 1. Reduce a shortest collision to a signed difference

Equal 9-decks imply equal counts for shorter patterns at the same length $n\geq9$. For a fixed pattern of length $r$, each occurrence extends to $\binom{n-r}{9-r}$ sets of nine positions. Counting those extensions from the deck gives the original count after division. Matching first or last bits can then be cancelled by subtracting occurrences using that endpoint, working upwards in pattern length. See [descent](../Phase%201%20-%207-decks/lean/Descent.lean) and the [trimmed reduction](../Phase%201%20-%207-decks/lean/Trimmed.lean).

At length nine the whole word distinguishes the pair. A shortest collision must therefore have different bits at both ends. Orient it so that the first word starts with 1. Write $v_i=x_i-y_i$ with indices starting at zero. In `primitive.txt` the symbols `+`, `-` and `.` represent $1,-1,0$. A dot leaves a common bit to be chosen.

Counting shorter patterns ending in 1 gives nine necessary [moment equations](../Phase%201%20-%207-decks/lean/Moments.lean).

$$
\sum_i v_i\binom{i}{r}=0 \qquad (0\leq r\leq 8).
$$

### 2. Check that no difference row was missed

[The enumerator](source/checkpoint.cpp) pads the difference on the right with zeroes to length 85. This includes shorter lengths without treating padding as a fixed shared bit. The centre is position 42. For $j>0$ put $e_j=v_{42-j}+v_{42+j}$ and $d_j=v_{42+j}-v_{42-j}$, with $e_0=v_{42}$. In centred power coordinates the same nine equations are

$$
\sum_{j=0}^{42} e_j (j^2)^a=0 \quad (0\leq a\leq4),\qquad
\sum_{j=1}^{42} j d_j (j^2)^a=0 \quad (0\leq a\leq3).
$$

The first bit difference is positive. This leaves three choices for the outer sum and five for each of the next five sums, giving $3\cdot5^5=9{,}375$ partitions. The search tries sums first. The values of $e_j+d_j$ and $e_j-d_j$ must both be even and lie between −2 and 2. These conditions recover exactly two ternary entries at each radius.

For each polynomial test, an assigned contribution can be cancelled only if its magnitude is at most the sum of the remaining absolute bounds. Equality must survive. The [root table](source/roots.inc) supplies test polynomials. At the inner radii the program solves for the remaining coefficients by interpolation and checks integrality and range. Reviewers should check the bounds, indexing and fixed-width arithmetic as well as the terminal equations.

The separate [reflection check](checks/reflected.cpp) generates just the rows satisfying $v_i=-v_{n-1-i}$. Under this restriction the even moments vanish automatically. It recovered all **1,340** such rows at length 84 and **891** at length 85. Other rows remain outside this cross-check. The main search makes no reflection assumption.

### 3. Check every common-bit assignment

For two marked ones at indices $i<j$, count subsequences with $a$ positions before the first and $b$ between the two. Equality of shorter decks implies

$$
\sum_{i<j}(x_i x_j-y_i y_j)\binom{i}{a}\binom{j-i-1}{b}=0
\qquad (a,b\geq0,\ a+b\leq7).
$$

When both bits are shared the product difference vanishes. When exactly one is shared the difference is linear in that bit. When neither is shared the row fixes both values. This gives necessary linear tests.

- [binary.cpp](source/binary.cpp) uses shared bits in reverse column order, the displayed weights and modulus 2,147,483,647.
- [pivot.cpp](source/pivot.cpp) encodes shared bits as signs, uses weights in the two position indices and reduces modulo 1,000,000,007. It checks surviving assignments against the integer equations.

Both programs split the free choices into two tables and retain ties when matching sums. A true integer solution must pass the modular tests. A match of partial sums alone says nothing about equality of whole decks.

| Program | Entries in the two halves, summed over rows | Matching keys including ties | Remaining candidates |
| --- | ---: | ---: | ---: |
| Signed | 977,721,381 | 143,878 | 0 |
| Binary | 705,273,454 | 140,572 | 0 |

An alternative implementation should compare **sets of rows** and then audit the completion step. Checking only the total count would allow one missing row and one extra row to cancel.

## Original files

The [unchanged Colab ZIP](downloads/deck-9-extend-20261213T205227903419Z.zip) contains `report.json`, `witnesses.json`, the seed list and journal, the sorted rows, both transcripts, match lists and logs. It is the result of the `9-extend` run. The [source files](source/) match the four SHA-256 values recorded inside. The Python tools here are review and reproduction scripts prepared for this publication.

| Artifact | SHA-256 |
| --- | --- |
| Original ZIP | `016f6cf9c0e59115bedb44d05efdbf462870d637893335c93d5d3b7f75d2aad7` |
| `primitive.txt` | `2950893054243bdbab55c8befd943349a4abbf210d9f65012e964034f269914e` |
| `pivot.txt` | `6ea9dcb784013e5d18eb809789c0b8769d17a9931b7b85d7b90bbb7bfaca64ea` |
| `binary.txt` | `ff7ef7b50f962a801747fa56b358879602aa56b70208373ab657c63ede749b4c` |

[Back to the findings](README.md)

# Proof guide for A392406

[Paper](paper/A392406.pdf) · [Exact statement](lean/Exact.lean) · [Earlier work](RELATED_WORK.md)

## What counts as an extension

Let x₀ be a nonempty integer seed and xᵢ the list after i extensions. Each extension appends the number of applications of the run-length transform L needed to obtain a singleton. A singleton already has resistance zero. The cost is the least nonnegative k for which the last entries of xⱼ and xₖ agree for every j ≥ k. Thus the cost of (1,1) is zero. The cost of (1) is six even though its first successful stopping test is at seven.

[A392406_formula](lean/Exact.lean) explicitly quantifies over **all integer lists of length n**. It gives both directions of the assertion that k works uniformly exactly when k ≥ F(n). Here F(1..5) = 6, 5, 5, 7, 9 and F(n) = max(2n+1, 3n−18) thereafter.

## Why the words give a finite bound

Once a run is complete, write U for all completed lengths. For a list of at least two entries, a new finite run has length equal to the least positive j for which R(Uj) differs from R(U). In this notation Uj appends one symbol j to the list of lengths. Only j equal to the last symbol of U can behave differently from the other candidates. Once the next length differs from its predecessor it must be 1 or 2, and all following lengths remain in that alphabet. No length can be repeated three times after it has appeared.

For a word of completed lengths w, **length** counts runs and **weight** counts the underlying entries. The word (2,1,2) has length 3 and weight 5. A fresh boundary means that the last completed length before w differs from its first symbol.

* [ExtraPairs](lean/ExtraPairs.lean) records two opportunities to use a test at length 1. A move of length 2 preserves resistance at length 1. A following move of length 2 gives an equality at the other end of the comparison as well.
* [Reject](lean/Reject.lean) and [Prefix](lean/Prefix.lean) prove soundness for every nonempty history. [Tight](lean/Tight.lean) rules out 20 words and verifies the 151 leaves. Its theorem `tight_limits` bounds a binary block at a fresh boundary by 16 completed runs and 25 original entries.
* [Refined](lean/Refined.lean) gives weights 22 and 21 after one and two repetitions. If q is the just-completed length, [chain_weight12](lean/Long12.lean) bounds the weight of every following finite chain by max(25, q+22, 2q+21). Add one entry to count through the start of the infinite run.

## Why there is no cutoff on n

For n ≥ 2, any putative change at extension j can be decomposed into r initial matches with the last seed entry, a chain w of finite completed runs, then that change. Thus j = r + weight(w) + 1. The proof bounds every such j. A singleton reaches length two by appending once, and F(1) = 1 + F(2).

| Step | Lean declarations | Purpose |
| --- | --- | --- |
| Track closure | [Closes and OpenBound](lean/Chain.lean), [cases_suffice](lean/Cases.lean) | The last seed run either closes immediately, grows once from the exceptional length, or grows to that length. An unchanging tail needs no further bound. |
| Long prefix | [long_cases12](lean/Long12.lean) | If the prefix V from the case split weighs at least 12, the chain bounds give the three inequalities directly. |
| Short prefix | [profile_floor](lean/MinWeight.lean), [covered_short](lean/Coverage.lean), [short_table](lean/Table.lean) | For h = L(V), sum(h) + floor(length(h)/2) is at most the weight of V. The 465 positive profiles including the empty one with this estimate at most 11 cover every remaining V. |
| Unbounded run lengths | [fits_sound](lean/EngineProof.lean), [checkH_sound](lean/ProfileProof.lean) | A representative 3 models length 3+d for all d ≥ 0. Each use consumes three ordinary units and one unit of the allowance for d. A successful test with budgets B and C proves weight(w) ≤ B + Cd. |
| All future times | [from_upper](lean/Bridge.lean), [universal_upper](lean/Exact.lean) | No change can occur beyond F(n). No assumption of prior stabilization enters this deduction. |
| Sharpness | [attainment](lean/Small.lean), [lower_witness](lean/Witness.lean) | Every length has a seed whose final run starts at exactly F(n). The general family begins at n = 19. |
| Final statement | [exact_maximum and A392406_formula](lean/Exact.lean) | The upper bound and the attaining seeds give the uniform equivalence. |

All certificate data is included in the Lean sources. The count of 465 follows by summing the binomial coefficients in §6 of the paper. The proof of coverage in Lean checks the allowed children directly, without assuming that count.

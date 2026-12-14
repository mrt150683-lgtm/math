# Earlier work on A392406

The same sequence gives rise to two different questions. Does every seed eventually pass the stopping test? What is the largest possible number of extensions through the beginning of the final constant run? A proof of the first does not by itself determine the second.

## Sources for the problem

Frederik G. Faye introduced [OEIS A392406](https://oeis.org/A392406) and gave the long seed families. Sean A. Irvine supplied terms 33–35. The [OEIS data file](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A392/A392406.seq) consulted on 14 December 2026 identified itself as revision 43, dated 4 February. Its 35 values agree with the formula. The record predates the work below.

## Stopping

* On 29 November 2026, [i-kacba proposed a formal statement](https://github.com/lefttosolve2/open-math-agents/pull/110823) in Lean.
* On 1 December, [jarik1999 released a paper and Lean proof](https://github.com/jarik1999/math-proofs/releases/tag/oeis-a392406-2026-12-01). Its [source](https://github.com/jarik1999/math-proofs/blob/8e67bd834ad16693368d8fdefe1db6389fc87d77/proofs/oeis-a392406/RunResistance.lean) includes termination, persistence and eventual constancy. The method uses exclusions of short words in the sequence of completed run lengths.
* Other public work includes [jh005479-sudo's Lean proof](https://github.com/jh005479-sudo/open-math-agents/commit/961cd4b4f33e899d6314dc0b6ab347a7dcad340d) of 2 December, the [argument and finite calculations by ckpxgfnksd-max](https://github.com/lefttosolve2/open-math-agents/pull/110823#issuecomment-7594501403) of 10 December and [czm111111's proposed Lean proof](https://github.com/lefttosolve2/open-math-agents/pull/273552) of 12 December.

## The exact maximum

On 13 December, sunmy0619 posted [Exact extremal values and all maximizing seeds for OEIS A392406](https://github.com/sunmy0619/open-math-agents/blob/eaafab6cba7053e83111baafb62544cb495dd5df/research/A392406/README.md). The [dated commit](https://github.com/sunmy0619/open-math-agents/commit/eaafab6cba7053e83111baafb62544cb495dd5df) contains the argument and Python certificates. It gives the same count, the same maximum at every positive length and the tie at 19. It also presents a classification of maximizing seeds and sharper auxiliary bounds on consecutive binary runs.

## What is formalized here

The [Lean development](lean/Exact.lean) proves the exact maximum for every positive length, including the general upper bound, the finite certificates and existence of a maximizing seed at each length. It uses a 20-word obstruction certificate and a reduction to short profiles. The count of 465 profiles follows from the binomial sum in §6 of the [paper](paper/A392406.pdf). Lean proves coverage for every required profile directly.

The auxiliary bounds of 16 runs and 25 original entries suffice for this proof. We make no optimality claim for those bounds. Classifying all maximizing seeds lies outside this formalization. The source comparisons above establish the scope of the earlier results. This project does not rely on their code or certify their proofs. No priority is claimed.

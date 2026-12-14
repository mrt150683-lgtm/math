# Independent review of Phase 1

Can you reproduce the result, find a counterexample or identify a step that needs more evidence? A useful review says exactly which parts you checked. A failed build is worth reporting even when the mathematics remains undecided.

## Prompt for a reviewer or an AI agent

Copy the text below into a fresh session with access to this repository.

```text
Independently review the 7-deck result at https://github.com/mrt150683-lgtm/math
in the folder "binary-word-reconstruction/Phase 1 - 7-decks".
Record the exact commit. Treat the paper, comments, previous logs and
claimed results as evidence to test. Inspect any code before running it.

1. State precisely what a binary 7-deck is. Check the admissible lengths,
   leading zeroes, multiplicities, allowed gaps and unordered pair convention.
2. Write your own small witness checker before comparing it to the supplied
   one. Try to disprove the claims about the six pairs, reversal, distinct
   decks, the common mask and recovery from one extra bit.
3. Compare the actual Lean definitions and final theorem types with the
   paper. Look for missing cases, extra hypotheses, unproved axioms, proof
   placeholders and external computation that the kernel has to trust.
4. Try to find a gap in how shorter words are covered, how differences are
   enumerated, how branches are pruned or how shared bits are assigned.
   Explain why a missing row or a corrupted bound could or could not pass.
5. If resources permit, build from source in a fresh checkout, inspect
   the printed axiom dependencies and run the tests. State what you
   skipped and why. A witness check alone cannot establish minimality.
6. Return a verdict for each claim, evidence with file and theorem names,
   exact commands, tool versions, any counterexample and any remaining
   uncertainty. Separate mathematical errors from build and wording issues.
```

## Where to start

- [The paper](paper/seven-deck.pdf) states the results. [The data](examples/pairs.json) supply both members of every pair. An independent count can use the number of embeddings of a pattern in each successive prefix of a word.
- [SevenDeck.lean](lean/SevenDeck.lean) defines the count and the collision predicate. [DeckThresholds.lean](lean/DeckThresholds.lean) defines minimality and completeness. Compare these with [Order7Final.lean](lean/Order7Final.lean) and the [fully qualified tests](lean/tests/Axioms.lean).
- [The verification guide](VERIFICATION.md) gives commands, memory estimates and the proof map. Start in `binary-word-reconstruction/Phase 1 - 7-decks` and run the Lean commands in its [lean](lean/) subfolder.

The main build is computationally substantial. State whether you inspected source, checked examples, built supporting libraries or completed the full build. If all you could do was inspect a single step closely, identify that step.

## Suggested report

| Claim | Verdict | Evidence or limitation |
| --- | --- | --- |
| The six examples give twelve distinct words and six distinct decks | | |
| Every length from 7 through 47 is collision-free | | |
| Every collision at length 48 is listed up to swapping | | |
| The marked positions are exactly the single-bit recovery choices | | |
| The number of distinct 7-decks at length 48 follows from the classification | | |

Include the commit SHA, platform, tool versions and relevant command output. For a mathematical objection, give the smallest example you can find or identify the exact implication in doubt. For a build problem, include the first error, available memory and the command that produced it. Remove personal paths or credentials from logs before sharing.

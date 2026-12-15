# How to verify the 7-deck result

Start in the repository’s `binary-word-reconstruction/Phase 1 - 7-decks` folder. The paper calls this the project root. In the standalone ZIP it is named `seven-deck`.

The [k-deck](lean/SevenDeck.lean) is the multiset of length-k subsequences, one for each increasing choice of k positions. [Lean proves](lean/Order7Final.lean) that no 7-deck collision occurs at lengths 7 through 47 and that the six pairs at 48 are the complete list. The kernel checks the finite computations with `decide +kernel` and verifies coverage without using `native_decide` or trusting an external search or certificate.

## 1. Check the examples

From this folder, run `python3 examples/check.py` with Python 3.8 or newer. On Windows, `py -3 examples/check.py` also works when the Python launcher is installed.

The [checker](examples/check.py) compares a counting recurrence with direct enumeration on all six-bit words before reading [the data](examples/pairs.json). Each 48-bit word contributes 73,629,072 subsequences to 128 bins. The checker compares the full vectors, verifies reversal, checks that all twelve words and all six decks are distinct and finds the common difference mask.

## 2. Build the full Lean proof

Start with a fresh extraction or checkout. The [toolchain file](lean/lean-toolchain) pins Lean 4.19.0. Use Lake from that toolchain. The project uses Lean's standard library and has no external package dependencies. All generated Lean sources needed to check the proof are included.

```sh
cd lean
lean --version
lake build
lake env lean tests/Axioms.lean
```

The complete default build includes `DeckThresholds`, `Order7Proof`, `Order7Run` and `Order7Final`. The first two libraries alone leave finite computations as hypotheses. The final two supply the checked computations and discharge them. Some source comments describe earlier stages of the project. Read [Order7Final.lean](lean/Order7Final.lean) for the finished statements.

**Resources.** The recorded full clean build of the proof sources took 80 minutes 38 seconds on a four-core Linux machine with 16 GB of RAM. One Lean process peaked at about 5.7 GB. Allow ample memory and expect timing to vary. If several large checks run concurrently, reduce parallelism by setting `LEAN_NUM_THREADS=2` in the environment before starting Lake.

**Expected result.** The build and the axiom test both exit successfully. The axiom lists for `lowerBound7`, `exhaustive7` and `firstCollision7` contain only `propext`, `Classical.choice` and `Quot.sound`. The [test file](lean/tests/Axioms.lean) also checks fully qualified types. Its central checks are

```lean
example : SevenDeck.LowerBound 7 48 := SevenDeck.Order7P.lowerBound7
example : SevenDeck.Exhaustive 7 48 SevenDeck.pairs := SevenDeck.Order7P.exhaustive7
example : SevenDeck.FirstCollision 7 48 := SevenDeck.Order7P.firstCollision7
```

The three declarations above are unconditional and require no higher-order result. The [pending Left to Solve proposal](../Phase%202%20-%208-decks/) concerns the separate 8-deck question at length 67.

## 3. Check the supporting arguments

Run these commands from the same `lean` directory.

```sh
lake env lean tests/Forms.lean
lake env lean tests/CorruptCut.lean
lake env lean tests/NonVacuous.lean
lake env lean extras/OneBit.lean
```

- [Forms](lean/tests/Forms.lean) checks selected coefficients of the equations for shared bits.
- [CorruptCut](lean/tests/CorruptCut.lean) shows that weakening a required bound or corrupting a stored change makes the validation fail.
- [NonVacuous](lean/tests/NonVacuous.lean) checks that a known solution reaches the final test and that refusing that solution makes the check fail.
- [OneBit](lean/extras/OneBit.lean) verifies the mask and proves `SevenDeck.OneBit.criterion`. Its premise is exactly `SevenDeck.Exhaustive 7 48 SevenDeck.pairs`, supplied by `SevenDeck.Order7P.exhaustive7`. Index 0 in Lean is the first bit in the paper.

A successful negative test means Lean proved the corrupted input was rejected. All four commands should return success.

## 4. Follow the completeness proof

| Question | Source |
| --- | --- |
| What is counted and what would constitute a shorter collision? | [SevenDeck](lean/SevenDeck.lean), [DeckThresholds](lean/DeckThresholds.lean) |
| How are the examples, reversals and distinctness verified? | [Witnesses](lean/Witnesses.lean) |
| How are matching ends cancelled and shorter lengths covered? | [Trimmed](lean/Trimmed.lean), [Order7Assembly](lean/Order7Assembly.lean) |
| Why must every actual difference occur among the 647 rows? | [Order7Moments](lean/Order7Moments.lean), [Order7Census](lean/Order7Census.lean) |
| Why do the equations for the common bits follow from the deck? | [Order7TwoSlot](lean/Order7TwoSlot.lean), [Order7Completion](lean/Order7Completion.lean) |
| Why is it safe to stop exploring a branch? | [Box](lean/Box.lean), [Order7Checks](lean/Order7Checks.lean) |
| Where are the finite checks joined to the mathematical argument? | [Order7Run](lean/Order7Run.lean), [Order7Final](lean/Order7Final.lean) |

[Order7Run](lean/Order7Run.lean) supplies both checks required by [Order7Assembly](lean/Order7Assembly.lean). The [coverage proof](lean/Order7Census.lean) uses `searchOK` to show that every possible difference is listed. `rowsOK` supplies the checks for the shared bits in every row. All generated inputs are included.

## 5. File identity and verification history

[SHA256SUMS](SHA256SUMS) records the bytes of this public distribution, excluding the manifest itself. On a system with GNU coreutils, run `sha256sum -c SHA256SUMS` in this folder. Git can produce different ZIP containers for the same source tree. The manifest checks the files inside. The [standalone ZIP](downloads/seven-deck-v1.0.zip) has its [own checksum](downloads/seven-deck-v1.0.zip.sha256) and original manifest. This GitHub edition adds review and sharing material and adapts the instructions to the folder layout. All Lean files, witness data, the example checker and the paper are unchanged.

The 371 project modules, four test files and three toolchain and Lake files in `lean/` match the archived clean-build inputs byte for byte. The reference SHA-256 below identifies the original audit archive, which includes working material omitted from this distribution. The public download has a separate checksum.

```text
0e7dfdb96d3060fbb7cfde052e2e3da9a8795db920c6f58350678308e91a29d1
```

The recorded clean build passed all four original tests. The archived kernel replay records cover 371 distinct project modules across two batches, including an exact replay of the top-level `Order7Run` module. The [one-bit corollary](lean/extras/OneBit.lean) is a separate addition.

For this edition the two libraries `DeckThresholds` and `Order7Proof` were rebuilt from source. The examples, the three supporting tests and the separate one-bit corollary were rerun. The full generated search and the axiom test on the final theorems are supported by the archived run of the identical proof sources.

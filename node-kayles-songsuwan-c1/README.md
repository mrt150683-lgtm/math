# A period-four counterexample to Songsuwan’s first Node-Kayles conjecture

**@quantum_states** · Preprint 1.3 · 14 December 2026

[Read the seven-page paper](source/paper/Songsuwan-Conjecture-1.pdf) · [Detailed proof](source/proof.md) · [Second example](source/proof119.md) · [Reproduction guide](source/README.md)

In Node-Kayles, each move removes a vertex and all its neighbours. The first player who cannot move loses. A position’s Grundy value determines how it behaves when played alongside another game.

[Songsuwan’s Conjecture 1](https://arxiv.org/pdf/2512.24221v2#page=14) predicts that, if you vary one branching number of a level-regular tree, adding two will eventually always give the same Grundy value.

**Here is where the prediction fails.** Start with a path of 110 edges. At one end attach $n$ identical forks. Each fork adds four vertices in a line, then two leaves at the tip. Root the tree at the opposite end of the path.

| Number of forks | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Grundy value | 4 | **7** | 4 | **3** | 4 | **7** | 4 | **3** |

The block **4, 7, 4, 3** repeats forever. For every integer $k \ge 3$, the value at $4k$ is 7 and the value at $4k+2$ is 3. No matter how far along the sequence you go, another pair of indices two apart disagrees.

Replacing the 110-edge path with a 119-edge path gives a second example. Its repeating block is **1, 17, 1, 10** from $n=12$. Both examples have least eventual period four.

## What the proof covers

The paper derives a recurrence from the legal graph moves. [Lean](source/lean/Components.lean) checks the branch calculations against the implemented option list. It then proves the [first formula and period classification](source/lean/Result.lean) and the [second exact sequence](source/lean/Exact119.lean) for the recurrence. The correspondence with play on every full tree remains a written proof. Three finite calculations use Lean’s `native_decide`. The [guide](source/README.md) explains compiler trust, prior work and AI assistance. This preprint has not undergone human peer review.

## Reproduce the result

[Download the paper, code, certificate and logs](https://github.com/mrt150683-lgtm/math/raw/refs/heads/main/node-kayles-songsuwan-c1/downloads/Songsuwan-C1-v1.3.zip) · [SHA-256 checksum](downloads/Songsuwan-C1-v1.3.zip.sha256)

Run these commands inside the extracted `Songsuwan-C1` folder or the repository’s [source](source/) directory. The first two use Python 3.9+ and Node.js 18+. The last requires Lean 4.19.0 with its matching C compiler on Windows or Linux.

```sh
python -B integrity.py
python -B replay.py --graphs
python -B verify.py --fast
```

The replay rebuilds the certificate and checks 4,857,600 local equations. Add `--numpy` to the replay command for an additional check derived from the branch graphs. The [complete instructions](source/README.md) include the optional tests and build logs.

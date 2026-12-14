# How much can local patterns tell us about a wave?

**@quantum_states · Preprint 3.1 · 14 December 2026**

[Read the paper (PDF)](paper/locality.pdf) · [Download the paper, source and checks (ZIP)](https://github.com/mrt150683-lgtm/math/raw/refs/heads/main/wave-locality/downloads/wave-locality-v3.1.zip) · [ZIP checksum](https://github.com/mrt150683-lgtm/math/blob/main/wave-locality/downloads/wave-locality-v3.1.zip.sha256) · [Verification guide](VERIFICATION.md)

Suppose you know what each layer of a material does to light. You also know exactly how often every short sequence of layers occurs. How accurately can you predict how much light passes through the whole stack?

## Two stacks with the same counts

Each stack below contains 28 layers of refractive index 1 and four of index 2. Slide a window four layers wide along either stack. Of its 29 positions, 13 contain only the first material. The other 16 each contain one high-index layer, four times in each possible position. The counts also agree at every shorter length.

![Two 32-layer stacks with four high-index layers at different spacings. At h equal to pi over four, the solid curve for A reaches 100 percent transmission and the dashed curve for B falls to about 1.55 percent.](paper/stacks.png)

At the centre of the plot, **A transmits all the incident power and B transmits about 1.55%**. The high-index layers are five positions apart in A and seven in B. The spacing changes how the reflected waves combine. [Reproduce the figure](paper/figure.py) or [check the two words by hand](VERIFICATION.md#the-32-layer-example).

## What longer windows buy you

The example shows how far apart two predictions can be at a single wavelength. The paper asks a second question. Given exact counts for every consecutive pattern through length $L$, what is the smallest worst-case error any prediction rule can achieve over the full range of phases?

For a stack of $N$ layers with transmitted power fraction $T$, the target is $-\log(T)/(2N)$. Call the best worst-case root mean square error over phase $R$. For two fixed refractive indices $1$ and $q>1$, Theorem 7 gives

$$
L R \longrightarrow \frac{\pi}{\sqrt{12}} \approx 0.9069
\qquad \text{as } L\to\infty \text{ and } N/L\to\infty.
$$

Doubling the window length therefore halves the leading error. Section 9 gives a rule built from the counts. Sections 10–12 construct stacks that force the same leading error for every rule. The paper also treats the long-run growth of waves in stationary and periodic media.

## What if the two materials become almost identical?

Even if each material must occupy exactly half the stack, two different regimes appear as $q$ approaches 1 and the lengths grow as above.

| Scale | What happens to the error |
| --- | --- |
| $L(q-1)^2$ tends to zero | $R$ shrinks faster than $1/L$. The target itself can also shrink. |
| $L(q-1)^2$ tends to infinity | $LR$ approaches the same constant $\pi/\sqrt{12}$. |

Theorems 9 and 10 give both directions of these criteria and account for limits on the number of material changes and for rare materials. The inverse-square scale is familiar from weak scattering. The paper studies what it implies for prediction from local counts.

The model assumes equal widths, normal incidence, no absorption, equal permeability and exact counts. Section 8 defines the phase average. These limits concern absolute error in the stated logarithmic quantity. They give no guarantee at an individual wavelength or over a chosen narrow band. The paper leaves the intermediate regime and the sharp fixed-contrast limit under prescribed composition open.

## Read and verify

| Question | Where to look |
| --- | --- |
| What is the general result for transfer matrices? | [Theorems 1 and 2, page 2](paper/locality.pdf#page=2) |
| How much of the frequency range can show a large contrast? | [Sections 6–7, page 7](paper/locality.pdf#page=7) |
| Why do two fixed materials suffice? | [Theorem 7, page 9](paper/locality.pdf#page=9) |
| What controls the error at weak contrast? | [Theorems 9 and 10, page 16](paper/locality.pdf#page=16) |
| What can I run locally? | [Verification guide](VERIFICATION.md), [Python checks](checks/), [Lean proof](checks/Marker.lean) and [recorded outputs](logs/) |

The analytic results have written proofs. Lean checks the window-counting argument in Section 4. The Python programs test examples and estimates. The very large sufficient lengths in equation (27) describe the proof and are unsuitable as experimental design targets.

This is a human-directed preprint. OpenAI Codex assisted with the mathematics, code, formal verification, literature searches and writing. Claude reviewed earlier drafts. Human peer review and priority remain open.

[LaTeX source](paper/locality.tex) · [Citation details](CITATION.cff)

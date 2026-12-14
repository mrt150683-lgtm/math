# A counterexample to Songsuwan's first conjecture for Node-Kayles

## Statement

In normal-play Node-Kayles, selecting a vertex removes its closed neighbourhood.
Write $G$ for the Sprague–Grundy value, computed by taking the least missing
nonnegative integer (mex) of the option values. Disjoint components combine
by bitwise exclusive or, written $\oplus$.

In [Songsuwan, *Grundy Values of Node-Kayles on Level-Regular Trees*,
version 2, §4](https://arxiv.org/pdf/2512.24221v2#page=14), Conjecture 1
asks whether varying any single branching parameter always gives eventual
period two. The notation $T(a_1,\ldots,a_k)$ means each vertex at depth
$i-1$ has $a_i$ children. A superscript in $1^h$ denotes repetition.

**Theorem 1.** Put $X_h(n)=T(1^h,n,1,1,1,2)$. For positive $n$,

$$
G(X_{110}(n))=
\begin{cases}
4 & n \text{ odd},\\
3 & n\equiv 2\pmod 4,\ n\ge14,\\
7 & \text{otherwise}.
\end{cases}
$$

Thus $G(X_{110}(4k))=7$ and $G(X_{110}(4k+2))=3$ for every $k\ge3$.
The least eventual period is four. The equality at shift four holds from
$n=11$ onward and fails at $n=10$. This refutes Conjecture 1. The parameter
is the branching number at depth 110, with all other branching numbers fixed.
It is coordinate 111 of a depth-115 tree. The Lean statement is for
$F(0,0,0,n;110)$ in the recurrence derived below. The identification with
the original graph and the use of disjoint sums are written arguments.

The same certificate shows that 110 is the least nonnegative $h$ giving
a counterexample **with this fixed suffix**. At $h=119$ it also certifies
a second failure of eventual period two. A lower bound suffices for that
conclusion. The [addendum](proof119.md) resolves the exact values separately.

## Positioning and earlier work

With $G$ a path on $h+1$ vertices, $u$ one endpoint and $H=T(1,1,1,2)$,
the unrooted graph is $G_u\langle H;n\rangle$ in Songsuwan's notation.
The same example thus refutes Conjecture 2 even with a path as host.
[Correia](https://doi.org/10.5281/zenodo.24844179) already refuted that
conjecture on a cyclic host. [Schubr](https://doi.org/10.5281/zenodo.25135474)
already refuted it on a tree host. Here rooting at the opposite endpoint
makes the entire tree level-regular, so the example answers Conjecture 1.
The comparison through $h=119$ concerns a fixed suffix and does not settle
Conjecture 3 about varying the length of a run of ones.

[Schubr, Theorem 8.1](https://doi.org/10.5281/zenodo.25137898)
includes $h=0$, where the answer is 0 for odd positive $n$ and 3 for
even positive $n$. See also [Table 2.1 in the spider and branch
paper](https://doi.org/10.5281/zenodo.25136840) for the fork data.
To our knowledge no earlier public refutation of Conjecture 1 has been
identified. We make no priority claim for the method or Conjecture 2.

## The recurrence

We specialise [Schubr’s recurrence for a centre with repeated branches,
§2.1 and Table 2.1](https://doi.org/10.5281/zenodo.25136840). When
$h>0$ we distinguish one path arm as the handle. It may be identical
to an ordinary arm. Duplicate option values leave the mex unchanged.
When $h=0$ there is no handle.

The handle runs $h$ edges from the original root to a hub. Below the hub
are $n$ copies of the same fork. Each fork is a path of four vertices
$x_1,x_2,x_3,x_4$ in order, with $x_1$ adjacent to the hub and two leaves
adjacent to $x_4$. Hence each repeated branch has six vertices and the
whole tree has $h+1+6n$ vertices.

Allow arbitrary counts $a,b,c$ of ordinary arms of lengths one, two and
three, together with $d$ copies of the fork. Write $F(a,b,c,d;h)$ for the
value of this tree. The target is $F(0,0,0,n;h)$, also defined at $n=0$.
Let $p(k)$ be the value of a path on $k$ vertices, with $p(k)=0$ for
$k\le0$. A move at position $i$ leaves two disjoint paths, so
$$p(k)=\operatorname{mex}\{p(i-2)\oplus p(k-i-1):1\le i\le k\}\qquad(k>0).$$

The following table gives each branch's contribution on disconnection.
The last column is the value of the part left in that branch after
selecting its first vertex.

| Branch | Intact | First vertex deleted | First vertex selected |
|---|---:|---:|---:|
| $P_1$ | 1 | 0 | 0 |
| $P_2$ | 1 | 1 | 0 |
| $P_3$ | 2 | 1 | 1 |
| Fork | 0 | 3 | 1 |

For the fork the options of its detached graph at $x_1,\ldots,x_4$ and
one of the equivalent leaves are respectively $1,2,1,1,3$, of mex zero.
With $x_1$ already deleted these options at $x_2,x_3,x_4$ and a leaf
are $2,0,1,0$, of mex three. For example selecting $x_1$ leaves a
three-leaf star, of value one. Selecting $x_2$ leaves $x_4$ with two leaves,
of value two.

Write $[x]=x\bmod2$ and set
$$B=[b]\oplus[c]\oplus3[d],\qquad D=[a]\oplus[b]\oplus2[c].$$
Here $3[d]$ and $2[c]$ use ordinary multiplication. Taking the mex of
the following options gives $F(a,b,c,d;h)$.

| Selected vertex | Condition | Option value |
|---|---|---|
| Hub | always | $B\oplus p(h-1)$ |
| First vertex of an ordinary arm of length one or two, or of a fork | $a+b+d>0$ | $D\oplus1\oplus p(h)$ |
| First vertex of an arm of length three | $c>0$ | $D\oplus3\oplus p(h)$ |
| First handle vertex from the hub | $h>0$ | $D\oplus p(h-2)$ |
| Handle position $r+2$ from the hub | $0\le r\le h-2$ | $F(a,b,c,d;r)\oplus p(h-3-r)$ |

All other moves are in branches and leave the hub in place. In each row
require a positive count of the indicated branch and first subtract one
from that count. Each entry below gives a replacement arm (possibly
empty) and the nimber of the disconnected remainder. The option is the
value $F$ with the replacement and the same handle, XOR the given nimber.

| Branch | Replacements and detached nimbers in order from position two |
|---|---|
| $P_1$ | none |
| $P_2$ | $(\varnothing,0)$ |
| $P_3$ | $(\varnothing,0),(P_1,0)$ |
| Fork | $(\varnothing,2),(P_1,0),(P_2,0),(P_3,1)$ |

Indeed a move at $x_3$ isolates both leaves, whose values cancel.
A move at a leaf isolates the other leaf. Every move is now accounted
for, including when $h=0$ or some branch types are absent.

## Why an exact low-value computation suffices

Let $\tau(z)=\min(16,z)$. Direct use of the path recurrence gives
$\max_{0\le k\le119}p(k)=9$. All detached values used in the recurrence
are below 16. For $t<16$, XOR by $t$ preserves the set of integers at
least 16, since it changes only the four low bits. Thus $\tau(z\oplus t)$
is determined by $\tau(z)$ and $t$. The low values $0,\ldots,15$ that
occur among the options determine the truncated mex completely. If
none of these is missing the truncated mex is 16. Consequently the
displayed recursion closes exactly on $\tau F$. An entry 16 means
“at least 16” throughout.

The truncation matters. In an untruncated calculation the states
$(a,b,c,d;h)=(0,12,2,7;98)$ and $(0,10,2,7;98)$ have values 17 and 19
respectively, but share a representative below. Both reduce to 16.
These two exact values can be reproduced by the auxiliary full
recurrence with `node branches.js --witness` and do not enter the proof.

## The proposed table

For $x\ge0$ put
$$q_{t,p}(x)=\begin{cases}x&x<t,\\t+((x-t)\bmod p)&x\ge t.\end{cases}$$

The use of a capped minimum and a signed gap, with thresholds raised by
one and two when checking moves, has a direct precedent in
[Correia, §3.3](https://doi.org/10.5281/zenodo.24844179). Related capped
counts, minimum and gap coordinates, signed reductions and finite mex
checks occur in [Schubr on spiders](https://doi.org/10.5281/zenodo.25136840)
and [Schubr on signed fanout](https://doi.org/10.5281/zenodo.24767371).

Change variables to $u=\min(b,d)$ and $v=b-d$. The inverse is
$b=u+\max(v,0)$ and $d=u+\max(-v,0)$. Reduce the four coordinates
independently as follows, leaving $h$ unchanged.

| Coordinate | Reduction | Representative range |
|---|---|---|
| $a$ | $q_{1,2}(a)$ | $0,\ldots,2$ |
| $c$ | $q_{7,2}(c)$ | $0,\ldots,8$ |
| $u$ | $q_{14,8}(u)$ | $0,\ldots,21$ |
| $v\ge0$ | $q_{3,2}(v)$ | $0,\ldots,4$ |
| $v<0$ | $-q_{24,12}(-v)$ | $-35,\ldots,-1$ |

Call this map $R$. Its ranges give $3\cdot9\cdot22\cdot40=23\,760$
rows. Each has $120$ entries, one for each $0\le h\le119$. The proof
below establishes the validity of these reductions by checking local
identities. No periodicity in the counts is assumed.

The script builds a candidate table $M$ in increasing lexicographic order
of $(d,c,b,a,h)$ on representatives. Every recursive call decreases that
tuple, even after reduction, since reducing $u$ or $|v|$ never increases
either $b$ or $d$. In detail a fork move decreases $d$, a three-arm move
decreases $c$, a two-arm move decreases $b$, and a handle move decreases
$h$. A sentinel checks that no unbuilt entry is read. The verification
below is independent of the order used for construction.

## Why a finite check covers every position

For an arbitrary position $s$, define $V(s)=M(R(s))$. Its local equation
is the truncated mex recursion with $V$ on both sides. Verify this equation
at **every** combination
$$
0\le a\le3,\quad 0\le c\le9,\quad 0\le u\le22,\quad -37\le v\le6,
\quad 0\le h\le119.
$$

Here is a proof of sufficiency. Define a second map $P$ by keeping the
periods of $R$ but increasing the thresholds of $a,c,u$ by one and both
thresholds of the signed coordinate by two. Its image is precisely the
displayed verification box. It preserves $h$, all branch-presence tests,
all four count parities, and the distinctions $v\le-2$, $v=-1$, $v=0$,
$v\ge1$. These facts follow since the periods are even and the positive
and negative parts remain on their original sides of zero.

For any unsigned coordinate with threshold $t$ and period $p$, when
$|e|\le k$ and $x+e\ge0$ one has
$$
q_{t,p}(q_{t+k,p}(x)+e)=q_{t,p}(x+e).
$$
Indeed either the inner reduction fixes $x$, or both shifted arguments
are at least $t$ and congruent modulo $p$. On a signed side the same
argument applies to the magnitude with the shift sign adjusted. Whenever
a value can cross zero under the shift, it is already fixed by $P$.

Every branch move changes $a,c$ by at most one. A move changing $b,d$
has one of the following effects on $(u,v)$.

| Change in $(b,d)$ | Change in $u$ | Change in $v$ |
|---|---|---:|
| $(-1,0)$ | $-1$ if $v\le0$, otherwise 0 | $-1$ |
| $(0,-1)$ | $-1$ if $v\ge0$, otherwise 0 | $1$ |
| $(1,-1)$ | $1$ if $v\le-2$, 0 if $v=-1$, $-1$ if $v\ge0$ | $2$ |

These increments are the same at $s$ and $P(s)$. The identity for $q$
therefore gives $R(P(s))=R(s)$ and equal reduced successors for each
corresponding internal move. The options that destroy the hub agree
directly by preserved parities and presence. A handle move leaves the
branch counts unchanged. Hence the full local equation at $s$ is exactly
the one checked at $P(s)$, even when several coordinates are large.

There are $4\cdot10\cdot23\cdot44\cdot120=4\,857\,600$ such checks.
For a stored value $g$, the verifier checks that every smaller nonnegative
value occurs and, if $g<16$, that $g$ is missing. These are exactly the
conditions for truncated mex. Once these identities hold, induction on
the actual number of vertices gives $V(s)=\tau F(s)$ for all states.
The induction applies to the hub component remaining after any internal
move, which has fewer vertices. Disconnected remainders were evaluated
explicitly above.

## Reading the result

For $a=b=c=0,d=n$ one has $u=0,v=-n$. Thus for $n\ge24$ the representative
uses $24+((n-24)\bmod12)$, preserving $n\bmod4$. The entries $n=0,\ldots,35$
at $h=110$ give the formula in the theorem (with auxiliary $n=0$ value 3).
All these values are below 16 and therefore exact.

For every $h\in\{0,\ldots,119\}\setminus\{110,119\}$ the twelve tail
representatives are below 16 and agree at shift two, including wraparound.
This proves the asserted minimality within the fixed suffix. At $h=119$
and $n\ge24$, the even classes have value 1, class $3\bmod4$ has value
10, and class $1\bmod4$ has value at least 16. This separates the odd
classes and disproves eventual period two there as well. The clipped
calculation alone does not identify the exact period at 119. The separate
[high-option argument](proof119.md) gives the missing value 17 and proves
that the cycle begins at 12.

**Corollary.** The same conclusions hold if the final branching number
two is replaced by any positive even integer. This follows from
[Songsuwan's Lemma 2.1 (Leaf-Pair Lemma) and Corollary 2.1](https://arxiv.org/pdf/2512.24221v2#page=8).
For completeness, adding two leaves at a vertex already supporting a
leaf preserves the value. Compare options by induction on the size of
the smaller graph. Playing the support deletes all its leaves. Playing
one of its leaves can be matched with an old leaf, and playing another
neighbour can be matched with that same neighbour. In both cases the
larger graph leaves two extra isolated vertices whose values cancel.
All other choices leave the support with its old leaf and the two new
leaves, so induction applies. The two sets of option values coincide.
Apply this argument separately to the end of every branch.

## Reproduction

Run `node certificate.js` from this directory with Node.js 18 or later.
No dependencies, external data, or precomputed tables are required.
The optional argument `--write-table` writes `table.bin` beside the script.
This is a headerless array of 2,851,200 unsigned bytes. For representative
coordinates the zero-based byte offset is
$$
120\bigl(3(9(40u+v+35)+c)+a\bigr)+h.
$$
The SHA-256 digest is
`80b165e28e44111db2c6f8f2a4f9917bd4bc7d3e0a56d3a24c826535163a092c`.

Only bits zero through fifteen are used for option masks. The construction
locates the least zero bit using 32-bit operations, with bit 16 available
when the mask is full. The validation uses the defining conditions of
mex directly. The largest byte offset is 2,851,199, safely within exact
integer arithmetic. The search programs rays.js and branches.js are unnecessary for the certificate.


## Formal scope

Lean checks the specialised recurrence for every nonnegative multiplicity
and every handle through 119. The exact formula at 110 and the
classification of exceptional handles are in lean/Result.lean. Checking
the representatives from 12 through 35 also strengthens the auxiliary
tail bounds above from 24 to 12. The sweep and the final row checks in Verify, Result
and Exact119 use native_decide. The formal trust boundary thus includes
the Lean compiler and runtime, and the accelerated path also relies on
the C compiler invoked by leanc.

[Paths.lean](lean/Paths.lean) proves the exact path recurrence for every
nonnegative length. The array for 0 through 119 is checked by kernel
reduction and extended by mex. [Components.lean](lean/Components.lean)
calculates the branch triples and internal replacements by deleting
closed neighbourhoods in the four explicit branch graphs. Its theorem
`Fork.Components.opts_eq_local` proves that `Fork.opts` equals the list
rebuilt by `localOpts` for every continuation, multiplicity and handle
length. This checks the parity coefficients, first-vertex changes and
internal replacements against the actual implementation. The hub and
handle rules and the use of XOR enter the definition of `localOpts`.

The written derivation above identifies play on each full graph with
this recurrence. The solver in [graphs](graphs/README.md) tests fourteen
full trees and replays 2,709 first moves. Separately, Lemma 2 in the
paper extends the checked equations to every count, and induction on
weight identifies the table with the clipped recurrence. The use of the
disjoint-sum theorem and the leaf-pair corollary remain written arguments.
See README.md for prior work and instructions for reproducing the checks.

# Exact values at handle length 119

This optional addendum uses the move list and the certified table of
$\min(16,F)$ from the main proof. The additional finite checks are in
`verify119.js`. The Lean result `Fork.clipped_119` establishes the clipped
tail. The argument here supplies the exact values above the cutoff.
[High.lean](lean/High.lean) proves the two mex steps and [Exact119.lean](lean/Exact119.lean)
proves the formula and its sharp onset for the recurrence.

**Proposition.** For $A_n=F(0,0,0,n;119)$, the values at $n=1,\ldots,11$ are

$$
2,\ 1,\ 9,\ 1,\ 17,\ 1,\ 17,\ 1,\ 10,\ 1,\ 17.
$$

Beginning at $n=12$ the repeating block is $1,17,1,10$. The least
eventual period is four, and the earliest onset is twelve.

## Recovering the exact value

Call a value *high* if it is at least 16. A table entry of 16 guarantees
that every option value from 0 through 15 occurs. It leaves open which
high values occur among the options.

Consider a state $(a,0,0,d;119)$ with $a=0$ or $1$ and $d>0$.
Every move removing the hub has value below 16 by the detached values
and path bound in the main proof. Any one-vertex arm has only such a move.
The remaining moves give the following recursive states.

| Move | Hub component | Detached value |
|---|---|---:|
| Fork $x_2$ | $(a,0,0,d-1;119)$ | 2 |
| Fork $x_3$ | $(a+1,0,0,d-1;119)$ | 0 |
| Fork $x_4$ | $(a,1,0,d-1;119)$ | 0 |
| Fork leaf | $(a,0,1,d-1;119)$ | 1 |
| Handle vertex $r+2$, $0\le r\le117$ | $(a,0,0,d;r)$ | $p(116-r)$ |

Here $p(k)=0$ for $k\le0$. Every detached value is below 16, so an
option is high exactly when its hub component has table entry 16.

For $1\le n\le38$, the entry for $A_n$ is 16 exactly at

$$
n=5,7,11,13,17,21,25,29,33,37.
$$

At each of these ten indices, the only high option type is $x_3$.
Its value is $B_n=F(1,0,0,n-1;119)$ since the detached value is zero.
Applying the same table of moves to $B_n$ gives **no high options**.
Thus $B_n$ has all values 0 through 15 among its options and lacks 16,
so $B_n=16$. In turn $A_n$ has options 0 through 16 and lacks 17,
so $A_n=17$. At the other indices the entry for $A_n$ is already exact.

## Why 38 indices suffice

For $n\ge27$, every state queried above has $a\le2$, $b,c\le1$,
$d\ge b$ and $d-b=n-j$ for $0\le j\le3$. The largest subtraction
occurs in the $x_4$ successor of $B_n$, where $d=n-2$ and $b=1$.
Thus $\min(b,d)=b$ and the only varying reduced coordinate is the
negative excess, of magnitude

$$
24+((n-j-24)\bmod12).
$$

Increasing $n$ by 12 preserves every table lookup and every move type
in this calculation. The block $27,\ldots,38$ covers all twelve
residues, and the proposed four-term cycle also repeats after twelve.
The finite checks therefore prove the formula for every positive $n$.

On the tail, 17 occurs precisely at $n\equiv1\pmod4$, forcing every
eventual period to be a multiple of four. For every positive multiple
$k$ of four, $A_{11}=17$ while $A_{11+k}=10$. No such period starts
before $n=12$.

## Reproduction

After verifying the main certificate, run the following command with
Node.js 18 or later, supplying the path to its binary table.

```sh
node verify119.js table.bin
```

The argument may be omitted if `table.bin` is beside the script.
The script checks the file size and SHA-256 digest against the main
certificate, then checks the entries and the high options above.
It relies on the main proof for the validity of the clipped table.

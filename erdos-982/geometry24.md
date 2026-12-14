# Geometric obligations for the seven 24-vertex inputs

Read [the statement and case enumeration](result24.md) first. The following is the interpretation of the relevant parts of [ranks.py](ranks.py). This argument uses the supporting geometry developed in [Yüksel's proof](https://github.com/dorukyksl/erdos-982/blob/main/PROOF.md). The profile contains the counts of edges on paths AB, BC, CA in that order. Label vertices from 0 through 23 counterclockwise. Then A is 0, B is the first count, and C is the sum of the first two counts. The encoding uses ten available ranks, entered explicitly as k=10. Each discussion of contact caps allows either traversal direction.

## Base formula and switches

At each pin $p$ rank its positive distances from zero upwards, equal lengths sharing a rank. Ranks in different rows have no common scale. Write $r(p,x,h)$ for whether the rank of $px$ is at least $h$, with threshold 0 always true and 10 always false. The higher thresholds imply all lower ones. For $v=L(p,x,y)$, meaning $px<py$, impose $v\land r(p,x,h)\Rightarrow r(p,y,h+1)$ and $\neg v\land r(p,y,h)\Rightarrow r(p,x,h)$. These clauses force exactly the stated comparison. Here $pa$ denotes a distance. In any triangle $pa<pb$ implies $pa<ab$ or $ab<pb$. In a convex quadrilateral with vertices $i,j,h,l$ in cyclic order, the diagonals satisfy $ih+jl>il+jh$ and $ih+jl>ij+hl$ by cutting them at their crossing. Thus for each sum at least one of its two incident comparisons is strict in the corresponding direction. Ordered cap triples impose the endpoint comparisons proved in [the reduction](result24.md#reduction).

### s. Ray sectors

All outgoing rays at a vertex lie in a fan of width less than $\pi$, ordered by the other vertices in forward cyclic order. Starting at the first ray, take the floor of each angular displacement divided by $\pi/3$. These labels are nondecreasing in $\{0,1,2\}$, encoded with thresholds 1 and 2. If $ab$ is a longest side of triangle $pab$, the apex angle at $p$ is at least $\pi/3$, hence the rays have different sector indices. At an interior pin of an ordered cap triple, its endpoint rays also have distinct sectors by the right-angle bound.

### a, x and b. Comparisons at the contacts

Take contacts $A,B,C$ in either direction and use the same letters for their angles. Let $X$ be inside the $AB$ cap and $Z$ be on the $BC$ cap after $B$ up to and including $C$. Put $L=AB$, $t=BX$, $r=BZ$, $\phi=\angle ABX$, $\theta=\angle ABZ$. Then $\theta\ge B$, $\phi<C$ by the circle, and $t\le L\cos\phi$. When $r\le t$ and $\theta>\phi$,

$$
AZ^2-AX^2=(t-r)(2L\cos\phi-t-r)+2Lr(\cos\phi-\cos\theta)>0.
$$


The following implications are used.

* Under $AC\ge AB$ we have $B\ge C$, so $r\le t$ suffices.
* If $t\ge BC$ then $r\le t$ automatically. The available chord length along $BX$ is $2R\sin(C-\phi)$ for circumradius $R$, whereas $BC=2R\sin A$. Thus $\phi\le C-A<B$.
* If $AC\ge BC$ and $BX\ge AX$, then $B\ge A$ and $B>\pi/4$ while $\phi\le\pi/4$ since $\angle AXB$ is obtuse. Again $r\le t$ suffices.

Moreover $AX^2+BX^2\le AB^2<AC^2+BC^2$, giving $AX<AC$ or $BX<BC$. When $BC\ge BA$ we have $XC>XA$. With origin at the centre, the vector of $X$ is a positive linear combination of those of $A,B$, and its dot product with $A-C$ is positive. These rules form switch a.

For x, if $AB$ is shortest then $C\le\pi/3$ and the angle at any middle cap vertex between its two bounding vertices is at least $\pi-C\ge 2\pi/3$. This uses the inscribed-angle bound throughout the circular segment and ray inclusion. The sector labels must be 0 and 2. If $AC$ is longest then $\angle XBZ>B\ge\pi/3$ so $XZ>\min(BX,BZ)$.

Switch b uses the transfer below with $U=A,V=B,W=C$. In particular $AX\le AC$ and $BZ\le BX$ force $AZ>AX$.

### Transfer used in b and t

Suppose the whole polygon lies in a disk through $U,V$, with $X$ on the intervening cap, $W$ across the chord satisfying $\angle UWV<\pi/2$, and $Z$ on the opposite path from $V$ toward $W$, excluding $V$. Then

$$
UX\le UW,\quad VZ\le VX\ \Longrightarrow\ UZ>UX.
$$


In the coordinates of the cap argument use signed heights for disk centres on the perpendicular bisector. A disk through the endpoints contains $(x,y)$ if $x^2+y^2-s^2\le 2ty$. Hence the circumcentre heights of $UVX,UVW$ satisfy $t_X\le t\le t_W<0$, and their radii satisfy $R_X\ge R_W$. The sine rule gives $\sin\angle UVX\le\sin\angle UVW$. The first angle is acute, so it is no larger than the second. For $Z\ne W$ the ray to $Z$ makes a strictly larger angle with $VU$ than does $VW$. The displayed cosine calculation applies. For $Z=W$, the sums of squared distances to the endpoints instead give the strict comparison immediately.

### t. Recursive supporting disks

Starting with any active cap $ab$, lower its disk centre in the signed-height coordinates until it first reaches the maximum of $(x^2+y^2-s^2)/(2y)$ over the interior chain points. Opposite-side constraints only relax. The disk still contains the whole polygon and touches an interior point $p$. Both child intervals $ap,pb$ now have supporting disks. Since $\angle apb$ is obtuse, $\angle abp$ and $\angle bap$ are acute. Thus the new circumcentre is on the same side of $ap$ as $b$ and the same side of $pb$ as $a$. In each case this is opposite the interior of the corresponding child chain, as required for the next cap argument. Recursion ends at single edges. The selection variables in the code require at least one such split per active nonsingleton interval. A genuine polygon may choose just one at each step, setting unused selections false.

The circumcentre has barycentric coefficients $\lambda_a,\lambda_b>0$ and $\lambda_p<0$ in $apb$, since the angle at $p$ is obtuse. Put $h,l$ equal to the endpoints in either order. For $z$ in the disk,

$$
\sum_{j\in\{a,p,b\}}\lambda_j(zj^2-hj^2)\le 0
$$

by expansion about the circumcentre. Thus $pz\le ph$ with $z\ne h,p,l$ forces $lz<lh$. For $x$ in child $hp$ and $z$ in sibling $pl$ after $p$, the transfer with $U=h,V=p,W=l$ uses $hx<hl$. For $z$ across the parent, take $U=p,V=h,W=l$ with $px\le pl$. If $ph\le pl$ this last hypothesis follows from $px<ph$. This accounts for both orders of the endpoints and the redundant shorter-child clause.

### d. Diameter disks

An auxiliary variable for $p,a,b$ represents $\angle apb\ge\pi/2$, equivalently $pa^2+pb^2\le ab^2$. It implies the two endpoint comparisons, is preserved by enlarging the fan interval and by decreasing both distances, and cannot hold on two adjacent intervals in one fan. The sum of quadrilateral angles forces at least one right or obtuse angle. The contact triangle is acute and a cap has the opposite property at its internal vertices. If all ten interior vertices of an eleven-edge chain were in its diameter disk, its endpoint would see eleven strictly increasing distances.

For $h,i,x,j$ in cyclic order with $hx\le hi,hj$, the angle at $x$ in triangle $hix$ is at least the angle at $i$ and hence at least $(\pi-\angle ihx)/2$. The analogous bound in $hxj$ gives $\angle ixj\ge\pi-\angle ihj/2>\pi/2$.

## Completing the assignment

Choose the numerical ranks, comparisons, angle sectors and diameter memberships from the actual polygon. For each cap use a recursive subdivision as above, setting an interval active exactly when it occurs in that subdivision and setting its selected split true. Set every unused split false. Each active interval of more than one edge has at least one selected split. Unused intervals impose no requirement to select a split. An adjacent pair of vertices is a leaf.

The only additional clauses in the seven formulas are the two units for (8,8,8). The negation of the comparison at B between BA and BC asserts BA at least BC. The negation of the comparison at C between CB and CA asserts CB at least CA. The relabelling in the main statement permits both. Therefore an actual counterexample would supply a satisfying assignment in one of the seven formulas. No realization of arbitrary Boolean assignments as polygons is required.

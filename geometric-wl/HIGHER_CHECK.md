# A check of two rounds in dimensions at least three

This is a mathematical argument for scrutiny. The planar Lean development does not certify this extension.

**Claim.** For every integer $d\ge3$, two iterations of geometric $(d-1)$-WL distinguish finite point sets in $\mathbb R^d$ up to Euclidean isometry. We use the joint update in [Delle Rose et al., NeurIPS 2023, Section 2, equation (1)](https://papers.nips.cc/paper_files/paper/2023/file/1e6cf8f77bd8e907f53babcd7664c710-Paper-Conference.pdf#page=4). This is an upper bound for each such $d$. A one-round obstruction in dimension two alone does not show sharpness in any larger dimension.

## Data available from one matched tuple

Write $k=d-1$. The initial colour of an ordered $k$-tuple is its distance matrix. Each update retains the old colour and the multiset, over replacement points $p$, of the ordered list of all $k$ colours obtained by replacing one coordinate by that **same** $p$. We may square all distances.

Suppose the multisets of second colours of $S,T$ agree. Their cardinalities give $|S|^k=|T|^k$. The empty case is immediate. Choose any ordered anchor tuple $a=(a_1,\ldots,a_k)$ in $S$ and a corresponding tuple in $T$ with the same second colour.

* For every tuple $c$, the first colour determines the multiset of vectors of distances to all members of $c$. Indeed, for each replacement point and each $j$, read its distance to $c_j$ from a replacement matrix for an index other than $j$. This uses $k\ge2$ and the joint update.
* Apply this observation to the first colours inside the matched second colours. Matching the outer multiset entries gives a single bijection $f:S\to T$. For each $p$, the initial matrices of the replaced tuples give its distances to all anchors. In particular the anchor positions correspond, by the zero distances. The first colour for replacement of the last member gives the entire multiset

$$
  \{\!\{(\|z-a_1\|^2,\dots,\|z-a_{k-1}\|^2,\|z-p\|^2): z\in S\}\!\}.
$$

  This multiset agrees with its counterpart at $f(p)$. The matching of targets $z$ inside this row can depend on $p$.
* Dropping the anchor coordinates of every such row gives all row sums $s(p)=\sum_z\|z-p\|^2$. With $n=|S|$ and centroid $g$, expansion gives

$$
   \|p-g\|^2=\frac{s(p)}n-\frac{\sum_z s(z)}{2n^2}.
$$

Translate both centroids to zero. Anchor Gram matrices agree by polarization. The linear map between anchor spans matching corresponding anchors is well-defined because the squared norm of every linear combination is given by that Gram matrix. It preserves inner products and extends to an orthogonal map by matching orthonormal bases of the complements. Align the two sets using this map. For every $p$, $f(p)$ now has its norm and its orthogonal projection onto the span of the anchors.

If the centred set $S$ spans at most $k$ dimensions, take the anchors to span it, repeating a point if necessary. The projection already has the full norm, so $f(p)=p$ throughout. Henceforth $S$ spans $\mathbb R^d$.

## Choosing the anchors

We need linearly independent anchors with span $H$ and a vector $z\in H$ such that $z\cdot a_i=1$ for every $i$ and $z\cdot p<1$ for every $p\in S\setminus H$. The following elementary argument supplies them.

Set $K=\{u:u\cdot p\le1\text{ for all }p\in S\}$. This set is compact. In each unit direction the maximum dot product with $S$ is strictly positive since $S$ spans the space and has sum zero. By continuity on the unit sphere the maximum has a positive lower bound, giving boundedness of $K$. Call a constraint active at $u$ when $u\cdot p=1$, and call $u$ a vertex when its active vectors span the space. There are finitely many vertices since each is determined by $d$ independent equalities. At least one exists. Start at zero and move in a direction orthogonal to all current active vectors up to the first new equality. Compactness gives a finite endpoint and each step increases the active rank.

Take a vertex $u$ of minimum norm. There is a vector $w$ satisfying

$$
 u\cdot w=-1,\qquad p\cdot w\le0\quad(p\text{ active at }u)
$$

with equality in the second condition for $d-1$ linearly independent active vectors. Begin at $-u/\|u\|^2$. While the active vectors with $p\cdot w=0$ have rank below $d-1$, choose a nonzero direction orthogonal to those vectors and to $u$. Choose its sign so that its dot product with some remaining active vector is positive, possible by spanning. Move $w$ in that direction to the first new equality. Each step preserves the conditions and increases the rank. Choose $a_1,\dots,a_k$ from the resulting zero constraints. They span $H=w^\perp$.

Move from $u$ in direction $w$ up to the last point $v=u+\lambda w$ of $K$ on this ray. The initial inequalities give $\lambda>0$. A newly active vector has positive dot product with $w$, so together with the $a_i$ it certifies that $v$ is a vertex. Therefore

$$
 0\le\|v\|^2-\|u\|^2=-2\lambda+\lambda^2\|w\|^2.
$$

Thus $z=u+w/\|w\|^2$ is strictly inside the segment $[u,v]$ and lies in $H$. Every anchor is active throughout the segment. Any constraint active at $z$ must be active at both ends, forcing its vector into $H$. This proves the desired strict inequality off $H$.

## A spherical lemma

Let $U,V$ be nonempty finite sets of unit vectors in three dimensions. Suppose there are linear forms $h,\ell$ with $h>0$ on both sets, $\ell>0$ on $U$, and $\ell<0$ on $V$. Join $x\in U$ to $y\in V$ at the maximum cross dot product $q$. Some edge has an endpoint of degree one.

To prove this, project each vector $x$ to $x/h(x)$ in the plane $h=1$. All projected edges cross the line $\ell=0$ in this plane. Choose an edge $xy$ giving an extreme crossing along that line. If it has other neighbours at both ends, write them $y'$ adjacent to $x$ and $x'$ adjacent to $y$. Neither of the new crossings can equal the selected crossing. For example, equality for $xy'$ would place $y,y'$ on the same great semicircle $h>0$ as $x$, on the same side of the separating zero of $\ell$. On that side their angular distances from $x$ are strictly monotone along the arc, so the same dot product with $x$ would force $y=y'$. The argument for $x'$ is identical.

The two new crossings therefore lie strictly on the same side of the projected line through $x,y$. Since each new edge shares an endpoint with the chosen edge, the projected $x',y'$ are on that same side as well. Equivalently there is a unit normal $n$ to $\operatorname{span}(x,y)$ with $t=n\cdot y'>0$ and $b=n\cdot x'>0$. The sign assumptions exclude both $q=1$ and $q=-1$. Put $s=1-q^2>0$. Orthogonality of $y'-y$ to $x$, and of $x'-x$ to $y$, gives

$$
 (y'-y)/t=A(qx-y)+n,\qquad (x'-x)/b=B(qy-x)+n.
$$

Here $A,B>0$, as seen by taking inner products with $y,x$, respectively. Squaring $y'$ and $x'$ gives

$$
 1/t=(1+A^2s)/(2As),\qquad 1/b=(1+B^2s)/(2Bs).
$$

The new pair satisfies $x'\cdot y'-q=tb(1-ABqs)$. If this is nonpositive, $ABqs\ge1$. But

$$
 \frac{y'}t-\frac{x'}b
 =\left(Aq+\frac B2-\frac{1}{2Bs}\right)x
 -\left(Bq+\frac A2-\frac{1}{2As}\right)y .
$$

Both coefficients in parentheses are then positive. The linear form $\ell$ is strictly negative on the left and strictly positive on the right. This contradiction proves the lemma.

## Applying the lemma

Align the sets using the chosen anchors. Write $R$ for reflection in $H$. Each $p$ maps to $p$ or $Rp$. Let $P$ contain the fixed points and $Q$ the other points. Then $S=P\sqcup Q$ and $T=P\sqcup RQ$. A reflection orbit cannot meet both $P,Q$ by injectivity. Each orbit with both members present thus lies entirely in one part.

Fix $o=a_1$ and put $L=\operatorname{span}\{a_i-o:1\le i\le k-1\}$. The anchors are linearly independent, so $\dim L=d-3$. Write

$$
  p=o+l_p+\rho_p u_p,\quad l_p\in L,\quad \rho_p\ge0,\quad
  u_p\in W=L^\perp,\quad \|u_p\|=1 .
$$

When $\rho_p=0$, no direction is needed. The first $k-1$ squared anchor distances determine the tag $(l_p,\rho_p)$. Subtracting the squared distance to $o$ gives inner products with a spanning family of $L$, and $\rho_p^2=\|p-o\|^2-\|l_p\|^2$. The tag is unchanged by $R$. Since $L\subset H$ and $o\in H$, the reflection restricts to a reflection of the three-space $W$ and $u_{Rp}=Ru_p$ when $\rho_p>0$.

At $p\in P$ cancel contributions of $P$ from the matched row. At $p\in Q$ reflect the entire target row before cancelling contributions of $Q$. In either case the multiset of distances to the other part, conditioned on the target tag, is unchanged by reflecting that other part. Points on $H$ and complete reflection pairs contribute equally on both sides and cancel. Choose a unit normal $m$ to $H$ and call $m\cdot p>0$ the upper side. From each remaining singleton reflection orbit in $P$ take the upper representative $x$ with sign $\alpha(x)=1$ if $x$ is present and $-1$ if $Rx$ is present. Define $Y$ and $\beta$ in the same way for $Q$, and call the first set of representatives $X$.

If $X$ or $Y$ is empty, one of $P,Q$ is reflection-invariant, so $T=RS$ or $T=S$. Suppose both are nonempty. All their radii are positive. For a fixed root $x$ and target tag $(l_y,\rho_y)$ the squared distance is

$$
 \|l_x-l_y\|^2+\rho_x^2+\rho_y^2+2\rho_x\rho_y(-u_x\cdot u_y).
$$

Hence for each $x\in X$, tag $c$ and real $r$, cancellation gives

$$
 \sum_{\substack{y\in Y\\(l_y,\rho_y)=c}}\beta(y)
 \left(\mathbf1_{-u_x\cdot u_y=r}-\mathbf1_{-u_x\cdot Ru_y=r}\right)=0.
$$

There is a symmetric equation for every $y\in Y$ with signs $\alpha$ on $X$. Taking an upper representative when the actual root lies below $H$ merely negates the equality.

Apply the spherical lemma to the **sets of directions** $U=\{u_x:x\in X\}$ and $V=\{-Ru_y:y\in Y\}$. The form $h=m\cdot{}$ is positive on both sets. The vector $z$ from the anchor construction lies in $H$ and is orthogonal to $L$, hence belongs to $W$. With $\ell(v)=-z\cdot v$ we have $\rho_x\ell(u_x)=1-z\cdot x>0$, and similarly for $y$. Since $Rz=z$, this gives $\ell(-Ru_y)<0$.

At the maximum cross dot product $q$ no first indicator can fire, because

$$
 -u_x\cdot u_y < -u_x\cdot Ru_y \le q
$$

by strict positivity of both upper heights. Take the endpoint of degree one provided by the lemma, choose any representative inducing its direction, and use the tag of any representative of its unique neighbouring direction in the appropriate row equation. The second indicator then fires exactly once. Indeed the tag and direction together recover the full representative, even if many points have the same direction. The resulting sum is $1$ or $-1$, a contradiction.

This proves congruence. The converse follows by applying an isometry to each tuple and all replacements at each step.

## Scope and checks for review

* This argument does not require that the same inner-row matching work for different roots. Only the outer multiset has to supply a common correspondence for all anchor distances, row sums and conditional rows.
* The strictly positive hemisphere condition and the strict separator are separate hypotheses. Both were used in proving the spherical lemma. The anchor construction only needs strict inequalities off $H$.
* If actual input points have multiplicities, one can match distinct locations using their zero-distance counts as weights, take a weighted centroid and replace each signed singleton coefficient by the difference of weights of the two reflected locations. The same degree-one contradiction then uses a nonzero real coefficient. The statement above is restricted to sets to keep the check independent of conventions for multisets.
* The proof leaves no need to identify the chosen tuple computationally when comparing complete multisets of colours. A tuple with the required properties exists in the first set. An equal colour in the second suffices, irrespective of how its tuple was chosen.

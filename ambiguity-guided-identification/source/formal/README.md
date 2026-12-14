# Lean proofs for binary reconstruction

The four source files are independent. All arithmetic on bits takes place in `ZMod 2`.

## Scope

* [TripleParity.lean](TripleParity.lean) proves `TripleParity.reconstruct_unit`. On any finite abelian group, suppose that convolution by a signal z is bijective. If a signal y has the same anchored triple parities for all pairs of offsets, including repeats, there is a t with y(i+t) = z(i) for every i. Only z needs the invertibility assumption.
* `TripleParity.odd_unit` obtains bijectivity from odd weight when a power of two annihilates the group. `reconstruct_odd` combines the results. `reconstruct_cyclic` specializes to the cyclic group of order 2^r, for arbitrary natural r.
* [Fold.lean](Fold.lean) works with natural-number indices and x(m+i) = 1+x(i). It proves periodicity of the equality signal, the opposite-pair identity, odd weight for even m and the weighted fold for arbitrary offsets. The two sums in `OppositeFold.folded_triple` range over 2m and m consecutive indices. Finally, `OppositeFold.lift_shift` lifts equality of shifted equality signals to a shift of the input words.
* [Moments.lean](Moments.lean) proves `BinaryMoments.support_bound`. A nonempty finite set of binary vectors with all squarefree moments below degree r equal to zero has size at least 2^r. The index set can be infinite. The empty monomial has degree zero. At equality, `affine_of_minimum` proves closure under x+y+z and `minimum_is_translate` exhibits a translate of a binary subspace of size 2^r. The latter describes the subspace by zero membership and closure under addition.
* [Pivot.lean](Pivot.lean) proves `BinaryPivot.two_batch`. Given a binary block B with some nonsingular alternating one-row and one-column completion, there exists a single index j such that all valid completions agreeing on the other row entries coincide. The index depends only on B. The file proves the kernel statement, forced dot product and recovery rule for any finite coordinate set. It assumes the completion promise. It does not establish the translation model or the optimality of the decision tree.

The files prove these statements separately. The steps from the selected probes to weighted counts and the conversion between natural and cyclic indexing remain on paper. The finite optimization computations are independent of this formalization.

## Proof route

The triple data determine the trilinear form obtained by summing the pointwise product of three arbitrary linear combinations of translates. A coefficient vector giving a point mass for z must give a nonzero vector for y. Evaluating at one of its nonzero entries identifies the translation. In the dyadic case, the off-diagonal terms in the square of the convolution operator cancel in pairs. Iterated squaring gives the identity when the weight is odd and the shifts have all become zero.

The support bound follows by induction after splitting at a nonconstant coordinate. For the equality case, translating a monomial preserves its leading term. Its difference from the original has lower degree. Hence the symmetric difference of a minimum support with a translate has zero moments below degree r+1. If the two sets meet, that difference contains fewer than 2^(r+1) points and must be empty. Taking the translation vector to be the sum of any two support points proves closure under triple sums.

## Recheck

Lean 4.19.0 and Mathlib v4.19.0 are pinned in this directory. With Lean managed by elan and Git installed, the following commands set up a fresh checkout and print the axiom reports. Initial dependency and cache retrieval require network access.

```sh
lake update
lake exe cache get
lake env lean TripleParity.lean
lake env lean Moments.lean
lake env lean Fold.lean
lake env lean Pivot.lean
```

Alternatively, in an existing built Mathlib v4.19.0 checkout run `lake env lean /absolute/path/to/TripleParity.lean` and likewise for the other files. The recorded run used the Lean executable directly with the built Mathlib checkout and dependency libraries on `LEAN_PATH`. [axioms.txt](axioms.txt) records the compiler version, Mathlib revision, exit status and output of the nineteen `#print axioms` commands. The only reported axioms are `propext`, `Classical.choice` and `Quot.sound`.

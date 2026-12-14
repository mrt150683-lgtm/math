import Basic

noncomputable section
namespace Planar

variable {ι : Type} [Fintype ι]

/-- Vector from the root towards the centroid, multiplied by the point count. -/
def axis (X : ι → Pt) (a : ι) : Pt :=
  (∑ j, ((X j).1 - (X a).1), ∑ j, ((X j).2 - (X a).2))

/-- Squared Euclidean length, without a square root. -/
def norm (p : Pt) : ℝ := p.1 ^ 2 + p.2 ^ 2

/-- Translate the root to zero, then project onto the axis and its perpendicular.
    The two coordinates use the same scale, so no division is needed. -/
def localCoords (v o p : Pt) : Pt :=
  ((p.1 - o.1) * v.1 + (p.2 - o.2) * v.2,
   (p.2 - o.2) * v.1 - (p.1 - o.1) * v.2)

private theorem scale_dist (v o p q : Pt) :
    d (localCoords v o p) (localCoords v o q) = norm v * d p q := by
  simp only [localCoords, d, norm]
  ring

private theorem twice_projection (X : ι → Pt) (a i : ι) :
    2 * (localCoords (axis X a) (X a) (X i)).1 =
      ∑ j, (d (X a) (X j) + d (X a) (X i) - d (X i) (X j)) := by
  simp only [localCoords, axis, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold d
  ring

private theorem total_projection (X : ι → Pt) (a : ι) :
    (∑ i, (localCoords (axis X a) (X a) (X i)).1) = norm (axis X a) := by
  simp only [localCoords, Finset.sum_add_distrib, ← Finset.sum_mul]
  simp only [axis, norm, sq]

theorem align (X Y : ι → Pt) (a : ι) (ha : 0 < norm (axis X a))
    (hr : RowSums X Y) (hd : ∀ j, d (X a) (X j) = d (Y a) (Y j)) :
    ∃ (U V : ι → Pt) (k : ℝ), 0 < k ∧
      (∀ i j, d (U i) (U j) = k * d (X i) (X j)) ∧
      (∀ i j, d (V i) (V j) = k * d (Y i) (Y j)) ∧
      U a = (0,0) ∧ V a = (0,0) ∧ ∀ i, V i = U i ∨ V i = R (U i) := by
  let U := fun i => localCoords (axis X a) (X a) (X i)
  let V := fun i => localCoords (axis Y a) (Y a) (Y i)
  have first (i : ι) : (U i).1 = (V i).1 := by
    have rowsum := hr i
    apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
    dsimp only [U, V]
    rw [twice_projection, twice_projection]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hd, rowsum]
  have scale : norm (axis X a) = norm (axis Y a) := by
    rw [← total_projection X a, ← total_projection Y a]
    exact Finset.sum_congr rfl fun i _ => first i
  have hU (i j : ι) : d (U i) (U j) = norm (axis X a) * d (X i) (X j) :=
    scale_dist _ _ _ _
  have hV (i j : ι) : d (V i) (V j) = norm (axis X a) * d (Y i) (Y j) := by
    rw [scale]
    exact scale_dist _ _ _ _
  have zeroU : U a = (0, 0) := by simp [U, localCoords]
  have zeroV : V a = (0, 0) := by simp [V, localCoords]
  refine ⟨U, V, norm (axis X a), ha, hU, hV, zeroU, zeroV, ?_⟩
  intro i
  have equal : d (U a) (U i) = d (V a) (V i) := by rw [hU, hV, hd]
  rw [zeroU, zeroV] at equal
  simp only [d, zero_sub, neg_sq, first] at equal
  have factor : ((V i).2 - (U i).2) * ((V i).2 + (U i).2) = 0 := by
    nlinarith
  rcases mul_eq_zero.mp factor with same | opp
  · exact Or.inl (Prod.ext (first i).symm (sub_eq_zero.mp same))
  · exact Or.inr (Prod.ext (first i).symm (eq_neg_of_add_eq_zero_left opp))

theorem axis_exists (X : ι → Pt) (hne : ∃ i j, X i ≠ X j) :
    ∃ a, 0 < norm (axis X a) := by
  obtain ⟨i, j, different⟩ := hne
  letI : Nonempty ι := ⟨i⟩
  by_contra none
  have zero (a : ι) : axis X a = (0, 0) := by
    have h : ¬ 0 < norm (axis X a) := fun pos => none ⟨a, pos⟩
    apply (d_zero _ _).mp
    simp only [d, sub_zero]
    unfold norm at h
    linarith [sq_nonneg (axis X a).1, sq_nonneg (axis X a).2]
  have hi := zero i
  have hj := zero j
  simp only [axis, Prod.mk.injEq, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hi hj
  have card : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  apply different
  apply Prod.ext
  · apply mul_left_cancel₀ card
    linarith [hi.1, hj.1]
  · apply mul_left_cancel₀ card
    linarith [hi.2, hj.2]

#print axioms align
#print axioms axis_exists
end Planar


import ShapeDefs
import Five
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith

/- Ordered distance matrices in the infinite plane. The relative coordinate
   list is anchored at zero. No bound is assumed on the pattern diameter. -/
namespace CrystalPDD.Shapes

private def interval (r : ℕ) : Finset ℤ :=
  (Finset.range (2*r+1)).image fun (i : ℕ) => (i : ℤ) - r

private theorem in_interval (r : ℕ) (x : ℤ) (h : x^2 ≤ (r : ℤ)) :
    x ∈ interval r := by
  have h1 : x ≤ x^2 := by
    by_cases hx : x ≤ 0
    · exact le_trans hx (sq_nonneg x)
    · have : 1 ≤ x := by omega
      nlinarith
  have h2 : -x ≤ x^2 := by
    by_cases hx : 0 ≤ x
    · exact le_trans (by omega) (sq_nonneg x)
    · have : x ≤ -1 := by omega
      nlinarith
  refine Finset.mem_image.mpr ⟨(x+r).toNat, Finset.mem_range.mpr ?_, ?_⟩ <;> omega

private def words (a : Finset Pt) : ℕ → Finset (List Pt)
  | 0 => {[]}
  | n+1 => (a ×ˢ words a n).image (fun p => p.1 :: p.2)

private theorem in_words (D : List Pt) (a : Finset Pt) (h : ∀ p ∈ D, p ∈ a) :
    D ∈ words a D.length := by
  induction D with
  | nil => simp [words]
  | cons x xs ih =>
    rw [List.length_cons, words]
    exact Finset.mem_image.mpr ⟨(x,xs), Finset.mem_product.mpr
      ⟨h x (by simp), ih (fun p hp => h p (by simp [hp]))⟩, rfl⟩

private def radius (L : List ℤ) : ℕ :=
  L.foldr (fun n r => max n.toNat r) 0

private theorem radius_ge (L : List ℤ) (n : ℤ) (h : n ∈ L) :
    n ≤ (radius L : ℤ) := by
  induction L with
  | nil => simp at h
  | cons x xs ih =>
    change n ≤ ((max x.toNat (radius xs) : ℕ) : ℤ)
    rcases List.mem_cons.mp h with hx | hx
    · omega
    · have := ih hx
      omega

open Classical
noncomputable def anchored (M : List (List ℤ)) : Finset (List Pt) :=
  let a := interval (radius M.flatten)
  (words (a ×ˢ a) M.length).filter (fun D => D.head? = some (0,0) ∧ matrix D = M)

/-- Every valid displacement list with matrix M is included, even for
    templates crossing arbitrarily many cells. -/
theorem mem_anchored (D : List Pt) (M : List (List ℤ)) :
    D ∈ anchored M ↔ D.head? = some (0,0) ∧ matrix D = M := by
  unfold anchored
  rw [Finset.mem_filter]
  refine ⟨And.right, fun h => ⟨?_,h⟩⟩
  rcases h with ⟨hz,rfl⟩
  rw [matrix_length]
  refine in_words D _ fun p hp => ?_
  have h0 : (0,0) ∈ D := by
    obtain ⟨l,rfl⟩ := List.head?_eq_some_iff.mp hz
    simp
  have hdist : dist2 (0,0) p ∈ (matrix D).flatten :=
    List.mem_flatten.mpr ⟨D.map (dist2 (0,0)),
      List.mem_map.mpr ⟨(0,0),h0,rfl⟩, List.mem_map.mpr ⟨p,hp,rfl⟩⟩
  have hr := radius_ge _ _ hdist
  simp only [dist2, zero_sub, neg_sq] at hr
  exact Finset.mem_product.mpr
    ⟨in_interval _ _ (by linarith [sq_nonneg p.2]),
     in_interval _ _ (by linarith [sq_nonneg p.1])⟩

noncomputable def realisations (M : List (List ℤ)) : Finset (List Pt) :=
  (anchored M).filter valid

theorem mem_realisations (D : List Pt) (M : List (List ℤ)) :
    D ∈ realisations M ↔ valid D ∧ matrix D = M := by
  rw [realisations, Finset.mem_filter, mem_anchored]
  exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨h.1.1,h.2⟩,h.1⟩⟩

theorem flip_matrix (D : List Pt) : matrix (flip D) = matrix D := by
  simp only [matrix, flip, List.map_map]
  refine List.map_congr_left fun p _ => ?_
  refine List.map_congr_left fun q _ => ?_
  simp only [Function.comp_apply, dist2, neg_sub_neg]
  rw [← neg_sub p.1 q.1, ← neg_sub p.2 q.2, neg_sq, neg_sq]

theorem flip_mem {D : List Pt} {M : List (List ℤ)} (h : D ∈ realisations M) :
    flip D ∈ realisations M := by
  obtain ⟨⟨hz, hp⟩, hm⟩ := (mem_realisations D M).mp h
  refine (mem_realisations _ _).mpr ⟨⟨?_,?_⟩, (flip_matrix D).trans hm⟩
  · obtain ⟨l,rfl⟩ := List.head?_eq_some_iff.mp hz
    simp [flip]
  · intro p h
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    have := hp q hq
    change (-q.2) % 14 = (4*(-q.1)) % 14
    omega

noncomputable def frequency (U : ℤ → ℕ) (M : List (List ℤ)) : ℕ :=
  ∑ D ∈ realisations M, copies U D

theorem double_frequency (U : ℤ → ℕ) (M : List (List ℤ)) :
    (∑ D ∈ realisations M, (copies U D + copies U (flip D))) =
      frequency U M + frequency U M := by
  rw [Finset.sum_add_distrib]
  unfold frequency
  congr 1
  exact Finset.sum_nbij' flip flip (fun _ h => flip_mem h) (fun _ h => flip_mem h)
    (fun d _ => flip_flip d) (fun d _ => flip_flip d) (fun _ _ => rfl)

theorem matrix_frequency_five (M : List (List ℤ)) (h : M.length ≤ 5) :
    frequency S M = frequency T M := by
  have hsum : frequency S M + frequency S M = frequency T M + frequency T M := by
    rw [← double_frequency, ← double_frequency]
    refine Finset.sum_congr rfl fun D hd => pooled_five D ?_
    rw [← matrix_length, ((mem_realisations D M).mp hd).2]
    exact h
  omega

#print axioms mem_anchored
#print axioms mem_realisations
#print axioms flip_mem
#print axioms double_frequency
#print axioms matrix_frequency_five

end CrystalPDD.Shapes

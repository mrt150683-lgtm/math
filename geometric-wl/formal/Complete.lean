import Planar

/- The converse for the full signature, and a literal multiset signature
   that retains only the sum and multiplicities modulo two in each row. -/
noncomputable section
open Finset
namespace Planar

variable {ι : Type} [Fintype ι]

private theorem reindex_bag {α : Type} (f g : ι → α) (e : Equiv.Perm ι)
    (he : ∀ i, f i = g (e i)) : bag f = bag g := by
  have h : f = g ∘ e := funext he
  rw [h, bag, bag, ← Multiset.map_map, Multiset.map_univ_val_equiv]

/-- Congruence preserves the literal second-round signature, even with ties. -/
theorem roundTwo_of_congruent (X Y : ι → Pt) (h : Congruent X Y) :
    roundTwo X = roundTwo Y := by
  obtain ⟨e,he⟩ := h
  have hr (i : ι) : row X i = row Y (e i) := reindex_bag _ _ e (he i)
  apply reindex_bag _ _ e
  intro i
  exact Prod.ext (hr i) (reindex_bag _ _ e (fun j => Prod.ext (he i j) (hr j)))

/-- Equality of the two-round 1-WL signatures characterises planar congruence. -/
theorem two_rounds_iff (X Y : ι → Pt) (hx : Function.Injective X) (hy : Function.Injective Y) :
    roundTwo X = roundTwo Y ↔ Congruent X Y :=
  ⟨two_rounds X Y hx hy, roundTwo_of_congruent X Y⟩

/-- The count of each value, taken in the additive group of order two.
    Its support is contained in the finite image of the row. -/
def histogram₂ (x : ι → ℝ) (t : ℝ) : Fin 2 := ∑ j, if x j = t then 1 else 0

/-- Recover every binary-valued additive test from the literal parity histogram. -/
theorem tests_of_histogram₂ (x y : ι → ℝ) (h : histogram₂ x = histogram₂ y)
    (f : ℝ → Fin 2) : ∑ j, f (x j) = ∑ j, f (y j) := by
  let S := univ.image x ∪ univ.image y
  have split_sum (z : ι → ℝ) (hz : ∀ i, z i ∈ S) :
      ∑ i, f (z i) = ∑ t ∈ S, ∑ i, if z i = t then f t else 0 := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => (sum_ite_eq_of_mem S (z i) f (hz i)).symm
  rw [split_sum x (fun i => mem_union_left _ (mem_image_of_mem x (mem_univ i))),
      split_sum y (fun i => mem_union_right _ (mem_image_of_mem y (mem_univ i)))]
  apply sum_congr rfl
  intro t _
  have binary : f t = 0 ∨ f t = 1 := by omega
  rcases binary with zero | one
  · simp [zero]
  · rw [one]
    exact congrFun h t

def parityRow (X : ι → Pt) (i : ι) :=
  (∑ j, d (X i) (X j), histogram₂ (fun j => d (X i) (X j)))

/-- A root sees its distance to each point paired with that point's row
    sum and parity histogram. All distances are squared. -/
def parityColour (X : ι → Pt) (a : ι) :=
  bag (fun i => (d (X a) (X i), parityRow X i))

def parityRounds (X : ι → Pt) := bag (parityColour X)

private theorem parityColour_reindex (X Y : ι → Pt) (e : Equiv.Perm ι)
    (he : ∀ i j, d (X i) (X j) = d (Y (e i)) (Y (e j))) (a : ι) :
    parityColour X a = parityColour Y (e a) := by
  apply reindex_bag _ _ e
  intro i
  refine Prod.ext (he a i) (Prod.ext ?_ ?_)
  · change ∑ j, d (X i) (X j) = ∑ j, d (Y (e i)) (Y j)
    simp only [he]
    exact Equiv.sum_comp e (fun j => d (Y (e i)) (Y j))
  · funext t
    simp only [parityRow, histogram₂, he]
    exact Equiv.sum_comp e (fun j => if d (Y (e i)) (Y j) = t then (1 : Fin 2) else 0)

/-- One compressed colour at a noncentral root is a complete rooted invariant. -/
theorem parity_rooted_iff (X Y : ι → Pt) (hx : Function.Injective X)
    (hy : Function.Injective Y) (a b : ι) (ha : 0 < norm (axis X a)) :
    parityColour X a = parityColour Y b ↔
      ∃ e : Equiv.Perm ι, e a = b ∧ ∀ i j, d (X i) (X j) = d (Y (e i)) (Y (e j)) := by
  constructor
  · intro eq
    obtain ⟨w, hw⟩ := match_bag (fun j => (d (X a) (X j), parityRow X j))
      (fun j => (d (Y b) (Y j), parityRow Y j)) eq
    have dist (i : ι) : d (X a) (X i) = d (Y b) (Y (w i)) := congrArg Prod.fst (hw i)
    have hw0 : w a = b := by
      apply hy
      apply (d_zero _ _).mp
      rw [d_sym, ← dist, d_zero]
    have roweq (i : ι) : parityRow X i = parityRow Y (w i) := congrArg Prod.snd (hw i)
    have sums : RowSums X (Y ∘ w) := by
      intro i
      exact (congrArg Prod.fst (roweq i)).trans
        (Equiv.sum_comp w (fun j => d (Y (w i)) (Y j))).symm
    have tests : TestRows (Fin 2) X (Y ∘ w) := by
      intro i f
      have h := tests_of_histogram₂ (fun j => d (X i) (X j))
        (fun j => d (Y (w i)) (Y j)) (congrArg Prod.snd (roweq i)) f
      exact h.trans (Equiv.sum_comp w (fun j => f (d (Y (w i)) (Y j)))).symm
    have hd : ∀ j, d (X a) (X j) = d ((Y ∘ w) a) ((Y ∘ w) j) := by
      intro j
      simp only [Function.comp_apply, hw0]
      exact dist j
    obtain ⟨e, he, iso⟩ := parity_rigid X (Y ∘ w) a hx (hy.comp w.injective) ha sums tests hd
    exact ⟨e.trans w, by simp [he,hw0], iso⟩
  · rintro ⟨e, rfl, he⟩
    exact parityColour_reindex X Y e he a

/-- The multiset of compressed colours is a complete invariant, including
    the empty and singleton cases. -/
theorem parity_rounds_iff (X Y : ι → Pt) (hx : Function.Injective X)
    (hy : Function.Injective Y) : parityRounds X = parityRounds Y ↔ Congruent X Y := by
  constructor
  · intro eq
    by_cases h : ∃ i j, X i ≠ X j
    · obtain ⟨a,ha⟩ := axis_exists X h
      obtain ⟨p,hp⟩ := match_bag (parityColour X) (parityColour Y) eq
      obtain ⟨e,_,iso⟩ := (parity_rooted_iff X Y hx hy a (p a) ha).mp (hp a)
      exact ⟨e, iso⟩
    · refine ⟨Equiv.refl _, ?_⟩
      intro i j
      have same : i = j := hx (by by_contra ne; exact h ⟨i, j, ne⟩)
      subst j
      simp [d]
  · rintro ⟨e,he⟩
    exact reindex_bag _ _ e (parityColour_reindex X Y e he)

#print axioms two_rounds_iff
#print axioms parity_rooted_iff
#print axioms parity_rounds_iff
end Planar

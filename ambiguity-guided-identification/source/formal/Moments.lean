import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # A support bound for vanishing binary moments -/

namespace BinaryMoments
open Finset

variable {ι : Type*}

/-- The parity of every squarefree monomial below degree r vanishes on S.
The constant monomial corresponds to the empty set of indices. -/
def Vanishes (r : ℕ) (S : Finset (ι → ZMod 2)) : Prop :=
  ∀ A : Finset ι, A.card < r → (∑ x ∈ S, ∏ i ∈ A, x i) = 0

private theorem one_slice {r : ℕ} {S : Finset (ι → ZMod 2)} (h : Vanishes (r+1) S)
    (i : ι) : Vanishes r (S.filter (fun x => x i = 1)) := by
  classical
  intro A ha
  have hh := h (insert i A) (lt_of_le_of_lt (card_insert_le i A) (Nat.succ_lt_succ ha))
  rw [sum_filter]
  refine Eq.trans ?_ hh
  apply sum_congr rfl
  intro x _
  by_cases hi : x i = 1
  · rw [if_pos hi]
    by_cases ha' : i ∈ A
    · rw [insert_eq_of_mem ha']
    · rw [prod_insert ha', hi, one_mul]
  · rw [if_neg hi]
    have hz := (show ∀ a : ZMod 2, a ≠ 1 → a = 0 by decide) _ hi
    rw [← mul_prod_erase (insert i A) x (mem_insert_self i A), hz, zero_mul]

/-- A nonempty finite set in a Boolean cube with zero moments through
degree r-1 contains at least 2^r points. The index type can be infinite. -/
theorem support_bound {S : Finset (ι → ZMod 2)} {r : ℕ}
    (hne : S.Nonempty) (h : Vanishes r S) : 2^r ≤ S.card := by
  classical
  induction r generalizing S with
  | zero => simpa only [pow_zero] using card_pos.mpr hne
  | succ r ih =>
    obtain ⟨x,hx⟩ := hne
    have hsplit : ∃ i : ι, (∃ y ∈ S, y i = 1) ∧ (∃ y ∈ S, y i ≠ 1) := by
      by_contra hs
      have heq : S = {x} := by
        apply eq_singleton_iff_unique_mem.mpr
        refine ⟨hx, ?_⟩
        intro y hy
        funext i
        by_cases hi : x i = 1
        · rw [hi]
          by_contra hn
          exact hs ⟨i, ⟨x,hx,hi⟩, ⟨y,hy,hn⟩⟩
        · have hn : y i ≠ 1 := fun he => hs ⟨i, ⟨y,hy,he⟩, ⟨x,hx,hi⟩⟩
          have hz : ∀ a : ZMod 2, a ≠ 1 → a = 0 := by decide
          rw [hz _ hn, hz _ hi]
      have hconst := h ∅ (by simp)
      simp [heq] at hconst
      exact (show (1 : ZMod 2) ≠ 0 by decide) hconst
    obtain ⟨i,hone,hzero⟩ := hsplit
    have h₁ := one_slice h i
    have h₀ : Vanishes r (S.filter (fun x => ¬ x i = 1)) := by
      intro A ha
      have hh := sum_filter_add_sum_filter_not S (fun x => x i = 1)
        (fun x => ∏ j ∈ A, x j)
      rw [h₁ A ha, zero_add, h A (Nat.lt_succ_of_lt ha)] at hh
      exact hh
    have ha := ih (filter_nonempty_iff.mpr hone) h₁
    have hb := ih (filter_nonempty_iff.mpr hzero) h₀
    rw [pow_succ, Nat.mul_two, ← filter_card_add_filter_neg_card_eq_card (fun x => x i = 1)]
    exact Nat.add_le_add ha hb

/-! ## Equality by translation and finite differences -/

/-- Translate an arbitrary subset of the coordinates of each monomial.
Terms below the leading degree vanish after summing over the support. -/
private theorem mixed {r : ℕ} {S : Finset (ι → ZMod 2)} (h : Vanishes r S)
    (d : ι → ZMod 2) (A B : Finset ι) (hd : Disjoint A B) (hn : A.card + B.card ≤ r) :
    (∑ x ∈ S, (∏ i ∈ A, (x i + d i)) * ∏ i ∈ B, x i) =
    (∑ x ∈ S, (∏ i ∈ A, x i) * ∏ i ∈ B, x i) := by
  classical
  induction A using Finset.induction_on generalizing B with
  | empty => simp
  | @insert i A hi ih =>
    obtain ⟨hb,ha⟩ := disjoint_insert_left.mp hd
    rw [card_insert_of_not_mem hi] at hn
    have hsmall : A.card + B.card < r := by omega
    have hlow := h (A ∪ B) (by rw [card_union_of_disjoint ha]; exact hsmall)
    simp only [prod_union ha] at hlow
    have ht := ih B ha hsmall.le
    have hlead := ih (insert i B) (disjoint_insert_right.mpr ⟨hi, ha⟩)
      (by rw [card_insert_of_not_mem hb]; omega)
    simp only [prod_insert hb] at hlead
    simp only [prod_insert hi, add_mul, sum_add_distrib, mul_assoc]
    rw [← mul_sum, ht, hlow, mul_zero, add_zero]
    simpa only [mul_left_comm, mul_comm, mul_assoc] using hlead

/-- At minimum size the support is closed under x+y+z. For a nonempty
binary set this is the affine-flat condition, with any one point as origin. -/
theorem affine_of_minimum {S : Finset (ι → ZMod 2)} {r : ℕ}
    (h : Vanishes r S) (hs : S.card = 2^r)
    {x y z : ι → ZMod 2} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) : x + y + z ∈ S := by
  classical
  let d := x + y
  let T := S.image (fun v => v + d)
  have hmeet : (S ∩ T).Nonempty := by
    refine ⟨y, mem_inter.mpr ⟨hy, mem_image.mpr ⟨x,hx,?_⟩⟩⟩
    funext i
    exact (show ∀ a b : ZMod 2, a+(a+b) = b by decide) (x i) (y i)
  let D := (S ∪ T) \ (S ∩ T)
  have hD : Vanishes (r+1) D := by
    intro A ha
    let f := fun v : ι → ZMod 2 => ∏ i ∈ A, v i
    have ht : ∑ v ∈ T, f v = ∑ v ∈ S, f v := by
      unfold T
      rw [sum_image (fun _ _ _ _ e => add_right_cancel e)]
      have hm := mixed h d A ∅ (disjoint_empty_right _) (by simp; omega)
      simpa only [card_empty, prod_empty, mul_one, f, Pi.add_apply] using hm
    have hd : ∑ v ∈ D, f v + ∑ v ∈ S ∩ T, f v = ∑ v ∈ S ∪ T, f v :=
      sum_sdiff inter_subset_union
    have hu := sum_union_inter (s₁ := S) (s₂ := T) (f := f)
    rw [← hd, ht] at hu
    exact (show ∀ a b c : ZMod 2, a+b+b = c+c → a = 0 by decide) _ _ _ hu
  by_contra hnot
  have hmem : x + y + z ∈ T := mem_image.mpr ⟨z,hz,add_comm z d⟩
  have hne : D.Nonempty :=
    ⟨_, mem_sdiff.mpr ⟨mem_union_right S hmem, fun e => hnot (mem_inter.mp e).1⟩⟩
  have hsize := support_bound hne hD
  rw [pow_succ] at hsize
  have hm := card_pos.mpr hmeet
  have hu := card_union_add_card_inter S T
  have hu' : D.card ≤ (S ∪ T).card := card_le_card sdiff_subset
  have ht : T.card ≤ S.card := card_image_le
  omega

/-- Explicit affine description. V contains zero and is closed under addition,
so it is a binary vector subspace. Translation by a gives exactly S. -/
theorem minimum_is_translate {S : Finset (ι → ZMod 2)} {r : ℕ}
    (h : Vanishes r S) (hs : S.card = 2^r) :
    ∃ a : ι → ZMod 2, ∃ V : Finset (ι → ZMod 2),
      V.card = 2^r ∧ 0 ∈ V ∧
      (∀ u ∈ V, ∀ v ∈ V, u + v ∈ V) ∧
      (∀ w, w ∈ S ↔ w + a ∈ V) := by
  classical
  have hpos : 0 < S.card := by rw [hs]; exact Nat.two_pow_pos r
  obtain ⟨a,ha⟩ := card_pos.mp hpos
  refine ⟨a, S.image (fun v => v+a), ?_, ?_, ?_, ?_⟩
  · exact (card_image_iff.mpr (fun _ _ _ _ e => add_right_cancel e)).trans hs
  · refine mem_image.mpr ⟨a,ha,?_⟩
    funext i
    exact (show ∀ b : ZMod 2, b+b = 0 by decide) (a i)
  · intro u hu v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    refine mem_image.mpr ⟨x+y+a,affine_of_minimum h hs hx hy ha,?_⟩
    ac_rfl
  · intro w
    constructor
    · exact fun hw => mem_image.mpr ⟨w,hw,rfl⟩
    · intro hw
      obtain ⟨v,hv,he⟩ := mem_image.mp hw
      exact (show v = w from add_right_cancel he) ▸ hv


end BinaryMoments

#print axioms BinaryMoments.support_bound
#print axioms BinaryMoments.affine_of_minimum
#print axioms BinaryMoments.minimum_is_translate

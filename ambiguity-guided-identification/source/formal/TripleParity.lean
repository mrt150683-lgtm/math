import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Abel

/-!
# Binary triple reconstruction by translates

The ring of scalars is the two-element ring. All offsets, including repeated
offsets, are admitted. Only the first signal needs an invertibility hypothesis.
-/

namespace TripleParity
open Finset

abbrev Bit := ZMod 2

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Parity of the ordered triple count with the first offset anchored at zero. -/
def triple (z : G → Bit) (a b : G) : Bit :=
  ∑ i, z i * z (i + a) * z (i + b)

/-- The linear combination of translates with coefficient vector c. -/
def conv (z c : G → Bit) (i : G) : Bit :=
  ∑ a, c a * z (i - a)

private def form (v w r : G → Bit) : Bit := ∑ i, v i * w i * r i

omit [AddCommGroup G] in
private theorem cycle (v w r : G → Bit) : form v w r = form w r v := by
  apply sum_congr rfl
  intro i _
  dsimp
  ac_rfl

private theorem expand (z c w r : G → Bit) :
    form (conv z c) w r = ∑ a, c a * form (fun i => z (i - a)) w r := by
  simp only [form, conv, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

private theorem shifted (z : G → Bit) (a b c : G) :
    form (fun i => z (i - a)) (fun i => z (i - b)) (fun i => z (i - c)) =
      triple z (a - b) (a - c) := by
  unfold triple
  rw [← Equiv.sum_comp (Equiv.subRight a)]
  apply sum_congr rfl
  intro i _
  change z (i-a) * z (i-b) * z (i-c) = z (i-a) * z (i-a+(a-b)) * z (i-a+(a-c))
  rw [show i-a+(a-b) = i-b by abel, show i-a+(a-c) = i-c by abel]

private theorem transfer {z y : G → Bit} (h : triple z = triple y)
    (c d e : G → Bit) :
    form (conv z c) (conv z d) (conv z e) = form (conv y c) (conv y d) (conv y e) := by
  rw [expand, expand]
  apply sum_congr rfl
  intro a _
  rw [cycle, cycle (fun i => y (i - a)), expand, expand]
  apply congrArg (c a * ·)
  apply sum_congr rfl
  intro b _
  rw [cycle, cycle (fun i => y (i - b)), expand, expand]
  apply congrArg (d b * ·)
  apply sum_congr rfl
  intro p _
  rw [shifted, shifted, h]

section
variable [DecidableEq G]

private def point (i j : G) : Bit := if j = i then 1 else 0

omit [AddCommGroup G] in
private theorem eval (v w : G → Bit) (i : G) :
    form v w (point i) = v i * w i := by
  simp [form, point]

omit [AddCommGroup G] in
private theorem eval₂ (v : G → Bit) (i : G) :
    form v (point i) (point i) = v i := by
  simp [eval, point]

private theorem conv_point (z : G → Bit) (a i : G) :
    conv z (point a) i = z (i - a) := by
  simp [conv, point]

private theorem other_bijective {z y : G → Bit} (h : triple z = triple y)
    (hz : Function.Bijective (conv z)) : Function.Bijective (conv y) := by
  suffices hi : Function.Injective (conv y) from ⟨hi, Finite.surjective_of_injective hi⟩
  intro c d hcd
  apply hz.1
  funext i
  obtain ⟨e, he⟩ := hz.2 (point i)
  have hc := transfer h c e e
  have hd := transfer h d e e
  rw [he, eval₂, hcd] at hc
  rw [he, eval₂] at hd
  exact hc.trans hd.symm

end

/-- Equal triple parities force a translation if convolution by z is bijective. -/
theorem reconstruct_unit {z y : G → Bit} (hz : Function.Bijective (conv z))
    (h : triple z = triple y) : ∃ t : G, ∀ i, y (i + t) = z i := by
  classical
  have hy := other_bijective h hz
  obtain ⟨c, hc⟩ := hz.2 (point 0)
  have ht : ∃ t, conv y c t = 1 := by
    by_contra hypot
    have hzero : ∀ i, conv y c i = 0 := by
      intro i
      apply (show ∀ x : Bit, x ≠ 1 → x = 0 by decide)
      exact fun e => hypot ⟨i, e⟩
    have H := transfer h c c c
    rw [hc, eval₂] at H
    simp [form, hzero, point] at H
    exact (show (1 : Bit) ≠ 0 by decide) H
  obtain ⟨t, ht⟩ := ht
  obtain ⟨e, he⟩ := hy.2 (point t)
  have he0 := transfer h e c c
  rw [hc, eval₂, he, cycle, eval, ht, one_mul] at he0
  refine ⟨t, ?_⟩
  intro i
  have H := transfer h (point (-i)) e c
  rw [hc, eval, he0, mul_one, he, cycle (conv y _), cycle (point t), eval,
    ht, one_mul, conv_point, conv_point, sub_neg_eq_add, zero_add, sub_neg_eq_add,
    add_comm t i] at H
  exact H.symm

/-! ## Odd signals on groups killed by a power of two -/

omit [AddCommGroup G] in
private theorem diagonal (f : G → G → Bit) (hs : ∀ a b, f a b = f b a) :
    ∑ a, ∑ b, f a b = ∑ a, f a a := by
  classical
  have off : (∑ p : G × G, if p.1 = p.2 then (0 : Bit) else f p.1 p.2) = 0 := by
    apply sum_involution (fun p _ => p.swap)
    · rintro ⟨a,b⟩ _
      by_cases h : a = b
      · simp [h]
      · simp only [Prod.fst_swap, Prod.snd_swap, h, Ne.symm h, if_false, hs b a]
        exact (show ∀ x : Bit, x + x = 0 by decide) _
    · rintro ⟨a,b⟩ _ hn h
      have h' : b = a := congrArg Prod.fst h
      simp [h'] at hn
    · exact fun _ _ => rfl
    · exact fun _ _ => mem_univ _
  rw [Fintype.sum_prod_type] at off
  rw [← add_zero (∑ a, f a a), ← off, ← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  have hdiag : f a a = ∑ b, if a = b then f a b else 0 := by simp
  rw [hdiag, ← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  by_cases h : a = b <;> simp [h]

/-- Each shift is multiplied by k. Squaring this operator doubles k. -/
private def op (z : G → Bit) (k : ℕ) (c : G → Bit) (i : G) : Bit :=
  ∑ a, z a * c (i - k • a)

private theorem op_sq (z : G → Bit) (k : ℕ) (c : G → Bit) :
    op z k (op z k c) = op z (k * 2) c := by
  funext i
  simp only [op, mul_sum, ← mul_assoc]
  rw [diagonal]
  · apply sum_congr rfl
    intro a _
    dsimp
    rw [(show ∀ x : Bit, x * x = x by decide) (z a), mul_nsmul, two_nsmul,
      sub_sub]
  · intro a b
    dsimp
    rw [mul_comm (z a) (z b), sub_right_comm]

private theorem op_bijective (z : G → Bit) (hw : ∑ i, z i = 1)
    (r k : ℕ) (h : ∀ a : G, (k * 2^r) • a = 0) : Function.Bijective (op z k) := by
  classical
  induction r generalizing k with
  | zero =>
    simp only [pow_zero, mul_one] at h
    have hid : op z k = id := by
      funext c i
      simp only [op, h, sub_zero, ← sum_mul, hw, one_mul, id_eq]
    rw [hid]
    exact Function.bijective_id
  | succ r ih =>
    have h' : ∀ a : G, (k * 2 * 2^r) • a = 0 := by
      rw [mul_assoc, ← pow_succ']
      exact h
    have ih' := ih (k * 2) h'
    have hi : Function.Injective (op z k) := by
      intro c d hcd
      apply ih'.1
      rw [← op_sq, ← op_sq, hcd]
    exact ⟨hi, Finite.surjective_of_injective hi⟩

/-- Over F₂ an odd signal on a finite abelian group killed by 2^r is a unit. -/
theorem odd_unit (r : ℕ) (hg : ∀ a : G, (2^r : ℕ) • a = 0)
    {z : G → Bit} (hw : ∑ i, z i = 1) : Function.Bijective (conv z) := by
  have hc : conv z = op z 1 := by
    funext c i
    unfold conv op
    rw [← Equiv.sum_comp (Equiv.subLeft i) (fun a => c a * z (i-a))]
    apply sum_congr rfl
    intro a _
    change c (i-a) * z (i-(i-a)) = z a * c (i - (1 : ℕ) • a)
    rw [sub_sub_cancel, one_nsmul, mul_comm]
  rw [hc]
  exact op_bijective z hw r 1 (by simpa only [one_mul] using hg)

/-- The full odd-weight theorem for finite abelian groups of dyadic exponent. -/
theorem reconstruct_odd (r : ℕ) (hg : ∀ a : G, (2^r : ℕ) • a = 0)
    {z y : G → Bit} (hw : ∑ i, z i = 1) (h : triple z = triple y) :
    ∃ t : G, ∀ i, y (i + t) = z i :=
  reconstruct_unit (odd_unit r hg hw) h

/-- In particular, the cyclic group of length 2^r. -/
theorem reconstruct_cyclic (r : ℕ) {z y : ZMod (2^r) → Bit}
    (hw : ∑ i, z i = 1) (h : triple z = triple y) :
    ∃ t, ∀ i, y (i + t) = z i := by
  apply reconstruct_odd r _ hw h
  intro a
  rw [nsmul_eq_mul]
  have hcast (n : ℕ) : (n : ZMod n) = 0 := by
    cases n with
    | zero => exact Nat.cast_zero
    | succ n => exact Fin.natCast_self (n + 1)
  rw [hcast, zero_mul]

end TripleParity

#print axioms TripleParity.reconstruct_unit
#print axioms TripleParity.odd_unit
#print axioms TripleParity.reconstruct_odd
#print axioms TripleParity.reconstruct_cyclic

import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Folding opposite positions in a complementary word -/

namespace OppositeFold
open Finset

abbrev Bit := ZMod 2

/-- The adjacent equality indicator over the two-element ring. -/
def z (x : ℕ → Bit) (i : ℕ) : Bit := 1 + x i + x (i+1)

/-- The adjacent 11 indicator. -/
def q (x : ℕ → Bit) (i : ℕ) : Bit := x i * x (i+1)

variable {x : ℕ → Bit} {m : ℕ}

/-- The equality word repeats after one half-turn. -/
theorem periodic (h : ∀ i, x (m+i) = 1 + x i) (i : ℕ) : z x (m+i) = z x i := by
  unfold z
  rw [Nat.add_assoc m i 1, h, h]
  exact (show ∀ a b : Bit, 1 + (1 + a) + (1 + b) = 1 + a + b by decide) _ _

theorem opposite (h : ∀ i, x (m+i) = 1 + x i) (i : ℕ) :
    q x i + q x (m+i) = z x i := by
  unfold q z
  rw [Nat.add_assoc m i 1, h, h]
  exact (show ∀ a b : Bit, a * b + (1+a) * (1+b) = 1+a+b by decide) _ _

private theorem telescope (x : ℕ → Bit) (n : ℕ) :
    (∑ i ∈ range n, z x i) = (n : Bit) + x 0 + x n := by
  induction n with
  | zero =>
    rw [sum_range_zero, Nat.cast_zero, zero_add]
    exact (show ∀ a : Bit, 0 = a+a by decide) _
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.cast_succ, z]
    exact (show ∀ a b c d : Bit, a+b+c+(1+c+d) = (a+1)+b+d by decide) _ _ _ _

/-- When m is even the equality word has odd weight in one period. -/
theorem odd_weight (h : ∀ i, x (m+i) = 1 + x i) (hm : ∃ k, m = k+k) :
    (∑ i ∈ range m, z x i) = 1 := by
  have h₀ := h 0
  rw [Nat.add_zero] at h₀
  have he : (m : Bit) = 0 := by
    obtain ⟨k,hk⟩ := hm
    rw [hk, Nat.cast_add]
    exact (show ∀ a : Bit, a+a = 0 by decide) _
  rw [telescope, he, zero_add, h₀]
  exact (show ∀ a : Bit, a+(1+a) = 1 by decide) _

/-- The weighted count over both halves equals the ordinary triple count of
the shorter equality word. Natural offsets may be arbitrarily large. -/
theorem folded_triple (h : ∀ i, x (m+i) = 1 + x i) (a b : ℕ) :
    (∑ i ∈ range (m+m), q x i * z x (i+a) * z x (i+b)) =
    (∑ i ∈ range m, z x i * z x (i+a) * z x (i+b)) := by
  rw [sum_range_add, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [Nat.add_assoc m i a, Nat.add_assoc m i b, periodic h, periodic h,
    ← add_mul, ← add_mul, opposite h]

/-- A shifted equality word determines the input up to a shift. The two
choices for its first bit differ by the complementary half-turn. -/
theorem lift_shift {y : ℕ → Bit} (hy : ∀ i, y (m+i) = 1 + y i)
    (t : ℕ) (he : ∀ i, z y (t+i) = z x i) :
    ∃ s : ℕ, ∀ i, y (s+i) = x i := by
  have aux : ∀ i, y (t+i) + x i = y t + x 0 := by
    intro i
    induction i with
    | zero => rw [Nat.add_zero]
    | succ i ih =>
      have hh := he i
      unfold z at hh
      rw [Nat.add_assoc] at hh
      rw [← ih]
      exact (show ∀ a b c d : Bit, 1+a+b = 1+c+d → b+d = a+c by decide) _ _ _ _ hh
  by_cases ht : y t + x 0 = 0
  · refine ⟨t, fun i => ?_⟩
    exact (show ∀ a b : Bit, a+b = 0 → a = b by decide) _ _ ((aux i).trans ht)
  · refine ⟨m+t, fun i => ?_⟩
    rw [Nat.add_assoc, hy]
    exact (show ∀ a b : Bit, a+b ≠ 0 → 1+a = b by decide) _ _
      (fun e => ht ((aux i).symm.trans e))


end OppositeFold

#print axioms OppositeFold.periodic
#print axioms OppositeFold.opposite
#print axioms OppositeFold.odd_weight
#print axioms OppositeFold.folded_triple
#print axioms OppositeFold.lift_shift

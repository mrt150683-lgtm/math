import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-!
# Two batches for a nonsingular alternating binary matrix

The distinguished row and column have index none. All entries on pairs
of ordinary indices (some i, some j) form the observed principal block B.
The omitted index in the distinguished row can be chosen from B alone.
-/

namespace BinaryPivot
open Finset

abbrev Bit := ZMod 2
abbrev Mat (ι : Type*) := ι → ι → Bit

variable {ι : Type*}

/-- For binary matrices, alternation means symmetry and zero diagonal. -/
def Alternating (M : Mat ι) : Prop :=
  (∀ i j, M i j = M j i) ∧ ∀ i, M i i = 0

variable [Fintype ι]

/-- Multiplication by a column vector. -/
def mv (M : Mat ι) (x : ι → Bit) (i : ι) : Bit := ∑ j, M i j * x j

/-- The promise on the unknown completion of B. -/
def Completes (B : Mat ι) (M : Mat (Option ι)) : Prop :=
  (∀ i j, M (some i) (some j) = B i j) ∧ Alternating M ∧ Function.Injective (mv M)

/-- Pair off the two ordered copies of each off-diagonal term. -/
theorem quadratic_zero {M : Mat ι} (ha : Alternating M) (x : ι → Bit) :
    ∑ i, x i * mv M x i = 0 := by
  simp only [mv, mul_sum]
  rw [← Fintype.sum_prod_type' (fun i j => x i * (M i j * x j))]
  apply sum_involution (fun p _ => p.swap)
  · rintro ⟨i,j⟩ _
    change x i * (M i j * x j) + x j * (M j i * x i) = 0
    have he : x j * (M j i * x i) = x i * (M i j * x j) := by
      rw [ha.1 j i]
      ac_rfl
    rw [he]
    exact (show ∀ a : Bit, a+a = 0 by decide) _
  · rintro ⟨i,j⟩ _ hn he
    have hij : j = i := congrArg Prod.fst he
    simp [hij, ha.2] at hn
  · exact fun _ _ => rfl
  · exact fun _ _ => mem_univ _

private def pad (v : ι → Bit) : Option ι → Bit
  | none => 0
  | some i => v i

private def first : Option ι → Bit
  | none => 1
  | some _ => 0

variable {B : Mat ι} {M N : Mat (Option ι)} {v : ι → Bit}

private theorem tail_mul (hb : ∀ i j, M (some i) (some j) = B i j) (v : ι → Bit)
    (i : ι) : mv M (pad v) (some i) = mv B v i := by
  unfold mv
  rw [Fintype.sum_option]
  simp only [pad, mul_zero, zero_add, hb]

private theorem head_mul (M : Mat (Option ι)) (v : ι → Bit) :
    mv M (pad v) none = ∑ i, M none (some i) * v i := by
  unfold mv
  rw [Fintype.sum_option]
  simp only [pad, mul_zero, zero_add]

/-- Injectivity alone forces the missing row to pair to 1 with any
nonzero vector in the kernel of the observed block. -/
theorem dot_forced (hb : ∀ i j, M (some i) (some j) = B i j)
    (hi : Function.Injective (mv M)) (hk : mv B v = 0) (hv : v ≠ 0) :
    ∑ i, M none (some i) * v i = 1 := by
  rw [← head_mul]
  apply (show ∀ a : Bit, a ≠ 0 → a = 1 by decide)
  intro hz
  have hh : mv M (pad v) = mv M 0 := by
    funext i
    have hzero : mv M 0 i = 0 := by simp [mv]
    rw [hzero]
    cases i with
    | none => exact hz
    | some j => rw [tail_mul hb, hk, Pi.zero_apply]
  apply hv
  funext i
  exact congrFun (hi hh) (some i)

/-- The completion promise supplies a kernel vector without any determinant
argument. Solving Mx = e₀ forces the first coordinate of x to be zero. -/
theorem kernel_exists (h : Completes B M) : ∃ v, mv B v = 0 ∧ v ≠ 0 := by
  classical
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective h.2.2 first
  have h0 := quadratic_zero h.2.1 x
  rw [hx, Fintype.sum_option] at h0
  simp only [first, mul_one, mul_zero, sum_const_zero, add_zero] at h0
  let v := fun i => x (some i)
  have he : pad v = x := by
    funext i
    cases i with
    | none => exact h0.symm
    | some j => rfl
  refine ⟨v, ?_, ?_⟩
  · funext i
    rw [← tail_mul h.1, he, hx]
    rfl
  · intro hz
    have hh := head_mul M v
    rw [he, hx, hz] at hh
    simp [first] at hh
    exact (show (1 : Bit) ≠ 0 by decide) hh

/-- The first block identifies a unique nonzero kernel vector. -/
theorem kernel_unique (h : Completes B M) :
    ∃! v, mv B v = 0 ∧ v ≠ 0 := by
  obtain ⟨v,hk,hv⟩ := kernel_exists h
  refine ⟨v, ⟨hk,hv⟩, ?_⟩
  rintro w ⟨hw,hn⟩
  have he : mv M (pad w) = mv M (pad v) := by
    funext i
    cases i with
    | none => rw [head_mul, head_mul, dot_forced h.1 h.2.2 hw hn, dot_forced h.1 h.2.2 hk hv]
    | some j => rw [tail_mul h.1, tail_mul h.1, hw, hk]
  funext i
  exact congrFun (h.2.2 he) (some i)

/-- For any chosen support index j the omitted bit is an explicit sum
of the other row entries with known coefficients. -/
theorem missing_bit [DecidableEq ι] (h : Completes B M) (hk : mv B v = 0)
    {j : ι} (hj : v j = 1) :
    M none (some j) = 1 + ∑ i ∈ univ.erase j, M none (some i) * v i := by
  have hv : v ≠ 0 := by
    intro hz
    rw [hz, Pi.zero_apply] at hj
    exact (show (0 : Bit) ≠ 1 by decide) hj
  have he := dot_forced h.1 h.2.2 hk hv
  rw [← add_sum_erase _ _ (mem_univ j), hj, mul_one] at he
  exact (show ∀ a b : Bit, a+b = 1 → a = 1+b by decide) _ _ he

/-- Any support index of any nonzero kernel vector can be omitted. -/
theorem agree_off (hm : Completes B M) (hn : Completes B N)
    (hk : mv B v = 0) {j : ι} (hj : v j = 1)
    (hread : ∀ i, i ≠ j → M none (some i) = N none (some i)) : M = N := by
  classical
  have hrow : ∀ i, M none (some i) = N none (some i) := by
    intro i
    by_cases hi : i = j
    · subst i
      rw [missing_bit hm hk hj, missing_bit hn hk hj]
      apply congrArg ((1 : Bit) + ·)
      apply sum_congr rfl
      intro k hmem
      rw [hread k (mem_erase.mp hmem).1]
    · exact hread i hi
  funext i k
  cases i <;> cases k
  · rw [hm.2.1.2, hn.2.1.2]
  · exact hrow _
  · rw [hm.2.1.1 _ none, hn.2.1.1 _ none, hrow]
  · rw [hm.1, hn.1]

/-- Two-batch reconstruction. The choice of the skipped bit precedes all
quantification over the candidate completions of the observed block. -/
theorem two_batch (B : Mat ι) (h : ∃ M, Completes B M) :
    ∃ j : ι, ∀ M N, Completes B M → Completes B N →
      (∀ i, i ≠ j → M none (some i) = N none (some i)) → M = N := by
  classical
  obtain ⟨M,hM⟩ := h
  obtain ⟨v,hk,hv⟩ := kernel_exists hM
  have hj : ∃ j, v j = 1 := by
    by_contra he
    apply hv
    funext i
    exact (show ∀ a : Bit, a ≠ 1 → a = 0 by decide) _ (fun e => he ⟨i,e⟩)
  obtain ⟨j,hj⟩ := hj
  exact ⟨j, fun _ _ hm hn => agree_off hm hn hk hj⟩

end BinaryPivot

#print axioms BinaryPivot.quadratic_zero
#print axioms BinaryPivot.dot_forced
#print axioms BinaryPivot.kernel_exists
#print axioms BinaryPivot.kernel_unique
#print axioms BinaryPivot.missing_bit
#print axioms BinaryPivot.agree_off
#print axioms BinaryPivot.two_batch

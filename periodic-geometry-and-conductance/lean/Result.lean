import Bounds
import Tail
import Mathlib.Data.Real.Archimedean

/- An infinite positive series is described by upper bounds for all its
   partial sums.  Taking the infimum of feasible bounds optimizes over the
   voltage and the bound together.  This definition needs no choice of a
   minimizing potential. -/
noncomputable section
namespace CrystalPDD.Power

def partialPower (U : Pattern) (m : ℕ) (q : ℝ) (v : Voltage) (N : ℕ) :=
  energy (short U m) m q v + tail U m q v N

def feasible (U : Pattern) (m : ℕ) (q : ℝ) : Set ℝ :=
  {b | ∃ v : Voltage, ∀ N, partialPower U m q v N ≤ b}

/-- Conductance for weights q^n at squared length n, divided by q^m. -/
def scaled (U : Pattern) (m : ℕ) (q : ℝ) : ℝ := sInf (feasible U m q)

def KA (q : ℝ) := q^49 * scaled S 49 q
def KB (q : ℝ) := q^52 * scaled T 52 q

private theorem enclose (U : Pattern) (m : ℕ) (q : ℝ) (hq : 0 < q ∧ q ≤ 1/32)
    (hm : 49 ≤ m ∧ m ≤ 52) (v : Voltage) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1)
    (a b : ℝ) (lo : ∀ w, a ≤ energy (short U m) m q w)
    (hi : energy (short U m) m q v = b) :
    a ≤ scaled U m q ∧ scaled U m q ≤ b + 3000000000*q := by
  have hu : b + 3000000000*q ∈ feasible U m q := by
    refine ⟨v, fun n => ?_⟩
    unfold partialPower
    rw [hi]
    exact add_le_add (le_refl b) (tail_le U m q v n hm hq hv)
  have hl : a ∈ lowerBounds (feasible U m q) := by
    rintro r ⟨w, hw⟩
    exact (le_add_of_le_of_nonneg (lo w) (tail_nonneg U m q w 0 hq.1)).trans (hw 0)
  exact ⟨le_csInf ⟨_,hu⟩ hl, csInf_le ⟨a,hl⟩ hu⟩

theorem gaussianA (q : ℝ) (hq : 0 < q ∧ q ≤ 1/32) :
    2/5 - (79/25)*q ≤ scaled S 49 q ∧ scaled S 49 q ≤ 2/5 + 3000000000*q := by
  refine enclose S 49 q hq (by decide) (trial valA 5) ?_ _ _
    (lowerA q ⟨hq.1,hq.2.trans (by norm_num)⟩) (upperA q)
  intro i
  unfold trial valA
  split_ifs <;> norm_num

theorem gaussianB (q : ℝ) (hq : 0 < q ∧ q ≤ 1/32) :
    1 - 15*q ≤ scaled T 52 q ∧ scaled T 52 q ≤ 1 + 3000000000*q := by
  refine enclose T 52 q hq (by decide) (trial valB 1) ?_ _ _
    (lowerB q ⟨hq.1,hq.2.trans (by norm_num)⟩) (upperB q)
  intro i
  unfold trial valB
  split_ifs <;> norm_num

theorem ratio_error (q : ℝ) (h : 0 < q ∧ q ≤ 1/32) :
    0 < KB q ∧ 0 < KA q ∧
    |q^3 * (KA q / KB q) - 2/5| ≤ 7000000000*q := by
  have ha := gaussianA q h
  have hb := gaussianB q h
  have p := h.1
  have sa : 0 < scaled S 49 q := by linarith [h.2]
  have sb : 1/2 ≤ scaled T 52 q := by linarith [h.2]
  have sp : 0 < scaled T 52 q := by linarith
  have ident : q^3 * (KA q / KB q) = scaled S 49 q / scaled T 52 q := by
    unfold KA KB
    rw [← mul_div_assoc, ← mul_assoc, ← pow_add]
    exact mul_div_mul_left _ _ (pow_ne_zero 52 p.ne')
  have bound := mul_le_mul_of_nonneg_left sb p.le
  refine ⟨mul_pos (pow_pos p _) sp, mul_pos (pow_pos p _) sa, ?_⟩
  rw [ident, abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ sp, div_le_iff₀ sp]
  constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2, bound, p]

/-- A concrete choice of the common decay parameter beats any positive target. -/
theorem arbitrarily_large (M : ℝ) (hM : 0 < M) :
    ∃ q : ℝ, 0 < q ∧ q ≤ 1/32 ∧ 0 < KB q ∧ M < KA q / KB q := by
  let q : ℝ := 1/(3000000032 + 10*M)
  have p : 0 < q := by unfold q; positivity
  have eq : q * (3000000032 + 10*M) = 1 := by
    unfold q
    exact one_div_mul_cancel (by positivity)
  have mp := mul_pos hM p
  have h : 0 < q ∧ q ≤ 1/32 := ⟨p,by linarith only [p,mp,eq]⟩
  have ha : 1/4 < scaled S 49 q := by linarith [(gaussianA q h).1, h.2]
  have hb : scaled T 52 q ≤ 2 := by linarith only [(gaussianB q h).2,eq,mp,p]
  have h3 : q^3 ≤ q := by
    simpa using pow_le_pow_of_le_one p.le (show q ≤ 1 by linarith [h.2]) (show 1 ≤ 3 by decide)
  have hm : M * (q^3 * scaled T 52 q) < scaled S 49 q := by
    have hprod := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hb (pow_pos p 3).le).trans
        (mul_le_mul_of_nonneg_right h3 (by norm_num : (0:ℝ) ≤ 2))) hM.le
    linarith only [hprod, eq, p, ha]
  have b := (ratio_error q h).1
  refine ⟨q, h.1, h.2, b, (lt_div_iff₀ b).mpr ?_⟩
  unfold KA KB
  calc
    M * (q ^ 52 * scaled T 52 q) = q^49 * (M * (q^3 * scaled T 52 q)) := by ring
    _ < q^49 * scaled S 49 q := mul_lt_mul_of_pos_left hm (pow_pos p _)

#print axioms gaussianA
#print axioms gaussianB
#print axioms ratio_error
#print axioms arbitrarily_large

end CrystalPDD.Power
end

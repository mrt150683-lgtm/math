import ObliquePower
import ObliqueTail
import Sharp
import Mathlib.Data.Real.Archimedean

/- The horizontal potential increases by one under (24,12) and by zero
   under (0,36). The same cell voltage is used in every partial sum. -/
noncomputable section
namespace CrystalPDD.ObliqueCert

def feasible (rev : Bool) (m : ℕ) (q : ℝ) : Set ℝ :=
  {b | ∃ v : ℕ → ℝ, ∀ N, energy (short rev) m q v + tail rev m q v N ≤ b}

def scaled (rev : Bool) (m : ℕ) (q : ℝ) := sInf (feasible rev m q)
def KS (q : ℝ) := q^9 * scaled false 9 q
def KQ (q : ℝ) := q^8 * scaled true 8 q

private theorem bounds (rev : Bool) (m : ℕ) (h b : ℤ) (q : ℝ)
    (cert : Cert (short rev) (trial rev) m h b) (hm : m ≤ 9)
    (hq : 0 < q ∧ q ≤ 1/32) :
    (h : ℝ) - q*b ≤ scaled rev m q ∧ scaled rev m q ≤ h + 60000000*q := by
  have hw : ∀ i, 0 ≤ (trial rev i : ℝ) ∧ (trial rev i : ℝ) ≤ 1 := by
    intro i
    rcases trial_range rev i with a | a <;> simp [a]
  have hu : (h:ℝ) + 60000000*q ∈ feasible rev m q := by
    refine ⟨fun i => (trial rev i : ℝ), fun n => ?_⟩
    rw [upper cert]
    exact add_le_add (le_refl _) (tail_le rev m q _ n hm hq hw)
  have hl : (h : ℝ) - q*b ∈ lowerBounds (feasible rev m q) := by
    rintro r ⟨w, hr⟩
    have lo := lower cert q w hq.1 (by linarith [hq.2])
    exact (le_add_of_le_of_nonneg lo (tail_nonneg rev m q w 0 hq.1)).trans (hr 0)
  exact ⟨le_csInf ⟨_,hu⟩ hl, csInf_le ⟨_,hl⟩ hu⟩

theorem boundsS (q : ℝ) (hq : 0 < q ∧ q ≤ 1/32) :
    8 - 454*q ≤ scaled false 9 q ∧ scaled false 9 q ≤ 8 + 60000000*q := by
  simpa [mul_comm q] using bounds false 9 8 454 q certS (by decide) hq

theorem boundsQ (q : ℝ) (hq : 0 < q ∧ q ≤ 1/32) :
    1 - 29*q ≤ scaled true 8 q ∧ scaled true 8 q ≤ 1 + 60000000*q := by
  simpa [mul_comm q] using bounds true 8 1 29 q certQ (by decide) hq

theorem asymptotic (q : ℝ) (h : 0 < q ∧ q ≤ 1/1024) :
    0 < KS q ∧ 0 < KQ q ∧ |q * (KQ q / KS q) - 1/8| ≤ 10000000*q := by
  have hq : 0 < q ∧ q ≤ 1/32 := ⟨h.1, by linarith [h.2]⟩
  have ha := boundsS q hq
  have hb := boundsQ q hq
  have p := h.1
  have sa : 7 ≤ scaled false 9 q := by linarith [h.2]
  have hs : 0 < scaled false 9 q := by linarith
  have ht : 0 < scaled true 8 q := by linarith [h.2]
  have ident : q * (KQ q / KS q) = scaled true 8 q / scaled false 9 q := by
    unfold KQ KS
    rw [← mul_div_assoc, ← mul_assoc, ← pow_succ']
    exact mul_div_mul_left _ _ (pow_ne_zero 9 p.ne')
  have bound := mul_le_mul_of_nonneg_left sa p.le
  refine ⟨mul_pos (pow_pos p _) hs, mul_pos (pow_pos p _) ht, ?_⟩
  rw [ident, abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hs, div_le_iff₀ hs]
  constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2, bound, p]

theorem unbounded (M : ℝ) (hM : 0 < M) :
    ∃ q : ℝ, 0 < q ∧ q ≤ 1/1024 ∧ 0 < KS q ∧ M < KQ q / KS q := by
  let q : ℝ := 1/(60000000 + 20*M)
  have p : 0 < q := by unfold q; positivity
  have eq : q * (60000000 + 20*M) = 1 := by
    unfold q
    exact one_div_mul_cancel (by positivity)
  have mp := mul_pos hM p
  have h : 0 < q ∧ q ≤ 1/1024 := ⟨p,by linarith only [p,mp,eq]⟩
  have hq : 0 < q ∧ q ≤ 1/32 := ⟨p,by linarith [h.2]⟩
  have hs : scaled false 9 q ≤ 9 := by linarith only [(boundsS q hq).2,eq,mp]
  have ht : 1/2 < scaled true 8 q := by linarith [(boundsQ q hq).1,h.2]
  have hm : M*q * scaled false 9 q < scaled true 8 q := by
    linarith only [mul_le_mul_of_nonneg_left hs mp.le, eq, ht, p, mp]
  have a := (asymptotic q h).1
  refine ⟨q,p,h.2,a,(lt_div_iff₀ a).mpr ?_⟩
  unfold KS KQ
  calc
    M * (q^9 * scaled false 9 q) = q^8 * (M*q * scaled false 9 q) := by ring
    _ < q^8 * scaled true 8 q := mul_lt_mul_of_pos_left hm (pow_pos p _)

theorem finite_contrast :
    2000000000 < KQ (1/17179869184) / KS (1/17179869184) := by
  have h := (asymptotic (1/17179869184) (by norm_num)).2.2
  rw [abs_le] at h
  linarith only [h.1]

theorem seven_with_contrast :
    (∀ D : List (List ℤ), D.length ≤ 7 → Seven.countMatrix Seven.S D = Seven.countMatrix Seven.T D) ∧
    Seven.octet.Nodup ∧ Seven.octet.length = 8 ∧
    Seven.countMatrix Seven.S (Shapes.matrix Seven.octet) = 1 ∧
    Seven.countMatrix Seven.T (Shapes.matrix Seven.octet) = 0 ∧
    ∀ M : ℝ, 0 < M → ∃ q : ℝ, 0 < q ∧ q ≤ 1/1024 ∧ 0 < KS q ∧ M < KQ q / KS q :=
  ⟨Seven.matrix_seven, Seven.octet_nodup, Seven.octet_length, Seven.eight_frequency.1,
    Seven.eight_frequency.2, unbounded⟩

#print axioms boundsS
#print axioms boundsQ
#print axioms asymptotic
#print axioms unbounded
#print axioms finite_contrast
#print axioms seven_with_contrast
end CrystalPDD.ObliqueCert
end

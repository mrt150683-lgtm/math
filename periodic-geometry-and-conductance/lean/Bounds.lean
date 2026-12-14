import Network

/- Quantitative primal and dual bounds on the low shells.
   These identities use real voltages with a unit horizontal rise. -/
noncomputable section
namespace CrystalPDD.Power

private theorem pointwise (x j c r : ℝ) (hr : 0 < r) :
    2*c*(j*x) - c^2*(j^2*r) ≤ x^2 / r := by
  rw [le_div_iff₀ hr]
  nlinarith only [sq_nonneg (x - c*j*r)]

private theorem dual (l : List Edge) (m g : ℕ) (j : Edge → ℕ) (q c : ℝ) (v : Voltage)
    (hq : 0 < q) (hq' : q ≤ 1) (hg : ∀ e ∈ l, r2 e ≠ m → g ≤ m-r2 e) :
    2*c*(l.map fun e => (j e:ℝ) * dropV v e).sum -
    c^2*((total l (high m j):ℝ) + q^g*(total l (low m j):ℝ)) ≤ energy l m q v := by
  unfold energy total
  induction l with
  | nil => simp
  | cons e l ih =>
    have hle := hg e (List.mem_cons_self ..)
    have aux := ih (fun z hz => hg z (List.mem_cons_of_mem e hz))
    have hp := pointwise (dropV v e) (j e) c (q^(m-r2 e)) (by positivity)
    have he : (j e:ℝ)^2 * q^(m-r2 e) ≤ (high m j e:ℝ) + q^g*(low m j e:ℝ) := by
      by_cases hh : r2 e = m
      · simp [high,low,hh]
      · have h2 : q^(m-r2 e) ≤ q^g :=
          pow_le_pow_of_le_one hq.le hq' (hle hh)
        simp only [low, high, if_neg hh, Nat.cast_zero, Nat.cast_pow, zero_add]
        rw [mul_comm (q^g)]
        exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    linarith only [hp,aux,mul_le_mul_of_nonneg_left he (sq_nonneg c)]

/-- A separation of g in squared lengths saves a factor of q^g on every
    subcritical edge of the dual energy. -/
theorem lower_gap {l : List Edge} {m s a b g : ℕ} {j : Edge → ℕ}
    (h : FlowCert l m j s a b) (q c : ℝ) (v : Voltage) (hq : 0 < q) (hq' : q ≤ 1)
    (hg : ∀ e ∈ l, r2 e ≠ m → g ≤ m-r2 e) :
    2*c*(s:ℝ) - c^2*((a:ℝ) + q^g*(b:ℝ)) ≤ energy l m q v := by
  have r := dual l m g j q c v hq hq' hg
  rwa [sum_drop h, h.2.2.1, h.2.2.2.1] at r

theorem lower {l : List Edge} {m s a b : ℕ} {j : Edge → ℕ}
    (h : FlowCert l m j s a b) (q c : ℝ) (v : Voltage) (hq : 0 < q) (hq' : q ≤ 1) :
    2*c*(s:ℝ) - c^2*((a:ℝ) + q*(b:ℝ)) ≤ energy l m q v := by
  have hm := List.all_eq_true.mp h.2.2.2.2
  have gap : ∀ e ∈ l, r2 e ≠ m → 1 ≤ m-r2 e := by
    intro e he hn
    have := of_decide_eq_true (hm e he)
    omega
  simpa only [pow_one] using lower_gap h q c v hq hq' gap

theorem upper {l : List Edge} {m p a : ℕ} {v : ℕ → ℕ}
    (h : TrialCert l m v p a) (q : ℝ) (hp : 0 < p) :
    energy l m q (trial v p) = (a:ℝ) / (p:ℝ)^2 := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have he (e : Edge) (he : e ∈ l) :
      (dropV (trial v p) e)^2 / q^(m-r2 e) = (1/(p:ℝ)^2) * ((jump v p e ^ 2:ℕ):ℝ) := by
    have h0 := List.all_eq_true.mp h.2 e he
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h0
    have hj : dropV (trial v p) e = (jump v p e:ℝ) / p := by
      unfold dropV trial jump
      rw [Nat.cast_sub h0.1, Nat.cast_add, Nat.cast_mul]
      field_simp
      ring
    rw [hj, Nat.cast_pow, div_pow]
    rcases h0.2 with r | r
    · rw [r, Nat.sub_self, pow_zero, div_one]
      ring
    · simp [r]
  unfold energy
  rw [List.map_congr_left he, List.sum_map_mul_left, tsum_cast, h.1]
  ring

theorem lowerA (q : ℝ) (h : 0 < q ∧ q ≤ 1) (v : Voltage) :
    2/5 - (79/25)*q ≤ energy (short S 49) 49 q v := by
  have t := lower certA.1 q (1/5) v h.1 h.2
  norm_num at t
  linarith only [t]

theorem lowerB (q : ℝ) (h : 0 < q ∧ q ≤ 1) (v : Voltage) :
    1 - 15*q ≤ energy (short T 52) 52 q v := by
  have t := lower certB.1 q 1 v h.1 h.2
  norm_num at t
  linarith only [t]

theorem upperA (q : ℝ) : energy (short S 49) 49 q (trial valA 5) = 2/5 := by
  rw [upper certA.2 q (by decide)]
  norm_num
theorem upperB (q : ℝ) : energy (short T 52) 52 q (trial valB 1) = 1 := by
  rw [upper certB.2 q (by decide)]
  norm_num

#print axioms lower_gap
#print axioms lowerA
#print axioms lowerB
#print axioms upperA
#print axioms upperB
end CrystalPDD.Power
end

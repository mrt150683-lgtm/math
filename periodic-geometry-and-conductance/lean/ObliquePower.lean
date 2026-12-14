import ObliqueCert
import Network

/- A signed circulation supplies a lower bound for every real voltage.
   Orient edges by lexicographically positive displacement. -/
noncomputable section
namespace CrystalPDD.ObliqueCert

def dropV (v : ℕ → ℝ) (e : Edge) : ℝ := v e.dst + (e.wind : ℝ) - v e.src
def energy (l : List Edge) (m : ℕ) (q : ℝ) (v : ℕ → ℝ) : ℝ :=
  (l.map fun e => (dropV v e)^2 / q^(m-e.n)).sum

private theorem circulate (l : List Edge) (v : ℕ → ℝ) :
    (l.map fun e => (e.flow : ℝ) * dropV v e).sum =
    ((l.map fun e => e.flow*(e.wind : ℤ)).sum : ℤ) +
    ((ends l false).map v).sum - ((ends l true).map v).sum := by
  induction l with
  | nil => simp [ends]
  | cons e l ih =>
    have hi : (e.flow : ℝ) = (e.flow.toNat : ℝ) - ((-e.flow).toNat : ℝ) := by
      have a : e.flow = (e.flow.toNat : ℤ) - ((-e.flow).toNat : ℤ) := by omega
      exact_mod_cast a
    rw [List.map_cons, List.sum_cons, ih]
    simp only [ends, List.flatMap_cons, List.map_append, List.map_replicate,
      List.sum_append, List.sum_replicate, nsmul_eq_mul, List.map_cons, List.sum_cons,
      Int.cast_add, Int.cast_mul, Int.cast_natCast, Bool.false_eq_true, if_false, if_true,
      dropV]
    rw [hi]
    ring

theorem flow_identity {l : List Edge} {m : ℕ} {h b : ℤ} {w : ℕ → ℤ}
    (c : Cert l w m h b) (v : ℕ → ℝ) :
    (l.map fun e => (e.flow : ℝ) * dropV v e).sum = (h : ℝ) := by
  rw [circulate, c.2.1, (c.1.map v).sum_eq]
  ring

private def high (m : ℕ) (e : Edge) : ℤ := if e.n = m then e.flow^2 else 0
private def low (m : ℕ) (e : Edge) : ℤ := if e.n = m then 0 else e.flow^2

private theorem dual (l : List Edge) (m : ℕ) (q : ℝ) (v : ℕ → ℝ)
    (hq : 0 < q) (hq' : q ≤ 1) (hl : ∀ e ∈ l, e.n ≤ m) :
    2*(l.map fun e => (e.flow:ℝ) * dropV v e).sum -
    (((l.map (high m)).sum : ℤ) + q*((l.map (low m)).sum : ℤ)) ≤ energy l m q v := by
  unfold energy
  induction l with
  | nil => simp
  | cons e l ih =>
    have hn := hl e (List.mem_cons_self ..)
    have aux := ih (fun z hz => hl z (List.mem_cons_of_mem e hz))
    have hr : 0 < q^(m-e.n) := pow_pos hq _
    have hp : 2 * ((e.flow : ℝ)*dropV v e) - (e.flow : ℝ)^2 * q^(m-e.n)
        ≤ (dropV v e)^2 / q^(m-e.n) := by
      rw [le_div_iff₀ hr]
      nlinarith only [sq_nonneg (dropV v e - (e.flow:ℝ)*q^(m-e.n))]
    have he : (e.flow:ℝ)^2 * q^(m-e.n) ≤ (high m e:ℝ) + q*(low m e:ℝ) := by
      by_cases hh : e.n = m
      · simp [high,low,hh]
      · have hq2 : q^(m-e.n) ≤ q := pow_le_of_le_one hq.le hq' (by omega)
        simp only [high,low, if_neg hh, Int.cast_zero, Int.cast_pow, zero_add]
        rw [mul_comm q]
        exact mul_le_mul_of_nonneg_left hq2 (sq_nonneg _)
    simp only [List.map_cons, List.sum_cons, Int.cast_add]
    linarith only [hp, aux, he]

theorem lower {l : List Edge} {m : ℕ} {h b : ℤ} {w : ℕ → ℤ}
    (c : Cert l w m h b) (q : ℝ) (v : ℕ → ℝ) (hq : 0 < q) (hq' : q ≤ 1) :
    (h : ℝ) - q*(b : ℝ) ≤ energy l m q v := by
  have r := dual l m q v hq hq' (fun e he => (c.2.2.2.2.2 e he).1)
  unfold high low at r
  rw [flow_identity c, c.2.2.1, c.2.2.2.1] at r
  linarith only [r]

private theorem trial_cost (l : List Edge) (w : ℕ → ℤ) (q : ℝ) (m : ℕ)
    (hx : ∀ e ∈ l, e.n = m ∨ jump w e = 0) :
    energy l m q (fun p => w p) = ((l.map fun e => (jump w e)^2).sum : ℤ) := by
  unfold energy
  induction l with
  | nil => simp
  | cons e l ih =>
    have hj : dropV (fun p => w p) e = (jump w e : ℝ) := by
      simp [dropV, jump]
    have aux := ih (fun z hz => hx z (List.mem_cons_of_mem e hz))
    simp only [List.map_cons, List.sum_cons, Int.cast_add, aux, hj]
    rcases hx e (List.mem_cons_self ..) with h | h <;> simp [h]

theorem upper {l : List Edge} {m : ℕ} {h b : ℤ} {w : ℕ → ℤ}
    (c : Cert l w m h b) (q : ℝ) :
    energy l m q (fun p => w p) = (h : ℝ) := by
  rw [trial_cost l w q m (fun e he => (c.2.2.2.2.2 e he).2), c.2.2.2.2.1]

#print axioms flow_identity
#print axioms lower
#print axioms upper
end CrystalPDD.ObliqueCert
end

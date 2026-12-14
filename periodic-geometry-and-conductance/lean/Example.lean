import Result

/- Explicit separation at q = 1/32. A gap below 49 improves the current
   bound in S. A different gap above 52 improves the trial bound in T. -/
namespace CrystalPDD.Power
noncomputable section

private theorem gap_A : ∀ e ∈ short S 49, r2 e ≠ 49 → 9 ≤ 49-r2 e := by
  have h : (short S 49).all (fun e => decide (r2 e = 49 ∨ r2 e ≤ 40)) = true := by
    decide +kernel
  intro e he hn
  have := of_decide_eq_true (List.all_eq_true.mp h e he)
  omega

theorem sharp_A (q : ℝ) (h : 0 < q ∧ q ≤ 1/32) :
    2/5 - (79/25)*q^9 ≤ scaled S 49 q := by
  have hv : ∀ i, 0 ≤ trial valA 5 i ∧ trial valA 5 i ≤ 1 := by
    intro i
    unfold trial valA
    split_ifs <;> norm_num
  have hu : 2/5 + 3000000000*q ∈ feasible S 49 q := by
    refine ⟨trial valA 5, fun n => ?_⟩
    unfold partialPower
    rw [upperA]
    exact add_le_add (le_refl _) (tail_le _ _ _ _ n (by decide) h hv)
  refine le_csInf ⟨_,hu⟩ ?_
  rintro r ⟨w,hw⟩
  have low := lower_gap certA.1 q (1/5) w h.1 (h.2.trans (by norm_num)) gap_A
  have full := (le_add_of_le_of_nonneg low (tail_nonneg S 49 q w 0 h.1)).trans (hw 0)
  norm_num at full
  linarith only [full]

/- No displacement in the staggered lattice has squared length 53 to 60.
   A finite check suffices after bounding each coordinate by 7. -/
private theorem gap_B (d t : ℤ) (hd : 0 ≤ d) (ht : t % 14 = (4*d) % 14)
    (hn : d^2 + t^2 ≤ 60) : d^2 + t^2 ≤ 52 := by
  have bound (x y : ℤ) (h : x^2 + y^2 ≤ 60) : -7 ≤ x ∧ x ≤ 7 := by
    constructor
    · by_contra bad
      have h8 : x ≤ -8 := by omega
      nlinarith only [h, sq_nonneg y, h8, sq_nonneg (x+8)]
    · by_contra bad
      have h8 : 8 ≤ x := by omega
      nlinarith only [h, sq_nonneg y, h8, sq_nonneg (x-8)]
  have tab : ∀ i : Fin 8, ∀ j : Fin 15,
      (j.val - 7 : ℤ) % 14 = (4*(i.val : ℤ)) % 14 →
      (i.val : ℤ)^2 + (j.val - 7 : ℤ)^2 ≤ 60 →
      (i.val : ℤ)^2 + (j.val - 7 : ℤ)^2 ≤ 52 := by decide +kernel
  have bd := bound d t hn
  have bt := bound t d (by rw [add_comm]; exact hn)
  have hz := tab ⟨d.toNat,by omega⟩ ⟨(t+7).toNat,by omega⟩
  dsimp only at hz
  rw [Int.toNat_of_nonneg hd, show ((t+7).toNat : ℤ) - 7 = t by omega] at hz
  exact hz ht hn

theorem empty_shell (U : Pattern) (n : ℕ) (v : Voltage) (h : 52 < n ∧ n ≤ 60) :
    shellPower U n v = 0 := by
  unfold shellPower
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun d _ =>
    Finset.sum_eq_zero fun k _ => if_neg ?_
  intro hg
  obtain ⟨_,_,_,ht,hn⟩ := hg
  have hh := gap_B d ((k : ℤ)-n) (by omega) ht (hn.le.trans (by omega))
  omega

private theorem first_eight (U : Pattern) (q : ℝ) (v : Voltage)
    (N : ℕ) (hN : N ≤ 8) : tail U 52 q v N = 0 := by
  unfold tail
  refine Finset.sum_eq_zero fun k hk => ?_
  have := Finset.mem_range.mp hk
  rw [empty_shell _ _ _ (by omega), mul_zero]

private theorem shift_eight (U : Pattern) (q : ℝ) (v : Voltage) (N : ℕ) :
    tail U 52 q v (8+N) = q^8 * tail U 60 q v N := by
  induction N with
  | zero =>
    rw [first_eight _ _ _ _ (by decide)]
    simp [tail]
  | succ n ih =>
    unfold tail at ih ⊢
    rw [Nat.add_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ _ n,
      mul_add, ← mul_assoc (q^8) (q^(n+1)), ← pow_add]
    rw [show 52+1+(8+n) = 60+1+n by omega, Nat.add_assoc]

private theorem tail_after_gap (q : ℝ) (h : 0 < q ∧ q ≤ 1/32) (v : Voltage)
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1) (N : ℕ) :
    tail T 52 q v N ≤ 336*62^4*q^9 := by
  have hp := h.1
  by_cases hN : N ≤ 8
  · rw [first_eight _ _ _ N hN]
    positivity
  rw [show N = 8+(N-8) by omega, shift_eight]
  have hx := tail_general T 60 q v (N-8) h hv
  calc
    q^8 * tail T 60 q v (N-8) ≤ q^8 * (336 * ((60:ℝ)+2)^4 * q) := by
      norm_num at hx
      norm_num
      exact mul_le_mul_of_nonneg_left hx (by positivity)
    _ = 336*62^4*q^9 := by ring

theorem sharp_B (q : ℝ) (h : 0 < q ∧ q ≤ 1/32) :
    scaled T 52 q ≤ 1 + 336*62^4*q^9 := by
  have hl : 1 - 15*q ∈ lowerBounds (feasible T 52 q) := by
    rintro r ⟨w,hw⟩
    have low := lowerB q ⟨h.1,h.2.trans (by norm_num)⟩ w
    exact (le_add_of_le_of_nonneg low (tail_nonneg T 52 q w 0 h.1)).trans (hw 0)
  have hv : ∀ i, 0 ≤ trial valB 1 i ∧ trial valB 1 i ≤ 1 := by
    intro i
    unfold trial valB
    split_ifs <;> norm_num
  refine csInf_le ⟨_,hl⟩ ?_
  refine ⟨trial valB 1, fun n => ?_⟩
  unfold partialPower
  rw [upperB]
  exact add_le_add (le_refl _) (tail_after_gap q h _ hv n)

/-- The common all-pairs conductance law at q = 1/32. -/
theorem ratio_at_32 : 13105 < KA (1/32) / KB (1/32) := by
  have h : (0 : ℝ) < 1/32 ∧ (1 : ℝ)/32 ≤ 1/32 := by norm_num
  have a := sharp_A _ h
  have b := sharp_B _ h
  have gap : 13105 * (1/32 : ℝ)^3 * scaled T 52 (1/32) < scaled S 49 (1/32) := by
    norm_num at a b ⊢
    linarith only [a,b]
  rw [lt_div_iff₀ (ratio_error _ h).1,KA,KB]
  calc
    13105 * ((1/32 : ℝ)^52 * scaled T 52 (1/32)) =
        (1/32 : ℝ)^49 * (13105 * (1/32 : ℝ)^3 * scaled T 52 (1/32)) := by
      rw [show 52 = 49+3 by decide, pow_add]
      ring
    _ < (1/32 : ℝ)^49 * scaled S 49 (1/32) := mul_lt_mul_of_pos_left gap (by positivity)

#print axioms sharp_A
#print axioms empty_shell
#print axioms sharp_B
#print axioms ratio_at_32

end
end CrystalPDD.Power


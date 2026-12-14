import Verify
import Transfer
import Induction

/-!
Theorems about Fork.grundy, the recurrence for n fork arms and no ordinary
arms. The paper justifies its graph interpretation. Here we infer an
unclipped value where the certified entry is strictly below 16.
-/
namespace Fork

private def predicted (n : Nat) :=
  if n%2 = 1 then 4 else if 14 ≤ n ∧ n%4 = 2 then 3 else 7

private def lastTail (n : Nat) :=
  if n%2 = 0 then 1 else if n%4 = 3 then 10 else 16

set_option maxHeartbeats 0 in
/-- Read all positive representatives at 110 and the tails at all
    other handle lengths. The final two comparisons wrap around via
    the reduction inside `table`. -/
private theorem rows : ∀ n : Fin 36,
    (0 < n.val → table digits 0 0 0 n.val 110 = predicted n.val) ∧
    (12 ≤ n.val → table digits 0 0 0 n.val 119 = lastTail n.val) ∧
    (∀ h : Fin 119, h.val ≠ 110 → 12 ≤ n.val →
      table digits 0 0 0 (n.val+2) h.val = table digits 0 0 0 n.val h.val ∧
      table digits 0 0 0 n.val h.val < 16) := by native_decide

private theorem cap_shift (n i : Nat) :
    cap 24 12 (n+i) = cap 24 12 (cap 24 12 n+i) := by
  by_cases hn : n < 24
  · rw [show cap 24 12 n = n from if_pos hn]
  · rw [show cap 24 12 n = 24 + (n-24)%12 from if_neg hn]
    unfold cap
    rw [if_neg (by omega), if_neg (by omega)]
    omega

private theorem project (n i h : Nat) :
    table digits 0 0 0 (n+i) h = table digits 0 0 0 (cap 24 12 n+i) h := by
  simp only [table, reduce, Nat.zero_sub, Nat.sub_zero, Nat.zero_min, cap_shift n i]

private theorem reps (n : Nat) :
    cap 24 12 n < 36 ∧ (0 < n → 0 < cap 24 12 n) ∧ (12 ≤ n → 12 ≤ cap 24 12 n) ∧
    predicted (cap 24 12 n) = predicted n ∧ lastTail (cap 24 12 n) = lastTail n := by
  unfold cap
  split
  · simp_all
    omega
  · have h2 : (24+(n-24)%12)%2 = n%2 := by omega
    have h4 : (24+(n-24)%12)%4 = n%4 := by omega
    have below : 14 ≤ 24+(n-24)%12 := by omega
    have above : 14 ≤ n := by omega
    simp [predicted, lastTail, h2, h4, below, above]
    omega

private theorem read_row (n i h : Nat) (hh : h ≤ 119) :
    min 16 (grundy 0 0 0 (n+i) h) = table digits 0 0 0 (cap 24 12 n+i) h :=
  (from_valid digits (all_valid digits all_checked) 0 0 0 (n+i) h hh).trans (project n i h)

private theorem unclip {x y : Nat} (he : min 16 x = y) (hy : y < 16) : x = y := by omega

/-- The exact Grundy value at handle length 110. -/
theorem formula (n : Nat) (hn : 0 < n) :
    grundy 0 0 0 n 110 = if n%2 = 1 then 4 else if 14 ≤ n ∧ n%4 = 2 then 3 else 7 := by
  obtain ⟨hb,hp,_,he,_⟩ := reps n
  have hr := (rows ⟨_,hb⟩).1 (hp hn)
  apply unclip ((read_row n 0 110 (by decide)).trans (hr.trans he))
  unfold predicted
  repeat' first | omega | split

/-- Characterization of every positive period k and starting point N.
    The least period is four, and the earliest onset is eleven. -/
theorem periods_iff (N k : Nat) (hk : 0 < k) :
    (∀ n, N ≤ n → grundy 0 0 0 (n+k) 110 = grundy 0 0 0 n 110) ↔
      11 ≤ N ∧ k%4 = 0 := by
  constructor
  · intro h
    have hd : k%4 = 0 := by
      have hw := h (4*N+14) (by omega)
      rw [formula (4*N+14+k) (by omega), formula (4*N+14) (by omega),
          if_neg (show (4*N+14)%2 ≠ 1 by omega),
          if_pos (show 14 ≤ 4*N+14 ∧ (4*N+14)%4 = 2 by omega)] at hw
      split at hw <;> first | omega | (split at hw <;> omega)
    refine ⟨?_, hd⟩
    by_cases hs : N ≤ 10
    · have hw := h 10 hs
      rw [formula (10+k) (by omega), formula 10 (by decide),
          if_neg (show (10+k)%2 ≠ 1 by omega),
          if_pos (show 14 ≤ 10+k ∧ (10+k)%4 = 2 by omega)] at hw
      simp at hw
    · omega
  · rintro ⟨hN,hk4⟩ n hn
    rw [formula (n+k) (by omega), formula n (by omega),
        show (n+k)%2 = n%2 by omega, show (n+k)%4 = n%4 by omega]
    have ht : (14 ≤ n+k ∧ n%4 = 2) ↔ (14 ≤ n ∧ n%4 = 2) := by omega
    simp only [ht]

theorem no_period_two :
    ¬ ∃ N, ∀ n, N ≤ n → grundy 0 0 0 (n+2) 110 = grundy 0 0 0 n 110 := by
  rintro ⟨N,h⟩
  have := ((periods_iff N 2 (by decide)).mp h).2
  omega

theorem period_four (n : Nat) (hn : 11 ≤ n) :
    grundy 0 0 0 (n+4) 110 = grundy 0 0 0 n 110 :=
  (periods_iff 11 4 (by decide)).mpr (by decide) n hn

/-- Every other handle length below 119 has a two-step repetition
    starting no later than n = 12. -/
theorem other_handles (h n : Nat) (hh : h < 119) (ne : h ≠ 110) (hn : 12 ≤ n) :
    grundy 0 0 0 (n+2) h = grundy 0 0 0 n h := by
  obtain ⟨hb,_,ht,_,_⟩ := reps n
  obtain ⟨he,hl⟩ := (rows ⟨_,hb⟩).2.2 ⟨h,hh⟩ ne (ht hn)
  exact (unclip ((read_row n 2 h (by omega)).trans he) hl).trans
    (unclip (read_row n 0 h (by omega)) hl).symm

/-- At 119 an entry 16 is only a lower bound for the true value. -/
theorem clipped_119 (n : Nat) (hn : 12 ≤ n) :
    min 16 (grundy 0 0 0 n 119) = if n%2 = 0 then 1 else if n%4 = 3 then 10 else 16 := by
  obtain ⟨hb,_,ht,_,he⟩ := reps n
  have hr := (rows ⟨_,hb⟩).2.1 (ht hn)
  exact (read_row n 0 119 (by decide)).trans (hr.trans he)

theorem no_period_two_119 :
    ¬ ∃ N, ∀ n, N ≤ n → grundy 0 0 0 (n+2) 119 = grundy 0 0 0 n 119 := by
  rintro ⟨N,h⟩
  have hw := congrArg (min 16) (h (4*N+15) (by omega))
  rw [clipped_119 (4*N+15+2) (by omega), clipped_119 (4*N+15) (by omega),
      if_neg (show (4*N+15+2)%2 ≠ 0 by omega),
      if_neg (show (4*N+15+2)%4 ≠ 3 by omega),
      if_neg (show (4*N+15)%2 ≠ 0 by omega),
      if_pos (show (4*N+15)%4 = 3 by omega)] at hw
  omega

/-- This also identifies 110 as the first exceptional handle length. -/
theorem exceptions_iff (h : Nat) (hh : h ≤ 119) :
    (¬ ∃ N, ∀ n, N ≤ n → grundy 0 0 0 (n+2) h = grundy 0 0 0 n h) ↔
      h = 110 ∨ h = 119 := by
  constructor
  · intro fail
    by_cases h₁ : h = 110
    · exact Or.inl h₁
    by_cases h₂ : h = 119
    · exact Or.inr h₂
    exact (fail ⟨12,fun n hn => other_handles h n (by omega) h₁ hn⟩).elim
  · rintro (rfl | rfl)
    · exact no_period_two
    · exact no_period_two_119

#print axioms formula
#print axioms periods_iff
#print axioms no_period_two
#print axioms exceptions_iff

end Fork

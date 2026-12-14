import Spec
import Binary

namespace Runs

private theorem sum_last (U : List Nat) (q : Nat) : (U ++ [q]).sum = U.sum + q := by
  induction U with
  | nil => simp
  | cons a U ih => simp [ih, Nat.add_assoc]

/-- The target is nondecreasing starting at length two. The singleton
    value is larger than the value at two. -/
theorem target_mono {m n : Nat} (hm : 2 ≤ m) (hle : m ≤ n) :
    target m ≤ target n := by
  induction hle with
  | refl => exact Nat.le_refl _
  | @step k hk ih =>
    apply Nat.le_trans ih
    have lower := Nat.le_trans hm hk
    by_cases h : k ≤ 5
    · have : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
    · rw [target, if_neg h, target, if_neg (by omega)]
      omega

/-- Each additional entry raises the target by at least two from
    length three onwards. At length two the first increment is zero. -/
theorem target_shift {m n d : Nat} (hm : 2 ≤ m) (hd : d = 0 ∨ 3 ≤ m)
    (hle : m + d ≤ n) : target m + 2*d ≤ target n := by
  apply Nat.le_trans _ (target_mono (by omega) hle)
  clear hle
  rcases hd with rfl | hd
  · simp
  induction d with
  | zero => simp
  | succ d ih =>
    have rise : target (m+d) + 2 ≤ target (m+d+1) := by
      by_cases h : m+d ≤ 5
      · have : m+d = 3 ∨ m+d = 4 ∨ m+d = 5 := by omega
        rcases this with e | e | e <;> rw [e] <;> decide
      · rw [target, if_neg h, target, if_neg (by omega)]
        omega
    rw [← Nat.add_assoc m d 1]
    omega

theorem target_lower (n : Nat) : 3*n - 18 ≤ target n := by
  rw [target]
  split <;> omega

/-- At closure the seed's last run either has its initial length,
    grows once from the preceding run's length, or grows to that length.
    In the last case the cost is largest at initial length one. -/
theorem cases_suffice (h : ∀ V : List Nat, (∀ a ∈ V, 0 < a) → CasesBound V)
    (V : List Nat) (t : Nat) (pos : ∀ a ∈ V, 0 < a) (ht : 0 < t)
    (hn : 2 ≤ V.sum + t) : OpenBound V t (target (V.sum+t)) := by
  intro r w close chain
  rcases close with rfl | ⟨early, diff⟩
  · simpa only [Nat.zero_add] using (h V pos).1 t w ht hn chain
  have hr : 0 < r := by
    apply Nat.pos_of_ne_zero
    intro he
    exact diff (by rw [he, Nat.add_zero])
  by_cases he : V.getLast? = some t
  · have one : r = 1 := by
      apply Decidable.byContradiction
      intro hne
      have off (i : Nat) (hi : 0 < i) : V.getLast? ≠ some (t+i) := by
        rw [he]
        exact fun e => by have := Option.some.inj e; omega
      exact diff ((exceptional (off r hr) (off 1 (by decide))).trans (early 1 (by omega)))
    subst r
    have := (h V pos).2.1 t w ht he (Ne.symm diff) chain
    omega
  · have last : V.getLast? = some (t+r) := by
      apply Decidable.byContradiction
      exact fun hne => diff (exceptional hne he)
    have off : V.getLast? ≠ some 1 := by
      rw [last]
      exact fun e => by have := Option.some.inj e; omega
    have test : R (V ++ [t+r]) ≠ R (V ++ [1]) :=
      fun e => diff (e.trans (exceptional off he))
    obtain ⟨U,rfl⟩ := List.getLast?_eq_some_iff.mp last
    have hc := (h U (List.forall_mem_append.mp pos).1).2.2 (t+r) w (by omega) test chain
    rw [sum_last]
    have mono := target_mono (m := U.sum + (t+r) + 1) (n := U.sum + (t+r) + t)
      (by omega) (by omega)
    omega

end Runs

import Base

namespace Runs

/-- Count runs against twice the excess over the all-ones list. A leading
    one can account for one extra run. On changing from one to another
    symbol that extra allowance disappears. -/
private theorem scan_floor (a n : Nat) (xs : List Nat) (ha : 0 < a)
    (pos : ∀ b ∈ xs, 0 < b) :
    2 * (xs.length + 1) + (scan a n xs).length ≤
      2 * (a + xs.sum) + (if a = 1 then 1 else 0) := by
  induction xs generalizing a n with
  | nil =>
    simp only [List.length_nil, List.sum_nil, scan, List.length_cons]
    split <;> omega
  | cons b xs ih =>
    obtain ⟨hb,rest⟩ := List.forall_mem_cons.mp pos
    simp only [List.length_cons, List.sum_cons, scan]
    by_cases eq : a = b
    · rw [if_pos eq, eq]
      have := ih b (n+1) hb rest
      omega
    · rw [if_neg eq, List.length_cons]
      have step := ih b 1 hb rest
      split at step <;> split <;> omega

/-- Each disjoint pair of consecutive runs has distinct positive symbols.
    At least one contributes an excess of one over its length. -/
theorem profile_floor (V : List Nat) (pos : ∀ a ∈ V, 0 < a) :
    (L V).sum + (L V).length / 2 ≤ V.sum := by
  rw [L_sum]
  cases V with
  | nil => simp
  | cons a xs =>
    obtain ⟨ha,rest⟩ := List.forall_mem_cons.mp pos
    have step := scan_floor a 1 xs ha rest
    rw [L, List.length_cons, List.sum_cons]
    split at step <;> omega

end Runs

import Low

namespace Fork

/-- Cached path values, checked against the recurrence below. -/
private def pathCache : Array Nat :=
  #[0, 1, 1, 2, 0, 3, 1, 1, 0, 3, 3, 2, 2, 4, 0, 5, 2, 2, 3, 3,
    0, 1, 1, 3, 0, 2, 1, 1, 0, 4, 5, 2, 7, 4, 0, 1, 1, 2, 0, 3,
    1, 1, 0, 3, 3, 2, 2, 4, 4, 5, 5, 2, 3, 3, 0, 1, 1, 3, 0, 2,
    1, 1, 0, 4, 5, 3, 7, 4, 8, 1, 1, 2, 0, 3, 1, 1, 0, 3, 3, 2,
    2, 4, 4, 5, 5, 9, 3, 3, 0, 1, 1, 3, 0, 2, 1, 1, 0, 4, 5, 3,
    7, 4, 8, 1, 1, 2, 0, 3, 1, 1, 0, 3, 3, 2, 2, 4, 4, 5, 5, 9]

/-- Zero-based position i leaves subpaths on i−1 and n−i−2 vertices.
Natural subtraction implements the two endpoint cases. -/
def pathOpts (p : Nat → Nat) (n : Nat) : List Nat :=
  (List.range n).map fun i => p (i-1) ^^^ p (n-i-2)

private def entry (xs : Array Nat) (i : Nat) : Nat := xs[i]?.getD 0

/-- Append one mex for each additional length. -/
private def extendPaths : Nat → Array Nat
  | 0 => pathCache
  | k+1 =>
    let xs := extendPaths k
    xs.push (mex (pathOpts (entry xs) (120+k)))

/-- Path value for every length. For n ≤ 119 this is a single cached lookup. -/
def path (n : Nat) : Nat := entry (extendPaths (n-119)) n

private theorem extend_size (k : Nat) : (extendPaths k).size = 120 + k := by
  induction k with
  | zero => decide +kernel
  | succ k ih => simp [extendPaths, ih, Nat.add_assoc]

private theorem entry_stable {i k : Nat} (hi : i < 120 + k) :
    entry (extendPaths k) i = path i := by
  unfold path
  have h : i - 119 ≤ k := by omega
  induction h with
  | refl => rfl
  | @step k hk ih =>
    have h' : i - 119 ≤ k := hk
    unfold entry
    rw [extendPaths, Array.getElem?_push, if_neg (by rw [extend_size]; omega)]
    exact ih (by omega)

private theorem opts_congr {n : Nat} {p q : Nat → Nat}
    (h : ∀ i, i < n → p i = q i) : pathOpts p n = pathOpts q n := by
  apply List.map_congr_left
  intro i hi
  have := List.mem_range.mp hi
  rw [h (i-1) (by omega), h (n-i-2) (by omega)]

/- In the kernel it is faster to read four bits per entry than to traverse
   the array for both subpaths of every move. Check the encoding as well. -/
private def packed (n : Nat) : Nat :=
  (0x955442233011302118473540112031103395544223301130211847354011203110332554422330113021104725401120311033225042233011302110 >>> (n*4)) % 16

private theorem packed_eq {n : Nat} (hn : n ≤ 119) : path n = packed n := by
  have check : (List.range 120).all (fun k => path k == packed k) = true := by
    decide +kernel
  exact eq_of_beq (List.all_eq_true.mp check n (List.mem_range.mpr (by omega)))

theorem path_low {n : Nat} (hn : n ≤ 119) : path n < 16 := by
  rw [packed_eq hn]
  exact Nat.mod_lt _ (by decide)

theorem path_eq {n : Nat} (hn : n ≤ 119) : path n = mex (pathOpts path n) := by
  have check : (List.range 120).all (fun k => test (packed k) (pathOpts packed k)) = true := by
    decide +kernel
  have h := List.all_eq_true.mp check n (List.mem_range.mpr (by omega))
  rw [packed_eq hn, opts_congr (q := packed) (fun _ hi => packed_eq (by omega))]
  exact (test_exact h (Nat.mod_lt _ (by decide))).symm

/-- The cache satisfies the same recurrence as every subsequent entry. -/
theorem path_recurrence (n : Nat) : path n = mex (pathOpts path n) := by
  by_cases hn : n ≤ 119
  · exact path_eq hn
  obtain ⟨k, rfl⟩ : ∃ k, n = 120 + k := ⟨n - 120, by omega⟩
  have he : pathOpts (entry (extendPaths k)) (120+k) = pathOpts path (120+k) :=
    opts_congr (fun _ hi => entry_stable hi)
  rw [← he]
  unfold path entry
  rw [show 120 + k - 119 = k + 1 by omega, extendPaths, Array.getElem?_push,
    if_pos (extend_size k).symm]
  rfl

end Fork

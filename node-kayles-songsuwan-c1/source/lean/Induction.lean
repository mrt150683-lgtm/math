import Core

namespace Fork

private theorem join {l l' r r' : List Nat} (hl : l = l') (hr : r = r') :
    l ++ r = l' ++ r' := by rw [hl,hr]

/-- A table satisfying the local equations gives the clipped exact value
    whenever the evaluation has more fuel than the remaining weight. -/
private theorem fuel_valid (t : ByteArray)
    (hv : ∀ a b c d h, h ≤ 119 → valid t a b c d h = true)
    (n a b c d h : Nat) (hh : h ≤ 119) (hn : weight a b c d h < n) :
    min 16 (eval n a b c d h) = table t a b c d h := by
  induction n generalizing a b c d h with
  | zero => omega
  | succ n ih =>
    rw [eval]
    apply test_sound (hv a b c d h hh)
    have step (i j k l r : Nat) (hr : r ≤ 119) (hw : weight i j k l r < n) :
        min 16 (table t i j k l r) = min 16 (eval n i j k l r) := by
      rw [← ih i j k l r hr hw, ← Nat.min_assoc, Nat.min_self]
    unfold weight at hn step
    simp only [opts, List.map_append]
    refine join (join (join (join rfl ?_) ?_) ?_) ?_
    · split
      · simp only [List.map_cons, List.map_nil, step a (b-1) c d h hh (by omega)]
      · rfl
    · split
      · simp only [List.map_cons, List.map_nil, step a b (c-1) d h hh (by omega),
          step (a+1) b (c-1) d h hh (by omega)]
      · rfl
    · split
      · simp only [List.map_cons, List.map_nil,
          xor_low (step a b c (d-1) h hh (by omega)) (by decide : 2 < 16),
          step (a+1) b c (d-1) h hh (by omega),
          step a (b+1) c (d-1) h hh (by omega),
          xor_low (step a b (c+1) (d-1) h hh (by omega)) (by decide : 1 < 16)]
      · rfl
    · rw [List.map_map, List.map_map]
      apply List.map_congr_left
      intro r mem
      have hr := List.mem_range.mp mem
      exact xor_low (step a b c d r (by omega) (by omega)) (path_low (by omega))

theorem from_valid (t : ByteArray)
    (hv : ∀ a b c d h, h ≤ 119 → valid t a b c d h = true)
    (a b c d h : Nat) (hh : h ≤ 119) :
    min 16 (grundy a b c d h) = table t a b c d h :=
  fuel_valid t hv (weight a b c d h + 1) a b c d h hh (Nat.lt_succ_self _)

end Fork

import Result

/-! Recover two exact mex values at the clipping threshold by counting
    large options with multiplicity. -/
namespace Fork

def onlySmall (a b c d h : Nat) : Bool :=
  (opts (table digits) a b c d h).all fun x => x < 16

def onlyOne (n : Nat) : Bool :=
  ((opts (table digits) 0 0 0 n 119).filter fun x => 16 ≤ x).length == 1

private theorem append_eq {l l' r r' : List Nat} (hl : l = l') (hr : r = r') :
    l ++ r = l' ++ r' := by rw [hl, hr]

/-- Compare option lists after either exact evaluation or clipping. -/
private theorem compare_opts (p : Nat → Nat)
    (xorp : ∀ {x y z}, p x = p y → z < 16 → p (x ^^^ z) = p (y ^^^ z))
    (f g : Val) (a b c d h : Nat) (hh : h ≤ 119)
    (step : ∀ i j k l r, r ≤ 119 → weight i j k l r < weight a b c d h →
      p (f i j k l r) = p (g i j k l r)) :
    (opts f a b c d h).map p = (opts g a b c d h).map p := by
  unfold weight at step
  simp only [opts, List.map_append]
  refine append_eq (append_eq (append_eq (append_eq rfl ?_) ?_) ?_) ?_
  · split
    · simp only [List.map_cons, List.map_nil, step a (b-1) c d h hh (by omega)]
    · rfl
  · split
    · simp only [List.map_cons, List.map_nil, step a b (c-1) d h hh (by omega),
        step (a+1) b (c-1) d h hh (by omega)]
    · rfl
  · split
    · simp only [List.map_cons, List.map_nil,
        xorp (step a b c (d-1) h hh (by omega)) (by decide : 2 < 16),
        step (a+1) b c (d-1) h hh (by omega),
        step a (b+1) c (d-1) h hh (by omega),
        xorp (step a b (c+1) (d-1) h hh (by omega)) (by decide : 1 < 16)]
    · rfl
  · rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro r mem
    have hr := List.mem_range.mp mem
    exact xorp (step a b c d r (by omega) (by omega)) (path_low (by omega))

private theorem opts_eq (f g : Val) (a b c d h : Nat) (hh : h ≤ 119)
    (step : ∀ i j k l r, r ≤ 119 → weight i j k l r < weight a b c d h →
      f i j k l r = g i j k l r) :
    opts f a b c d h = opts g a b c d h := by
  have he := compare_opts id (fun {_ _ z} eq _ => congrArg (fun x => x ^^^ z) eq)
    f g a b c d h hh step
  simpa only [List.map_id] using he

private theorem fuel_stable (n m a b c d h : Nat) (hh : h ≤ 119)
    (hn : weight a b c d h < n) (hm : weight a b c d h < m) :
    eval n a b c d h = eval m a b c d h := by
  induction n generalizing m a b c d h with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [eval, eval]
      apply congrArg mex
      apply opts_eq _ _ _ _ _ _ _ hh
      intro i j k l r hr hw
      exact ih m i j k l r hr (by omega) (by omega)

theorem grundy_eq (a b c d h : Nat) (hh : h ≤ 119) :
    grundy a b c d h = mex (opts grundy a b c d h) := by
  rw [grundy, eval]
  apply congrArg mex
  apply opts_eq _ _ _ _ _ _ _ hh
  intro i j k l r hr hw
  exact fuel_stable _ _ i j k l r hr hw (Nat.lt_succ_self _)

private theorem clipped_opts (a b c d h : Nat) (hh : h ≤ 119) :
    (opts grundy a b c d h).map (min 16) =
      (opts (table digits) a b c d h).map (min 16) := by
  apply compare_opts _ xor_low _ _ _ _ _ _ _ hh
  intro i j k l r hr _
  rw [← from_valid digits (all_valid digits all_checked) i j k l r hr,
      ← Nat.min_assoc, Nat.min_self]

theorem force16 (a b c d h : Nat) (hh : h ≤ 119)
    (ht : table digits a b c d h = 16) (hs : onlySmall a b c d h = true) :
    grundy a b c d h = 16 := by
  have bound := (from_valid digits (all_valid digits all_checked) a b c d h hh).trans ht
  by_cases ne : grundy a b c d h = 16
  · exact ne
  have gt : 16 < grundy a b c d h := by omega
  rw [grundy_eq a b c d h hh] at gt
  have mem := (mex_spec (opts grundy a b c d h)).2 16 gt
  have hc : 16 ∈ (opts grundy a b c d h).map (min 16) :=
    List.mem_map.mpr ⟨16, mem, by decide⟩
  rw [clipped_opts a b c d h hh] at hc
  obtain ⟨x, hx, eq⟩ := List.mem_map.mp hc
  have small := of_decide_eq_true (List.all_eq_true.mp hs x hx)
  omega

private theorem high_count (xs : List Nat) :
    ((xs.map (min 16)).filter fun x => 16 ≤ x).length =
      (xs.filter fun x => 16 ≤ x).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have preserve : 16 ≤ min 16 x ↔ 16 ≤ x := by omega
    by_cases hx : 16 ≤ x <;> simp [List.filter_cons, preserve, hx, ih]

theorem force17 (n : Nat) (hn : 0 < n)
    (ht : table digits 0 0 0 n 119 = 16) (hs : onlyOne n = true)
    (hb : grundy 1 0 0 (n-1) 119 = 16) : grundy 0 0 0 n 119 = 17 := by
  have bound := (from_valid digits (all_valid digits all_checked) 0 0 0 n 119
    (by decide)).trans ht
  have mem : 16 ∈ opts grundy 0 0 0 n 119 := by
    unfold opts
    apply List.mem_append.mpr
    left
    apply List.mem_append.mpr
    right
    rw [if_pos hn]
    exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl hb.symm)))
  have one : ((opts grundy 0 0 0 n 119).filter fun x => 16 ≤ x).length = 1 := by
    rw [← high_count, clipped_opts 0 0 0 n 119 (by decide), high_count]
    exact beq_iff_eq.mp hs
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp one
  have unique (i : Nat) (hi : i ∈ opts grundy 0 0 0 n 119) (ge : 16 ≤ i) :
      i = x := by
    apply List.mem_singleton.mp
    rw [← hx]
    exact List.mem_filter.mpr ⟨hi, decide_eq_true ge⟩
  rw [grundy_eq 0 0 0 n 119 (by decide)] at bound ⊢
  obtain ⟨missing, present⟩ := mex_spec (opts grundy 0 0 0 n 119)
  have ne : mex (opts grundy 0 0 0 n 119) ≠ 16 := fun he => missing (he.symm ▸ mem)
  by_cases bad : mex (opts grundy 0 0 0 n 119) = 17
  · exact bad
  have gt : 17 < mex (opts grundy 0 0 0 n 119) := by omega
  have h16 := unique 16 mem (by decide)
  have h17 := unique 17 (present 17 gt) (by decide)
  omega

end Fork

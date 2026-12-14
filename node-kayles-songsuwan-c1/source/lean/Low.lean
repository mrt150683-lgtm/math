import Std

namespace Fork

private theorem member_le_sum {x : Nat} {xs : List Nat} (h : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | ht
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih ht) (Nat.le_add_left _ _)

private def probe (xs : List Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let y := probe xs n
    if y ∈ xs then y+1 else y

private theorem probe_spec (xs : List Nat) (n : Nat) :
    (probe xs n = n ∨ probe xs n ∉ xs) ∧
    ∀ j, j < probe xs n → j ∈ xs := by
  induction n with
  | zero => simp [probe]
  | succ n ih =>
    by_cases h : probe xs n ∈ xs
    · simp only [probe, if_pos h]
      have he := ih.1.resolve_right (fun hne => hne h)
      refine ⟨Or.inl (congrArg Nat.succ he), ?_⟩
      intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | hj'
      · exact ih.2 j hj'
      · exact hj'.symm ▸ h
    · simp only [probe, if_neg h]
      exact ⟨Or.inr h, ih.2⟩

/-- The least natural number not among the options. -/
def mex (opts : List Nat) : Nat := probe opts (opts.sum+1)

theorem mex_spec (xs : List Nat) :
    mex xs ∉ xs ∧ ∀ j, j < mex xs → j ∈ xs := by
  have h := probe_spec xs (xs.sum+1)
  refine ⟨?_, h.2⟩
  rcases h.1 with he | hne
  · unfold mex
    rw [he]
    exact fun hmem => Nat.not_succ_le_self _ (member_le_sum hmem)
  · exact hne

/-- Check a clipped mex directly, without needing to search above 15. -/
def test (t : Nat) (xs : List Nat) : Bool :=
  decide (t ≤ 16) && (t == 16 || !(xs.contains t)) &&
    (List.range t).all (fun i => xs.contains i)

private theorem mem_low {i : Nat} (hi : i < 16) (xs : List Nat) :
    i ∈ xs.map (min 16) ↔ i ∈ xs := by
  constructor
  · intro h
    obtain ⟨v,hv,eq⟩ := List.mem_map.mp h
    rwa [show i = v by omega]
  · exact fun h => List.mem_map.mpr ⟨i,h, Nat.min_eq_right (by omega)⟩

theorem test_sound {t : Nat} {xs ys : List Nat} (h : test t xs = true)
    (he : xs.map (min 16) = ys.map (min 16)) : min 16 (mex ys) = t := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', List.all_eq_true, List.mem_range, List.contains_iff_mem] at h
  obtain ⟨⟨bound,missing⟩,lower⟩ := h
  have same (i : Nat) (hi : i < 16) : i ∈ xs ↔ i ∈ ys := by
    rw [← mem_low hi, ← mem_low hi ys, he]
  obtain ⟨absent,present⟩ := mex_spec ys
  apply Nat.le_antisymm
  · apply Nat.le_of_not_gt
    intro gt
    have hx := (same t (by omega)).mpr (present t (by omega))
    rcases missing with ht | hn
    · omega
    · rw [List.contains_iff_mem.mpr hx] at hn
      contradiction
  · have ge : t ≤ mex ys := by
      apply Nat.le_of_not_gt
      intro lt
      exact absent ((same _ (by omega)).mp (lower _ lt))
    omega

theorem test_exact {t : Nat} {xs : List Nat} (h : test t xs = true)
    (ht : t < 16) : mex xs = t := by
  have := test_sound h (ys := xs) rfl
  omega

/-- Xor by a value below sixteen leaves the higher bits untouched. -/
theorem xor_low {a b c : Nat} (h : min 16 a = min 16 b) (hc : c < 16) :
    min 16 (a ^^^ c) = min 16 (b ^^^ c) := by
  have keep (x : Nat) : (x ^^^ c) / 16 = x / 16 := by
    have eq : c / 2 / 2 / 2 / 2 = 0 := by omega
    have shift : (x ^^^ c) / 2 / 2 / 2 / 2 = x / 2 / 2 / 2 / 2 := by
      rw [Nat.xor_div_two, Nat.xor_div_two, Nat.xor_div_two, Nat.xor_div_two,
          eq, Nat.xor_zero]
    simpa only [Nat.div_div_eq_div_mul] using shift
  by_cases eq : a = b
  · rw [eq]
  · have ka := keep a
    have kb := keep b
    omega

end Fork

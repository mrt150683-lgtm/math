import Moves

/-!
An infinite chain of completed runs would have a tail over {1, 2} starting
at a change of symbol. We need at most three moves to find this change.
-/

namespace Runs

/-- Any two entries different from the current last entry give the same resistance. -/
theorem exceptional {u : List Nat} {a b : Nat}
    (ha : u.getLast? ≠ some a) (hb : u.getLast? ≠ some b) :
    R (u ++ [a]) = R (u ++ [b]) := by
  cases u with
  | nil => simp
  | cons p us =>
    rw [R_step ((p :: us) ++ [a]) (by simp),
        R_step ((p :: us) ++ [b]) (by simp),
        L_append (u := p :: us) (v := [a]) ha,
        L_append (u := p :: us) (v := [b]) hb, L_single, L_single]

/-- If the first change occurs later than 2 it must repeat the previous length. -/
theorem large_move {u : List Nat} {v : Nat} (h : Move u v) (hv : 2 < v) :
    u.getLast? = some v := by
  apply Decidable.byContradiction
  intro hne
  have early (i : Nat) (hi : 0 < i) (hlt : i < v) : u.getLast? = some i := by
    apply Decidable.byContradiction
    intro hn
    exact h.2.1 ((exceptional hne hn).trans (h.2.2 i hi hlt))
  have he := (early 1 (by decide) (by omega)).symm.trans (early 2 (by decide) hv)
  contradiction

/-- The first and third repetitions already force incompatible requirements
on the run length preceding the open run. -/
theorem no_three {u : List Nat} {a : Nat} (hl : u.getLast? = some a)
    (h₁ : Move u a) (h₃ : Move (u ++ [a] ++ [a]) a) : False := by
  obtain ⟨d,p,b,hb,hd,rfl⟩ := last_run (x := u) (by intro e; simp [e] at hl)
  have hp : p = a := by
    simpa [List.getLast?_append, List.getLast?_replicate, Nat.ne_of_gt hb] using hl
  subst p
  have res (n : Nat) (hn : 0 < n) (hsize : 2 ≤ d.length + n) :
      R (d ++ List.replicate n a) = R (L d ++ [n]) + 1 := by
    rw [R_step _ (by simpa using hsize), L_append, L_rep a hn]
    simpa [List.head?_replicate, Nat.ne_of_gt hn] using hd
  have req (n : Nat) (hn : 0 < n) (hsize : 2 ≤ d.length + n)
      (hm : Move (d ++ List.replicate n a) a) :
      (L d).getLast? = some n ∨ (L d).getLast? = some (n+1) := by
    by_cases h : (L d).getLast? = some n
    · exact Or.inl h
    right
    apply Decidable.byContradiction
    intro h'
    apply hm.2.1
    rw [List.append_assoc, ← List.replicate_succ', res (n+1) (by omega) (by omega),
        res n hn hsize, exceptional h' h]
  rw [List.append_assoc d, ← List.replicate_succ', List.append_assoc,
      ← List.replicate_succ'] at h₃
  have e₃ := req (b+2) (by omega) (by omega) h₃
  have hd' : d ≠ [] := by intro e; simp [e] at e₃
  have e₁ := req b hb (by have := List.length_pos_iff.mpr hd'; omega) h₁
  rcases e₁ with h | h <;> rw [h] at e₃ <;> simp at e₃ <;> omega

private theorem tail_moves {u : List Nat} {f : Nat → Nat}
    (hf : ∀ n, Move (u ++ (List.range n).map f) (f n)) :
    ∀ n, Move (u ++ [f 0] ++ (List.range n).map (f ∘ Nat.succ)) ((f ∘ Nat.succ) n) := by
  intro n
  have h := hf (n+1)
  rw [List.range_succ_eq_map, List.map_cons, List.map_map] at h
  rw [List.append_assoc]
  exact h

private theorem fresh_start {u : List Nat} (hun : u ≠ []) (e : Endless u) :
    ∃ (p : List Nat) (f : Nat → Nat), p ≠ [] ∧ p.getLast? ≠ some (f 0) ∧
      ∀ n, Move (p ++ (List.range n).map f) (f n) := by
  obtain ⟨f,hf⟩ := e
  have ht := tail_moves hf
  have htt := tail_moves ht
  by_cases h : u.getLast? = some (f 0)
  · by_cases h' : f 0 = f 1
    · refine ⟨u ++ [f 0] ++ [f 1], _, by simp, ?_, htt⟩
      have h₁ : Move u (f 0) := by simpa using hf 0
      have h₃ : Move (u ++ [f 0] ++ [f 1]) (f 2) := by simpa using htt 0
      intro he
      have h'' : f 1 = f 2 := by simpa using he
      rw [← h'', ← h'] at h₃
      exact no_three h h₁ h₃
    · exact ⟨u ++ [f 0], _, by simp, by simpa using h', ht⟩
  · exact ⟨u,f,hun,h,hf⟩

theorem binary_start {u : List Nat} (hun : u ≠ []) (e : Endless u) :
    ∃ (p : List Nat) (f : Nat → Nat), p ≠ [] ∧ p.getLast? ≠ some (f 0) ∧
      (∀ n, f n = 1 ∨ f n = 2) ∧ ∀ n, Move (p ++ (List.range n).map f) (f n) := by
  obtain ⟨p,f,hp,hf,hm⟩ := fresh_start hun e
  refine ⟨p,f,hp,hf,?_,hm⟩
  intro n
  induction n with
  | zero =>
    have h : Move p (f 0) := by simpa using hm 0
    have hle : ¬ 2 < f 0 := fun hgt => hf (large_move h hgt)
    have := h.1
    omega
  | succ n ih =>
    have h := hm (n+1)
    have := h.1
    by_cases hgt : 2 < f (n+1)
    · have he : f n = f (n+1) := by
        have hlast := large_move h hgt
        rw [List.range_succ, List.map_append, List.map_singleton,
            ← List.append_assoc, List.getLast?_concat] at hlast
        exact Option.some.inj hlast
      omega
    · omega

end Runs

import Trajectory

/-!
Faye's aabcd{e}6 family. Compute each new run from the two-step profile, then
locate the start of the final constant run using one-based extension numbers.
-/

namespace Runs

/-- A seed of length m+6 with terminal run starting at extension 3m. -/
def family (m : Nat) : List Int :=
  [7,7,8,9,10] ++ List.replicate m 11 ++ [6]

@[simp] theorem family_length (m : Nat) : (family m).length = m+6 := by
  simp [family]

private def Profile (x : List Int) (m t : Nat) : Prop :=
  L x = [2,1,1,1] ++ List.replicate t m

private theorem fresh {α : Type} [DecidableEq α] {x : List α} {a : α} {j : Nat}
    (hd : x.getLast? ≠ some a) (hj : 0 < j) :
    L (x ++ List.replicate j a) = L x ++ [j] := by
  rw [L_append, L_rep a hj]
  simpa [List.head?_replicate, Nat.ne_of_gt hj] using hd

private theorem Profile.more {x : List Int} {m t : Nat} {a : Int}
    (h : Profile x m t) (hm : 0 < m) (hd : x.getLast? ≠ some a) :
    Profile (x ++ List.replicate m a) m (t+1) := by
  unfold Profile at *
  rw [fresh hd hm, h, List.replicate_succ', List.append_assoc]

private theorem twice {x : List Int} {u : List Nat}
    (hu : L x = u) (hlen : 2 ≤ u.length) : R x = R (L u) + 2 := by
  have hlen' := L_length_le x
  rw [hu] at hlen'
  rw [R_step x (by omega), hu, R_step u hlen]

private theorem lengths {m t : Nat} (hm : 1 < m) (ht : 0 < t) :
    L ([2,1,1,1] ++ List.replicate t m) = [1,3,t] := by
  have hd : [2,1,1,1].getLast? ≠ some m := by simp; omega
  rw [fresh hd ht]
  rfl

private theorem Profile.full {x : List Int} {m t : Nat} (h : Profile x m t)
    (hm : 1 < m) (ht : 0 < t) : R x = R [1,3,t] + 2 := by
  unfold Profile at h
  rw [twice h (by simp), lengths hm ht]

private theorem Profile.partialRun {x : List Int} {m t j : Nat} {a : Int}
    (h : Profile x m t) (hm : 1 < m) (ht : 0 < t) (hd : x.getLast? ≠ some a)
    (hj : 0 < j) (hne : j ≠ m) :
    R (x ++ List.replicate j a) = R [1,3,t,1] + 2 := by
  have edge : ([2,1,1,1] ++ List.replicate t m).getLast? ≠ [j].head? := by
    rw [List.getLast?_append, List.getLast?_replicate, if_neg (Nat.ne_of_gt ht)]
    simpa using Ne.symm hne
  unfold Profile at h
  rw [twice (fresh hd hj) (by rw [h]; simp), h, L_append edge, lengths hm ht]
  rfl

/-- A proposed block of identical outputs follows the actual iteration if
    each of its proper prefixes calls for the same next value. -/
private theorem run {x : List Int} {a n : Nat}
    (h : ∀ i, i < n → R (x ++ List.replicate i (Int.ofNat a)) = a) :
    (∀ i, i < n → R (iterateSeed x i) = a) ∧
    iterateSeed x n = x ++ List.replicate n (Int.ofNat a) := by
  have atIndex (i : Nat) (hi : i ≤ n) :
      iterateSeed x i = x ++ List.replicate i (Int.ofNat a) := by
    induction i with
    | zero => simp [iterateSeed]
    | succ i ih =>
      rw [iterateSeed, ih (by omega), h i hi, List.replicate_succ', List.append_assoc]
  exact ⟨fun i hi => by rw [atIndex i (by omega), h i hi], atIndex n (Nat.le_refl _)⟩

private theorem Profile.block {x : List Int} {m t : Nat} (h : Profile x m t)
    (hm : 1 < m) (ht : 0 < t) (a : Nat) (hd : x.getLast? ≠ some (Int.ofNat a))
    (ha : R [1,3,t] + 2 = a) (hb : R [1,3,t,1] + 2 = a) :
    (∀ i, i < m → R (iterateSeed x i) = a) ∧
    iterateSeed x m = x ++ List.replicate m (Int.ofNat a) := by
  apply run
  intro i hi
  by_cases he : i = 0
  · simpa [he] using (h.full hm ht).trans ha
  · exact (h.partialRun hm ht hd (by omega) (by omega)).trans hb

private theorem Profile.final {x : List Int} {m : Nat} (h : Profile x m 4)
    (hm : 1 < m) (hd : x.getLast? ≠ some 4) (k : Nat) :
    R (iterateSeed x k) = 4 := by
  have allCopies (j : Nat) : R (x ++ List.replicate j (Int.ofNat 4)) = 4 := by
    by_cases h0 : j = 0
    · simp [h0, h.full hm (by decide)]
      decide
    by_cases he : j = m
    · subst j
      exact ((h.more (by omega) hd).full hm (by decide)).trans (by decide)
    · exact (h.partialRun hm (by decide) hd (by omega) he).trans (by decide)
  exact (run (n := k+1) (fun j _ => allCopies j)).1 k (by omega)

/-- The next entry after k extensions of the seed. The initial 6 in the
    seed is already the first copy of a run of length m. -/
theorem family_resistance (m : Nat) (hm : 13 ≤ m) (k : Nat) :
    R (iterateSeed (family m) k) =
      if k < m-1 then 6 else if k < 2*m-1 then 4 else if k < 3*m-1 then 5 else 4 := by
  let x₁ : List Int := [7,7,8,9,10] ++ List.replicate m 11
  let x₂ := x₁ ++ List.replicate m (6 : Int)
  let x₃ := x₂ ++ List.replicate m (4 : Int)
  let x₄ := x₃ ++ List.replicate m (5 : Int)
  have hm0 : 0 < m := by omega
  have hm1 : 1 < m := by omega
  have freshNext (x : List Int) (a b : Int) (h : a ≠ b) :
      (x ++ List.replicate m a).getLast? ≠ some b := by
    rw [List.getLast?_append, List.getLast?_replicate, if_neg (Nat.ne_of_gt hm0)]
    simpa using h
  have d₁ : x₁.getLast? ≠ some 6 := freshNext _ _ _ (by decide)
  have d₂ : x₂.getLast? ≠ some 4 := freshNext _ _ _ (by decide)
  have d₃ : x₃.getLast? ≠ some 5 := freshNext _ _ _ (by decide)
  have d₄ : x₄.getLast? ≠ some 4 := freshNext _ _ _ (by decide)
  have p₁ : Profile x₁ m 1 := by
    unfold Profile x₁
    rw [fresh (by decide) hm0]
    rfl
  have p₂ : Profile x₂ m 2 := p₁.more hm0 d₁
  have p₃ : Profile x₃ m 3 := p₂.more hm0 d₂
  have p₄ : Profile x₄ m 4 := p₃.more hm0 d₃
  have seedCopy (j : Nat) :
      family m ++ List.replicate j (Int.ofNat 6) = x₁ ++ List.replicate (j+1) 6 := by
    rw [List.replicate_succ]
    change (x₁ ++ [6]) ++ List.replicate j 6 = _
    rw [List.append_assoc]
    rfl
  obtain ⟨first,e₁⟩ := run (x := family m) (n := m-1) (a := 6) (by
    intro j hj
    rw [seedCopy]
    exact (p₁.partialRun hm1 (by decide) d₁ (by omega) (by omega)).trans (by decide))
  rw [seedCopy, show m-1+1 = m by omega] at e₁
  change iterateSeed (family m) (m-1) = x₂ at e₁
  obtain ⟨second,e₂⟩ := p₂.block hm1 (by decide) 4 d₂ (by decide) (by decide)
  obtain ⟨third,e₃⟩ := p₃.block hm1 (by decide) 5 d₃ (by decide) (by decide)
  change iterateSeed x₂ m = x₃ at e₂
  change iterateSeed x₃ m = x₄ at e₃
  split
  · exact first k (by omega)
  · have shift : iterateSeed (family m) k = iterateSeed x₂ (k-(m-1)) := by
      rw [← e₁, ← iterateSeed_add, show m-1+(k-(m-1)) = k by omega]
    rw [shift]
    split
    · exact second _ (by omega)
    · rw [show k-(m-1) = m+(k-(2*m-1)) by omega, iterateSeed_add, e₂]
      split
      · exact third _ (by omega)
      · rw [show k-(2*m-1) = m+(k-(3*m-1)) by omega, iterateSeed_add, e₃]
        exact p₄.final hm1 d₄ _

/-- Position zero refers to the last seed entry. Position n+1 is the
    (n+1)-st extension. -/
def ConstantFrom (x : List Int) (t : Nat) : Prop :=
  ∀ n, t ≤ n → (iterateSeed x n).getLast? = (iterateSeed x t).getLast?

private theorem extension (x : List Int) (n : Nat) :
    (iterateSeed x (n+1)).getLast? = some (Int.ofNat (R (iterateSeed x n))) :=
  List.getLast?_concat

theorem family_after (m : Nat) (hm : 13 ≤ m) (n : Nat) (hn : 3*m ≤ n) :
    (iterateSeed (family m) n).getLast? = some 4 := by
  cases n with
  | zero => omega
  | succ n =>
    rw [extension, family_resistance m hm n, if_neg (by omega), if_neg (by omega),
        if_neg (by omega)]
    rfl

theorem family_before (m : Nat) (hm : 13 ≤ m) :
    (iterateSeed (family m) (3*m-1)).getLast? = some 5 := by
  rw [show 3*m-1 = (3*m-2)+1 by omega, extension, family_resistance m hm,
      if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  rfl

/-- The final run begins exactly at the 3m-th extension. -/
theorem family_tail_iff (m : Nat) (hm : 13 ≤ m) (t : Nat) :
    ConstantFrom (family m) t ↔ 3*m ≤ t := by
  constructor
  · intro h
    by_cases ht : 3*m ≤ t
    · exact ht
    · have he := (h (3*m-1) (by omega)).trans (h (3*m) (by omega)).symm
      rw [family_before m hm, family_after m hm _ (Nat.le_refl _)] at he
      contradiction
  · intro ht n hn
    rw [family_after m hm n (by omega), family_after m hm t ht]

/-- A lower-bound witness at each length n at least 19. -/
theorem lower_witness (n : Nat) (hn : 19 ≤ n) :
    ∃ x : List Int, x.length = n ∧ ∀ t, ConstantFrom x t ↔ 3*n-18 ≤ t := by
  refine ⟨family (n-6), by rw [family_length]; omega, fun t => ?_⟩
  rw [family_tail_iff _ (by omega), show 3*(n-6) = 3*n-18 by omega]

end Runs

import Moves

/-!
The integer-valued extension and the reduction to completed run lengths.
Only the final theorem uses the hypothesis excluding infinite chains of moves.
-/

namespace Runs

/-- The list after `k` successive extensions, including the original seed. -/
def iterateSeed (seed : List Int) : Nat → List Int
  | 0 => seed
  | k+1 =>
    let x := iterateSeed seed k
    x ++ [Int.ofNat (R x)]

theorem iterateSeed_add (x : List Int) (m n : Nat) :
    iterateSeed x (m+n) = iterateSeed (iterateSeed x m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change iterateSeed x (m+n) ++ [Int.ofNat (R (iterateSeed x (m+n)))] = _
    rw [ih]
    rfl

@[simp] theorem iterateSeed_length (x : List Int) (n : Nat) :
    (iterateSeed x n).length = x.length + n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iterateSeed, ih, Nat.add_assoc]

/-- Either there is only one run or the last is longer than its predecessor. -/
def FinalRun (h : List Nat) : Prop :=
  h.length = 1 ∨ ∃ (d : List Nat) (p q : Nat), h = d ++ [p,q] ∧ p < q

/-- Faye's stopping test on the current list. -/
def StoppingCriterion (x : List Int) : Prop :=
  1 < x.length ∧ x.getLast? = some (Int.ofNat (R x)) ∧ FinalRun (L x)

theorem grow_run {α : Type} [DecidableEq α] {x : List α} {a : α}
    {d : List Nat} {q : Nat} (hl : x.getLast? = some a) (hr : L x = d ++ [q]) :
    L (x ++ [a]) = d ++ [q+1] := by
  have hn : x ≠ [] := by
    intro he
    simp [he] at hl
  obtain ⟨u,p,b,hb,hp,rfl⟩ := last_run hn
  have he : p = a := by
    simpa [List.getLast?_append, List.getLast?_replicate, Nat.ne_of_gt hb] using hl
  subst p
  have run (n : Nat) (hn : 0 < n) : L (u ++ List.replicate n a) = L u ++ [n] := by
    rw [L_append, L_rep a hn]
    simpa [List.head?_replicate, Nat.ne_of_gt hn] using hp
  rw [run b hb] at hr
  obtain ⟨rfl,rfl⟩ := List.concat_inj.mp (by simpa using hr :
      (L u).concat b = d.concat q)
  rw [List.append_assoc, ← List.replicate_succ', run (b+1) (by omega)]

private theorem grow_safe {x : List Int} {a : Int}
    (hl : x.getLast? = some a) (hf : FinalRun (L x)) :
    R (L (x ++ [a])) = R (L x) ∧ FinalRun (L (x ++ [a])) := by
  rcases hf with h | ⟨d,p,q,h,hpq⟩
  · obtain ⟨q,hq⟩ := List.length_eq_one_iff.mp h
    rw [grow_run (d := []) (q := q) hl hq, hq]
    simp [FinalRun]
  · have hb : L x = (d ++ [p]) ++ [q] := by simpa using h
    rw [grow_run hl hb, hb]
    constructor
    · rw [R_step ((d ++ [p]) ++ [q+1]) (by simp),
          R_step ((d ++ [p]) ++ [q]) (by simp),
          L_append (u := d ++ [p]) (v := [q+1]) (by simp; omega),
          L_append (u := d ++ [p]) (v := [q]) (by simp; omega)]
      simp
    · exact Or.inr ⟨d,p,q+1,by simp,by omega⟩

/-- A single extension preserves both the stopping test and resistance. -/
theorem stopped_step {x : List Int} (h : StoppingCriterion x) :
    StoppingCriterion (x ++ [Int.ofNat (R x)]) ∧ R (x ++ [Int.ofNat (R x)]) = R x := by
  obtain ⟨hlen,hl,hf⟩ := h
  obtain ⟨hr,hf'⟩ := grow_safe hl hf
  have hlen' : 2 ≤ (x ++ [Int.ofNat (R x)]).length := by simp; omega
  have he : R (x ++ [Int.ofNat (R x)]) = R x :=
    (R_step _ hlen').trans ((congrArg Nat.succ hr).trans (R_step x hlen).symm)
  exact ⟨⟨hlen', by rw [he, List.getLast?_concat], hf'⟩, he⟩

/-- Once the test holds, every subsequent extension appends the same integer. -/
theorem stopped_forever {x : List Int} (h : StoppingCriterion x) (n : Nat) :
    StoppingCriterion (iterateSeed x n) ∧ R (iterateSeed x n) = R x := by
  induction n with
  | zero => exact ⟨h,rfl⟩
  | succ n ih =>
    obtain ⟨hs,hr⟩ := stopped_step ih.1
    exact ⟨hs,hr.trans ih.2⟩

private def NeverStops (x : List Int) : Prop :=
  ∀ n, ¬ StoppingCriterion (iterateSeed x n)

private theorem later {x : List Int} (h : NeverStops x) (k : Nat) :
    NeverStops (iterateSeed x k) := by
  intro n
  rw [← iterateSeed_add]
  exact h (k+n)

/-- The next extension after this list starts a fresh run. -/
private def Changes (x : List Int) : Prop :=
  x.getLast? ≠ some (Int.ofNat (R x))

/-- Without a further change, the open run grows past its predecessor. -/
private theorem must_change {x : List Int} (hs : 1 ≤ x.length) (bad : NeverStops x) :
    ∃ n, 0 < n ∧ Changes (iterateSeed x n) := by
  apply Classical.byContradiction
  intro h
  have same (n : Nat) : (iterateSeed x (n+1)).getLast? =
      some (Int.ofNat (R (iterateSeed x (n+1)))) :=
    Classical.byContradiction fun hn => h ⟨n+1, by omega, hn⟩
  have hne : iterateSeed x 1 ≠ [] := by
    intro he
    have := iterateSeed_length x 1
    rw [he, List.length_nil] at this
    omega
  obtain ⟨d,q,hd⟩ := (List.eq_nil_or_concat (L (iterateSeed x 1))).resolve_left (L_ne_nil hne)
  have growth (n : Nat) : L (iterateSeed x (n+1)) = d ++ [q+n] := by
    induction n with
    | zero => simpa using hd
    | succ n ih => exact grow_run (same n) ih
  have reaches : ∃ n : Nat, FinalRun (d ++ [q+n]) := by
    rcases List.eq_nil_or_concat d with rfl | ⟨e,p,rfl⟩
    · exact ⟨0, Or.inl rfl⟩
    · exact ⟨p+1, Or.inr ⟨e,p,q+(p+1),by simp,by omega⟩⟩
  obtain ⟨n,hn⟩ := reaches
  exact bad (n+1) ⟨by rw [iterateSeed_length]; omega, same n, by rw [growth]; exact hn⟩

theorem first_hit {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ i, i < n → ¬ P i := by
  obtain ⟨n,hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h' : ∃ i, i < n ∧ P i
    · obtain ⟨i,hi,hP⟩ := h'
      exact ih i hi hP
    · exact ⟨n,hn,fun i hi hP => h' ⟨i,hi,hP⟩⟩

/- The list of completed run lengths at a change of value, on a trajectory
   assumed never to stop. The length condition rules out the singleton
   exception to `R_step`. -/
private def Cut (u : List Nat) : Prop :=
  ∃ x : List Int, 2 ≤ x.length ∧ NeverStops x ∧ Changes x ∧ L x = u

private theorem next_cut {u : List Nat} (h : Cut u) :
    ∃ v, Move u v ∧ Cut (u ++ [v]) := by
  obtain ⟨x,hx,bad,hc,rfl⟩ := h
  obtain ⟨v,⟨hv,hcv⟩,early⟩ := first_hit (must_change (by omega) bad)
  -- At every position through v the new run consists of copies of R x.
  have block (i : Nat) (hi : 0 < i) (hiv : i ≤ v) :
      L (iterateSeed x i) = L x ++ [i] ∧
      (iterateSeed x i).getLast? = some (Int.ofNat (R x)) := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases hz : i = 0
      · subst i
        exact ⟨(L_append (u := x) (v := [Int.ofNat (R x)]) hc).trans rfl,
               List.getLast?_concat⟩
      · obtain ⟨hr,hl⟩ := ih (by omega) (by omega)
        have he : (iterateSeed x i).getLast? =
            some (Int.ofNat (R (iterateSeed x i))) :=
          Classical.byContradiction fun hn => early i (by omega) ⟨by omega,hn⟩
        exact ⟨grow_run he hr, List.getLast?_concat.trans (he.symm.trans hl)⟩
  -- Taking run lengths subtracts one on both sides of each comparison.
  have test (i : Nat) (hi : 0 < i) (hiv : i ≤ v) :
      R (L x ++ [i]) = R (L x) ↔
      (iterateSeed x i).getLast? = some (Int.ofNat (R (iterateSeed x i))) := by
    obtain ⟨hr,hl⟩ := block i hi hiv
    rw [hl, R_step x hx, R_step (iterateSeed x i) (by rw [iterateSeed_length]; omega), hr]
    simp [Int.ofNat_inj, eq_comm]
  refine ⟨v, ⟨hv, ?_, ?_⟩, iterateSeed x v, ?_, later bad v, hcv, (block v hv (Nat.le_refl _)).1⟩
  · exact fun he => hcv ((test v hv (Nat.le_refl _)).mp he)
  · intro i hi hiv
    apply (test i hi (Nat.le_of_lt hiv)).mpr
    exact Classical.byContradiction fun hn => early i hiv ⟨hi,hn⟩
  · rw [iterateSeed_length]
    omega

private def advance {α : Type} (next : α → α) (s : α) : Nat → α
  | 0 => s
  | n+1 => next (advance next s n)

/-- Successively choose the length of the next completed run. -/
private theorem cut_endless {u : List Nat} (h : Cut u) : Endless u := by
  let S := {s : List Nat // Cut s}
  let val (s : S) : Nat := Classical.choose (next_cut s.property)
  have spec (s : S) : Move s.val (val s) ∧ Cut (s.val ++ [val s]) :=
    Classical.choose_spec (next_cut s.property)
  let next (s : S) : S := ⟨s.val ++ [val s], (spec s).2⟩
  let track : Nat → S := advance next ⟨u,h⟩
  let f (n : Nat) := val (track n)
  have segment (n : Nat) : (track n).val = u ++ (List.range n).map f := by
    induction n with
    | zero => simp [track, advance]
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, ← List.append_assoc, ← ih]
      simp only [track, advance, next, f]
  refine ⟨f, fun n => ?_⟩
  rw [← segment n]
  exact (spec (track n)).1

/-- A nonempty integer seed eventually passes the stopping test whenever
    infinite chains of completed lengths are impossible. -/
theorem settles (no : ∀ u : List Nat, u ≠ [] → ¬ Endless u)
    (seed : List Int) (hs : 1 ≤ seed.length) :
    ∃ k : Nat, StoppingCriterion (iterateSeed seed k) := by
  apply Classical.byContradiction
  intro h
  have bad : NeverStops seed := fun n hn => h ⟨n,hn⟩
  obtain ⟨k,hk,hc⟩ := must_change hs bad
  have hlen : 2 ≤ (iterateSeed seed k).length := by rw [iterateSeed_length]; omega
  have hne : iterateSeed seed k ≠ [] := by
    intro he
    simp [he] at hlen
  exact no _ (L_ne_nil hne) (cut_endless ⟨_,hlen,later bad k,hc,rfl⟩)

end Runs


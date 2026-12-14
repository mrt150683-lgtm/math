import Cases
import Refined

namespace Runs

/-- At a change of symbol the next move has length at most two.
    A later large move would have to repeat another large move. -/
private theorem fresh_bits {u w : List Nat} (chain : Chain u w)
    (fresh : u.getLast? ≠ w.head?) : ∀ a ∈ w, a = 1 ∨ a = 2 := by
  have small (a : Nat) (ha : u.getLast? = some a) (hw : w.head? = some a) : a ≤ 2 :=
    (fresh (ha.trans hw.symm)).elim
  clear fresh
  induction w generalizing u with
  | nil => simp
  | cons a w ih =>
    obtain ⟨move, tail⟩ := chain.step
    have hp := move.1
    have ha : a ≤ 2 := Nat.le_of_not_gt fun h =>
      Nat.not_lt_of_ge (small a (large_move move h) rfl) h
    refine List.forall_mem_cons.mpr ⟨by omega, ih tail ?_⟩
    intro b last _
    rw [List.getLast?_concat] at last
    rwa [← Option.some.inj last]

private theorem change_or_repeat {u w : List Nat} {q : Nat}
    (last : u.getLast? = some q) (chain : Chain u w) :
    u.getLast? ≠ w.head? ∨ ∃ t, w = q :: t ∧ Move u q ∧ Chain (u ++ [q]) t := by
  by_cases same : u.getLast? = w.head?
  · obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp (same.symm.trans last)
    exact Or.inr ⟨t,rfl,chain.step⟩
  · exact Or.inl same

/-- The initial symbol can repeat at most twice. Each repeat raises the
    last count in the profile, tightening the bound on the binary tail. -/
theorem chain_weight12 {u w : List Nat} {q : Nat}
    (last : u.getLast? = some q) (chain : Chain u w) :
    w.sum ≤ 25 ∨ w.sum ≤ q + 22 ∨ w.sum ≤ 2*q + 21 := by
  have hu : u ≠ [] := by intro e; simp [e] at last
  rcases change_or_repeat last chain with fresh | ⟨s,rfl,first,cs⟩
  · exact Or.inl (tight_bound w ⟨u,hu,fresh,chain⟩ (fresh_bits chain fresh))
  obtain ⟨d,k,hk⟩ := (List.eq_nil_or_concat (L u)).resolve_left (L_ne_nil hu)
  rw [List.concat_eq_append] at hk
  have hp : 0 < k := L_pos (x := u) (by simp [hk])
  have h₁ := grow_run last hk
  rw [List.sum_cons]
  rcases change_or_repeat List.getLast?_concat cs with fresh | ⟨t,rfl,_,ct⟩
  · have hl : (L (u ++ [q])).getLast? = some (k+1) := by rw [h₁, List.getLast?_concat]
    have := (refined_bound (by simp) fresh cs (fresh_bits cs fresh) hl (by omega)).1
    omega
  have h₂ := grow_run List.getLast?_concat h₁
  rw [List.sum_cons]
  rcases change_or_repeat List.getLast?_concat ct with fresh | ⟨_,_,third,_⟩
  · have hl : (L (u ++ [q] ++ [q])).getLast? = some (k+1+1) := by
      rw [h₂, List.getLast?_concat]
    have := (refined_bound (by simp) fresh ct (fresh_bits ct fresh) hl (by omega)).2 (by omega)
    omega
  · exact (no_three last first third).elim

/-- For a prefix of weight at least twelve, the first target line suffices
    for immediate closure and one-step growth. The second covers growth
    to the preceding run length. -/
theorem long_cases12 (V : List Nat) (_pos : ∀ a ∈ V, 0 < a) (hs : 12 ≤ V.sum) :
    CasesBound V := by
  refine ⟨?_, ?_, ?_⟩
  · intro q w hq _ chain
    have := chain_weight12 List.getLast?_concat chain
    rw [target, if_neg (by omega)]
    omega
  · intro p w hp _ _ chain
    have := chain_weight12 List.getLast?_concat chain
    rw [target, if_neg (by omega)]
    omega
  · intro q w hq _ chain
    have := chain_weight12 List.getLast?_concat chain
    rw [target, if_neg (by omega)]
    omega

end Runs

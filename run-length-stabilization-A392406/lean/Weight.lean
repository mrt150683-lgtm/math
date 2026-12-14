import Cover

namespace Runs

/-- Leaves already witness an impossible suffix. The weight and length
limits are checked at every other node, including the root. -/
def boundsOK (weight steps : Nat) : Tree → List Nat → Bool
  | .fork l r, w =>
      decide (w.sum ≤ weight ∧ w.length ≤ steps) &&
        (boundsOK weight steps l (w ++ [1]) && boundsOK weight steps r (w ++ [2]))
  | .leaf _ _, _ => true

theorem RealBlock.initial {u v : List Nat} (hr : RealBlock (u ++ v)) : RealBlock u := by
  obtain ⟨p, hp, hd, hm⟩ := hr
  refine ⟨p, hp, ?_, ?_⟩
  · cases u with
    | nil => simp [hp]
    | cons a t => exact hd
  · intro s a t he
    apply hm s a (t ++ v)
    rw [he, List.append_assoc, List.cons_append]

private theorem bound_from (weight steps : Nat)
    (xs : List (List Nat)) (hf : ∀ w ∈ xs, ¬ RealBlock w)
    (t : Tree) (u v : List Nat) (hc : covers xs t u) (hok : boundsOK weight steps t u)
    (hr : RealBlock (u ++ v)) (hb : ∀ a ∈ v, a = 1 ∨ a = 2) :
    (u ++ v).sum ≤ weight ∧ (u ++ v).length ≤ steps := by
  induction t generalizing u v with
  | leaf i j =>
    simp only [covers, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne] at hc
    exact (hf _ (List.mem_of_getElem? hc.1) (hr.initial.drop i hc.2)).elim
  | fork l r ihl ihr =>
    simp only [covers, Bool.and_eq_true] at hc
    simp only [boundsOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    cases v with
    | nil => simpa using hok.1
    | cons a v =>
      simp only [List.forall_mem_cons] at hb
      rw [show u ++ a :: v = (u ++ [a]) ++ v by simp] at hr ⊢
      rcases hb.1 with rfl | rfl
      · exact ihl _ v hc.1 hok.2.1 hr hb.2
      · exact ihr _ v hc.2 hok.2.2 hr hb.2

theorem bounds_bound (weight steps : Nat) (xs : List (List Nat)) (t : Tree)
    (hc : covers xs t []) (hf : ∀ w ∈ xs, ¬ RealBlock w) (hok : boundsOK weight steps t [])
    (w : List Nat) (hr : RealBlock w) (hb : ∀ a ∈ w, a = 1 ∨ a = 2) :
    w.sum ≤ weight ∧ w.length ≤ steps :=
  bound_from weight steps xs hf t [] w hc hok hr hb

end Runs

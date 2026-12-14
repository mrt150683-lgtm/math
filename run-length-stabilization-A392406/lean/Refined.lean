import Tight

namespace Runs

/-! A repetition just before the fresh block forces the last entry of
    the preceding profile to be at least two. This allows a second
    application of L across some of the cuts within the block. -/

private def shape (w : List Nat) : Bool :=
  decide (w.sum ≤ 21) ||
  [1,2,1,1,2,2,1,2,1,1,2].isPrefixOf w ||
  [2,1,1,2,2,1,2].isPrefixOf w ||
  (decide (w.sum ≤ 22) && [1,1].isPrefixOf w)

private def shapesOK : Tree → List Nat → Bool
  | .fork l r, w =>
      shape w && (shapesOK l (w ++ [1]) && shapesOK r (w ++ [2]))
  | .leaf _ _, _ => true

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem refined_checked : shapesOK tightTree [] = true := by decide +kernel

/-- Only the three indicated starts can exceed weight 21 in the earlier tree. -/
private theorem block_shape (t : Tree) (u v : List Nat) (hc : covers tightForbidden t u)
    (hs : shapesOK t u) (hr : RealBlock (u ++ v)) (hb : ∀ a ∈ v, a = 1 ∨ a = 2) :
    shape (u ++ v) = true := by
  induction t generalizing u v with
  | leaf i j =>
    simp only [covers, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne] at hc
    exact (exclude_extended tightAtlas tight_obstructions _
      (List.mem_of_getElem? hc.1) (hr.initial.drop i hc.2)).elim
  | fork l r ihl ihr =>
    simp only [covers, Bool.and_eq_true] at hc
    simp only [shapesOK, Bool.and_eq_true] at hs
    cases v with
    | nil => simpa using hs.1
    | cons a v =>
      simp only [List.forall_mem_cons] at hb
      rw [show u ++ a :: v = (u ++ [a]) ++ v by simp] at hr ⊢
      rcases hb.1 with rfl | rfl
      · exact ihl _ v hc.1 hs.2.1 hr hb.2
      · exact ihr _ v hc.2 hs.2.2 hr hb.2

private theorem twice (p x : List Nat) (hp : p ≠ []) (hx : x ≠ [])
    (hd : p.getLast? ≠ x.head?) (hd' : (L p).getLast? ≠ (L x).head?) :
    R (p ++ x) = R (L (L p) ++ L (L x)) + 2 := by
  have step (a b : List Nat) (ha : a ≠ []) (hb : b ≠ [])
      (h : a.getLast? ≠ b.head?) : R (a ++ b) = R (L a ++ L b) + 1 := by
    have := List.length_pos_iff.mpr ha
    have := List.length_pos_iff.mpr hb
    rw [R_step _ (by simp only [List.length_append]; omega), L_append h]
  rw [step p x hp hx hd, step _ _ (L_ne_nil hp) (L_ne_nil hx) hd']

private theorem same (p x y : List Nat) (hp : p ≠ []) (hx : x ≠ []) (hy : y ≠ [])
    (h₁ : p.getLast? ≠ x.head?) (h₂ : p.getLast? ≠ y.head?)
    (h₃ : (L p).getLast? ≠ (L x).head?) (h₄ : (L p).getLast? ≠ (L y).head?)
    (test : reject 1 [(L (L x), L (L y))] = true) :
    R (p ++ x) = R (p ++ y) := by
  rw [twice p x hp hx h₁ h₃, twice p y hp hy h₂ h₄]
  apply congrArg (· + 2)
  apply Decidable.byContradiction
  intro h
  apply reject_sound 1 _ _ test (L (L p)) (L_ne_nil (L_ne_nil hp))
  · intro e he
    obtain rfl := List.mem_singleton.mp he
    exact h
  · have hx' := L_ne_nil (L_ne_nil hx)
    have hy' := L_ne_nil (L_ne_nil hy)
    simp [Valid, words, hx', hy']

/-- After a repetition the fresh block has weight at most 22.
    After two repetitions even weight 22 is excluded. -/
theorem refined_bound {p w : List Nat} {k : Nat} (hp : p ≠ [])
    (hd : p.getLast? ≠ w.head?)
    (hm : ∀ u v t, w = u ++ v :: t → Move (p ++ u) v)
    (hb : ∀ a ∈ w, a = 1 ∨ a = 2)
    (hl : (L p).getLast? = some k) (hk : 2 ≤ k) :
    w.sum ≤ 22 ∧ (3 ≤ k → w.sum ≤ 21) := by
  have hs := block_shape tightTree [] w tight_covered refined_checked ⟨p,hp,hd,hm⟩ hb
  change shape w = true at hs
  simp only [shape, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.isPrefixOf_iff_prefix] at hs
  have hn : (L p).getLast? ≠ some 1 := by simp [hl]; omega
  rcases hs with ((h | ⟨t,rfl⟩) | ⟨t,rfl⟩) | ⟨le, t, rfl⟩
  · omega
  · -- The last 2 preserves resistance at 1 and then changes it at 2.
    have mv := hm [1,2,1,1,2,2,1,2,1,1] 2 t rfl
    exfalso
    apply mv.2.1
    rw [← mv.2.2 1 (by decide) (by decide), List.append_assoc, List.append_assoc]
    exact same p _ _ hp (by decide) (by decide) hd hd hn hn (by decide +kernel)
  · -- The move at 1 changes resistance, and the next test at 1 preserves it.
    have mv := hm [2,1,1,2,2] 1 (2::t) rfl
    have nextMove := hm [2,1,1,2,2,1] 2 t rfl
    exfalso
    apply mv.2.1
    rw [List.append_assoc]
    change R (p ++ [2,1,1,2,2,1]) = _
    rw [← nextMove.2.2 1 (by decide) (by decide), List.append_assoc]
    exact same p _ _ hp (by decide) (by decide) hd hd hn hn (by decide +kernel)
  · refine ⟨le, ?_⟩
    intro hk'
    have hn' : (L p).getLast? ≠ some 2 := by simp [hl]; omega
    exfalso
    apply (hm [1] 1 t rfl).2.1
    rw [List.append_assoc]
    exact same p _ _ hp (by decide) (by decide) hd hd hn' hn (by decide +kernel)

#print axioms Runs.refined_checked
#print axioms Runs.refined_bound

end Runs

import Moves

namespace Runs

/-- A block starts at a run boundary and each entry satisfies the move rule. -/
def RealBlock (w : List Nat) : Prop :=
  ∃ (p : List Nat), p ≠ [] ∧ p.getLast? ≠ w.head? ∧
    ∀ (u : List Nat) (v : Nat) (t : List Nat), w = u ++ v :: t → Move (p ++ u) v

inductive Tree where
  | fork : Tree → Tree → Tree
  | leaf : Nat → Nat → Tree

/-- Read a binary word from the root. A leaf records a suffix starting at
a run boundary and an index into the list of forbidden words. -/
def covers (xs : List (List Nat)) : Tree → List Nat → Bool
  | .fork l r, w => covers xs l (w ++ [1]) && covers xs r (w ++ [2])
  | .leaf i j, w => xs[j]? == some (w.drop i) &&
      (i == 0 || (w.take i).getLast? != (w.drop i).head?)

private theorem path_block (p : List Nat) (f : Nat → Nat) (hp : p ≠ [])
    (hd : p.getLast? ≠ some (f 0))
    (hm : ∀ n, Move (p ++ (List.range n).map f) (f n)) (n : Nat) :
    RealBlock ((List.range n).map f) := by
  refine ⟨p, hp, ?_, ?_⟩
  · by_cases h : n = 0
    · simp [h, hp]
    · simpa [List.head?_map, List.head?_range, h] using hd
  · intro u v t he
    have hlen : u.length < n := by
      have h := congrArg List.length he
      simp only [List.length_map, List.length_range, List.length_append, List.length_cons] at h
      omega
    have hu := congrArg (List.take u.length) he
    rw [← List.map_take, List.take_range, Nat.min_eq_left (Nat.le_of_lt hlen),
      List.take_left] at hu
    have hv : f u.length = v := by
      have h := congrArg (fun w => w[u.length]?) he
      simpa [List.getElem?_map, List.getElem?_range hlen,
        List.getElem?_append_right (Nat.le_refl u.length)] using h
    simpa only [hu, hv] using hm u.length

/-- Removing initial whole runs moves them into the shared prefix. -/
theorem RealBlock.drop {w : List Nat} (hw : RealBlock w) (i : Nat)
    (hd : i = 0 ∨ (w.take i).getLast? ≠ (w.drop i).head?) :
    RealBlock (w.drop i) := by
  rcases hd with rfl | hd
  · exact hw
  cases e : (w.take i).getLast? with
  | none =>
    have he : w.drop i = w := by
      simpa [List.getLast?_eq_none_iff.mp e] using List.take_append_drop i w
    rwa [he]
  | some a =>
    obtain ⟨p, hp, _, hm⟩ := hw
    refine ⟨p ++ w.take i, List.append_ne_nil_of_left_ne_nil hp _, ?_, ?_⟩
    · rw [List.getLast?_append, e]
      rwa [e] at hd
    · intro u v t he
      rw [List.append_assoc]
      apply hm (w.take i ++ u) v t
      rw [List.append_assoc, ← he, List.take_append_drop]

theorem cover_sound (xs : List (List Nat)) (t : Tree) (hc : covers xs t [])
    (p : List Nat) (f : Nat → Nat) (hp : p ≠ []) (hd : p.getLast? ≠ some (f 0))
    (hb : ∀ n, f n = 1 ∨ f n = 2)
    (hm : ∀ n, Move (p ++ (List.range n).map f) (f n)) :
    ∃ w ∈ xs, RealBlock w := by
  suffices h : ∀ n, covers xs t ((List.range n).map f) → ∃ w ∈ xs, RealBlock w from
    h 0 hc
  clear hc
  induction t with
  | leaf i j =>
    intro n hc
    simp only [covers, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne] at hc
    exact ⟨_, List.mem_of_getElem? hc.1, (path_block p f hp hd hm n).drop i hc.2⟩
  | fork l r ihl ihr =>
    intro n hc
    simp only [covers, Bool.and_eq_true] at hc
    rcases hb n with h | h
    · apply ihl (n+1)
      simpa only [List.range_succ, List.map_append, List.map_cons, List.map_nil, h] using hc.1
    · apply ihr (n+1)
      simpa only [List.range_succ, List.map_append, List.map_cons, List.map_nil, h] using hc.2

end Runs

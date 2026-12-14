import DeckThresholds

/-!
An exact list at a single length can imply minimality. In particular,
the four conjuncts of SevenDeck.Remaining reduce to the two complete
fixed-length classifications. This file does not claim those classifications.
-/
namespace SevenDeck

/-- A common prefix preserves the k-deck when the original words
have equal length at least k. -/
theorem prefix_preserves_deck {k : Nat} {x y : Word} (len : x.length = y.length)
    (hk : k ≤ x.length) (agree : EqualDeck k x y) (u : Word) :
    EqualDeck k (u ++ x) (u ++ y) := by
  intro p hp
  have e := prefix_difference (descent len hk agree) u p (by omega)
  rw [agree p hp] at e
  exact Nat.add_right_cancel e

/-- If every pair on a complete length-n list starts with different bits,
a shorter collision is impossible. Pad a shorter pair to n with a
common nonempty zero prefix to contradict the list. -/
theorem lower_of_exhaustive {k n : Nat} {ps : List (Word × Word)}
    (complete : Exhaustive k n ps)
    (diff : ∀ z ∈ ps, z.1.head? ≠ z.2.head?) : LowerBound k n := by
  rintro m hk lt ⟨_,x,y,lx,ly,ne,agree⟩
  let u : Word := false :: List.replicate (n-m-1) false
  have lu : u.length = n-m := by simp [u]; omega
  have ux : (u ++ x).length = n := by rw [List.length_append, lu, lx]; omega
  have uy : (u ++ y).length = n := by rw [List.length_append, lu, ly]; omega
  have distinct : u ++ x ≠ u ++ y := fun h => ne (List.append_cancel_left h)
  have e := prefix_preserves_deck (lx.trans ly.symm) (by omega) agree u
  rcases complete _ _ ux uy distinct e with xy | yx
  · exact diff _ xy rfl
  · exact diff _ yx rfl

theorem lower7_of_exhaustive (c : Exhaustive 7 48 pairs) : LowerBound 7 48 :=
  lower_of_exhaustive c (by decide +kernel)

theorem lower8_of_exhaustive (c : Exhaustive 8 67 eightPairs) : LowerBound 8 67 :=
  lower_of_exhaustive c (by decide +kernel)

/-- Only the two fixed-length completeness obligations remain. -/
theorem remaining_iff_exhaustive :
    Remaining ↔ Exhaustive 7 48 pairs ∧ Exhaustive 8 67 eightPairs := by
  constructor
  · exact fun h => ⟨h.2.1, h.2.2.2⟩
  · rintro ⟨s,e⟩
    exact ⟨lower7_of_exhaustive s, s, lower8_of_exhaustive e, e⟩

theorem seven_of_exhaustive (c : Exhaustive 7 48 pairs) : FirstCollision 7 48 :=
  seven_if_lower (lower7_of_exhaustive c)

theorem eight_of_exhaustive (c : Exhaustive 8 67 eightPairs) : FirstCollision 8 67 :=
  eight_if_lower (lower8_of_exhaustive c)

theorem nine_of_exhaustive (c : Exhaustive 8 67 eightPairs) :
    LowerBound 9 68 ∧ CollisionAt 9 109 :=
  nine_if_eight (lower8_of_exhaustive c) c

#print axioms lower_of_exhaustive
#print axioms remaining_iff_exhaustive
#print axioms seven_of_exhaustive
#print axioms eight_of_exhaustive
#print axioms nine_of_exhaustive
end SevenDeck

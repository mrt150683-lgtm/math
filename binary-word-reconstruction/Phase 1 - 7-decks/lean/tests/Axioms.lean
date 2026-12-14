import Order7Final

/-! Axiom report for the intermediate results of the order-7 proof (not part of the build).
Run: `lake env lean tests/Axioms.lean`. Expected: only propext, Classical.choice, Quot.sound. -/

#print axioms SevenDeck.Box.check_sound
#print axioms SevenDeck.Order7P.moment_zero
#print axioms SevenDeck.Order7P.E_target
#print axioms SevenDeck.Order7P.D_target
#print axioms SevenDeck.Order7P.census_row
#print axioms SevenDeck.Order7P.two_deck
#print axioms SevenDeck.Order7P.forms_inv
#print axioms SevenDeck.Order7P.build_inv
#print axioms SevenDeck.Order7P.leaf_sound
#print axioms SevenDeck.Order7P.core48
#print axioms SevenDeck.Order7P.trimmed7
#print axioms SevenDeck.Order7.Run.composeTake
#print axioms SevenDeck.Order7.Run.Forall_of_all
#print axioms SevenDeck.Order7.Run.row94
#print axioms SevenDeck.Order7.Run.top94
#print axioms SevenDeck.Order7.Run.g94_0
#print axioms SevenDeck.Order7.Run.row466
#print axioms SevenDeck.from_trimmed
#print axioms SevenDeck.Moments.necessary

/-! Statement check with fully qualified names: the final theorems prove exactly the
original order-7 conjuncts of `SevenDeck.Remaining`. -/
example : SevenDeck.LowerBound 7 48 := SevenDeck.Order7P.lowerBound7
example : SevenDeck.Exhaustive 7 48 SevenDeck.pairs := SevenDeck.Order7P.exhaustive7
example : SevenDeck.FirstCollision 7 48 := SevenDeck.Order7P.firstCollision7
example : SevenDeck.LowerBound 8 67 → SevenDeck.Exhaustive 8 67 SevenDeck.eightPairs →
    SevenDeck.Remaining := SevenDeck.Order7P.remaining_of_eight
example : SevenDeck.Remaining ↔ (SevenDeck.LowerBound 8 67 ∧ SevenDeck.Exhaustive 8 67 SevenDeck.eightPairs) :=
  ⟨fun h => ⟨h.2.2.1, h.2.2.2⟩, fun h => SevenDeck.Order7P.remaining_of_eight h.1 h.2⟩

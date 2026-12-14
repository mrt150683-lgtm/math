import Order7Assembly
import Order7Run

/-!
The order-7 conjuncts of `SevenDeck.Remaining`, with the two kernel
computations of Order7Run (`searchOK`, `rowsOK`) plugged in.
Credit for the problem setting and the original project: @quantum_states.
-/

namespace SevenDeck.Order7P
open SevenDeck SevenDeck.Order7

/-- No two distinct binary words of length m, 7 ≤ m < 48, have equal 7-decks. -/
theorem lowerBound7 : LowerBound 7 48 := (order7_of Run.searchOK Run.rowsOK).1

/-- Every equal-7-deck pair of distinct words of length 48 is listed in `pairs`. -/
theorem exhaustive7 : Exhaustive 7 48 pairs := (order7_of Run.searchOK Run.rowsOK).2

/-- S(7) = 48. -/
theorem firstCollision7 : FirstCollision 7 48 := seven_if_lower lowerBound7

/-- The order-7 half of `SevenDeck.Remaining`. -/
theorem remaining7 : LowerBound 7 48 ∧ Exhaustive 7 48 pairs := ⟨lowerBound7, exhaustive7⟩

/-- `Remaining` reduces to the order-8 conjuncts. -/
theorem remaining_of_eight (l8 : LowerBound 8 67) (e8 : Exhaustive 8 67 eightPairs) : Remaining :=
  ⟨lowerBound7, exhaustive7, l8, e8⟩

end SevenDeck.Order7P

#print axioms SevenDeck.Order7.Run.searchOK
#print axioms SevenDeck.Order7.Run.rowsOK
#print axioms SevenDeck.Order7P.order7_of
#print axioms SevenDeck.Order7P.lowerBound7
#print axioms SevenDeck.Order7P.exhaustive7
#print axioms SevenDeck.Order7P.firstCollision7
#print axioms SevenDeck.Order7P.remaining7
#print axioms SevenDeck.Order7P.remaining_of_eight

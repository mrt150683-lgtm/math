import Nine

/-!
Two examples at length 109. The first pair in examples/pairs.json is
defined here. The second pair is the one in Nine.lean.
These are witness theorems only. No search coverage is assumed.
-/

namespace SevenDeck
set_option maxHeartbeats 120000000
set_option maxRecDepth 40000

def otherLeft9 := bits "1000110101010110001110001101010101100011010101010101010101100011100011010101010110001101010101011000111000110"
def otherRight9 := bits "0110001110001101010101011000110101010101100011100011010101010101010101100011010101011000111000110101010110001"

theorem otherPair9 : EqualDeck 9 otherLeft9 otherRight9 := by
  apply compareDeck_sound
  decide +kernel

theorem bothPairs9 :
    EqualDeck 9 otherLeft9 otherRight9 ∧ EqualDeck 9 left9 right9 :=
  ⟨otherPair9, pair9⟩

theorem lengths9 :
    otherLeft9.length = 109 ∧ otherRight9.length = 109 ∧
    left9.length = 109 ∧ right9.length = 109 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem fourDistinct9 : [otherLeft9, otherRight9, left9, right9].Nodup := by
  decide +kernel

theorem reversals9 : otherLeft9.reverse = otherRight9 ∧ left9.reverse = right9 :=
  ⟨rfl, rfl⟩

theorem complements9 :
    otherLeft9.map Bool.not = right9 ∧ otherRight9.map Bool.not = left9 :=
  ⟨rfl, rfl⟩

theorem twoDifferentDecks9 : ¬ EqualDeck 9 otherLeft9 left9 := by
  intro h
  have diff : count otherLeft9 (bits "000000000") ≠ count left9 (bits "000000000") := by
    decide +kernel
  exact diff (h _ rfl)

#print axioms upperBound9
#print axioms bothPairs9
#print axioms lengths9
#print axioms fourDistinct9
#print axioms reversals9
#print axioms complements9
#print axioms twoDifferentDecks9
end SevenDeck

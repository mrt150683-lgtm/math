import SevenDeck

/-! An explicit upper bound for the shortest binary nine-deck collision. -/

namespace SevenDeck
set_option maxHeartbeats 120000000
set_option maxRecDepth 40000

def left9 := bits "1001110001110010101010100111001010101010011100011100101010101010101010011100101010100111000111001010101001110"
def right9 := bits "0111001010101001110001110010101010011100101010101010101010011100011100101010101001110010101010100111000111001"

theorem pair9 : EqualDeck 9 left9 right9 := by
  apply compareDeck_sound
  decide +kernel

theorem upperBound9 : CollisionAt 9 109 := by
  refine ⟨by decide, left9, right9, rfl, rfl, ?_, pair9⟩
  intro h
  have bad : (some true : Option Bool) = some false := congrArg List.head? h
  contradiction

#print axioms upperBound9

end SevenDeck

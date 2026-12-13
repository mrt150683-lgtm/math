import SevenDeck

/-! An explicit upper bound for the shortest binary eight-deck collision. -/

namespace SevenDeck
set_option maxHeartbeats 30000000
set_option maxRecDepth 20000

def left8 := bits "1001110110010111010011101010011101011100101011100101110100110111001"
def right8 := bits "0111010100111011010011011100101011101010011101100101101110010101110"

theorem pair8 : EqualDeck 8 left8 right8 := by
  apply compareDeck_sound
  decide +kernel

theorem upperBound8 : CollisionAt 8 67 := by
  refine ⟨by decide, left8, right8, rfl, rfl, ?_, pair8⟩
  intro h
  have bad : (some true : Option Bool) = some false := congrArg List.head? h
  contradiction

def otherLeft8 := bits "1000101011000100101100100011010100010101100010011010010001101010001"
def otherRight8 := bits "0110001001101000101100010101100010100011010100011010001011001000110"

theorem otherPair8 : EqualDeck 8 otherLeft8 otherRight8 := by
  apply compareDeck_sound
  decide +kernel

theorem otherLengths8 : otherLeft8.length = 67 ∧ otherRight8.length = 67 :=
  ⟨rfl, rfl⟩

theorem fourDistinct8 : [left8, right8, otherLeft8, otherRight8].Nodup := by
  decide +kernel

theorem palindromes8 : left8.reverse = left8 ∧ right8.reverse = right8 ∧
    otherLeft8.reverse = otherLeft8 ∧ otherRight8.reverse = otherRight8 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem complements8 : left8.map Bool.not = otherRight8 ∧ right8.map Bool.not = otherLeft8 :=
  ⟨rfl, rfl⟩

theorem twoDifferentDecks8 : ¬ EqualDeck 8 left8 otherLeft8 := by
  intro h
  have diff : count left8 (bits "00000000") ≠ count otherLeft8 (bits "00000000") := by
    decide +kernel
  exact diff (h _ rfl)

#print axioms upperBound8
#print axioms otherPair8
#print axioms fourDistinct8
#print axioms palindromes8
#print axioms complements8
#print axioms twoDifferentDecks8

end SevenDeck

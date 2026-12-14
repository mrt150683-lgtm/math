import Ten
import Overlap
namespace SevenDeck
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- The length-163 witness starts and ends with the same 17 bits.
Its period 146 gives an order-eleven collision of length 309. -/
theorem upperBound11 : CollisionAt 11 309 := by
  have h : EqualDeck 10 right10 left10 := fun p hp => (pair10 p hp).symm
  have diff : right10 ≠ left10 := by
    intro he
    have bad : (some false : Option Bool) = some true := congrArg List.head? he
    contradiction
  exact raise_order (a:=right10) (b:=left10) (t:=left10.take 146)
    (s:=left10.drop 17) (k:=10) rfl (by decide) h diff rfl (by decide)

#print axioms upperBound11
end SevenDeck

import Alphabet
import Witnesses
import Descent
import Overlap
import Moments
import Eight
import Nine
import Eleven

/-! Verified scope and the remaining targets. The definitions below specify
the exact statements for a future formal proof. The first-collision theorems
require the lower-bound hypotheses supplied as explicit parameters. -/
namespace SevenDeck

def LowerBound (k n : Nat) : Prop :=
  ∀ m : Nat, k ≤ m → m < n → ¬ CollisionAt k m

def Exhaustive (k n : Nat) (ps : List (Word × Word)) : Prop :=
  ∀ x y : Word, x.length = n → y.length = n → x ≠ y → EqualDeck k x y →
    (x,y) ∈ ps ∨ (y,x) ∈ ps

def eightPairs : List (Word × Word) :=
  [(left8,right8),(otherLeft8,otherRight8)]

def Remaining : Prop :=
  LowerBound 7 48 ∧ Exhaustive 7 48 pairs ∧
  LowerBound 8 67 ∧ Exhaustive 8 67 eightPairs

theorem seven_if_lower (h : LowerBound 7 48) : FirstCollision 7 48 := ⟨upperBound,h⟩
theorem eight_if_lower (h : LowerBound 8 67) : FirstCollision 8 67 := ⟨upperBound8,h⟩

/-- A complete minimum list whose pairs separate at the next order
raises the lower bound by one. The list can use either orientation. -/
theorem next_lower {k n : Nat} {ps : List (Word × Word)}
    (lower : LowerBound k n) (all : Exhaustive k n ps)
    (sep : ∀ p ∈ ps, ¬ EqualDeck (k+1) p.1 p.2) :
    LowerBound (k+1) (n+1) := by
  rintro m hm lt ⟨_,x,y,lx,ly,ne,h⟩
  have eq : EqualDeck k x y := descend_one (lx.trans ly.symm) (by omega) h
  by_cases mn : m < n
  · exact lower m (by omega) mn ⟨by omega,x,y,lx,ly,ne,eq⟩
  have en : m = n := by omega
  rcases all x y (lx.trans en) (ly.trans en) ne eq with xy | yx
  · exact sep (x,y) xy h
  · exact sep (y,x) yx (fun p hp => (h p hp).symm)

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

/-- A single pattern separates each listed pair at order nine. -/
theorem separate8 : ∀ p ∈ eightPairs, ¬ EqualDeck 9 p.1 p.2 := by
  intro p hp h
  have eq := h (bits "000000001") (by decide)
  simp only [eightPairs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (by decide +kernel : count left8 (bits "000000001") ≠
        count right8 (bits "000000001")) eq
  · exact (by decide +kernel : count otherLeft8 (bits "000000001") ≠
        count otherRight8 (bits "000000001")) eq

/-- The lower end of the interval [68,109] depends on both parts of
the order-eight computation. Its upper end is unconditional. -/
theorem nine_if_eight (lower : LowerBound 8 67) (all : Exhaustive 8 67 eightPairs) :
    LowerBound 9 68 ∧ CollisionAt 9 109 :=
  ⟨next_lower lower all separate8, upperBound9⟩

#print axioms separate8
#print axioms nine_if_eight

#print axioms upperBound
#print axioms upperBound8
#print axioms upperBound9
#print axioms upperBound10
#print axioms upperBound11
#print axioms Moments.necessary
#print axioms Alphabet.classify
#print axioms raise_order
end SevenDeck

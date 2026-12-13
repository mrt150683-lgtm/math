import SevenDeck

/-!
Six length-48 collision witnesses, in the order of the submitted JSON.
Every pattern check is performed by the Lean kernel. These theorems give
an upper bound and a list of examples. Completeness is a separate question.
-/

namespace SevenDeck
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000

def x1 := bits "011000100110100010101100010011010010001101010001"
def y1 := bits "100010101100010010110010001101010001011001000110"
def x2 := bits "011001000110100011001100010010110010001100110001"
def y2 := bits "100011001100010011010010001100110001011000100110"
def x3 := bits "011001000110100100101100010011001010001100110001"
def y3 := bits "100011001100010100110010001101001001011000100110"
def x4 := bits "011100110011101011001101110010110110100111011001"
def y4 := bits "100110111001011011010011101100110101110011001110"
def x5 := bits "011100110011101100101101110011001110100111011001"
def y5 := bits "100110111001011100110011101101001101110011001110"
def x6 := bits "011101010011101101001101110010101110100110111001"
def y6 := bits "100111011001011101010011101100101101110010101110"

/-- The first bits of all displayed pairs are different. -/
private theorem unequal {x y : Word} (hx : x.head? = some false)
    (hy : y.head? = some true) : x ≠ y := by
  intro h
  have bad := hx.symm.trans ((congrArg List.head? h).trans hy)
  contradiction

theorem pair1 : EqualDeck 7 x1 y1 := by
  apply compareDeck_sound
  decide +kernel

theorem pair2 : EqualDeck 7 x2 y2 := by
  apply compareDeck_sound
  decide +kernel

theorem pair3 : EqualDeck 7 x3 y3 := by
  apply compareDeck_sound
  decide +kernel

theorem pair4 : EqualDeck 7 x4 y4 := by
  apply compareDeck_sound
  decide +kernel

theorem pair5 : EqualDeck 7 x5 y5 := by
  apply compareDeck_sound
  decide +kernel

theorem pair6 : EqualDeck 7 x6 y6 := by
  apply compareDeck_sound
  decide +kernel

/-- A pair of length 48 exists, equivalently S(7) ≤ 48. -/
theorem upperBound : CollisionAt 7 48 :=
  ⟨by decide, x1, y1, rfl, rfl, unequal rfl rfl, pair1⟩

def pairs : List (Word × Word) :=
  [(x1,y1), (x2,y2), (x3,y3), (x4,y4), (x5,y5), (x6,y6)]

def ValidPair (z : Word × Word) : Prop :=
  z.1.length = 48 ∧ z.2.length = 48 ∧ z.1 ≠ z.2 ∧
  z.1.reverse = z.2 ∧ EqualDeck 7 z.1 z.2

private theorem valid_cons {a : Word × Word} {xs : List (Word × Word)}
    (ha : ValidPair a) (rest : ∀ z ∈ xs, ValidPair z) :
    ∀ z ∈ a :: xs, ValidPair z := by
  intro z hz
  cases hz with
  | head => exact ha
  | tail _ h => exact rest z h

theorem allValid : ∀ z ∈ pairs, ValidPair z := by
  unfold pairs
  refine valid_cons ⟨rfl, rfl, unequal rfl rfl, rfl, pair1⟩ ?_
  refine valid_cons ⟨rfl, rfl, unequal rfl rfl, rfl, pair2⟩ ?_
  refine valid_cons ⟨rfl, rfl, unequal rfl rfl, rfl, pair3⟩ ?_
  refine valid_cons ⟨rfl, rfl, unequal rfl rfl, rfl, pair4⟩ ?_
  refine valid_cons ⟨rfl, rfl, unequal rfl rfl, rfl, pair5⟩ ?_
  refine valid_cons ⟨rfl, rfl, unequal rfl rfl, rfl, pair6⟩ ?_
  intro z hz
  cases hz

/-- The displayed list consists of twelve distinct binary words. -/
theorem twelveDistinct :
    [x1,y1,x2,y2,x3,y3,x4,y4,x5,y5,x6,y6].Nodup := by
  decide +kernel

/-- A single pattern of length seven suffices to separate the six decks. -/
theorem separatingCounts :
    [x1,x2,x3,x4,x5,x6].map (fun w => count w (bits "0000001")) =
    [979940,1028380,1030886,129196,129706,136665] := by
  decide +kernel

theorem sixDistinctScores :
    ([x1,x2,x3,x4,x5,x6].map (fun w => count w (bits "0000001"))).Nodup := by
  rw [separatingCounts]
  decide +kernel

private theorem member_map {α β : Type} {a : α} {xs : List α} {f : α → β}
    (h : a ∈ xs) : f a ∈ xs.map f := by
  induction h with
  | head => exact List.Mem.head _
  | tail _ _ ih => exact List.Mem.tail _ ih

private theorem scores_sound {s : List (Word × Word)}
    (h : (s.map fun z => count z.1 (bits "0000001")).Nodup) :
    s.Pairwise (fun a b => ¬ EqualDeck 7 a.1 b.1) := by
  induction s with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
    cases h with
    | cons head tail =>
      refine List.Pairwise.cons ?_ (ih tail)
      intro b hb equal
      have hm := member_map (f := fun z : Word × Word => count z.1 (bits "0000001")) hb
      exact head _ hm (equal (bits "0000001") rfl)

theorem sixDifferentDecks : pairs.Pairwise (fun a b => ¬ EqualDeck 7 a.1 b.1) :=
  scores_sound sixDistinctScores

#print axioms upperBound
#print axioms allValid
#print axioms twelveDistinct
#print axioms sixDifferentDecks

end SevenDeck

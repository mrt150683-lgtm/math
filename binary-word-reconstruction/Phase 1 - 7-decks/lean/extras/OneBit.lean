import DeckThresholds

/- One extra coordinate at the first collision length. Indices in Lean start at 0.
   The only hypothesis used below is the seven-deck classification at length 48. -/
namespace SevenDeck.OneBit

def bitAt : Word → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: w, i + 1 => bitAt w i

def difference : Word → Word → Word
  | a :: x, b :: y => (a != b) :: difference x y
  | _, _ => []

def mask := bits "111010001010110000011110011110000011010100010111"

theorem weight : mask.length = 48 ∧ mask.count true = 24 := by decide +kernel

theorem common_mask : ∀ p ∈ pairs, difference p.1 p.2 = mask := by
  intro p hp
  simp only [pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem differs (i : Nat) (x y : Word) (h : x.length = y.length) :
    bitAt (difference x y) i = true ↔ bitAt x i ≠ bitAt y i := by
  induction i generalizing x y with
  | zero =>
    cases x <;> cases y <;> simp_all [difference, bitAt]
  | succ i ih =>
    cases x with
    | nil => cases y <;> simp_all [difference, bitAt]
    | cons a x =>
      cases y with
      | nil => simp at h
      | cons b y => exact ih x y (Nat.succ.inj h)

def resolves (i : Nat) : Prop :=
  ∀ x y : Word, x.length = 48 → y.length = 48 →
    EqualDeck 7 x y → bitAt x i = bitAt y i → x = y

theorem criterion (all : Exhaustive 7 48 pairs) (i : Nat) :
    resolves i ↔ bitAt mask i = true := by
  constructor
  · intro resolve
    have h : difference x1 y1 = mask := common_mask (x1,y1) (by simp [pairs])
    rw [← h, differs i x1 y1 rfl]
    intro same
    have impossible : x1 ≠ y1 := by decide +kernel
    exact impossible (resolve x1 y1 rfl rfl pair1 same)
  · intro good x y lx ly decks same
    apply Classical.byContradiction
    intro ne
    have len := lx.trans ly.symm
    rcases all x y lx ly ne decks with xy | yx
    · have h : difference x y = mask := common_mask (x,y) xy
      rw [← h] at good
      exact ((differs i x y len).mp good) same
    · have h : difference y x = mask := common_mask (y,x) yx
      rw [← h] at good
      exact ((differs i y x len.symm).mp good) same.symm

theorem firstBit (all : Exhaustive 7 48 pairs) : resolves 0 :=
  (criterion all 0).mpr rfl

#print axioms weight
#print axioms common_mask
#print axioms criterion
#print axioms firstBit
end SevenDeck.OneBit

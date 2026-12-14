import Std

/-!
Binary words and scattered subsequences. The first argument of `count`
is the source word. Pattern occurrences are counted with multiplicity.
-/

namespace SevenDeck

abbrev Word := List Bool

/-- For nonempty words and patterns, an occurrence either skips the
first source bit or matches it to the first pattern bit. -/
def count : Word → Word → Nat
  | [], [] => 1
  | [], _ :: _ => 0
  | _ :: _, [] => 1
  | b :: w, c :: p => count w (c :: p) + if b = c then count w p else 0

/-- Equality of the entire table indexed by patterns of exactly length k. -/
def EqualDeck (k : Nat) (x y : Word) : Prop :=
  ∀ p : Word, p.length = k → count x p = count y p

/-- Existence of two different words of the prescribed length with equal decks. -/
def CollisionAt (k n : Nat) : Prop :=
  k ≤ n ∧ ∃ x y : Word, x.length = n ∧ y.length = n ∧ x ≠ y ∧ EqualDeck k x y

/-- Exact threshold for the minimum length. -/
def FirstCollision (k n : Nat) : Prop :=
  CollisionAt k n ∧ ∀ m : Nat, k ≤ m → m < n → ¬ CollisionAt k m

/-- Literals below consist entirely of 0 and 1. Leading zeros are retained. -/
def bits (s : String) : Word := s.toList.map fun c => c == '1'

/-- Evaluate a Boolean test on all 2^k binary patterns. -/
def allWords : Nat → (Word → Bool) → Bool
  | 0, test => test []
  | k + 1, test => allWords k (fun p => test (false :: p) && test (true :: p))

private theorem succ_nonzero (i : Nat) : Nat.succ i ≠ 0 := by
  intro h
  nomatch h

private theorem and_true {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b
  · contradiction
  · contradiction
  · contradiction
  · exact ⟨rfl, rfl⟩

theorem allWords_sound {k : Nat} {test : Word → Bool} (ok : allWords k test = true)
    (p : Word) (hp : p.length = k) : test p = true := by
  induction k generalizing p test with
  | zero =>
    cases p with
    | nil => exact ok
    | cons => exact False.elim (succ_nonzero _ hp)
  | succ k ih =>
    cases p with
    | nil => exact False.elim (succ_nonzero _ hp.symm)
    | cons b p =>
      have hp' : p.length = k := Nat.succ.inj hp
      have h := ih (test := fun q => test (false :: q) && test (true :: q)) ok p hp'
      cases b
      · exact (and_true h).1
      · exact (and_true h).2

def compareDeck (k : Nat) (x y : Word) : Bool :=
  allWords k (fun p => Nat.beq (count x p) (count y p))

theorem compareDeck_sound {k : Nat} {x y : Word} (h : compareDeck k x y = true) :
    EqualDeck k x y := by
  intro p hp
  exact Nat.eq_of_beq_eq_true (allWords_sound (test := fun q => Nat.beq (count x q) (count y q)) h p hp)

end SevenDeck

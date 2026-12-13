import Descent

/-!
Necessary position equations for every order k. The coefficient of
a set bit at index i in equation r is the binomial coefficient C(i,r).
-/

namespace SevenDeck.Moments

/-- Pascal recurrence for C(i,r). -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | i + 1, r + 1 => binom i (r + 1) + binom i r

/-- Sum C(i,r) over 1-bits, with the first position of w indexed by i. -/
def weighted : Word → Nat → Nat → Nat
  | [], _, _ => 0
  | b :: w, i, r => weighted w (i+1) r + if b then binom i r else 0

/-- Sum f on all words of length r+1 ending in a 1. -/
def sumEndingOne : Nat → (Word → Nat) → Nat
  | 0, f => f [true]
  | r+1, f => sumEndingOne r (fun q => f (false :: q) + f (true :: q))

private theorem sum_add (r : Nat) (f g : Word → Nat) :
    sumEndingOne r (fun p => f p + g p) = sumEndingOne r f + sumEndingOne r g := by
  induction r generalizing f g with
  | zero => rfl
  | succ r ih =>
    rw [sumEndingOne, sumEndingOne, sumEndingOne, ← ih]
    apply congrArg (sumEndingOne r)
    funext p
    omega

private theorem sum_congr (r : Nat) {f g : Word → Nat}
    (h : ∀ p : Word, p.length = r + 1 → f p = g p) :
    sumEndingOne r f = sumEndingOne r g := by
  induction r generalizing f g with
  | zero => exact h [true] rfl
  | succ r ih =>
    apply ih (f := fun q => f (false :: q) + f (true :: q))
      (g := fun q => g (false :: q) + g (true :: q))
    intro q hq
    rw [h (false :: q) (congrArg Nat.succ hq), h (true :: q) (congrArg Nat.succ hq)]

private theorem sum_cons (r : Nat) (b : Bool) (w : Word) :
    sumEndingOne (r+1) (count (b::w)) =
      sumEndingOne (r+1) (count w) + sumEndingOne r (count w) := by
  rw [sumEndingOne, sumEndingOne, ← sum_add]
  apply congrArg (sumEndingOne r)
  funext p
  cases b <;> simp [count] <;> omega

private theorem shift (w : Word) (i r : Nat) :
    weighted w (i+1) (r+1) = weighted w i (r+1) + weighted w i r := by
  induction w generalizing i with
  | nil => rfl
  | cons b w ih =>
    simp only [weighted, binom, ih]
    split <;> omega

private theorem weight_zero (w : Word) (i : Nat) : weighted w i 0 = count w [true] := by
  induction w generalizing i with
  | nil => rfl
  | cons b w ih =>
    have hw : count w [] = 1 := by cases w <;> rfl
    cases b <;> simp [weighted, binom, count, ih, hw]

theorem single_position (w : Word) (r : Nat) :
    weighted w 0 r = sumEndingOne r (count w) := by
  induction w generalizing r with
  | nil =>
    have hz : ∀ n : Nat, sumEndingOne n (fun _ => 0) = 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ _ ih => exact ih
    rw [sum_congr (g := fun _ => 0) r (by
      intro p hp
      cases p with
      | nil => simp at hp
      | cons => rfl), hz]
    rfl
  | cons b w ih =>
    cases r with
    | zero => exact weight_zero (b :: w) 0
    | succ r => simp [weighted, binom, shift w 0 r, ih, sum_cons]

/-- Each equal k-deck forces all k binomial position sums to agree. -/
theorem necessary {k : Nat} {x y : Word} (len : x.length = y.length)
    (hk : k ≤ x.length) (h : EqualDeck k x y) (r : Nat) (hr : r < k) :
    weighted x 0 r = weighted y 0 r := by
  rw [single_position, single_position]
  apply sum_congr
  intro p hp
  exact descent len hk h p (by omega)

#print axioms necessary

end SevenDeck.Moments

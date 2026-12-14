import Order7Census

/-!
Part C of the order-7 proof: two-slot sums.

`two w a b` = Σ_{i<j, w_i = w_j = 1} C(i,a) C(j-i-1,b), defined by head
recursion. `two_eq_TS` shows that it is the total count of the patterns
q ++ 1 :: q' with |q| = a and q' of length b+1 ending in 1. Hence words with
equal k-decks, k = a+b+2, have equal two-slot sums (`two_deck`).
-/

namespace SevenDeck.Order7P
open SevenDeck SevenDeck.Moments

/-- Σ f over all words of length a. -/
def sumAll : Nat → (Word → Nat) → Nat
  | 0, f => f []
  | a+1, f => sumAll a (fun q => f (false :: q) + f (true :: q))

theorem sumAll_add (a : Nat) : ∀ (f g : Word → Nat),
    sumAll a (fun q => f q + g q) = sumAll a f + sumAll a g := by
  induction a with
  | zero => intro f g; rfl
  | succ a ih =>
    intro f g
    show sumAll a (fun q => (f (false :: q) + g (false :: q)) + (f (true :: q) + g (true :: q))) =
      sumAll a (fun q => f (false :: q) + f (true :: q)) + sumAll a (fun q => g (false :: q) + g (true :: q))
    rw [← ih]
    congr 1; funext q; omega

theorem sumAll_congr (a : Nat) : ∀ {f g : Word → Nat}, (∀ q : Word, q.length = a → f q = g q) →
    sumAll a f = sumAll a g := by
  induction a with
  | zero => intro f g h; exact h [] rfl
  | succ a ih =>
    intro f g h
    apply ih
    intro q hq
    rw [h (false :: q) (by simp [hq]), h (true :: q) (by simp [hq])]

theorem sumAll_zero (a : Nat) : sumAll a (fun _ => 0) = 0 := by
  induction a with
  | zero => rfl
  | succ a ih => exact ih

theorem sumE_add (r : Nat) : ∀ (f g : Word → Nat),
    sumEndingOne r (fun p => f p + g p) = sumEndingOne r f + sumEndingOne r g := by
  induction r with
  | zero => intro f g; rfl
  | succ r ih =>
    intro f g
    show sumEndingOne r (fun q => (f (false :: q) + g (false :: q)) + (f (true :: q) + g (true :: q))) =
      sumEndingOne r (fun q => f (false :: q) + f (true :: q)) +
        sumEndingOne r (fun q => g (false :: q) + g (true :: q))
    rw [← ih]
    congr 1; funext q; omega

theorem sumE_congr (r : Nat) : ∀ {f g : Word → Nat}, (∀ p : Word, p.length = r + 1 → f p = g p) →
    sumEndingOne r f = sumEndingOne r g := by
  induction r with
  | zero => intro f g h; exact h [true] rfl
  | succ r ih =>
    intro f g h
    apply ih (f := fun q => f (false :: q) + f (true :: q)) (g := fun q => g (false :: q) + g (true :: q))
    intro q hq
    rw [h (false :: q) (by simp [hq]), h (true :: q) (by simp [hq])]

theorem sumE_zero (r : Nat) : sumEndingOne r (fun _ => 0) = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => exact ih

theorem sumE_ite (r : Nat) (c : Bool) (f : Word → Nat) :
    sumEndingOne r (fun p => if c = true then f p else 0) = if c = true then sumEndingOne r f else 0 := by
  cases c
  · simp only [Bool.false_eq_true, if_false]; exact sumE_zero r
  · rfl

/-- Two-slot sums by head recursion. -/
def two : Word → Nat → Nat → Nat
  | [], _, _ => 0
  | c :: w, 0, b => two w 0 b + (if c then weighted w 0 b else 0)
  | _ :: w, a+1, b => two w (a+1) b + two w a b

/-- The same sum, as a total of 7-deck entries when a + b + 2 = 7. -/
def TS (w : Word) (a b : Nat) : Nat :=
  sumAll a (fun q => sumEndingOne b (fun q' => count w (q ++ true :: q')))

theorem count_cons_cons (c d : Bool) (w p : Word) :
    count (c :: w) (d :: p) = count w (d :: p) + if c = d then count w p else 0 := rfl

theorem count_nil_ne (p : Word) (q' : Word) : count [] (p ++ true :: q') = 0 := by
  cases p <;> rfl

theorem two_eq_TS : ∀ (w : Word) (a b : Nat), two w a b = TS w a b := by
  intro w
  induction w with
  | nil =>
    intro a b
    show 0 = sumAll a _
    rw [sumAll_congr a (g := fun _ => 0) (fun q _ => by
      rw [sumE_congr b (g := fun _ => 0) (fun q' _ => count_nil_ne q q'), sumE_zero]), sumAll_zero]
  | cons c w ih =>
    intro a b
    cases a with
    | zero =>
      show two w 0 b + (if c then weighted w 0 b else 0) =
        sumEndingOne b (fun q' => count (c :: w) ([] ++ true :: q'))
      have e : (fun q' => count (c :: w) ([] ++ true :: q')) =
          (fun q' => count w (true :: q') + if c = true then count w q' else 0) := by
        funext q'; rfl
      rw [e, sumE_add, sumE_ite, ← single_position, ih 0 b]
      rfl
    | succ a =>
      show two w (a+1) b + two w a b = TS (c :: w) (a+1) b
      rw [ih (a+1) b, ih a b]
      show _ = sumAll a (fun q => sumEndingOne b (fun q' => count (c :: w) ((false :: q) ++ true :: q')) +
          sumEndingOne b (fun q' => count (c :: w) ((true :: q) ++ true :: q')))
      have e : ∀ q : Word, sumEndingOne b (fun q' => count (c :: w) ((false :: q) ++ true :: q')) +
          sumEndingOne b (fun q' => count (c :: w) ((true :: q) ++ true :: q')) =
          (sumEndingOne b (fun q' => count w ((false :: q) ++ true :: q')) +
            sumEndingOne b (fun q' => count w ((true :: q) ++ true :: q'))) +
          sumEndingOne b (fun q' => count w (q ++ true :: q')) := by
        intro q
        simp only [List.cons_append, count_cons_cons]
        rw [sumE_add, sumE_add]
        cases c <;> simp [sumE_zero] <;> omega
      rw [show (fun q => sumEndingOne b (fun q' => count (c :: w) ((false :: q) ++ true :: q')) +
          sumEndingOne b (fun q' => count (c :: w) ((true :: q) ++ true :: q'))) =
          (fun q => (sumEndingOne b (fun q' => count w ((false :: q) ++ true :: q')) +
            sumEndingOne b (fun q' => count w ((true :: q) ++ true :: q'))) +
          sumEndingOne b (fun q' => count w (q ++ true :: q'))) from funext e, sumAll_add]
      rfl

theorem TS_deck {k : Nat} {x y : Word} (h : EqualDeck k x y) (a b : Nat) (hk : a + b + 2 = k) :
    TS x a b = TS y a b := by
  apply sumAll_congr
  intro q hq
  apply sumE_congr
  intro q' hq'
  apply h
  simp [hq, hq']
  omega

theorem two_deck {x y : Word} (h : EqualDeck 7 x y) (a : Nat) (ha : a ≤ 5) :
    two x a (5 - a) = two y a (5 - a) := by
  rw [two_eq_TS, two_eq_TS]
  exact TS_deck h a (5 - a) (by omega)

end SevenDeck.Order7P

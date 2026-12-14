import SevenDeck

/-!
Equal decks of a fixed order determine every lower order when the
source lengths agree and are at least the given order.
-/

namespace SevenDeck

def Through (k : Nat) (x y : Word) : Prop :=
  ∀ p : Word, p.length ≤ k → count x p = count y p

private theorem eq_add {a b c d : Nat} (h1 : a = b) (h2 : c = d) : a+c = b+d := by
  rw [h1, h2]

/-- Sum f over each insertion of one bit into p. An insertion is counted
once for each slot and bit, even when different slots produce the same word. -/
def inserts : (Word → Nat) → Word → Nat
  | f, [] => f [false] + f [true]
  | f, b :: p => f (false :: b :: p) + f (true :: b :: p) +
      inserts (fun q => f (b :: q)) p

theorem inserts_add (f g : Word → Nat) (p : Word) :
    inserts (fun q => f q + g q) p = inserts f p + inserts g p := by
  induction p generalizing f g with
  | nil => simp only [inserts]; omega
  | cons b p ih =>
    simp only [inserts, ih (fun q => f (b :: q)) (fun q => g (b :: q))]
    omega

theorem inserts_congr (p : Word) {f g : Word → Nat}
    (h : ∀ q : Word, q.length = p.length + 1 → f q = g q) :
    inserts f p = inserts g p := by
  induction p generalizing f g with
  | nil => exact eq_add (h [false] rfl) (h [true] rfl)
  | cons b p ih =>
    exact eq_add (eq_add (h (false :: b :: p) rfl)
      (h (true :: b :: p) rfl))
      (ih (f := fun q => f (b :: q)) (g := fun q => g (b :: q))
        (fun q hq => h (b :: q) (congrArg Nat.succ hq)))

theorem inserts_empty (p : Word) : inserts (count []) p = 0 := by
  have hzero : ∀ p : Word, inserts (fun _ => 0) p = 0 := by
    intro w
    induction w with
    | nil => rfl
    | cons b q ih => simp only [inserts, ih, Nat.zero_add]
  exact (inserts_congr p (f := count []) (g := fun _ => 0) (by
    intro q h
    cases q with
    | nil => simp at h
    | cons => rfl)).trans (hzero p)

/-- The first source bit is skipped, is the inserted bit, or matches
the first bit of the original pattern. -/
theorem inserts_cons (b c : Bool) (w p : Word) :
    inserts (count (b :: w)) (c :: p) =
    inserts (count w) (c :: p) + count w (c :: p) +
      (if b = c then inserts (count w) p else 0) := by
  cases b <;> cases c <;>
    simp only [inserts, count, if_true, if_false, Bool.false_eq_true, Bool.true_eq_false, Nat.add_zero]
  all_goals try rw [inserts_add]
  all_goals omega

theorem insertion_count (w p : Word) :
    inserts (count w) p + p.length * count w p = w.length * count w p := by
  induction w generalizing p with
  | nil =>
    have h : p.length * count [] p = 0 := by cases p <;> simp [count]
    rw [inserts_empty, h, List.length_nil, Nat.zero_mul]
  | cons b w ih =>
    cases p with
    | nil =>
      have hh := ih []
      have hw : count w [] = 1 := by cases w <;> rfl
      cases b <;> simp [inserts, count, hw] at hh ⊢ <;> omega
    | cons c p =>
      have h1 := ih (c :: p)
      have h2 := ih p
      rw [inserts_cons, List.length_cons, List.length_cons, count]
      rw [List.length_cons, Nat.succ_mul] at h1
      by_cases eq : b = c
      · simp only [if_pos eq, Nat.succ_mul, Nat.mul_add]
        omega
      · simp only [if_neg eq, Nat.add_zero, Nat.succ_mul]
        omega

/-- An occurrence of p has exactly |w| − |p| unused positions at which
one further bit of w can be selected. -/
theorem insertion_formula (w p : Word) :
    inserts (count w) p = (w.length - p.length) * count w p := by
  rw [Nat.sub_mul, ← insertion_count w p, Nat.add_sub_cancel]

theorem descend_one {k : Nat} {x y : Word} (len : x.length = y.length)
    (hk : k + 1 ≤ x.length) (h : EqualDeck (k + 1) x y) : EqualDeck k x y := by
  intro p hp
  have equal := inserts_congr p (f := count x) (g := count y)
    (fun q hq => h q (by rw [hq, hp]))
  rw [insertion_formula, insertion_formula, ← len] at equal
  exact Nat.eq_of_mul_eq_mul_left (by omega) equal

/-- Equality at order k implies equality through order k. -/
theorem descent {k : Nat} {x y : Word} (len : x.length = y.length)
    (hk : k ≤ x.length) (h : EqualDeck k x y) : Through k x y := by
  induction k with
  | zero =>
    intro p hp
    exact h p (by omega)
  | succ k ih =>
    intro p hp
    by_cases he : p.length = k + 1
    · exact h p he
    · exact ih (by omega) (descend_one len hk h) p (by omega)

#print axioms descent

end SevenDeck

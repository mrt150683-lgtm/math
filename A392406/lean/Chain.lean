import Moves
namespace Runs

/-- Any finite sequence of further completed run lengths. -/
def Chain (u w : List Nat) : Prop :=
  ∀ (d : List Nat) (v : Nat) (t : List Nat), w = d ++ v :: t → Move (u ++ d) v

def Closes (V : List Nat) (t r : Nat) : Prop :=
  r = 0 ∨ ((∀ i : Nat, i < r → R (V ++ [t+i]) = R (V ++ [t])) ∧
    R (V ++ [t+r]) ≠ R (V ++ [t]))

def OpenBound (V : List Nat) (t k : Nat) : Prop :=
  ∀ (r : Nat) (w : List Nat), Closes V t r → Chain (V ++ [t+r]) w → r + w.sum + 1 ≤ k

theorem Chain.step {u w : List Nat} {v : Nat} (h : Chain u (v::w)) :
    Move u v ∧ Chain (u ++ [v]) w := by
  constructor
  · simpa using h [] v w rfl
  · intro d b t he
    simpa only [List.append_assoc, List.singleton_append] using
      h (v::d) b t (by simp [he])

end Runs

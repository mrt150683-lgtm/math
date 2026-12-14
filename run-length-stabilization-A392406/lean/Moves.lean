import Base

namespace Runs

/-- A completed run of length v changes resistance for the first time at v. -/
def Move (u : List Nat) (v : Nat) : Prop :=
  0 < v ∧ R (u ++ [v]) ≠ R u ∧ ∀ i : Nat, 0 < i → i < v → R (u ++ [i]) = R u

def Endless (u : List Nat) : Prop :=
  ∃ f : Nat → Nat, ∀ n : Nat, Move (u ++ (List.range n).map f) (f n)

end Runs

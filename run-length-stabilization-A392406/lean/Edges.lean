import Base
namespace Runs

abbrev Edge := List Nat × List Nat
def Sep (q : List Nat) (ps : List Edge) : Prop :=
  ∀ e ∈ ps, R (q ++ e.1) ≠ R (q ++ e.2)

end Runs

import Small
import Chain
namespace Runs

/-- Three bounds for a fixed prefix V. In the third, take the worst open
run of length 1, so the extra cost before closure is q - 1. -/
def CasesBound (V : List Nat) : Prop :=
  (∀ (q : Nat) (w : List Nat), 0 < q → 2 ≤ V.sum + q →
    Chain (V ++ [q]) w → w.sum + 1 ≤ target (V.sum + q)) ∧
  (∀ (p : Nat) (w : List Nat), 0 < p → V.getLast? = some p →
    R (V ++ [p]) ≠ R (V ++ [p+1]) → Chain (V ++ [p+1]) w →
    w.sum + 2 ≤ target (V.sum + p)) ∧
  (∀ (q : Nat) (w : List Nat), 2 ≤ q →
    R (V ++ [q] ++ [q]) ≠ R (V ++ [q] ++ [1]) →
    Chain (V ++ [q] ++ [q]) w → q + w.sum ≤ target (V.sum + q + 1))

end Runs

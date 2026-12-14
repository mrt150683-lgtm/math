import Spec
import Binary
namespace Runs

def incrLast : List Nat → List Nat
  | [] => []
  | [a] => [a+1]
  | a :: b :: t => a :: incrLast (b :: t)

def advanceH (h : List Nat) (p q : Nat) : List Nat :=
  if p = q then incrLast h else h ++ [1]

def differentH (h : List Nat) : Bool :=
  R (incrLast h) != R (h ++ [1])

def baseR (h : List Nat) := if h = [1] then 0 else R h + 1

def nextLen (h : List Nat) (q : Nat) : Nat :=
  let alt := if q = 1 then 2 else q
  if R (advanceH h q 1) + 1 ≠ baseR h then 1
  else if R (advanceH h q alt) + 1 ≠ baseR h then alt
  else 0

/-- Each occurrence of a large symbol may spend one unit of slope. -/
def fits : Nat → List Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | k+1, h, q, b, c =>
    let v := nextLen h q
    if v = 0 then true
    else decide (v ≤ b) && decide ((if 3 ≤ v then 1 else 0) ≤ c) &&
      fits k (advanceH h q v) v (b-v) (c-(if 3 ≤ v then 1 else 0))

def expandLen (q d : Nat) : Nat := if 3 ≤ q then q+d else q

end Runs

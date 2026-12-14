import Engine
namespace Runs

/-- A and C with the chosen junction already incorporated into u.
    Use the full target even for short seeds. In particular, the line
    2*n+1 alone is too weak at n = 3, 4, 5. The singleton is handled
    separately in from_upper. -/
def testAC (s q : Nat) (u : List Nat) : Bool :=
  (decide (s+q < 2) || fits 22 u q (target (s+q) - 1) 2) &&
  (decide (q < 2) || !differentH u ||
    (decide (q ≤ target (s+q+1)) && fits 22 (incrLast u) q (target (s+q+1)-q) 1) ||
    (decide (18+q ≤ 3*(s+q+1)) && fits 22 (incrLast u) q (3*(s+q+1)-18-q) 2))

-- As in A, use the piecewise target for the entire range of B.
def testB (s p : Nat) (h : List Nat) : Bool :=
  decide (p = 0) || !differentH h ||
    (decide (2 ≤ target (s+p)) && fits 22 (h ++ [1]) (p+1) (target (s+p)-2) 2)

def checkH (h : List Nat) : Bool :=
  let s := h.sum + h.length / 2
  let a := h ++ [1]
  let b := incrLast h
  testAC s 1 a && testAC s 2 a && testAC s 3 a &&
    (h.isEmpty ||
      (testAC s 1 b && testAC s 2 b && testAC s 3 b &&
       testB s 1 h && testB s 2 h))

def treeH : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | k+1, free, h =>
    checkH h &&
    (List.range (free - h.length % 2)).all fun i =>
      treeH k (free - h.length % 2 - (i+1)) ((i+1)::h)

end Runs

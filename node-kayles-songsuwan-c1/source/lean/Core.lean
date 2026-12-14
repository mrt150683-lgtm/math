import Low
import Paths
import Bounds

/-! Normal-play Node-Kayles, written in the coordinates of a hub with
    a,b,c ordinary arms of lengths 1,2,3, d fork arms, and a handle of
    length h. The options use unbounded counts, one per type of move.
    The article derives the constants by deleting closed neighbourhoods. -/
namespace Fork

abbrev Val := Nat → Nat → Nat → Nat → Nat → Nat

def opts (f : Val) (a b c d h : Nat) : List Nat :=
  let off := a%2 ^^^ b%2 ^^^ (2*(c%2))
  let hub := b%2 ^^^ c%2 ^^^ (3*(d%2))
  [hub ^^^ path (h-1)] ++
  (if 0 < h then [off ^^^ path (h-2)] else []) ++
  (if 0 < a ∨ 0 < b ∨ 0 < d then [off ^^^ 1 ^^^ path h] else []) ++
  (if 0 < c then [off ^^^ 3 ^^^ path h] else []) ++
  (if 0 < b then [f a (b-1) c d h] else []) ++
  (if 0 < c then [f a b (c-1) d h, f (a+1) b (c-1) d h] else []) ++
  (if 0 < d then [f a b c (d-1) h ^^^ 2, f (a+1) b c (d-1) h,
      f a (b+1) c (d-1) h, f a b (c+1) (d-1) h ^^^ 1] else []) ++
  (List.range (h-1)).map fun r => f a b c d r ^^^ path (h-3-r)

def weight (a b c d h : Nat) := a + 2*b + 3*c + 6*d + h

def eval : Nat → Val
  | 0 => fun _ _ _ _ _ => 0
  | n+1 => fun a b c d h => mex (opts (eval n) a b c d h)

/-- Value of the specialised recurrence of Sections 1 and 2. Its recursion
    budget is one plus the number of non-hub vertices. The loop over handle
    lengths in the certificate is restricted to h ≤ 119. No bound is imposed
    on the four multiplicities. The identification with play on a graph is
    the mathematical argument in the paper. -/
def grundy (a b c d h : Nat) := eval (weight a b c d h + 1) a b c d h

def address (x : Nat × Nat × Nat × Nat) :=
  let (a,b,c,d) := x
  (((min b d * 40 + (35+b-d)) * 9 + c) * 3 + a) * 120

def lookup (t : ByteArray) (start h : Nat) := (t.get! (start+h)).toNat - 48

/-- Read a certificate row at handle lengths 0 through 119 only. The
    function path, in contrast, is defined by the recurrence for every n. -/
def table (t : ByteArray) (a b c d : Nat) : Nat → Nat :=
  lookup t (address (reduce a b c d))

def valid (t : ByteArray) (a b c d h : Nat) :=
  test (table t a b c d h) (opts (table t) a b c d h)

def sweep (t : ByteArray) : Bool :=
  (List.range 23).all fun u =>
  (List.range 44).all fun w =>
  (List.range 10).all fun c =>
  (List.range 4).all fun a =>
  (List.range 120).all fun h =>
    valid t a (u + (w-37)) c (u + (37-w)) h

end Fork

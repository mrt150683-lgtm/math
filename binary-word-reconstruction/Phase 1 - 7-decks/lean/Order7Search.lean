import Order7Data
import Order7Rows

/-!
The order-7 census as one Boolean computation, `search`, for the kernel.

* E stage: the 24 centred sums e_i = v(23-i) + v(24+i) against the four even
  moment columns (1, t, t^2, t^3), t = i(i+1).
* D stage, run at each E leaf: the pairs (v(23-i), v(24+i)) against the three
  odd columns (2i+1)(1, t, t^2), restricted to the variants allowed by e_i.
* At each D leaf the difference (p, q) must be one of the 647 rows in
  Order7Rows.lean; the rows are completed separately (Order7Comp.lean).

The meaning of every piece is established in Order7Proof.lean.
-/

noncomputable section

namespace SevenDeck.Order7
open SevenDeck.Box

/-! ## D stage -/

def mkD (t : DTab) (e : Nat) : Level DTag := ⟨t.cuts, t.var.getD e []⟩

def levelsD (epath : List Nat) : List (Level DTag) := List.zipWith mkD tablesD epath.reverse

def pOf (dpath : List DTag) : List Bool := (dpath.map (·.1)).reverse ++ dpath.map (·.2.2.1)
def qOf (dpath : List DTag) : List Bool := (dpath.map (·.2.1)).reverse ++ dpath.map (·.2.2.2)

/-- Membership of a difference (p, q) in the list of rows. -/
def rowMem (p q : List Bool) : Bool := rowsList.any (fun r => decide (r = (p, q)))

/-- At a zero final state the difference must be one of the listed rows. -/
def baseD (sp sn : List Nat) (dpath : List DTag) : Bool :=
  bor (bnot (eqN sp sn)) (rowMem (pOf dpath) (qOf dpath))

def checkD (epath : List Nat) : Bool := check baseD (levelsD epath) [] [] []

/-! ## E stage -/

/-- At a zero final state the D stage must succeed. -/
def baseE (sp sn : List Nat) (epath : List Nat) : Bool := bor (bnot (eqN sp sn)) (checkD epath)

def search : Bool := check baseE levelsE [] [] []

end SevenDeck.Order7

import Order7Split

/-!
Static properties of the literal tables in Order7Data.lean, each checked by
the kernel. These are the only facts about the tables that the proof uses.
-/

noncomputable section

namespace SevenDeck.Order7
open SevenDeck.Box

/-- Centred moment parameter t = i(i+1). -/
def tc (i : Nat) : Nat := i * (i + 1)
/-- Even columns for centred index i. -/
def colE (i : Nat) : List Nat := [1, tc i, tc i * tc i, tc i * tc i * tc i]
/-- Odd columns for centred index i. -/
def colD (i : Nat) : List Nat := [2*i+1, (2*i+1) * tc i, (2*i+1) * (tc i * tc i)]

/-- The child changes the state by s * col, where s = sp - sn as an integer
given by a positive part a and a negative part b. -/
def repKid (a b : Nat) (col : List Nat) (dp dn : List Nat) : Bool :=
  eqN (addN dp (col.map (b * ·))) (addN dn (col.map (a * ·)))

def fullD : List (Level DTag) := tablesD.map fun t => ⟨t.cuts, t.full⟩

/-- E children: tag t means value t - 2. -/
def repE : Bool :=
  (List.range 24).all fun k =>
    ((levelsE.getD k ⟨[], []⟩).kids.all fun c =>
      decide (c.tag ≤ 4) && repKid (c.tag - 2) (2 - c.tag) (colE (23 - k)) c.dp c.dn)

def bi (b : Bool) : Nat := if b then 1 else 0

/-- D children: tag (L=+1, L=-1, R=+1, R=-1); the value is R - L. -/
def repDKid (k : Nat) (c : Child DTag) : Bool :=
  !(c.tag.1 && c.tag.2.1) && !(c.tag.2.2.1 && c.tag.2.2.2) &&
  repKid (bi c.tag.2.2.1 + bi c.tag.2.1) (bi c.tag.1 + bi c.tag.2.2.2) (colD (23 - k)) c.dp c.dn

/-- Every variant child is a full child, represents its value, and has L + R = t - 2. -/
def repD : Bool :=
  (List.range 24).all fun k =>
    let t := tablesD.getD k ⟨[], [], []⟩
    (List.range 5).all fun e =>
      (t.var.getD e []).all fun c =>
        decide (c ∈ t.full) && repDKid k c &&
        decide (bi c.tag.1 + bi c.tag.2.2.1 + 2 = e + bi c.tag.2.1 + bi c.tag.2.2.2)

/-- The tag of the pair (L, R) of values in {-1, 0, 1}. -/
def dtag (l r : Int) : DTag := (l == 1, l == -1, r == 1, r == -1)

/-- Coverage: E level 0 offers 0, 1, 2, other levels offer -2..2. -/
def coverE : Bool :=
  (List.range 24).all fun k =>
    ((if k = 0 then [2, 3, 4] else [0, 1, 2, 3, 4]).all fun t =>
      (levelsE.getD k ⟨[], []⟩).kids.any fun c => decide (c.tag = t))

/-- Coverage: every pair (L, R) with L + R = t - 2 is offered by variant t,
with R = 1 on level 0. -/
def coverD : Bool :=
  (List.range 24).all fun k =>
    ([-1, 0, 1] : List Int).all fun l => ([-1, 0, 1] : List Int).all fun r =>
      !(decide (k = 0 → r = 1)) ||
        (((tablesD.getD k ⟨[], [], []⟩).var.getD (l + r + 2).toNat []).any fun c =>
          decide (c.tag = dtag l r))

theorem validE : validB levelsE = true := by decide +kernel
theorem validFullD : validB fullD = true := by decide +kernel
theorem repE_ok : repE = true := by decide +kernel
theorem repD_ok : repD = true := by decide +kernel
theorem coverE_ok : coverE = true := by decide +kernel
theorem coverD_ok : coverD = true := by decide +kernel

end SevenDeck.Order7

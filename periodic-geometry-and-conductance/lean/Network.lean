import Shells
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/- Right-facing bonds in one cell.  A pair (x,d) has origin x and
   horizontal displacement d.  Only the nearest vertical lift is used
   here.  At squared length at most 52 that lift is unique. -/
namespace CrystalPDD.Power
abbrev Site := ℕ
abbrev Edge := ℕ × ℕ
abbrev Pattern := ℤ → ℕ
def dst (e : Edge) := (e.1 + e.2) % 84
def wind (e : Edge) := (e.1 + e.2) / 84
def r2 (e : Edge) :=
  let t : ℤ := ((4 * (e.2:ℤ) + 7) % 14) - 7
  e.2 ^ 2 + (t * t).toNat

def short (U : Pattern) (m : ℕ) : List Edge :=
  ((List.range 84).filter (fun (x : ℕ) => U (x : ℤ) == 1)).flatMap fun (x : ℕ) =>
    (([1,2,3,4,5,6,7] : List ℕ).filter fun (d : ℕ) =>
      U (Int.ofNat (x + d)) == 1 && decide (r2 (x,d) ≤ m)).map (fun (d : ℕ) => (x,d))

def valA (x : ℕ) : ℕ := if x ≤ 7 then 0 else if x ≤ 66 then 2 else 4
def valB (x : ℕ) : ℕ := if x ≤ 30 then 0 else 1

-- Integer flows. In A, the two paths coincide from site 3 to site 77.
def flowA (e : Edge) : ℕ :=
  if [(0,3),(1,2),(77,1),(77,7),(78,7)].contains e then 1
  else if [(3,4),(7,7),(14,4),(18,3),(21,3),(24,2),(26,4),(30,1),
           (31,4),(35,3),(38,4),(42,3),(45,4),(49,1),(50,4),(54,3),
           (57,3),(60,3),(63,3),(66,7),(73,4)].contains e then 2 else 0

def flowB (e : Edge) : ℕ :=
  if [(0,7),(7,4),(11,7),(18,7),(25,2),(27,3),(30,6),(36,3),(39,3),
      (42,7),(49,4),(53,7),(60,7),(67,7),(74,3),(77,7)].contains e then 1 else 0

def ends (l : List Edge) (j : Edge → ℕ) (p : Edge → ℕ) :=
  l.flatMap (fun e => List.replicate (j e) (p e))

def total (l : List Edge) (g : Edge → ℕ) := (l.map g).sum
def high (m : ℕ) (j : Edge → ℕ) (e : Edge) := if r2 e = m then (j e)^2 else 0
def low (m : ℕ) (j : Edge → ℕ) (e : Edge) := if r2 e = m then 0 else (j e)^2

def FlowCert (l : List Edge) (m : ℕ) (j : Edge → ℕ) (s a b : ℕ) : Prop :=
  ends l j dst = (ends l j Prod.fst).drop s ++ (ends l j Prod.fst).take s ∧
  total l (fun e => j e * wind e) = s ∧
  total l (high m j) = a ∧ total l (low m j) = b ∧
  l.all (fun e => decide (r2 e ≤ m)) = true

def jump (v : ℕ → ℕ) (p : ℕ) (e : Edge) :=
  v (dst e) + p * wind e - v e.1

def TrialCert (l : List Edge) (m : ℕ) (v : ℕ → ℕ) (p a : ℕ) : Prop :=
  total l (fun e => (jump v p e)^2) = a ∧
  l.all (fun e => decide (v e.1 ≤ v (dst e) + p * wind e) &&
    (r2 e == m || jump v p e == 0)) = true

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

theorem certA : FlowCert (short S 49) 49 flowA 2 10 79 ∧
    TrialCert (short S 49) 49 valA 5 10 := by
  unfold FlowCert TrialCert
  decide +kernel
theorem certB : FlowCert (short T 52) 52 flowB 1 1 15 ∧
    TrialCert (short T 52) 52 valB 1 1 := by
  unfold FlowCert TrialCert
  decide +kernel

noncomputable section
abbrev Voltage := ℕ → ℝ
def dropV (v : Voltage) (e : Edge) := v (dst e) + (wind e:ℝ) - v e.1
def trial (v : ℕ → ℕ) (p : ℕ) : Voltage := fun x => (v x : ℝ) / (p:ℝ)

-- The short part of the power, divided by q^m.
def energy (l : List Edge) (m : ℕ) (q : ℝ) (v : Voltage) : ℝ :=
  (l.map fun e => (dropV v e)^2 / q^(m-r2 e)).sum

theorem tsum_cast (l : List Edge) (g : Edge → ℕ) :
    (l.map fun e => (g e:ℝ)).sum = (total l g:ℝ) := by
  unfold total
  induction l with
  | nil => simp
  | cons e l ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]

theorem sum_ends (l : List Edge) (j p : Edge → ℕ) (v : Voltage) :
    ((ends l j p).map v).sum = (l.map fun e => (j e:ℝ) * v (p e)).sum := by
  induction l with
  | nil => simp [ends]
  | cons e l ih =>
    simp only [ends, List.flatMap_cons, List.map_append, List.map_replicate, List.sum_append,
      List.sum_replicate, nsmul_eq_mul, List.map_cons, List.sum_cons] at *
    rw [ih]

theorem map_sub (l : List Edge) (f g : Edge → ℝ) :
    (l.map fun e => f e - g e).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

theorem sum_drop {l : List Edge} {m s a b : ℕ} {j : Edge → ℕ}
    (h : FlowCert l m j s a b) (v : Voltage) :
    (l.map fun e => (j e:ℝ) * dropV v e).sum = (s:ℝ) := by
  have hp : (ends l j dst).Perm (ends l j Prod.fst) := by
    rw [h.1]
    exact List.perm_append_comm.trans (by rw [List.take_append_drop])
  have hh := (hp.map v).sum_eq
  rw [sum_ends, sum_ends] at hh
  rw [← h.2.1, ← tsum_cast]
  simp only [dropV, mul_sub, mul_add, Nat.cast_mul, map_sub, List.sum_map_add]
  rw [hh]
  ring

#print axioms sum_drop
#print axioms certA
#print axioms certB
end
end CrystalPDD.Power

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

noncomputable section
namespace Planar

abbrev Pt := ℝ × ℝ
def R (x : Pt) : Pt := (x.1, -x.2)
def d (x y : Pt) : ℝ := (x.1-y.1)^2 + (x.2-y.2)^2

def RowSums {ι : Type} [Fintype ι] (X Y : ι → Pt) : Prop :=
  ∀ i, ∑ j, d (X i) (X j) = ∑ j, d (Y i) (Y j)

/-- Taking M = Fin 2 asks only for the parity of each distance multiplicity. -/
def TestRows (M : Type) [AddCommGroup M] {ι : Type} [Fintype ι] (X Y : ι → Pt) : Prop :=
  ∀ (i : ι) (f : ℝ → M), ∑ j, f (d (X i) (X j)) = ∑ j, f (d (Y i) (Y j))

@[simp] theorem RR (x : Pt) : R (R x) = x := by simp [R]
theorem R_inj : Function.Injective R := Function.LeftInverse.injective RR
theorem d_sym (x y : Pt) : d x y = d y x := by unfold d; ring
@[simp] theorem d_RR (x y : Pt) : d (R x) (R y) = d x y := by unfold R d; dsimp; ring
theorem d_R (x y : Pt) : d (R x) y = d x (R y) := by rw [← d_RR x (R y), RR]
theorem d_zero (x y : Pt) : d x y = 0 ↔ x = y := by
  rw [d, Prod.ext_iff]
  constructor
  · intro h
    exact ⟨by nlinarith [sq_nonneg (x.2-y.2)], by nlinarith [sq_nonneg (x.1-y.1)]⟩
  · rintro ⟨a,b⟩
    simp [a,b]

end Planar

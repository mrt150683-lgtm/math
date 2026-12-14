import Shells

/- Integer path and cut certificates for the two periodic point sets.
   The step lengths 1,2,3,4,7 are called strong, and 5,6 weak. -/
namespace CrystalPDD

def strongStep (d : Int) : Prop := d ∈ ([1, 2, 3, 4, 7] : List Int)
def weakStep (d : Int) : Prop := d = 5 ∨ d = 6

instance (d : Int) : Decidable (strongStep d) := by unfold strongStep; infer_instance
instance (d : Int) : Decidable (weakStep d) := by unfold weakStep; infer_instance

def pathS : List Int :=
  [0, 7, 14, 21, 24, 31, 38, 45, 49, 50, 57, 59, 66, 73, 77, 84]

theorem path_endpoints :
    pathS.length = 16 ∧ pathS[0] = 0 ∧ pathS[15] = 84 := by
  decide +kernel

theorem path_steps : ∀ i : Fin 15,
    let x := pathS[i.val]
    let y := pathS[i.val + 1]'(by rw [path_endpoints.1]; omega)
    0 ≤ x ∧ x < 84 ∧ x < y ∧ y ≤ 84 ∧
      S x = 1 ∧ S y = 1 ∧ strongStep (y - x) := by
  decide +kernel

theorem gap_T (z : Int) (lo : 30 < z) (hi : z < 35) : T z = 0 := by
  unfold T evenLayer oddLayer
  split <;> split <;> omega

/-- Exact characterization, including both directions and strict crossing
    immediately after 30. There is no lower bound on x or upper bound on y
    other than the one forced by the length of the step. -/
theorem cut_T (x y : Int) :
    (x ≤ 30 ∧ 30 < y ∧ T x = 1 ∧ T y = 1 ∧ 1 ≤ y - x ∧ y - x ≤ 7) ↔
    ((x = 30 ∧ y = 35) ∨ (x = 30 ∧ y = 36)) := by
  constructor
  · rintro ⟨h₁, h₂, hx, hy, _, h₇⟩
    have h₃ : 35 ≤ y := by
      by_cases h : y < 35
      · have := gap_T y h₂ h
        omega
      · omega
    unfold T evenLayer oddLayer at hx hy
    split at hx <;> split at hx <;> split at hy <;> split at hy <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

theorem across_gap_T (x y : Int) (hx : T x = 1) (hy : T y = 1)
    (lo : x ≤ 30) (hi : 35 ≤ y) (d : 1 ≤ y - x) (short : y - x ≤ 7) :
    ((x = 30 ∧ y = 35) ∨ (x = 30 ∧ y = 36)) ∧
    weakStep (y - x) ∧ ¬strongStep (y - x) := by
  have h := (cut_T x y).mp ⟨lo, by omega, hx, hy, d, short⟩
  refine ⟨h, ?_⟩
  rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

private theorem period_mul (x n : Int) :
    S (x + 84 * n) = S x ∧ T (x + 84 * n) = T x := by
  unfold S T evenLayer oddLayer
  rw [show (x + 84 * n) % 12 = x % 12 by omega,
      show (x + 84 * n) % 14 = x % 14 by omega,
      show (-(x + 84 * n)) % 14 = (-x) % 14 by omega]
  exact ⟨rfl, rfl⟩

theorem translated_steps (n : Int) (i : Fin 15) :
    let a := pathS[i.val] + 84 * n
    let b := pathS[i.val + 1]'(by rw [path_endpoints.1]; omega) + 84 * n
    84 * n ≤ a ∧ a < 84 * (n + 1) ∧ a < b ∧ b ≤ 84 * (n + 1) ∧
      S a = 1 ∧ S b = 1 ∧ strongStep (b - a) := by
  have h := path_steps i
  dsimp only at h ⊢
  rcases h with ⟨h₁, h₂, h₃, h₄, hx, hy, hd⟩
  rw [(period_mul _ n).1, (period_mul _ n).1, hx, hy]
  refine ⟨by omega, by omega, by omega, by omega, rfl, rfl, ?_⟩
  rw [show ∀ u v : Int, u + 84 * n - (v + 84 * n) = u - v by intros; omega]
  exact hd

theorem translated_cut (n x y : Int) :
    (x ≤ 30 + 84 * n ∧ 30 + 84 * n < y ∧ T x = 1 ∧ T y = 1 ∧
      1 ≤ y - x ∧ y - x ≤ 7) ↔
    ((x = 30 + 84 * n ∧ y = 35 + 84 * n) ∨
     (x = 30 + 84 * n ∧ y = 36 + 84 * n)) := by
  have h := cut_T (x + 84 * (-n)) (y + 84 * (-n))
  rw [(period_mul x (-n)).2, (period_mul y (-n)).2] at h
  omega

theorem crossing_is_weak (n x y : Int)
    (lo : x ≤ 30 + 84 * n) (hi : 30 + 84 * n < y)
    (hx : T x = 1) (hy : T y = 1) (short : y - x ≤ 7) :
    weakStep (y - x) ∧ ¬strongStep (y - x) := by
  have h := (translated_cut n x y).mp ⟨lo, hi, hx, hy, by omega, short⟩
  have d : y - x = 5 ∨ y - x = 6 := by omega
  rcases d with d | d <;> rw [d] <;> decide

#print axioms crossing_is_weak
#print axioms path_endpoints
#print axioms path_steps
#print axioms gap_T
#print axioms cut_T
#print axioms across_gap_T
#print axioms translated_steps
#print axioms translated_cut

end CrystalPDD


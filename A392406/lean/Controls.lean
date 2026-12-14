import Exact
namespace Runs

-- Separate numerical checks at the exceptional lengths and crossover.
example : (List.range 6).map target = [0,6,5,5,7,9] := by decide +kernel
example : [18,19,20,35].map target = [37,39,42,87] := by decide +kernel
example : R ([1,0,0] : List Int) = 3 := by decide +kernel
example : iterateSeed [0] 3 = [0,0,1,3] := by decide +kernel
example : fits 22 [2] 1 4 2 = true := by decide +kernel
example : fits 22 [2] 1 3 2 = false := by decide +kernel
example : fits 22 [1,3,2] 3 6 2 = true := by decide +kernel
example : fits 22 [1,3,2] 3 6 1 = false := by decide +kernel

theorem one_less_fails (n : Nat) (hn : 1 ≤ n) :
    ∃ x : List Int, x.length = n ∧ ¬ ConstantFrom x (target n - 1) := by
  obtain ⟨x,hx,ht⟩ := attainment n hn
  refine ⟨x,hx,?_⟩
  rw [ht]
  have hp : 0 < target n := by
    by_cases h : n = 1
    · rw [h]; decide
    · have := target_mono (m := 2) (n := n) (by decide) (by omega)
      have : target 2 = 5 := by decide
      omega
  omega

theorem million (k : Nat) :
    (∀ x : List Int, x.length = 1000000 → ConstantFrom x k) ↔ 2999982 ≤ k :=
  exact_maximum 1000000 (by decide) k

#print axioms Runs.one_less_fails
#print axioms Runs.million
#print axioms Runs.fits_sound
#print axioms Runs.covered_short
#print axioms Runs.checkH_sound
#print axioms Runs.long_cases12
#print axioms Runs.from_upper
#print axioms Runs.R_step

end Runs

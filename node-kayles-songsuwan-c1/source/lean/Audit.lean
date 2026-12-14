import Result
import Components
#print axioms Fork.path_recurrence
#print axioms Fork.path_low
#print axioms Fork.test_sound
#print axioms Fork.path_eq
#print axioms Fork.same_padded
#print axioms Fork.all_valid
#print axioms Fork.from_valid
#print axioms Fork.clipped_119
#check Fork.formula
#check Fork.periods_iff
#check Fork.no_period_two
#check Fork.exceptions_iff

example : Fork.grundy 0 0 0 12 110 = 7 := Fork.formula 12 (by decide)
example : Fork.grundy 0 0 0 14 110 = 3 := Fork.formula 14 (by decide)

namespace Fork

/-- First input beyond the cache. The path definition computes its
    options by the same recurrence outside the cached range. -/
theorem firstUncached : path 120 = 3 := by
  rw [path_recurrence]
  exact test_exact (by decide +kernel) (by decide)

#print axioms firstUncached

end Fork

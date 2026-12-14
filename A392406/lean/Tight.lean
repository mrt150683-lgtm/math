import ExtraPairs
import Weight

namespace Runs

-- Regenerate with tight.py. Each obstruction cites a subset of extendedPairs.
def tightAtlas : List Obstruction := [
  ⟨[1, 1, 1, 1], [0, 2], 0⟩,
  ⟨[1, 2, 1, 2], [0, 4], 1⟩,
  ⟨[1, 2, 2, 2], [8], 0⟩,
  ⟨[2, 1, 1, 1], [2], 0⟩,
  ⟨[2, 1, 2, 1], [0, 4], 1⟩,
  ⟨[2, 2, 2, 2], [0, 8], 0⟩,
  ⟨[1, 1, 1, 2, 2], [7], 0⟩,
  ⟨[1, 1, 2, 1, 2], [1, 6], 1⟩,
  ⟨[2, 2, 1, 1, 2], [4], 0⟩,
  ⟨[2, 2, 2, 1, 1], [7], 0⟩,
  ⟨[1, 1, 1, 2, 1, 2], [2, 7], 1⟩,
  ⟨[1, 1, 2, 1, 1, 2], [1, 2, 8], 2⟩,
  ⟨[1, 2, 2, 1, 2, 1], [10], 0⟩,
  ⟨[2, 2, 1, 2, 2, 1], [2, 4, 6, 10], 2⟩,
  ⟨[2, 2, 2, 1, 2, 1], [0, 10], 1⟩,
  ⟨[1, 1, 1, 2, 1, 1, 2], [2, 3, 9], 2⟩,
  ⟨[1, 1, 2, 2, 1, 2, 2], [10, 12], 1⟩,
  ⟨[2, 2, 2, 1, 2, 2, 1], [7, 9, 11, 14], 2⟩,
  ⟨[2, 2, 1, 2, 1, 1, 2, 2, 1, 1, 1, 2], [4, 6, 20], 2⟩,
  ⟨[2, 2, 1, 2, 1, 1, 2, 2, 1, 2, 1, 1], [0, 3, 4, 6, 10, 20], 2⟩
  ]

def tightTree : Tree :=
  (.fork (.fork (.fork (.fork (.leaf 0 0)
  (.fork (.fork (.fork (.leaf 3 3)
  (.leaf 0 15))
  (.leaf 0 10))
  (.leaf 0 6)))
  (.fork (.fork (.fork (.leaf 2 3)
  (.leaf 0 11))
  (.leaf 0 7))
  (.fork (.fork (.fork (.fork (.leaf 4 0)
  (.fork (.fork (.fork (.leaf 7 3) (.leaf 4 15)) (.leaf 4 10)) (.leaf 4 6)))
  (.leaf 2 8))
  (.fork (.fork (.fork (.leaf 5 3) (.fork (.fork (.fork (.leaf 8 3) (.leaf 6 11)) (.leaf 6 7)) (.fork (.fork (.fork (.fork (.leaf 10 0) (.leaf 2 18)) (.leaf 8 8)) (.fork (.fork (.leaf 2 19) (.leaf 10 1)) (.leaf 6 16))) (.fork (.fork (.leaf 8 9) (.fork (.leaf 8 14) (.fork (.leaf 8 17) (.leaf 11 2)))) (.leaf 8 5)))))
  (.leaf 4 1))
  (.leaf 0 16)))
  (.fork (.fork (.leaf 2 9)
  (.fork (.leaf 2 14)
  (.fork (.leaf 2 17) (.leaf 5 2))))
  (.leaf 2 5)))))
  (.fork (.fork (.fork (.leaf 1 3)
  (.fork (.fork (.fork (.leaf 4 3)
  (.leaf 2 11))
  (.leaf 2 7))
  (.fork (.fork (.fork (.fork (.leaf 6 0) (.fork (.fork (.fork (.leaf 9 3) (.leaf 6 15)) (.leaf 6 10)) (.leaf 6 6))) (.leaf 4 8))
  (.fork (.fork (.fork (.leaf 7 3) (.fork (.fork (.fork (.leaf 10 3) (.leaf 8 11)) (.leaf 8 7)) (.fork (.fork (.fork (.fork (.leaf 12 0) (.leaf 4 18)) (.leaf 10 8)) (.fork (.fork (.leaf 4 19) (.leaf 12 1)) (.leaf 8 16))) (.fork (.fork (.leaf 10 9) (.fork (.leaf 10 14) (.fork (.leaf 10 17) (.leaf 13 2)))) (.leaf 10 5))))) (.leaf 6 1)) (.leaf 2 16)))
  (.fork (.fork (.leaf 4 9) (.fork (.leaf 4 14) (.fork (.leaf 4 17) (.leaf 7 2))))
  (.leaf 4 5)))))
  (.leaf 0 1))
  (.fork (.fork (.fork (.fork (.leaf 3 0)
  (.fork (.fork (.fork (.leaf 6 3) (.leaf 3 15)) (.leaf 3 10))
  (.leaf 3 6)))
  (.leaf 1 8))
  (.fork (.leaf 0 12)
  (.fork (.leaf 1 13)
  (.leaf 3 2))))
  (.leaf 0 2))))
  (.fork (.fork (.fork (.leaf 0 3)
  (.fork (.fork (.fork (.leaf 3 3)
  (.leaf 1 11))
  (.leaf 1 7))
  (.fork (.fork (.fork (.fork (.leaf 5 0) (.fork (.fork (.fork (.leaf 8 3) (.leaf 5 15)) (.leaf 5 10)) (.leaf 5 6)))
  (.leaf 3 8))
  (.fork (.fork (.fork (.leaf 6 3) (.fork (.fork (.fork (.leaf 9 3) (.leaf 7 11)) (.leaf 7 7)) (.fork (.fork (.fork (.fork (.leaf 11 0) (.leaf 3 18)) (.leaf 9 8)) (.fork (.fork (.leaf 3 19) (.leaf 11 1)) (.leaf 7 16))) (.fork (.fork (.leaf 9 9) (.fork (.leaf 9 14) (.fork (.leaf 9 17) (.leaf 12 2)))) (.leaf 9 5))))) (.leaf 5 1))
  (.leaf 1 16)))
  (.fork (.fork (.leaf 3 9)
  (.fork (.leaf 3 14) (.fork (.leaf 3 17) (.leaf 6 2))))
  (.leaf 3 5)))))
  (.fork (.leaf 0 4)
  (.fork (.fork (.fork (.fork (.leaf 4 0)
  (.fork (.fork (.fork (.leaf 7 3) (.leaf 4 15)) (.leaf 4 10)) (.leaf 4 6)))
  (.leaf 2 8))
  (.fork (.leaf 1 12)
  (.fork (.leaf 2 13)
  (.leaf 4 2))))
  (.leaf 1 2))))
  (.fork (.fork (.fork (.fork (.leaf 2 0)
  (.fork (.fork (.fork (.leaf 5 3) (.leaf 2 15))
  (.leaf 2 10))
  (.leaf 2 6)))
  (.leaf 0 8))
  (.fork (.fork (.fork (.leaf 3 3)
  (.fork (.fork (.fork (.leaf 6 3) (.leaf 4 11)) (.leaf 4 7))
  (.fork (.fork (.fork (.fork (.leaf 8 0) (.leaf 0 18)) (.leaf 6 8)) (.fork (.fork (.leaf 0 19) (.leaf 8 1)) (.leaf 4 16))) (.fork (.fork (.leaf 6 9) (.fork (.leaf 6 14) (.fork (.leaf 6 17) (.leaf 9 2)))) (.leaf 6 5)))))
  (.leaf 2 1))
  (.fork (.leaf 0 13)
  (.leaf 2 2))))
  (.fork (.fork (.leaf 0 9)
  (.fork (.leaf 0 14)
  (.fork (.leaf 0 17)
  (.leaf 3 2))))
  (.leaf 0 5)))))

def tightForbidden := tightAtlas.map Obstruction.word

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem tight_obstructions : tightAtlas.all validateExtended = true := by decide +kernel

theorem tight_covered : covers tightForbidden tightTree [] = true := by decide +kernel

theorem tight_checked : boundsOK 25 16 tightTree [] = true := by decide +kernel

/-- Sum counts original entries. Length counts completed runs. -/
theorem tight_limits (w : List Nat) (hr : RealBlock w) (hb : ∀ a ∈ w, a = 1 ∨ a = 2) :
    w.sum ≤ 25 ∧ w.length ≤ 16 :=
  bounds_bound 25 16 tightForbidden tightTree tight_covered
    (exclude_extended tightAtlas tight_obstructions) tight_checked w hr hb

theorem tight_bound (w : List Nat) (hr : RealBlock w) (hb : ∀ a ∈ w, a = 1 ∨ a = 2) :
    w.sum ≤ 25 := (tight_limits w hr hb).1

#print axioms Runs.tight_obstructions
#print axioms Runs.tight_covered
#print axioms Runs.tight_checked
#print axioms Runs.tight_limits
#print axioms Runs.tight_bound

end Runs

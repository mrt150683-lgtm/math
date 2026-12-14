import Cover
import Edges

/-!
Produce the comparisons in the same order as `admissible` in check.py.
The argument uses only the move rule and a fresh boundary before the block.
-/

namespace Runs

private def pairsFrom (u : List Nat) : List Nat → List Edge
  | [] => []
  | v :: t =>
    let y := L (u ++ [v])
    let rest := pairsFrom (u ++ [v]) t
    (L u, y) :: (if v = 2 then (L (u ++ [1]), y) :: rest else rest)

/-- Compare the run profiles immediately before and after each move beyond
    the first. A move of length two also passed the test at length one. -/
def pairs : List Nat → List Edge
  | [] => []
  | a :: t => pairsFrom [a] t

private theorem pairsFrom_sound {w p : List Nat} (hp : p ≠ [])
    (hd : p.getLast? ≠ w.head?)
    (hm : ∀ u v t, w = u ++ v :: t → Move (p ++ u) v)
    (u t : List Nat) (hu : u ≠ []) (hw : w = u ++ t) :
    Sep (L p) (pairsFrom u t) := by
  induction t generalizing u with
  | nil => simp [Sep, pairsFrom]
  | cons v t ih =>
    have mv := hm u v t hw
    have tail := ih (u ++ [v]) (by simp) (by simpa using hw)
    -- Since u is nonempty, the join with p stays unchanged for every suffix.
    have shifted (s : List Nat) :
        R (p ++ u ++ s) = R (L p ++ L (u ++ s)) + 1 := by
      have he : p.getLast? ≠ (u ++ s).head? := by
        rw [hw] at hd
        cases u with
        | nil => contradiction
        | cons a t => exact hd
      have hplen := List.length_pos_iff.mpr hp
      have hulen := List.length_pos_iff.mpr hu
      rw [List.append_assoc, R_step _ (by simp only [List.length_append]; omega), L_append he]
    have base : R (p ++ u) = R (L p ++ L u) + 1 := by simpa using shifted []
    intro e he
    rw [pairsFrom, List.mem_cons] at he
    rcases he with rfl | he
    · intro heq
      apply mv.2.1
      exact (shifted [v]).trans ((congrArg Nat.succ heq.symm).trans base.symm)
    · split at he
      next hv =>
        rcases List.mem_cons.mp he with rfl | he
        · intro heq
          apply mv.2.1
          exact (shifted [v]).trans ((congrArg Nat.succ heq.symm).trans
            ((shifted [1]).symm.trans (mv.2.2 1 (by decide) (by omega))))
        · exact tail _ he
      next => exact tail _ he

/-- Every pair associated to an actual block is separated by one common
    nonempty prefix, namely the profile of the preceding completed runs. -/
theorem pairs_sound {w : List Nat} (h : RealBlock w) :
    ∃ q : List Nat, q ≠ [] ∧ Sep q (pairs w) := by
  obtain ⟨p,hp,hd,hm⟩ := h
  refine ⟨L p,L_ne_nil hp,?_⟩
  cases w with
  | nil => simp [Sep, pairs]
  | cons a t => exact pairsFrom_sound hp hd hm [a] t (by simp) rfl

end Runs

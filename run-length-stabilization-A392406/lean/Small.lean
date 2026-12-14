import Witness

namespace Runs

/-- The proposed maximum number of extensions to the start of the final run. -/
def target (n : Nat) : Nat :=
  if n ≤ 5 then [0,6,5,5,7,9][n]?.getD 0 else max (2*n+1) (3*n-18)

/-- A seed at each positive length below 19. -/
def smallSeed : Nat → List Int
  | 1 => [1]
  | 2 => [1,3]
  | 3 => [1,1,3]
  | 4 => [1,1,2,4]
  | 5 => [1,2,1,1,5]
  | n => [7,8,9] ++ List.replicate (n-4) 10 ++ [5]

/-- The small examples all pass the stopping test one step after the
    proposed start, when the last two runs have lengths 1 and 2. -/
private def checkStart (n : Nat) : Bool :=
  let x := smallSeed n
  let k := target n
  let u := iterateSeed x (k-1)
  let v := iterateSeed x k
  let w := iterateSeed x (k+1)
  decide (x.length = n ∧ 0 < k ∧ u.getLast? ≠ v.getLast? ∧ v.getLast? = w.getLast? ∧
    1 < w.length ∧ w.getLast? = some (Int.ofNat (R w)) ∧ (L w).reverse.take 2 = [2,1])

private theorem final12 {h : List Nat} (he : h.reverse.take 2 = [2,1]) : FinalRun h := by
  have ht := List.take_append_drop 2 h.reverse
  rw [he] at ht
  have hd := congrArg List.reverse ht.symm
  rw [List.reverse_reverse, List.reverse_append] at hd
  exact Or.inr ⟨(h.reverse.drop 2).reverse, 1, 2, hd, by decide⟩

private theorem checkStart_sound (n : Nat) (h : checkStart n) :
    (smallSeed n).length = n ∧ ∀ t, ConstantFrom (smallSeed n) t ↔ target n ≤ t := by
  simp only [checkStart, decide_eq_true_eq] at h
  obtain ⟨hlen, hk, hdiff, hsame, hsize, hlast, hfinal⟩ := h
  have hs : StoppingCriterion (iterateSeed (smallSeed n) (target n+1)) :=
    ⟨hsize, hlast, final12 hfinal⟩
  have stable (i : Nat) (hi : target n ≤ i) :
      (iterateSeed (smallSeed n) i).getLast? =
        (iterateSeed (smallSeed n) (target n+1)).getLast? := by
    by_cases he : i = target n
    · rwa [he]
    obtain ⟨hstop, hr⟩ := stopped_forever hs (i-(target n+1))
    rw [← iterateSeed_add, show target n+1+(i-(target n+1)) = i by omega] at hstop hr
    rw [hstop.2.1, hr, hlast]
  refine ⟨hlen, fun t => ⟨?_, ?_⟩⟩
  · intro ht
    apply Nat.le_of_not_gt
    intro hlt
    exact hdiff ((ht (target n-1) (by omega)).trans (ht (target n) (by omega)).symm)
  · intro ht i hi
    exact (stable i (by omega)).trans (stable t ht).symm

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem checked : (List.range 18).all (fun i => checkStart (i+1)) := by
  decide +kernel

theorem small_attainment (n : Nat) (hn : 1 ≤ n) (hu : n < 19) :
    (smallSeed n).length = n ∧ ∀ t, ConstantFrom (smallSeed n) t ↔ target n ≤ t := by
  have h : checkStart (n-1+1) :=
    List.all_eq_true.mp checked (n-1) (List.mem_range.mpr (by omega))
  rw [show n-1+1 = n by omega] at h
  exact checkStart_sound n h

/-- At every positive seed length the proposed bound is attained exactly. -/
theorem attainment (n : Nat) (hn : 1 ≤ n) :
    ∃ x : List Int, x.length = n ∧ ∀ t, ConstantFrom x t ↔ target n ≤ t := by
  by_cases hu : n < 19
  · exact ⟨smallSeed n, small_attainment n hn hu⟩
  · have he : target n = 3*n-18 := by
      rw [target, if_neg (by omega), Nat.max_eq_right (by omega)]
    rw [he]
    exact lower_witness n (by omega)

end Runs

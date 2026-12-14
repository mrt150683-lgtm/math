import Small
import Chain

/-!
A finite segment of a trajectory ending just before a change gives a
finite chain. The argument needs no prior guarantee of eventual stopping.
-/

namespace Runs

private def Same (x : List Int) : Prop :=
  x.getLast? = some (Int.ofNat (R x))

/-- Locate the first change in a finite segment. Until then, the same last
    run grows. Whenever its value is 1 + R u, this gives the exact
    resistance comparisons against u, including the first failure. -/
private theorem close_segment {x : List Int} {V : List Nat} {t n : Nat}
    (hx : 2 ≤ x.length) (hp : L x = V ++ [t]) (hc : ¬ Same (iterateSeed x n)) :
    ∃ r, r ≤ n ∧ ¬ Same (iterateSeed x r) ∧ L (iterateSeed x r) = V ++ [t+r] ∧
      (0 < r → Same x) ∧
      ∀ u : List Nat, x.getLast? = some (Int.ofNat (R u + 1)) →
        R (V ++ [t+r]) ≠ R u ∧ ∀ i, i < r → R (V ++ [t+i]) = R u := by
  obtain ⟨r,hr,early⟩ := first_hit (P := fun i => ¬ Same (iterateSeed x i)) ⟨n,hc⟩
  have same (i : Nat) (hi : i < r) : Same (iterateSeed x i) :=
    Classical.byContradiction (early i hi)
  have block (i : Nat) (hi : i ≤ r) :
      L (iterateSeed x i) = V ++ [t+i] ∧ (iterateSeed x i).getLast? = x.getLast? := by
    induction i with
    | zero => exact ⟨hp,rfl⟩
    | succ i ih =>
      obtain ⟨hlen,hlast⟩ := ih (by omega)
      have he := same i hi
      unfold Same at he
      exact ⟨grow_run he hlen, List.getLast?_concat.trans (he.symm.trans hlast)⟩
  refine ⟨r,Nat.le_of_not_gt (fun h => early n h hc),hr,(block r (by omega)).1,
    same 0,fun u hu => ?_⟩
  have test (i : Nat) (hi : i ≤ r) : Same (iterateSeed x i) ↔ R (V ++ [t+i]) = R u := by
    obtain ⟨hlen,hlast⟩ := block i hi
    rw [Same, hlast, hu, R_step (iterateSeed x i) (by rw [iterateSeed_length]; omega), hlen]
    simp [Int.ofNat_inj, eq_comm]
  exact ⟨fun h => hr ((test r (by omega)).mpr h),
    fun i hi => (test i (by omega)).mp (same i hi)⟩

private theorem prepend_move {u w : List Nat} {v : Nat} (hv : Move u v)
    (hw : Chain (u ++ [v]) w) : Chain u (v :: w) := by
  intro d b t he
  cases d with
  | nil =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj he
    simpa using hv
  | cons a d =>
    obtain ⟨rfl,htail⟩ := List.cons.inj he
    simpa only [List.append_assoc, List.singleton_append] using hw d b t htail

/-- The distance between two changes is the sum of the intervening
    completed run lengths, each satisfying the first-change rule. -/
private theorem between_changes {x : List Int} {n : Nat}
    (hx : 2 ≤ x.length) (hstart : ¬ Same x) (hend : ¬ Same (iterateSeed x n)) :
    ∃ w, Chain (L x) w ∧ w.sum = n := by
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    cases n with
    | zero => exact ⟨[], by intro d v t h; simp at h, rfl⟩
    | succ n =>
      let y := iterateSeed x 1
      have hy : 2 ≤ y.length := by unfold y; rw [iterateSeed_length]; omega
      have hp : L y = L x ++ [1] :=
        (L_append (u := x) (v := [Int.ofNat (R x)]) hstart).trans rfl
      have hc : ¬ Same (iterateSeed y n) := by
        unfold y
        rwa [← iterateSeed_add, Nat.add_comm 1]
      obtain ⟨r,hr,hcut,hlen,_,test⟩ := close_segment hy hp hc
      have hl : y.getLast? = some (Int.ofNat (R (L x) + 1)) := by
        rw [← R_step x hx]
        exact List.getLast?_concat
      obtain ⟨hdiff,heq⟩ := test (L x) hl
      have hm : Move (L x) (1+r) := by
        refine ⟨by omega,hdiff,fun i hi hir => ?_⟩
        rw [show i = 1+(i-1) by omega]
        exact heq _ (by omega)
      have later : ¬ Same (iterateSeed (iterateSeed y r) (n-r)) := by
        rwa [← iterateSeed_add, show r+(n-r) = n by omega]
      obtain ⟨w,hw,hs⟩ := ih (n-r) (by omega) (x := iterateSeed y r)
        (by rw [iterateSeed_length]; omega) hcut later
      rw [hlen] at hw
      exact ⟨(1+r)::w, prepend_move hm hw, by rw [List.sum_cons,hs]; omega⟩

/-- Once the open-run bound is reached, a later change would give a
    chain one entry longer than the bound allows. -/
private theorem closed_tail {x : List Int} {V : List Nat} {t k : Nat}
    (hx : 2 ≤ x.length) (hp : L x = V ++ [t]) (hu : OpenBound V t k) :
    ConstantFrom x k := by
  have stable (n : Nat) (hn : k ≤ n) : Same (iterateSeed x n) := by
    apply Classical.byContradiction
    intro hc
    obtain ⟨r,hr,hcut,hlen,hfirst,test⟩ := close_segment hx hp hc
    have hclose : Closes V t r := by
      by_cases hz : r = 0
      · exact Or.inl hz
      have hl := hfirst (by omega)
      rw [Same, R_step x hx, hp] at hl
      exact Or.inr (And.symm (test _ hl))
    have later : ¬ Same (iterateSeed (iterateSeed x r) (n-r)) := by
      rwa [← iterateSeed_add, show r+(n-r) = n by omega]
    obtain ⟨w,hw,hs⟩ := between_changes (by rw [iterateSeed_length]; omega) hcut later
    rw [hlen] at hw
    have := hu r w hclose hw
    omega
  intro n hn
  induction n with
  | zero => rw [show k = 0 by omega]
  | succ n ih =>
    by_cases he : n+1 = k
    · rw [he]
    have hk : k ≤ n := by omega
    have hl := stable n hk
    unfold Same at hl
    exact List.getLast?_concat.trans (hl.symm.trans (ih hk))

private theorem sum_last (V : List Nat) (t : Nat) : (V ++ [t]).sum = V.sum + t := by
  induction V with
  | nil => simp
  | cons a V ih => simp [ih, Nat.add_assoc]

/-- Transfer a uniform bound on open runs and their finite chains to
    every nonempty integer seed. One extension takes any singleton into
    the length-two case, with exactly the necessary one-entry allowance. -/
theorem from_upper (hu : ∀ (V : List Nat) (t : Nat), (∀ a ∈ V, 0 < a) →
    0 < t → 2 ≤ V.sum + t → OpenBound V t (target (V.sum+t)))
    (x : List Int) (hx : 1 ≤ x.length) : ConstantFrom x (target x.length) := by
  have main (y : List Int) (hy : 2 ≤ y.length) : ConstantFrom y (target y.length) := by
    have hne : y ≠ [] := by intro h; simp [h] at hy
    obtain ⟨V,t,hp⟩ := (List.eq_nil_or_concat (L y)).resolve_left (L_ne_nil hne)
    have hsum := L_sum y
    rw [List.concat_eq_append] at hp
    rw [hp, sum_last] at hsum
    have hpos : ∀ a ∈ V, 0 < a := fun a ha => L_pos (x := y) (by simp [hp,ha])
    have ht : 0 < t := L_pos (x := y) (by simp [hp])
    rw [← hsum]
    exact closed_tail hy hp (hu V t hpos ht (by omega))
  by_cases h : 2 ≤ x.length
  · exact main x h
  have h₁ : x.length = 1 := by omega
  have h₂ : (iterateSeed x 1).length = 2 := by rw [iterateSeed_length,h₁]
  have hs := main (iterateSeed x 1) (by omega)
  rw [h₂] at hs
  rw [h₁,show target 1 = 1 + target 2 by decide]
  intro n hn
  obtain ⟨m,rfl⟩ : ∃ m, n = 1+m := ⟨n-1,by omega⟩
  rw [iterateSeed_add, iterateSeed_add x 1]
  exact hs m (by omega)

end Runs

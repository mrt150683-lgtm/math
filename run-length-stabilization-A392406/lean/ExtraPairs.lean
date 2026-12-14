import Certificates

namespace Runs

/-! A move of length two means the test at one preserved resistance.
Use this equality at *both* endpoints of every change of resistance. -/

private def trials (t : List Nat) : List (List Nat) :=
  if t.head? = some 2 then [[], [1]] else [[]]

private theorem trial_eq {u t s : List Nat} (hs : s ∈ trials t)
    (hm : ∀ a r, t = a :: r → Move u a) :
    R (u ++ s) = R u := by
  unfold trials at hs
  split at hs
  next h =>
    obtain ⟨r, he⟩ := List.head?_eq_some_iff.mp h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · simp
    · exact (hm 2 r he).2.2 1 (by decide) (by decide)
  next =>
    simp only [List.mem_singleton] at hs
    simp [hs]

private def comparisons (u : List Nat) (v : Nat) (t : List Nat) : List Edge :=
  (trials t).flatMap fun y =>
    (trials (v :: t)).map fun x => (L (u ++ x), L ((u ++ [v]) ++ y))

private def extendedFrom (u : List Nat) : List Nat → List Edge
  | [] => []
  | v :: t => comparisons u v t ++ extendedFrom (u ++ [v]) t

/-- For each step after the first, compare all trial states on either side. -/
def extendedPairs : List Nat → List Edge
  | [] => []
  | a :: t => extendedFrom [a] t

private theorem extendedFrom_sound {w p : List Nat} (hp : p ≠ [])
    (hd : p.getLast? ≠ w.head?)
    (hm : ∀ u v t, w = u ++ v :: t → Move (p ++ u) v)
    (u t : List Nat) (hu : u ≠ []) (hw : w = u ++ t) :
    Sep (L p) (extendedFrom u t) := by
  induction t generalizing u with
  | nil => simp [Sep, extendedFrom]
  | cons v t ih =>
    have hw' : w = (u ++ [v]) ++ t := by simpa using hw
    intro e he
    rw [extendedFrom, List.mem_append] at he
    rcases he with he | he
    · obtain ⟨y, hy, h⟩ := List.mem_flatMap.mp he
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      have shift (s : List Nat) :
          R (p ++ u ++ s) = R (L p ++ L (u ++ s)) + 1 := by
        have hd' : p.getLast? ≠ (u ++ s).head? := by
          rw [hw] at hd
          cases u with
          | nil => contradiction
          | cons a r => exact hd
        have := List.length_pos_iff.mpr hp
        have := List.length_pos_iff.mpr hu
        rw [List.append_assoc, R_step _ (by simp only [List.length_append]; omega), L_append hd']
      have pre : R (p ++ u ++ x) = R (p ++ u) :=
        trial_eq hx (fun a r h => hm u a r (by rw [hw, h]))
      have post : R (p ++ (u ++ [v]) ++ y) = R (p ++ (u ++ [v])) :=
        trial_eq hy (fun a r h => hm (u ++ [v]) a r (by rw [hw', h]))
      intro heq
      apply (hm u v t hw).2.1
      rw [List.append_assoc p u [v], ← post, ← List.append_assoc p u [v],
          List.append_assoc (p ++ u) [v] y, ← pre, shift, shift x, ← List.append_assoc u [v] y]
      exact congrArg Nat.succ heq.symm
    · exact ih (u ++ [v]) (by simp) hw' e he

theorem extendedPairs_sound {w : List Nat} (h : RealBlock w) :
    ∃ q : List Nat, q ≠ [] ∧ Sep q (extendedPairs w) := by
  obtain ⟨p, hp, hd, hm⟩ := h
  refine ⟨L p, L_ne_nil hp, ?_⟩
  cases w with
  | nil => simp [Sep, extendedPairs]
  | cons a t => exact extendedFrom_sound hp hd hm [a] t (by simp) rfl

def validateExtended (o : Obstruction) : Bool :=
  let ps := o.indices.filterMap (fun i => (extendedPairs o.word)[i]?)
  (words ps).all (fun x => !x.isEmpty) && reject o.depth ps

theorem exclude_extended (os : List Obstruction) (ho : os.all validateExtended) :
    ∀ w ∈ os.map Obstruction.word, ¬ RealBlock w := by
  intro w hw hr
  obtain ⟨o, h, rfl⟩ := List.mem_map.mp hw
  obtain ⟨q, hq, hs⟩ := extendedPairs_sound hr
  have hv := List.all_eq_true.mp ho _ h
  simp only [validateExtended, Bool.and_eq_true, List.all_eq_true] at hv
  apply reject_sound _ _ _ hv.2 q hq
  · intro e he
    obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp he
    exact hs _ (List.mem_of_getElem? hi)
  · intro x hx
    have H := hv.1 x hx
    intro he
    simp [he] at H

end Runs

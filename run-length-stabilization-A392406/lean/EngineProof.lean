import Engine

namespace Runs

private theorem incr_append (d : List Nat) (a : Nat) :
    incrLast (d ++ [a]) = d ++ [a+1] := by
  induction d with
  | nil => rfl
  | cons b t ih =>
    cases t with
    | nil => rfl
    | cons c t => exact congrArg (List.cons b) ih

private theorem adv_last {V : List Nat} {p : Nat} (hl : V.getLast? = some p) (q : Nat) :
    L (V ++ [q]) = advanceH (L V) p q := by
  unfold advanceH
  split
  next he =>
    subst q
    have hn : V ≠ [] := by intro he; simp [he] at hl
    obtain ⟨d,a,h⟩ := (List.eq_nil_or_concat (L V)).resolve_left (L_ne_nil hn)
    rw [List.concat_eq_append] at h
    rw [grow_run hl h, h, incr_append]
  next he =>
    rw [L_append (u := V) (v := [q]) (by simp [hl,he]), L_single]

/-- The empty prefix uses the sentinel 0, distinct from every next length. -/
theorem adv_eq (V : List Nat) (p q : Nat) (hl : V.getLast?.getD 0 = p) (hq : 0 < q) :
    L (V ++ [q]) = advanceH (L V) p q := by
  cases h : V.getLast? with
  | none =>
    have : p = 0 := by simpa [h,eq_comm] using hl
    subst p
    rw [advanceH, if_neg (by omega), L_append (u := V) (v := [q]) (by simp [h]), L_single]
  | some a =>
    have : a = p := by simpa [h] using hl
    subst a
    exact adv_last h q

theorem diff_other (V : List Nat) (p q : Nat) (hl : V.getLast? = some p) (hne : p ≠ q) :
    (R (V ++ [p]) ≠ R (V ++ [q])) ↔ differentH (L V) = true := by
  have hn : 0 < V.length := List.length_pos_iff.mpr (by intro he; simp [he] at hl)
  rw [R_step (V ++ [p]) (by simp; omega), R_step (V ++ [q]) (by simp; omega),
    adv_last hl, adv_last hl]
  simp [differentH, advanceH, hne]

theorem diff_eq (V : List Nat) (p : Nat) (hl : V.getLast? = some p) :
    (R (V ++ [p]) ≠ R (V ++ [p+1])) ↔ differentH (L V) = true :=
  diff_other V p (p+1) hl (by omega)

private theorem base_eq (U : List Nat) (hn : 0 < U.length) : baseR (L U) = R U := by
  by_cases h : 2 ≤ U.length
  · have he : L U ≠ [1] := by
      intro he
      have hs := L_sum U
      rw [he] at hs
      simp at hs
      omega
    rw [baseR, if_neg he, ← R_step U h]
  · obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (show U.length = 1 by omega)
    rfl

private theorem adv_expand (h : List Nat) (q v d : Nat) :
    advanceH h (expandLen q d) (expandLen v d) = advanceH h q v := by
  have he : expandLen q d = expandLen v d ↔ q = v := by
    unfold expandLen
    split <;> split <;> omega
  simp only [advanceH, he]

/-- The first change, if it occurs, must be at 1 or the alternative
    tested by the engine. Expansion preserves both tests. -/
private theorem next_eq {U : List Nat} {q d a : Nat}
    (hl : U.getLast? = some (expandLen q d)) (hm : Move U a) :
    expandLen (nextLen (L U) q) d = a := by
  have hn : 0 < U.length := List.length_pos_iff.mpr (by intro he; simp [he] at hl)
  have test (i : Nat) :
      R (advanceH (L U) q i) + 1 = R (U ++ [expandLen i d]) := by
    rw [R_step (U ++ [expandLen i d]) (by simp; omega), adv_last hl, adv_expand]
  have ha := hm.1
  unfold nextLen
  dsimp only
  rw [test, test, base_eq U hn, show expandLen 1 d = 1 by rfl]
  by_cases he : a = 1
  · subst a
    rw [if_pos hm.2.1]
    rfl
  have early := hm.2.2 1 (by decide) (by omega)
  have alt : expandLen (if q = 1 then 2 else q) d = a := by
    split
    next hq =>
      subst q
      have hle : ¬ 2 < a := by
        intro hgt
        have h := Option.some.inj (hl.symm.trans (large_move hm hgt))
        change 1 = a at h
        omega
      exact show 2 = a by omega
    next hq =>
      have h1 : expandLen q d ≠ 1 := by unfold expandLen; split <;> omega
      apply Decidable.byContradiction
      intro hne
      exact hm.2.1 ((exceptional (by simp [hl,hne]) (by simp [hl,h1])).trans early)
  rw [if_neg (show ¬ R (U ++ [1]) ≠ R U from fun h => h early),
    if_pos (by rw [alt]; exact hm.2.1), alt]

/-- A successful check bounds every prefix of the actual chain, uniformly
    for every nonnegative enlargement d of the large lengths. -/
theorem fits_sound {U w h : List Nat} {q d b c k : Nat}
    (hq : 0 < q) (hl : U.getLast? = some (expandLen q d)) (hh : L U = h)
    (hw : Chain U w) (hf : fits k h q b c = true) : w.sum ≤ b + c*d := by
  induction k generalizing U w h q b c with
  | zero => simp [fits] at hf
  | succ k ih =>
    cases w with
    | nil => simp
    | cons a w =>
      obtain ⟨hm,hw'⟩ := hw.step
      let v := nextLen h q
      have he : expandLen v d = a := by
        unfold v
        rw [← hh]
        exact next_eq hl hm
      have hv : 0 < v := by
        have := hm.1
        unfold expandLen at he
        split at he <;> omega
      have hlast : (U ++ [a]).getLast? = some (expandLen v d) := by simp [he]
      have hnext : L (U ++ [a]) = advanceH h q v := by
        rw [← he, adv_last hl, adv_expand, hh]
      have hcheck : (v ≤ b ∧ (if 3 ≤ v then 1 else 0) ≤ c) ∧
          fits k (advanceH h q v) v (b-v) (c-(if 3 ≤ v then 1 else 0)) = true := by
        simpa only [fits, if_neg (show nextLen h q ≠ 0 from Nat.ne_of_gt hv), Bool.and_eq_true,
          decide_eq_true_eq] using hf
      obtain ⟨⟨hb,hc⟩,hf'⟩ := hcheck
      have htail := ih hv hlast hnext hw' hf'
      rw [List.sum_cons, ← he, expandLen]
      split
      next hlarge =>
        rw [if_pos hlarge] at hc htail
        have hmul : (c-1)*d + d = c*d := by
          rw [← Nat.succ_mul, show (c-1).succ = c by omega]
        omega
      next hsmall =>
        rw [if_neg hsmall, Nat.sub_zero] at htail
        omega

end Runs

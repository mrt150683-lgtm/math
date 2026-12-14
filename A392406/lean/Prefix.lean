import Base

namespace Runs

def splitAtRun (p : Nat) (x : List Nat) : Nat × List Nat :=
  if x.head? = some p then ((L x).headD 0, (L x).tail) else (0, L x)

def tr (p b : Nat) (x : List Nat) : List Nat :=
  (b + (splitAtRun p x).1) :: (splitAtRun p x).2

theorem strip (q : List Nat) (p a : Nat) (ha : 0 < a) (x : List Nat)
    (hx : x.head? ≠ some p) :
    L (q ++ (List.replicate a p ++ x)) = L (q ++ List.replicate a p) ++ L x := by
  rw [← List.append_assoc]
  apply L_append
  rw [List.getLast?_append, List.getLast?_replicate, if_neg (Nat.ne_of_gt ha)]
  exact Ne.symm hx

theorem decompose (x : List Nat) (p : Nat) (hx : x.head? = some p) :
    ∃ t : List Nat, 0 < (L x).headD 0 ∧ x = List.replicate ((L x).headD 0) p ++ t ∧
       t.head? ≠ some p ∧ (L x).tail = L t := by
  have hne : x ≠ [] := by intro h; simp [h] at hx
  obtain ⟨d, a, k, hk, hd, he⟩ := last_run (List.reverse_ne_nil_iff.mpr hne)
  have hx' := congrArg List.reverse he
  rw [List.reverse_reverse, List.reverse_append, List.reverse_replicate] at hx'
  have ha : a = p := by
    rw [hx', List.head?_append, List.head?_replicate, if_neg (Nat.ne_of_gt hk)] at hx
    exact Option.some.inj hx
  subst a
  have ht : d.reverse.head? ≠ some p := by rwa [List.head?_reverse]
  have hl : L x = k :: L d.reverse := by
    rw [hx']
    simpa only [List.nil_append, L_rep p hk, List.singleton_append] using
      strip [] p k hk d.reverse ht
  rw [hl]
  exact ⟨d.reverse, hk, hx', ht, rfl⟩

theorem transform (d : List Nat) (p b : Nat) (hb : 0 < b)
    (hd : d.getLast? ≠ some p) (x : List Nat) :
    L ((d ++ List.replicate b p) ++ x) = L d ++ tr p b x := by
  have parts : ∃ t, x = List.replicate (splitAtRun p x).1 p ++ t ∧
      t.head? ≠ some p ∧ (splitAtRun p x).2 = L t := by
    by_cases hx : x.head? = some p
    · obtain ⟨t, _, he, ht, hl⟩ := decompose x p hx
      simp only [splitAtRun, if_pos hx]
      exact ⟨t, he, ht, hl⟩
    · simp only [splitAtRun, if_neg hx]
      exact ⟨x, rfl, hx, rfl⟩
  obtain ⟨t, he, ht, hl⟩ := parts
  have hk : 0 < b + (splitAtRun p x).1 := by omega
  have hn : d.getLast? ≠ (List.replicate (b + (splitAtRun p x).1) p).head? := by
    rw [List.head?_replicate, if_neg (Nat.ne_of_gt hk)]
    exact hd
  conv =>
    lhs
    rw [he, ← List.append_assoc, List.append_assoc d, List.replicate_append_replicate,
      List.append_assoc, strip d p _ hk t ht, L_append hn, L_rep p hk]
  simp only [tr, hl, List.append_assoc, List.singleton_append]

private theorem scan_rename (f : Nat → Nat) (hf : ∀ a b, f a = f b ↔ a = b)
    (a n : Nat) (xs : List Nat) :
    scan (f a) n (xs.map f) = scan a n xs := by
  induction xs generalizing a n with
  | nil => rfl
  | cons b xs ih => simp only [List.map_cons, scan, hf, ih]

private theorem R_rename (f : Nat → Nat) (hf : ∀ a b, f a = f b ↔ a = b)
    (xs : List Nat) : R (xs.map f) = R xs := by
  have he : L (xs.map f) = L xs := by
    cases xs with
    | nil => rfl
    | cons a xs => exact scan_rename f hf a 1 xs
  simp only [R, List.length_map, he]

/-- Rotate the interval from M+1 through b+K. This sends b+r to M+1+r
for every r ≤ K, while fixing all the smaller symbols in the tails. -/
private def rotate (b M K i : Nat) : Nat :=
  if i ≤ M then i else if i < b then i+K+1 else if i ≤ b+K then M+1+(i-b) else i

private theorem rotate_eq (b M K : Nat) (hb : M < b) (i j : Nat) :
    rotate b M K i = rotate b M K j ↔ i = j := by
  constructor
  · intro h
    unfold rotate at h
    repeat' first | split at h | omega
  · exact congrArg (rotate b M K)

theorem normalize (q : List Nat) (b M K : Nat) (hb : M < b) :
    ∃ q' : List Nat, (q' = [] ↔ q = []) ∧ ∀ (r : Nat) (t : List Nat),
      r ≤ K → (∀ i ∈ t, i ≤ M) → R (q ++ (b+r)::t) = R (q' ++ (M+1+r)::t) := by
  let f := rotate b M K
  refine ⟨q.map f, List.map_eq_nil_iff, ?_⟩
  intro r t hr ht
  have hval : f (b+r) = M+1+r := by
    dsimp [f, rotate]
    repeat' first | split | omega
  have htail : t.map f = t := by
    calc
      t.map f = t.map id := List.map_congr_left fun i hi => if_pos (ht i hi)
      _ = t := List.map_id t
  rw [← R_rename f (rotate_eq b M K hb), List.map_append, List.map_cons, hval, htail]

end Runs

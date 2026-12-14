import ShapeDefs
import Five

/- A single six-point distance matrix distinguishes the patterns. All
   positions below are relative to the first labelled point. -/
namespace CrystalPDD.Shapes

def witness : List Pt := [(0,0), (1,4), (2,-6), (3,-2), (6,-4), (7,0)]

theorem witness_valid : valid witness := by
  simp [valid, witness]
  <;> decide

theorem witness_nodup : witness.Nodup := by decide

theorem witness_length : witness.length = 6 := rfl

theorem witness_copies :
    copies S witness = 2 ∧ copies S (flip witness) = 0 ∧
    copies T witness = 0 ∧ copies T (flip witness) = 0 := by
  decide +kernel

/-- The occupied anchors for the positive orientation, given as columns. -/
theorem witness_anchors :
    (List.range 84).filter (fun (x : Nat) => witness.all (fun p =>
      S ((x : Int) + p.1) == 1 && p.2 % 14 == (4*p.1) % 14)) = [0,71] := by
  decide +kernel

private theorem square (x : Int) : x^2 = x*x := by
  rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]

private theorem bound_axis (x : Int) (h : x^2 ≤ 52) : -7 ≤ x ∧ x ≤ 7 := by
  have big (a : Int) (ha : 8 ≤ a) : 64 ≤ a*a :=
    Int.mul_self_le_mul_self (a := 8) (by decide) ha
  have hn := big (-x)
  rw [Int.neg_mul_neg] at hn
  have hp := big x
  rw [square] at h
  omega

private theorem square_nonneg (x : Int) : 0 ≤ x^2 := by
  rw [square]
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · rw [← Int.neg_mul_neg]
    exact Int.mul_nonneg (by omega) (by omega)

/-- Each of the five used squared norms selects only one vector up to sign. -/
private def radial (p : Pt) : Prop :=
  (dist2 (0,0) p = 17 → p = (1,4) ∨ p = (-1,-4)) ∧
  (dist2 (0,0) p = 40 → p = (2,-6) ∨ p = (-2,6)) ∧
  (dist2 (0,0) p = 13 → p = (3,-2) ∨ p = (-3,2)) ∧
  (dist2 (0,0) p = 52 → p = (6,-4) ∨ p = (-6,4)) ∧
  (dist2 (0,0) p = 49 → p = (7,0) ∨ p = (-7,0))

private instance (p : Pt) : Decidable (radial p) := by
  unfold radial
  infer_instance

private theorem small_table : ∀ i j : Fin 15,
    let p : Pt := ((i.val : Int) - 7, (j.val : Int) - 7)
    p.2 % 14 = (4*p.1) % 14 → radial p := by
  decide +kernel

private theorem radial_of_short (p : Pt) (hc : p.2 % 14 = (4*p.1) % 14)
    (hn : dist2 (0,0) p ≤ 52) : radial p := by
  have eq : dist2 (0,0) p = p.1^2 + p.2^2 := by
    simp only [dist2, Int.zero_sub, square, Int.neg_mul_neg]
  have h1 := square_nonneg p.1
  have h2 := square_nonneg p.2
  have b1 := bound_axis p.1 (by omega)
  have b2 := bound_axis p.2 (by omega)
  let i : Fin 15 := ⟨(p.1+7).toNat, by omega⟩
  let j : Fin 15 := ⟨(p.2+7).toNat, by omega⟩
  have hp : ((i.val : Int) - 7, (j.val : Int) - 7) = p :=
    Prod.ext (by dsimp [i]; omega) (by dsimp [j]; omega)
  have ht := small_table i j
  dsimp only at ht
  rw [hp] at ht
  apply ht
  dsimp only [i, j]
  omega

private theorem choose_sign {u p a b : Pt} {n : Int}
    (h : p = a ∨ p = b) (d : dist2 u p = n) (other : dist2 u b ≠ n) : p = a := by
  apply h.resolve_right
  rintro rfl
  exact other d

/-- Rigidity from distances alone. The first row restricts each point to
    two signs. The second row fixes their signs relative to the second point. -/
theorem six_rigid (D : List Pt) (hv : valid D) (hm : matrix D = matrix witness) :
    D = witness ∨ D = flip witness := by
  have hl : D.length = 6 := by
    rw [← matrix_length, hm, matrix_length, witness_length]
  rcases D with _ | ⟨o, _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, rest⟩⟩⟩⟩⟩⟩⟩
  all_goals try simp at hl
  obtain ⟨ho, hsite⟩ := hv
  have hz : o = (0,0) := Option.some.inj ho
  subst o
  have row₀ : [dist2 (0,0) (0,0), dist2 (0,0) a, dist2 (0,0) b,
      dist2 (0,0) c, dist2 (0,0) d, dist2 (0,0) e] = [0,17,40,13,52,49] :=
    Option.some.inj (congrArg (fun rows => rows[0]?) hm)
  have row₁ : [dist2 a (0,0), dist2 a a, dist2 a b, dist2 a c,
      dist2 a d, dist2 a e] = [17,0,101,40,89,52] :=
    Option.some.inj (congrArg (fun rows => rows[1]?) hm)
  simp only [List.cons.injEq] at row₀ row₁
  obtain ⟨_, ha, hb, hc, hd, he, _⟩ := row₀
  obtain ⟨_, _, db, dc, dd, de, _⟩ := row₁
  have ra := (radial_of_short a (hsite a (by simp)) (by omega)).1 ha
  have rb := (radial_of_short b (hsite b (by simp)) (by omega)).2.1 hb
  have rc := (radial_of_short c (hsite c (by simp)) (by omega)).2.2.1 hc
  have rd := (radial_of_short d (hsite d (by simp)) (by omega)).2.2.2.1 hd
  have re := (radial_of_short e (hsite e (by simp)) (by omega)).2.2.2.2 he
  rcases ra with rfl | rfl
  · left
    rw [choose_sign rb db (by decide), choose_sign rc dc (by decide),
      choose_sign rd dd (by decide), choose_sign re de (by decide)]
    rfl
  · right
    rw [choose_sign rb.symm db (by decide), choose_sign rc.symm dc (by decide),
      choose_sign rd.symm dd (by decide), choose_sign re.symm de (by decide)]
    rfl

/-- No other embedding of the same matrix can contribute in either pattern. -/
theorem six_embeddings (D : List Pt) (hv : valid D) (hm : matrix D = matrix witness) :
    copies S D = (if D = witness then 2 else 0) ∧ copies T D = 0 := by
  obtain ⟨a, b, c, d⟩ := witness_copies
  rcases six_rigid D hv hm with rfl | rfl
  · exact ⟨by rw [if_pos rfl, a], c⟩
  · have ne : flip witness ≠ witness := by decide
    exact ⟨by rw [if_neg ne, b], d⟩

private theorem row_sum_perm {xs ys : List Int} (h : xs.Perm ys) :
    xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [List.sum_cons, List.sum_cons, ih]
  | swap => simp only [List.sum_cons]; exact Int.add_left_comm _ _ _
  | trans _ _ h k => exact h.trans k

theorem witness_row_sums :
    (matrix witness).map List.sum = [171,299,239,103,191,199] := by decide

/-- A six-point subset admits at most one labelling with this matrix. The
    sum of squared distances to the other five points identifies each vertex. -/
theorem six_labelling (D E : List Pt) (hp : D.Perm E)
    (hd : matrix D = matrix witness) (he : matrix E = matrix witness) : D = E := by
  have nd : ((matrix D).map List.sum).Nodup := by
    rw [hd, witness_row_sums]
    decide
  apply List.ext_getElem hp.length_eq
  intro i hi hk
  obtain ⟨j, hj, eq⟩ := List.getElem_of_mem (hp.symm.subset (List.getElem_mem hk))
  have hj' : j < ((matrix D).map List.sum).length := by
    rw [List.length_map, matrix_length]
    exact hj
  have hk' : i < ((matrix E).map List.sum).length := by
    rw [List.length_map, matrix_length]
    exact hk
  have same : ((matrix D).map List.sum)[j]? = ((matrix E).map List.sum)[i]? := by
    rw [List.getElem?_eq_getElem hj', List.getElem?_eq_getElem hk']
    simp only [matrix, List.getElem_map]
    rw [eq]
    exact congrArg some (row_sum_perm (hp.map (dist2 E[i])))
  rw [he, ← hd] at same
  have ji := List.getElem?_inj hj' nd same
  subst j
  exact eq

#print axioms witness_valid
#print axioms witness_nodup
#print axioms witness_length
#print axioms witness_copies
#print axioms witness_anchors
#print axioms six_rigid
#print axioms six_embeddings
#print axioms witness_row_sums
#print axioms six_labelling

end CrystalPDD.Shapes

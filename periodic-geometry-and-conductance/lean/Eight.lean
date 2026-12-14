import Oblique

/- The octet is a list of relative points in the physical plane. Its two
   shortest initial vectors leave four possible frames. We count embeddings
   in each frame, allowing positions across all period boundaries. -/
namespace CrystalPDD.Seven
open CrystalPDD.Shapes

def octet : List Pt := [(0,0), (-1,1), (1,2), (-2,-4), (-4,-2), (-3,-3), (4,-1), (3,3)]

def swapAxes (D : List Pt) := D.map fun p => (p.2, p.1)

theorem octet_valid : admissible octet := by
  simp [admissible, octet]
  <;> decide

theorem octet_nodup : octet.Nodup := by decide

theorem octet_length : octet.length = 8 := rfl

theorem octet_counts :
    placements S octet = 1 ∧ placements T octet = 0 ∧
    placements S (flip octet) = 0 ∧ placements T (flip octet) = 0 ∧
    placements S (swapAxes octet) = 0 ∧ placements T (swapAxes octet) = 0 ∧
    placements S (flip (swapAxes octet)) = 0 ∧ placements T (flip (swapAxes octet)) = 0 := by
  decide +kernel

private theorem square (x : Int) : x^2 = x*x := by
  rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]

private theorem bound_axis (x : Int) (h : x^2 ≤ 5) : -2 ≤ x ∧ x ≤ 2 := by
  have big (a : Int) (ha : 3 ≤ a) : 9 ≤ a*a :=
    Int.mul_self_le_mul_self (a := 3) (by decide) ha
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

private def Frame (a b : Pt) : Prop :=
  (a = (-1,1) ∧ b = (1,2)) ∨ (a = (1,-1) ∧ b = (-1,-2)) ∨
  (a = (1,-1) ∧ b = (2,1)) ∨ (a = (-1,1) ∧ b = (-2,-1))

private instance (a b : Pt) : Decidable (Frame a b) := by
  unfold Frame
  infer_instance

private def vec (i j : Fin 5) : Pt := ((i.val : Int) - 2, (j.val : Int) - 2)

private theorem small_table : ∀ i j k l : Fin 5,
    let a := vec i j
    let b := vec k l
    (a.1+a.2)%3 = 0 → dist2 (0,0) a = 2 → dist2 (0,0) b = 5 →
    dist2 a b = 5 → Frame a b := by
  decide +kernel

private theorem short_box (p : Pt) (hn : dist2 (0,0) p ≤ 5) :
    ∃ i j : Fin 5, p = vec i j := by
  have eq : dist2 (0,0) p = p.1^2 + p.2^2 := by
    simp only [dist2, Int.zero_sub, square, Int.neg_mul_neg]
  have h1 := square_nonneg p.1
  have h2 := square_nonneg p.2
  have b1 := bound_axis p.1 (by omega)
  have b2 := bound_axis p.2 (by omega)
  exact ⟨⟨(p.1+2).toNat, by omega⟩, ⟨(p.2+2).toNat, by omega⟩,
    Prod.ext (by dsimp [vec]; omega) (by dsimp [vec]; omega)⟩

private theorem find_frame (a b : Pt) (hc : (a.1+a.2)%3 = 0)
    (ha : dist2 (0,0) a = 2) (hb : dist2 (0,0) b = 5) (hab : dist2 a b = 5) :
    Frame a b := by
  obtain ⟨i,j,rfl⟩ := short_box a (by omega)
  obtain ⟨k,l,rfl⟩ := short_box b (by omega)
  exact small_table i j k l hc ha hb hab

/-- Distances to three non-collinear anchors identify any further point. -/
private theorem trilateration {a b x y : Pt} (frame : Frame a b)
    (h0 : dist2 (0,0) x = dist2 (0,0) y)
    (ha : dist2 a x = dist2 a y) (hb : dist2 b x = dist2 b y) : x = y := by
  rcases frame with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals
    simp only [dist2, square, Int.sub_mul, Int.mul_sub] at h0 ha hb
    apply Prod.ext <;> omega

private theorem same_columns {a b : Pt} (f : Frame a b) (X Y : List Pt)
    (h0 : X.map (dist2 (0,0)) = Y.map (dist2 (0,0)))
    (ha : X.map (dist2 a) = Y.map (dist2 a))
    (hb : X.map (dist2 b) = Y.map (dist2 b)) : X = Y := by
  induction X generalizing Y with
  | nil => cases Y <;> simp_all
  | cons p X ih =>
    cases Y with
    | nil => simp at h0
    | cons q Y =>
      simp only [List.map_cons, List.cons.injEq] at h0 ha hb
      rw [trilateration f h0.1 ha.1 hb.1, ih Y h0.2 ha.2 hb.2]

private theorem same_frame (a b : Pt) (f : Frame a b) (X Y : List Pt)
    (h : matrix ((0,0)::a::b::X) = matrix ((0,0)::a::b::Y)) :
    (0,0)::a::b::X = (0,0)::a::b::Y := by
  simp only [matrix, List.map_cons, List.cons.injEq] at h
  obtain ⟨⟨_,_,_,h0⟩,⟨_,_,_,ha⟩,⟨_,_,_,hb⟩,_⟩ := h
  rw [same_columns f _ _ h0 ha hb]

theorem eight_rigid (D : List Pt) (hv : admissible D) (hm : matrix D = matrix octet) :
    D = octet ∨ D = flip octet ∨ D = swapAxes octet ∨ D = flip (swapAxes octet) := by
  have hl : D.length = 8 := by
    rw [← matrix_length, hm, matrix_length, octet_length]
  rcases D with _ | ⟨o, _ | ⟨a, _ | ⟨b,rest⟩⟩⟩
  all_goals try simp at hl
  obtain ⟨ho, hsite⟩ := hv
  have hz : o = (0,0) := Option.some.inj ho
  subst o
  have rows := hm
  simp only [matrix, octet, List.map_cons, List.cons.injEq] at rows
  have ha : dist2 (0,0) a = 2 := rows.1.2.1
  have hb : dist2 (0,0) b = 5 := rows.1.2.2.1
  have hab : dist2 a b = 5 := rows.2.1.2.2.1
  have f := find_frame a b (hsite a (by simp)) ha hb hab
  rcases f with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · left
    exact same_frame (-1,1) (1,2) (by decide) rest (octet.drop 3) hm
  · right; left
    exact same_frame (1,-1) (-1,-2) (by decide) rest ((flip octet).drop 3)
      (hm.trans (by decide))
  · right; right; left
    exact same_frame (1,-1) (2,1) (by decide) rest ((swapAxes octet).drop 3)
      (hm.trans (by decide))
  · right; right; right
    exact same_frame (-1,1) (-2,-1) (by decide) rest ((flip (swapAxes octet)).drop 3)
      (hm.trans (by decide))

theorem eight_embeddings (D : List Pt) (hv : admissible D) (hm : matrix D = matrix octet) :
    placements S D = (if D = octet then 1 else 0) ∧ placements T D = 0 := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := octet_counts
  rcases eight_rigid D hv hm with rfl | rfl | rfl | rfl
  · exact ⟨by rw [if_pos rfl, a], b⟩
  · exact ⟨by rw [if_neg (by decide), c], d⟩
  · exact ⟨by rw [if_neg (by decide), e], f⟩
  · exact ⟨by rw [if_neg (by decide), g], h⟩

theorem octet_anchors :
    (roots 0 ++ roots 1).filter (fits S (octet.map idx)) = [(5,5)] := by
  decide +kernel
private theorem row_sum_perm {xs ys : List Int} (h : xs.Perm ys) :
    xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [List.sum_cons, List.sum_cons, ih]
  | swap => simp only [List.sum_cons]; exact Int.add_left_comm _ _ _
  | trans _ _ h k => exact h.trans k

theorem octet_row_sums :
    (matrix octet).map List.sum = [100,120,160,220,228,208,244,280] := by decide

/-- A eight-point subset admits at most one labelling with this matrix. The
    sum of squared distances to the other seven points identifies each vertex. -/
theorem eight_labelling (D E : List Pt) (hp : D.Perm E)
    (hd : matrix D = matrix octet) (he : matrix E = matrix octet) : D = E := by
  have nd : ((matrix D).map List.sum).Nodup := by
    rw [hd, octet_row_sums]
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

#print axioms octet_valid
#print axioms octet_nodup
#print axioms octet_length
#print axioms octet_counts
#print axioms eight_rigid
#print axioms eight_embeddings
#print axioms octet_anchors
#print axioms octet_row_sums
#print axioms eight_labelling

end CrystalPDD.Seven

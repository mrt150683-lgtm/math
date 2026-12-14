import Planar
import Mathlib.Data.Real.Sqrt

/- A one-round collision on the triangular lattice. Coordinates (x,y)
   represent the Euclidean point (x, y * sqrt 3). All finite comparisons
   below use integer arithmetic and are checked by the kernel. -/
noncomputable section
namespace Planar
namespace Ten

abbrev I := Fin 10
abbrev ZPt := ℤ × ℤ

def S (i : I) : ZPt :=
  match i.val with
  | 0 => (2,0) | 1 => (-2,0) | 2 => (3,1) | 3 => (-3,-1) | 4 => (6,0)
  | 5 => (-3,3) | 6 => (-3,-3) | 7 => (6,2) | 8 => (-6,2) | _ => (0,-4)

def T (i : I) : ZPt :=
  match i.val with
  | 0 => (2,0) | 1 => (-2,0) | 2 => (-3,1) | 3 => (3,-1) | 4 => (6,0)
  | 5 => (-3,-3) | 6 => (-3,3) | 7 => (-6,2) | 8 => (6,2) | _ => (0,-4)

def q (x y : ZPt) : ℤ := (x.1 - y.1)^2 + 3 * (x.2 - y.2)^2

/-- The column matching for each row is an involution. -/
def col (i j : I) : I :=
  match i.val, j.val with
  | 0, 2 | 1, 2 | 4, 2 | 6, 2 => 3
  | 0, 3 | 1, 3 | 4, 3 | 6, 3 => 2
  | 0, 7 | 1, 7 | 4, 7 => 8
  | 0, 8 | 1, 8 | 4, 8 => 7
  | 2, 0 | 3, 0 | 7, 0 | 8, 0 => 1
  | 2, 1 | 3, 1 | 7, 1 | 8, 1 => 0
  | 2, 4 | 3, 4 | 7, 4 => 6
  | 2, 6 | 3, 6 | 7, 6 => 4
  | 5, 8 | 6, 7 => 9
  | 5, 9 => 8
  | 6, 9 => 7
  | 8, 4 | 9, 6 => 5
  | 8, 5 => 4
  | 9, 5 => 6
  | _, _ => j

set_option maxHeartbeats 2000000 in
theorem column_check : ∀ i j : I, col i (col i j) = j ∧
    q (S i) (S j) = q (T i) (T (col i j)) := by decide

theorem distinct : ∀ i j : I, (S i = S j → i = j) ∧ (T i = T j → i = j) := by decide

set_option maxHeartbeats 2000000 in
/-- In T, extending an oriented edge of squared length four to a triangle
    with legs (16,12) forces first endpoint 0. Legs (28,12) force 1. -/
theorem triangles : ∀ i j : I, q (T i) (T j) = 4 → ∀ k : I,
    q (T j) (T k) = 12 →
    (q (T i) (T k) = 16 → i = 0) ∧ (q (T i) (T k) = 28 → i = 1) := by decide

theorem incompatible (f : I → I)
    (h : ∀ i j, q (S i) (S j) = q (T (f i)) (T (f j))) : False := by
  have h4 : q (T (f 0)) (T (f 2)) = 4 := by rw [← h]; decide
  have h16 : q (T (f 0)) (T (f 4)) = 16 := by rw [← h]; decide
  have h28 : q (T (f 0)) (T (f 7)) = 28 := by rw [← h]; decide
  have h12 : q (T (f 2)) (T (f 4)) = 12 := by rw [← h]; decide
  have h12' : q (T (f 2)) (T (f 7)) = 12 := by rw [← h]; decide
  have a := (triangles _ _ h4 _ h12).1 h16
  have b := (triangles _ _ h4 _ h12').2 h28
  exact (show (0 : I) ≠ 1 by decide) (a.symm.trans b)

def embed (t : ℝ) (p : ZPt) : Pt := (p.1, p.2 * t)

theorem embed_dist (t : ℝ) (ht : t ^ 2 = 3) (x y : ZPt) :
    d (embed t x) (embed t y) = (q x y : ℝ) := by
  simp only [d, embed, q, ← sub_mul, mul_pow, ht]
  push_cast
  ring

theorem embed_inj (t : ℝ) (ht : t ^ 2 = 3) : Function.Injective (embed t) := by
  have hn : t ≠ 0 := by intro h; rw [h] at ht; norm_num at ht
  intro p q eq
  have hx : (p.1 : ℝ) = q.1 := congrArg Prod.fst eq
  have hy : (p.2 : ℝ) * t = q.2 * t := congrArg Prod.snd eq
  exact Prod.ext (Int.cast_injective hx) (Int.cast_injective (mul_right_cancel₀ hn hy))

theorem equal_rows (t : ℝ) (ht : t ^ 2 = 3) :
    row (embed t ∘ S) = row (embed t ∘ T) := by
  funext i
  have inv (j : I) : col i (col i j) = j := (column_check i j).1
  let e : Equiv.Perm I := ⟨col i, col i, inv, inv⟩
  let g := fun j => d (embed t (T i)) (embed t (T j))
  have h : (fun j => d ((embed t ∘ S) i) ((embed t ∘ S) j)) = g ∘ e := by
    funext j
    change d (embed t (S i)) (embed t (S j)) = d (embed t (T i)) (embed t (T (col i j)))
    rw [embed_dist t ht, embed_dist t ht, (column_check i j).2]
  rw [row, h, bag, ← Multiset.map_map, Multiset.map_univ_val_equiv]
  rfl

theorem different (t : ℝ) (ht : t ^ 2 = 3) :
    ¬ Congruent (embed t ∘ S) (embed t ∘ T) := by
  rintro ⟨e,he⟩
  apply incompatible e
  intro i j
  have h := he i j
  simp only [Function.comp_apply, embed_dist t ht] at h
  exact Int.cast_injective h

end Ten

open Ten

/-- One round of distance refinement can fail even on ten distinct points. -/
theorem one_round_collision :
    ∃ X Y : Fin 10 → Pt, Function.Injective X ∧ Function.Injective Y ∧
      bag (row X) = bag (row Y) ∧ ¬ Congruent X Y := by
  let t := Real.sqrt 3
  have ht : t ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  exact ⟨embed t ∘ S, embed t ∘ T,
    (embed_inj t ht).comp (fun {i j} => (distinct i j).1),
    (embed_inj t ht).comp (fun {i j} => (distinct i j).2),
    congrArg bag (equal_rows t ht), different t ht⟩

#print axioms one_round_collision
end Planar

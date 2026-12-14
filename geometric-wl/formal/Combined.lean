import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Sqrt

-- Basic.lean

noncomputable section
namespace Planar

abbrev Pt := ℝ × ℝ
def R (x : Pt) : Pt := (x.1, -x.2)
def d (x y : Pt) : ℝ := (x.1-y.1)^2 + (x.2-y.2)^2

def RowSums {ι : Type} [Fintype ι] (X Y : ι → Pt) : Prop :=
  ∀ i, ∑ j, d (X i) (X j) = ∑ j, d (Y i) (Y j)

/-- Taking M = Fin 2 asks only for the parity of each distance multiplicity. -/
def TestRows (M : Type) [AddCommGroup M] {ι : Type} [Fintype ι] (X Y : ι → Pt) : Prop :=
  ∀ (i : ι) (f : ℝ → M), ∑ j, f (d (X i) (X j)) = ∑ j, f (d (Y i) (Y j))

@[simp] theorem RR (x : Pt) : R (R x) = x := by simp [R]
theorem R_inj : Function.Injective R := Function.LeftInverse.injective RR
theorem d_sym (x y : Pt) : d x y = d y x := by unfold d; ring
@[simp] theorem d_RR (x y : Pt) : d (R x) (R y) = d x y := by unfold R d; dsimp; ring
theorem d_R (x y : Pt) : d (R x) y = d x (R y) := by rw [← d_RR x (R y), RR]
theorem d_zero (x y : Pt) : d x y = 0 ↔ x = y := by
  rw [d, Prod.ext_iff]
  constructor
  · intro h
    exact ⟨by nlinarith [sq_nonneg (x.2-y.2)], by nlinarith [sq_nonneg (x.1-y.1)]⟩
  · rintro ⟨a,b⟩
    simp [a,b]

end Planar
end

-- Bags.lean
section

namespace Planar

/-- A bijection of occurrences, including all ties in the two multisets. -/
theorem match_bag {ι α : Type} [Fintype ι] (f g : ι → α)
    (h : (Finset.univ : Finset ι).val.map f = (Finset.univ : Finset ι).val.map g) :
    ∃ e : Equiv.Perm ι, ∀ i, f i = g (e i) := by
  classical
  have cards (y : α) :
      Fintype.card {i // f i = y} = Fintype.card {i // g i = y} := by
    have e := congrArg (fun s : Multiset α => (s.filter (· = y)).card) h
    simp only [Multiset.filter_map, Multiset.card_map] at e
    simp only [Fintype.card_subtype, Finset.card_def, Finset.filter_val]
    exact e
  let fibres (y : α) : {i // f i = y} ≃ {i // g i = y} :=
    Fintype.equivOfCardEq (cards y)
  let e := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight fibres).trans (Equiv.sigmaFiberEquiv g))
  exact ⟨e, fun i => (fibres (f i) ⟨i, rfl⟩).property.symm⟩

#print axioms match_bag
end Planar
end

-- Extreme.lean
section

namespace Planar

/- For r = (a,b), p = (c,t) on the upper semicircle with p strictly
   to the left of r, the chord r-p has positive projection on r and
   on its clockwise quarter turn (b,-a). -/
private theorem chord {a b c t : ℝ} (hb : 0 < b) (ht : 0 < t)
    (he : c ^ 2 + t ^ 2 = a ^ 2 + b ^ 2)
    (hle : c ≤ a) (hne : c = a → t = b → False) :
    0 < a * (a - c) + b * (b - t) ∧ 0 < a * t - b * c := by
  have hbt := add_pos hb ht
  have hac : 0 < a - c := by
    apply sub_pos.mpr
    apply lt_of_le_of_ne hle
    intro heq
    apply hne heq
    rw [heq] at he
    have hz : (b + t) * (t - b) = 0 := by linarith only [he]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (ne_of_gt hbt))
  constructor
  · linarith only [he, sq_pos_of_pos hac, sq_nonneg (b - t)]
  · have hsum : 0 < a ^ 2 + b ^ 2 + a * c + b * t := by
      linarith only [he, sq_nonneg (a + c), sq_pos_of_pos hbt]
    apply (mul_pos_iff_of_pos_left hbt).mp
    have hmul : (b + t) * (a * t - b * c) =
        (a - c) * (a ^ 2 + b ^ 2 + a * c + b * t) := by
      have he' : a * (c ^ 2 + t ^ 2) = a * (a ^ 2 + b ^ 2) := by rw [he]
      linarith only [he']
    rw [hmul]
    exact mul_pos hac hsum

/- The chords from p and q to r have positive dot product. Consequently
   the fourth corner p+q-r lies strictly outside the circle. -/
private theorem corner {a b c t e f : ℝ} (hb : 0 < b) (ht : 0 < t) (hf : 0 < f)
    (hp : c ^ 2 + t ^ 2 = a ^ 2 + b ^ 2)
    (hq : e ^ 2 + f ^ 2 = a ^ 2 + b ^ 2)
    (hc : c ≤ a) (he : e ≤ a)
    (hnc : c = a → t = b → False) (hne : e = a → f = b → False) :
    a ^ 2 + b ^ 2 < (c + e - a) ^ 2 + (t + f - b) ^ 2 := by
  obtain ⟨hpr, hps⟩ := chord hb ht hp hc hnc
  obtain ⟨hqr, hqs⟩ := chord hb hf hq he hne
  have hr : 0 < a ^ 2 + b ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_pos hb)
  have hd : 0 < (a - c) * (a - e) + (b - t) * (b - f) := by
    apply (mul_pos_iff_of_pos_left hr).mp
    linarith only [add_pos (mul_pos hpr hqr) (mul_pos hps hqs)]
  linarith only [hd, hp, hq]

theorem extreme {x y u v : Pt} (hx : 0 < x.2) (hy : 0 < y.2)
    (hu : 0 < u.2) (hv : 0 < v.2) (hne : x ≠ u) (hne' : y ≠ v)
    (hp : d x (R v) = d x (R y)) (hq : d u (R y) = d x (R y))
    (h1 : y.1 ≤ v.1) (h2 : u.1 ≤ x.1) : d x (R y) < d u (R v) := by
  simp only [d, R, sub_neg_eq_add] at hp hq ⊢
  have hm := corner (add_pos hx hy) (add_pos hx hv) (add_pos hu hy) hp hq
    (by linarith only [h1]) (by linarith only [h2])
    (by
      intro h k
      exact hne' (Prod.ext (by linarith only [h]) (by linarith only [k])))
    (by
      intro h k
      exact hne (Prod.ext (by linarith only [h]) (by linarith only [k])))
  linarith only [hm]

#print axioms extreme

end Planar
end

-- Balance.lean

noncomputable section
open Finset
namespace Planar

def trim (s : Finset Pt) := s \ s.image R

def Balanced (M : Type) [AddCommGroup M] (s t : Finset Pt) : Prop :=
  ∀ x ∈ s, ∀ f : ℝ → M, ∑ y ∈ t, f (d x y) = ∑ y ∈ t, f (d x (R y))

@[simp] theorem reflect_reflect (s : Finset Pt) : (s.image R).image R = s := by
  simp [image_image, Function.comp_def]

theorem empty_trim {s : Finset Pt} (h : trim s = ∅) : s.image R = s := by
  have sub := sdiff_eq_empty_iff_subset.mp h
  have h' := image_mono (f := R) sub
  rw [reflect_reflect] at h'
  exact Subset.antisymm h' sub

variable {M : Type} [AddCommGroup M]

theorem trim_balance {s t : Finset Pt} (b : Balanced M s t) :
    Balanced M (trim s) (trim t) := by
  intro x hx f
  have he := b x (mem_sdiff.mp hx).1 f
  have hR : (trim t).image R = t.image R \ t := by
    rw [trim, image_sdiff _ _ R_inj, reflect_reflect]
  have h : ∑ y ∈ t, f (d x y) = ∑ y ∈ t.image R, f (d x y) := by
    rw [sum_image R_inj.injOn]
    exact he
  have eq : ∑ y ∈ trim t, f (d x y) = ∑ y ∈ (trim t).image R, f (d x y) := by
    rw [hR, trim, ← sub_eq_zero, sum_sdiff_sub_sum_sdiff, h, sub_self]
  rw [sum_image R_inj.injOn] at eq
  exact eq

def up (x : Pt) : Pt := if 0 < x.2 then x else R x
def far (x y : Pt) := d (up x) (R (up y))

theorem far_sym (x y : Pt) : far x y = far y x := by
  unfold far
  rw [d_sym, d_R]

theorem up_pos {x : Pt} {s : Finset Pt} (hx : x ∈ trim s) : 0 < (up x).2 := by
  obtain ⟨h, hn⟩ := mem_sdiff.mp hx
  unfold up
  split
  · assumption
  · have nz : x.2 ≠ 0 := by
      intro e
      apply hn
      exact mem_image.mpr ⟨x, h, by ext <;> simp [R, e]⟩
    change 0 < -x.2
    exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt (by assumption)) nz)

theorem up_ne {x y : Pt} {s : Finset Pt} (hx : x ∈ trim s) (hy : y ∈ trim s)
    (hne : x ≠ y) : up x ≠ up y := by
  have h := mem_sdiff.mp hx
  have g := mem_sdiff.mp hy
  unfold up
  split <;> split <;> intro e
  · exact hne e
  · exact h.2 (mem_image.mpr ⟨y, g.1, e.symm⟩)
  · exact g.2 (mem_image.mpr ⟨x, h.1, e⟩)
  · exact hne (R_inj e)

private theorem alternatives (x y : Pt) :
    (d x y = far x y ∧ d x (R y) = d (up x) (up y)) ∨
    (d x (R y) = far x y ∧ d x y = d (up x) (up y)) := by
  unfold far up
  split <;> split <;> simp [d_R]

/-- At a farthest edge there must be another farthest edge at the same
    vertex. Otherwise its contribution to one row could not cancel. -/
theorem second_edge [Nontrivial M] {s t : Finset Pt} (b : Balanced M (trim s) (trim t))
    {x y : Pt} (hx : x ∈ trim s) (hy : y ∈ trim t)
    (maximal : ∀ v ∈ trim t, far x v ≤ far x y) :
    ∃ v ∈ trim t, v ≠ y ∧ far x v = far x y := by
  obtain ⟨w, hw⟩ := exists_ne (0 : M)
  let f : ℝ → M := fun z => if z = far x y then w else 0
  have strict (v : Pt) (hv : v ∈ trim t) : d (up x) (up v) < far x y := by
    apply lt_of_lt_of_le _ (maximal v hv)
    change d (up x) (up v) < d (up x) (R (up v))
    unfold d R
    dsimp
    nlinarith only [mul_pos (up_pos hx) (up_pos hv)]
  by_contra bad
  have zero (v : Pt) (hv : v ∈ trim t) (h : v ≠ y) :
      f (d x v) - f (d x (R v)) = 0 := by
    have hn : far x v ≠ far x y := fun e => bad ⟨v,hv,h,e⟩
    rcases alternatives x v with ⟨a,c⟩ | ⟨a,c⟩ <;>
      simp [a, c, f, hn, ne_of_lt (strict v hv)]
  have eq := sub_eq_zero.mpr (b x hx f)
  rw [← sum_sub_distrib, sum_eq_single_of_mem y hy zero] at eq
  rcases alternatives x y with ⟨a,c⟩ | ⟨a,c⟩ <;>
    simp [a, c, f, hw, ne_of_lt (strict y hy)] at eq
end Planar
end

-- Split.lean

noncomputable section
open Finset
namespace Planar
variable {M : Type} [AddCommGroup M]

/-- A partial reflection preserving all rows must preserve one of the two
    parts as a set. No genericity assumptions on any distances are used. -/
theorem obstruction [Nontrivial M] {s t : Finset Pt} (h : Balanced M s t) (g : Balanced M t s) :
    s.image R = s ∨ t.image R = t := by
  by_cases es : trim s = ∅
  · exact Or.inl (empty_trim es)
  by_cases et : trim t = ∅
  · exact Or.inr (empty_trim et)
  exfalso
  let edges := (trim s) ×ˢ (trim t)
  have hn : edges.Nonempty := (nonempty_iff_ne_empty.mpr es).product
    (nonempty_iff_ne_empty.mpr et)
  obtain ⟨a, ha, longest⟩ := edges.exists_max_image (fun e => far e.1 e.2) hn
  let top := edges.filter (fun e => far e.1 e.2 = far a.1 a.2)
  have ht : top.Nonempty := ⟨a, mem_filter.mpr ⟨ha,rfl⟩⟩
  obtain ⟨⟨x,y⟩, he, rightmost⟩ := top.exists_max_image
    (fun e => (up e.1).1 - (up e.2).1) ht
  obtain ⟨he, eq⟩ := mem_filter.mp he
  obtain ⟨hx, hy⟩ := mem_product.mp he
  have bound (u : Pt) (hu : u ∈ trim s) (v : Pt) (hv : v ∈ trim t) :
      far u v ≤ far x y := by
    exact (longest (u,v) (mem_product.mpr ⟨hu,hv⟩)).trans_eq eq.symm
  obtain ⟨v, hv, vne, ev⟩ := second_edge (trim_balance h) hx hy (bound x hx)
  obtain ⟨u, hu, une, eu⟩ := second_edge (trim_balance g) hy hx (by
    intro u hu
    rw [far_sym y u, far_sym y x]
    exact bound u hu y hy)
  rw [far_sym y u, far_sym y x] at eu
  have hv' : (x,v) ∈ top :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hx,hv⟩, ev.trans eq⟩
  have hu' : (u,y) ∈ top :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hu,hy⟩, eu.trans eq⟩
  have ry := rightmost (x,v) hv'
  have rx := rightmost (u,y) hu'
  dsimp only at ry rx
  exact (not_lt_of_ge (bound u hu v hv))
    (extreme (up_pos hx) (up_pos hy) (up_pos hu) (up_pos hv)
      (up_ne hx hu une.symm) (up_ne hy hv vne.symm) ev eu (by linarith) (by linarith))

variable {ι : Type} [Fintype ι]

private theorem cross_balance [DecidableEq ι] (U V : ι → Pt) (inj : Function.Injective U)
    (hr : TestRows M U V) (I J : Finset ι) (cover : I ∪ J = univ)
    (dis : Disjoint I J) (fixed : ∀ i ∈ I, V i = U i)
    (flip : ∀ j ∈ J, V j = R (U j)) : Balanced M (I.image U) (J.image U) := by
  intro x hx f
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  rw [sum_image inj.injOn, sum_image inj.injOn]
  have e := hr i f
  rw [← cover, sum_union dis, sum_union dis, fixed i hi] at e
  have e₁ : (∑ j ∈ I, f (d (U i) (V j))) = ∑ j ∈ I, f (d (U i) (U j)) :=
    sum_congr rfl (fun j hj => by rw [fixed j hj])
  have e₂ : (∑ j ∈ J, f (d (U i) (V j))) = ∑ j ∈ J, f (d (U i) (R (U j))) :=
    sum_congr rfl (fun j hj => by rw [flip j hj])
  rw [e₁, e₂] at e
  exact add_left_cancel e

theorem global_reflection [Nontrivial M] (U V : ι → Pt) (inj : Function.Injective U)
    (hr : TestRows M U V) (h : ∀ i, V i = U i ∨ V i = R (U i)) :
    univ.image U = univ.image V ∨ (univ.image U).image R = univ.image V := by
  classical
  let I := univ.filter (fun i => V i = U i)
  let J := univ \ I
  have cover : I ∪ J = univ := by ext i; simp [J]
  have dis : Disjoint I J := disjoint_sdiff_self_right
  have fixed : ∀ i ∈ I, V i = U i := fun _ hi => (mem_filter.mp hi).2
  have flip : ∀ j ∈ J, V j = R (U j) := by
    intro j hj
    exact (h j).resolve_left (fun eq => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ _,eq⟩))
  have b := cross_balance U V inj hr I J cover dis fixed flip
  have g : Balanced M (J.image U) (I.image U) := by
    apply cross_balance U (fun i => R (V i)) inj _ J I (by rw [union_comm,cover]) dis.symm
    · intro j hj
      rw [flip j hj, RR]
    · intro i hi
      rw [fixed i hi]
    · intro i f
      simp only [d_RR]
      exact hr i f
  have iEq : I.image V = I.image U := image_congr fixed
  have jEq : J.image V = (J.image U).image R := by
    rw [image_image]
    exact image_congr flip
  rw [← cover, image_union, image_union, iEq, jEq]
  rcases obstruction b g with a | a
  · right
    rw [image_union, a]
  · left
    rw [a]

#print axioms obstruction
#print axioms global_reflection
end Planar
end

-- Align.lean

noncomputable section
namespace Planar

variable {ι : Type} [Fintype ι]

/-- Vector from the root towards the centroid, multiplied by the point count. -/
def axis (X : ι → Pt) (a : ι) : Pt :=
  (∑ j, ((X j).1 - (X a).1), ∑ j, ((X j).2 - (X a).2))

/-- Squared Euclidean length, without a square root. -/
def norm (p : Pt) : ℝ := p.1 ^ 2 + p.2 ^ 2

/-- Translate the root to zero, then project onto the axis and its perpendicular.
    The two coordinates use the same scale, so no division is needed. -/
def localCoords (v o p : Pt) : Pt :=
  ((p.1 - o.1) * v.1 + (p.2 - o.2) * v.2,
   (p.2 - o.2) * v.1 - (p.1 - o.1) * v.2)

private theorem scale_dist (v o p q : Pt) :
    d (localCoords v o p) (localCoords v o q) = norm v * d p q := by
  simp only [localCoords, d, norm]
  ring

private theorem twice_projection (X : ι → Pt) (a i : ι) :
    2 * (localCoords (axis X a) (X a) (X i)).1 =
      ∑ j, (d (X a) (X j) + d (X a) (X i) - d (X i) (X j)) := by
  simp only [localCoords, axis, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold d
  ring

private theorem total_projection (X : ι → Pt) (a : ι) :
    (∑ i, (localCoords (axis X a) (X a) (X i)).1) = norm (axis X a) := by
  simp only [localCoords, Finset.sum_add_distrib, ← Finset.sum_mul]
  simp only [axis, norm, sq]

theorem align (X Y : ι → Pt) (a : ι) (ha : 0 < norm (axis X a))
    (hr : RowSums X Y) (hd : ∀ j, d (X a) (X j) = d (Y a) (Y j)) :
    ∃ (U V : ι → Pt) (k : ℝ), 0 < k ∧
      (∀ i j, d (U i) (U j) = k * d (X i) (X j)) ∧
      (∀ i j, d (V i) (V j) = k * d (Y i) (Y j)) ∧
      U a = (0,0) ∧ V a = (0,0) ∧ ∀ i, V i = U i ∨ V i = R (U i) := by
  let U := fun i => localCoords (axis X a) (X a) (X i)
  let V := fun i => localCoords (axis Y a) (Y a) (Y i)
  have first (i : ι) : (U i).1 = (V i).1 := by
    have rowsum := hr i
    apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
    dsimp only [U, V]
    rw [twice_projection, twice_projection]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hd, rowsum]
  have scale : norm (axis X a) = norm (axis Y a) := by
    rw [← total_projection X a, ← total_projection Y a]
    exact Finset.sum_congr rfl fun i _ => first i
  have hU (i j : ι) : d (U i) (U j) = norm (axis X a) * d (X i) (X j) :=
    scale_dist _ _ _ _
  have hV (i j : ι) : d (V i) (V j) = norm (axis X a) * d (Y i) (Y j) := by
    rw [scale]
    exact scale_dist _ _ _ _
  have zeroU : U a = (0, 0) := by simp [U, localCoords]
  have zeroV : V a = (0, 0) := by simp [V, localCoords]
  refine ⟨U, V, norm (axis X a), ha, hU, hV, zeroU, zeroV, ?_⟩
  intro i
  have equal : d (U a) (U i) = d (V a) (V i) := by rw [hU, hV, hd]
  rw [zeroU, zeroV] at equal
  simp only [d, zero_sub, neg_sq, first] at equal
  have factor : ((V i).2 - (U i).2) * ((V i).2 + (U i).2) = 0 := by
    nlinarith
  rcases mul_eq_zero.mp factor with same | opp
  · exact Or.inl (Prod.ext (first i).symm (sub_eq_zero.mp same))
  · exact Or.inr (Prod.ext (first i).symm (eq_neg_of_add_eq_zero_left opp))

theorem axis_exists (X : ι → Pt) (hne : ∃ i j, X i ≠ X j) :
    ∃ a, 0 < norm (axis X a) := by
  obtain ⟨i, j, different⟩ := hne
  letI : Nonempty ι := ⟨i⟩
  by_contra none
  have zero (a : ι) : axis X a = (0, 0) := by
    have h : ¬ 0 < norm (axis X a) := fun pos => none ⟨a, pos⟩
    apply (d_zero _ _).mp
    simp only [d, sub_zero]
    unfold norm at h
    linarith [sq_nonneg (axis X a).1, sq_nonneg (axis X a).2]
  have hi := zero i
  have hj := zero j
  simp only [axis, Prod.mk.injEq, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hi hj
  have card : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  apply different
  apply Prod.ext
  · apply mul_left_cancel₀ card
    linarith [hi.1, hj.1]
  · apply mul_left_cancel₀ card
    linarith [hi.2, hj.2]

#print axioms align
#print axioms axis_exists
end Planar

end

-- Rigid.lean

noncomputable section
open Finset
namespace Planar
variable {ι : Type} [Fintype ι]

/-- An isometry in the distance-graph sense. -/
def Congruent (X Y : ι → Pt) : Prop :=
  ∃ e : Equiv.Perm ι, ∀ i j, d (X i) (X j) = d (Y (e i)) (Y (e j))

omit [Fintype ι] in
private theorem scaled_inj (X U : ι → Pt) (hx : Function.Injective X) (k : ℝ)
    (hk : 0 < k) (scale : ∀ i j, d (U i) (U j) = k * d (X i) (X j)) :
    Function.Injective U := by
  intro i j hij
  have e := (d_zero _ _).mpr hij
  rw [scale] at e
  exact hx ((d_zero _ _).mp ((mul_eq_zero.mp e).resolve_left hk.ne'))

private theorem match_image (U V : ι → Pt) (hu : Function.Injective U)
    (h : univ.image U = univ.image V) :
    ∃ e : Equiv.Perm ι, ∀ i, V (e i) = U i := by
  have ex (i : ι) : ∃ j, V j = U i := by
    have hm : U i ∈ univ.image V := h ▸ mem_image_of_mem U (mem_univ i)
    obtain ⟨j,_,hj⟩ := mem_image.mp hm
    exact ⟨j,hj⟩
  choose e he using ex
  have ei : Function.Injective e := by
    intro i j eq
    apply hu
    rw [← he, ← he j, eq]
  exact ⟨Equiv.ofBijective e (Fintype.bijective_iff_injective_and_card e |>.mpr ⟨ei,rfl⟩), he⟩

/-- A single noncentral root, with its distances and the first row at
    each matched point, already forces congruence. The concluding map
    is allowed to permute points with ambiguous matches. -/
theorem rigid {M : Type} [AddCommGroup M] [Nontrivial M] (X Y : ι → Pt) (a : ι) (hx : Function.Injective X) (hy : Function.Injective Y)
    (ha : 0 < norm (axis X a)) (hs : RowSums X Y) (hr : TestRows M X Y)
    (hd : ∀ j, d (X a) (X j) = d (Y a) (Y j)) :
    ∃ e : Equiv.Perm ι, e a = a ∧ ∀ i j, d (X i) (X j) = d (Y (e i)) (Y (e j)) := by
  obtain ⟨U,V,k,hk,hU,hV,ua,va,flips⟩ := align X Y a ha hs hd
  have hu := scaled_inj X U hx k hk hU
  have hrs : TestRows M U V := by
    intro i f
    simp only [hU, hV]
    exact hr i (fun t => f (k * t))
  have hv := scaled_inj Y V hy k hk hV
  have solve (W : ι → Pt) (inj : Function.Injective W)
      (hW : ∀ i j, d (W i) (W j) = d (U i) (U j))
      (root : W a = V a) (eq : univ.image W = univ.image V) :
      ∃ e : Equiv.Perm ι, e a = a ∧ ∀ i j, d (X i) (X j) = d (Y (e i)) (Y (e j)) := by
    obtain ⟨e, he⟩ := match_image W V inj eq
    refine ⟨e, hv ((he a).trans root), ?_⟩
    intro i j
    apply mul_left_cancel₀ hk.ne'
    rw [← hU, ← hV, he, he, hW]
  rcases global_reflection U V hu hrs flips with h | h
  · exact solve U hu (fun _ _ => rfl) (ua.trans va.symm) h
  · rw [image_image] at h
    exact solve (R ∘ U) (R_inj.comp hu) (fun i j => d_RR _ _)
      (by simp [ua, va, R]) h

/-- Anchor distances, sums of squared distances and parity tests suffice. -/
theorem parity_rigid (X Y : ι → Pt) (a : ι) (hx : Function.Injective X)
    (hy : Function.Injective Y) (ha : 0 < norm (axis X a))
    (hs : RowSums X Y) (hr : TestRows (Fin 2) X Y)
    (hd : ∀ j, d (X a) (X j) = d (Y a) (Y j)) :
    ∃ e : Equiv.Perm ι, e a = a ∧ ∀ i j, d (X i) (X j) = d (Y (e i)) (Y (e j)) :=
  rigid X Y a hx hy ha hs hr hd

#print axioms parity_rigid
#print axioms rigid
end Planar
end

-- Planar.lean

/- Finite sets of distinct points in ℝ². Each multiset includes the centre.
   Squared distances encode exactly the same information as distances.
   Points are indexed by any finite type, including empty types. -/
noncomputable section
open Finset
namespace Planar
variable {ι : Type} [Fintype ι]

def bag {α : Type} (f : ι → α) : Multiset α := (univ : Finset ι).val.map f

def row (X : ι → Pt) (i : ι) : Multiset ℝ := bag (fun j => d (X i) (X j))

def colour (X : ι → Pt) (i : ι) :=
  (row X i, bag (fun j => (d (X i) (X j), row X j)))

def roundTwo (X : ι → Pt) := bag (colour X)

/-- One equal second colour at a point away from the centroid suffices.
    The recovered isometry can be chosen to match those roots. -/
theorem rooted (X Y : ι → Pt) (hx : Function.Injective X) (hy : Function.Injective Y)
    (a b : ι) (ha : 0 < norm (axis X a)) (eq : colour X a = colour Y b) :
    ∃ e : Equiv.Perm ι, e a = b ∧ ∀ i j, d (X i) (X j) = d (Y (e i)) (Y (e j)) := by
  have h := congrArg Prod.snd eq
  obtain ⟨w, hw⟩ := match_bag (fun j => (d (X a) (X j), row X j))
    (fun j => (d (Y b) (Y j), row Y j)) h
  have dist (i : ι) : d (X a) (X i) = d (Y b) (Y (w i)) := congrArg Prod.fst (hw i)
  have hw0 : w a = b := by
    apply hy
    apply (d_zero _ _).mp
    rw [d_sym, ← dist, d_zero]
  have hr : TestRows ℝ X (Y ∘ w) := by
    intro i f
    have eqr : row X i = row Y (w i) := congrArg Prod.snd (hw i)
    obtain ⟨v,hv⟩ := match_bag (fun j => d (X i) (X j))
      (fun j => d (Y (w i)) (Y j)) eqr
    simp only [Function.comp_apply, hv]
    exact (Equiv.sum_comp v (fun j => f (d (Y (w i)) (Y j)))).trans
      (Equiv.sum_comp w (fun j => f (d (Y (w i)) (Y j)))).symm
  have hd : ∀ j, d (X a) (X j) = d ((Y ∘ w) a) ((Y ∘ w) j) := by
    intro j
    simp only [Function.comp_apply, hw0]
    exact dist j
  obtain ⟨e, he, iso⟩ := rigid X (Y ∘ w) a hx (hy.comp w.injective) ha (fun i => hr i id) hr hd
  exact ⟨e.trans w, by simp [he,hw0], iso⟩

/-- Geometric 1-WL after two rounds is complete for finite planar sets. -/
theorem two_rounds (X Y : ι → Pt) (hx : Function.Injective X) (hy : Function.Injective Y)
    (eq : roundTwo X = roundTwo Y) : Congruent X Y := by
  by_cases h : ∃ i j, X i ≠ X j
  · obtain ⟨a,ha⟩ := axis_exists X h
    obtain ⟨p,hp⟩ := match_bag (colour X) (colour Y) eq
    obtain ⟨e,_,iso⟩ := rooted X Y hx hy a (p a) ha (hp a)
    exact ⟨e, iso⟩
  · refine ⟨Equiv.refl _, ?_⟩
    intro i j
    have same : i = j := hx (by by_contra ne; exact h ⟨i, j, ne⟩)
    subst j
    simp [d]

#print axioms rooted
#print axioms two_rounds
end Planar
end

-- Complete.lean

/- The converse for the full signature, and a literal multiset signature
   that retains only the sum and multiplicities modulo two in each row. -/
noncomputable section
open Finset
namespace Planar

variable {ι : Type} [Fintype ι]

private theorem reindex_bag {α : Type} (f g : ι → α) (e : Equiv.Perm ι)
    (he : ∀ i, f i = g (e i)) : bag f = bag g := by
  have h : f = g ∘ e := funext he
  rw [h, bag, bag, ← Multiset.map_map, Multiset.map_univ_val_equiv]

/-- Congruence preserves the literal second-round signature, even with ties. -/
theorem roundTwo_of_congruent (X Y : ι → Pt) (h : Congruent X Y) :
    roundTwo X = roundTwo Y := by
  obtain ⟨e,he⟩ := h
  have hr (i : ι) : row X i = row Y (e i) := reindex_bag _ _ e (he i)
  apply reindex_bag _ _ e
  intro i
  exact Prod.ext (hr i) (reindex_bag _ _ e (fun j => Prod.ext (he i j) (hr j)))

/-- Equality of the two-round 1-WL signatures characterises planar congruence. -/
theorem two_rounds_iff (X Y : ι → Pt) (hx : Function.Injective X) (hy : Function.Injective Y) :
    roundTwo X = roundTwo Y ↔ Congruent X Y :=
  ⟨two_rounds X Y hx hy, roundTwo_of_congruent X Y⟩

/-- The count of each value, taken in the additive group of order two.
    Its support is contained in the finite image of the row. -/
def histogram₂ (x : ι → ℝ) (t : ℝ) : Fin 2 := ∑ j, if x j = t then 1 else 0

/-- Recover every binary-valued additive test from the literal parity histogram. -/
theorem tests_of_histogram₂ (x y : ι → ℝ) (h : histogram₂ x = histogram₂ y)
    (f : ℝ → Fin 2) : ∑ j, f (x j) = ∑ j, f (y j) := by
  let S := univ.image x ∪ univ.image y
  have split_sum (z : ι → ℝ) (hz : ∀ i, z i ∈ S) :
      ∑ i, f (z i) = ∑ t ∈ S, ∑ i, if z i = t then f t else 0 := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => (sum_ite_eq_of_mem S (z i) f (hz i)).symm
  rw [split_sum x (fun i => mem_union_left _ (mem_image_of_mem x (mem_univ i))),
      split_sum y (fun i => mem_union_right _ (mem_image_of_mem y (mem_univ i)))]
  apply sum_congr rfl
  intro t _
  have binary : f t = 0 ∨ f t = 1 := by omega
  rcases binary with zero | one
  · simp [zero]
  · rw [one]
    exact congrFun h t

def parityRow (X : ι → Pt) (i : ι) :=
  (∑ j, d (X i) (X j), histogram₂ (fun j => d (X i) (X j)))

/-- A root sees its distance to each point paired with that point's row
    sum and parity histogram. All distances are squared. -/
def parityColour (X : ι → Pt) (a : ι) :=
  bag (fun i => (d (X a) (X i), parityRow X i))

def parityRounds (X : ι → Pt) := bag (parityColour X)

private theorem parityColour_reindex (X Y : ι → Pt) (e : Equiv.Perm ι)
    (he : ∀ i j, d (X i) (X j) = d (Y (e i)) (Y (e j))) (a : ι) :
    parityColour X a = parityColour Y (e a) := by
  apply reindex_bag _ _ e
  intro i
  refine Prod.ext (he a i) (Prod.ext ?_ ?_)
  · change ∑ j, d (X i) (X j) = ∑ j, d (Y (e i)) (Y j)
    simp only [he]
    exact Equiv.sum_comp e (fun j => d (Y (e i)) (Y j))
  · funext t
    simp only [parityRow, histogram₂, he]
    exact Equiv.sum_comp e (fun j => if d (Y (e i)) (Y j) = t then (1 : Fin 2) else 0)

/-- One compressed colour at a noncentral root is a complete rooted invariant. -/
theorem parity_rooted_iff (X Y : ι → Pt) (hx : Function.Injective X)
    (hy : Function.Injective Y) (a b : ι) (ha : 0 < norm (axis X a)) :
    parityColour X a = parityColour Y b ↔
      ∃ e : Equiv.Perm ι, e a = b ∧ ∀ i j, d (X i) (X j) = d (Y (e i)) (Y (e j)) := by
  constructor
  · intro eq
    obtain ⟨w, hw⟩ := match_bag (fun j => (d (X a) (X j), parityRow X j))
      (fun j => (d (Y b) (Y j), parityRow Y j)) eq
    have dist (i : ι) : d (X a) (X i) = d (Y b) (Y (w i)) := congrArg Prod.fst (hw i)
    have hw0 : w a = b := by
      apply hy
      apply (d_zero _ _).mp
      rw [d_sym, ← dist, d_zero]
    have roweq (i : ι) : parityRow X i = parityRow Y (w i) := congrArg Prod.snd (hw i)
    have sums : RowSums X (Y ∘ w) := by
      intro i
      exact (congrArg Prod.fst (roweq i)).trans
        (Equiv.sum_comp w (fun j => d (Y (w i)) (Y j))).symm
    have tests : TestRows (Fin 2) X (Y ∘ w) := by
      intro i f
      have h := tests_of_histogram₂ (fun j => d (X i) (X j))
        (fun j => d (Y (w i)) (Y j)) (congrArg Prod.snd (roweq i)) f
      exact h.trans (Equiv.sum_comp w (fun j => f (d (Y (w i)) (Y j)))).symm
    have hd : ∀ j, d (X a) (X j) = d ((Y ∘ w) a) ((Y ∘ w) j) := by
      intro j
      simp only [Function.comp_apply, hw0]
      exact dist j
    obtain ⟨e, he, iso⟩ := parity_rigid X (Y ∘ w) a hx (hy.comp w.injective) ha sums tests hd
    exact ⟨e.trans w, by simp [he,hw0], iso⟩
  · rintro ⟨e, rfl, he⟩
    exact parityColour_reindex X Y e he a

/-- The multiset of compressed colours is a complete invariant, including
    the empty and singleton cases. -/
theorem parity_rounds_iff (X Y : ι → Pt) (hx : Function.Injective X)
    (hy : Function.Injective Y) : parityRounds X = parityRounds Y ↔ Congruent X Y := by
  constructor
  · intro eq
    by_cases h : ∃ i j, X i ≠ X j
    · obtain ⟨a,ha⟩ := axis_exists X h
      obtain ⟨p,hp⟩ := match_bag (parityColour X) (parityColour Y) eq
      obtain ⟨e,_,iso⟩ := (parity_rooted_iff X Y hx hy a (p a) ha).mp (hp a)
      exact ⟨e, iso⟩
    · refine ⟨Equiv.refl _, ?_⟩
      intro i j
      have same : i = j := hx (by by_contra ne; exact h ⟨i, j, ne⟩)
      subst j
      simp [d]
  · rintro ⟨e,he⟩
    exact reindex_bag _ _ e (parityColour_reindex X Y e he)

#print axioms two_rounds_iff
#print axioms parity_rooted_iff
#print axioms parity_rounds_iff
end Planar
end

-- Ten.lean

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
end

-- Spherical.lean
section

/- Algebra at a putative four-point obstruction on the unit sphere.
   In an orthonormal normal direction n to the span of x,y write
     y' = y + a(qx - y) + t n,   x' = x + b(qy - x) + w n.
   Here q = x dot y, s = 1 - q^2. The two square equations express that
   the new vectors are unit. X,Y,N are values of the separating functional
   at x,y,n. The conclusion says that x' dot y' - q is strictly positive.
   This lemma checks the scalar step only, not the reduction to the sphere. -/
namespace Planar

theorem spherical_corner {a b t w q s X Y N : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hw : 0 < w) (hs : 0 < s)
    (hX : 0 < X) (hY : Y < 0)
    (hy : a*q*X + (1-a)*Y + t*N < 0)
    (hx : 0 < (1-b)*X + b*q*Y + w*N)
    (et : t^2 = a*(2-a)*s) (ew : w^2 = b*(2-b)*s) :
    0 < t*w - a*b*q*s := by
  by_contra! h
  have e1 : t*(2-b) ≤ a*q*w := by
    apply le_of_mul_le_mul_left _ (mul_pos hb hs)
    calc
      b*s*(t*(2-b)) = t*w*w := by rw [mul_assoc t w, ← sq, ew]; ring
      _ ≤ a*b*q*s*w := mul_le_mul_of_nonneg_right (sub_nonpos.mp h) hw.le
      _ = b*s*(a*q*w) := by ring
  have e2 : w*(2-a) ≤ b*q*t := by
    apply le_of_mul_le_mul_left _ (mul_pos ha hs)
    calc
      a*s*(w*(2-a)) = t*w*t := by
        rw [show t*w*t = w*t^2 by ring, et]
        ring
      _ ≤ a*b*q*s*t := mul_le_mul_of_nonneg_right (sub_nonpos.mp h) ht.le
      _ = a*s*(b*q*t) := by ring
  have pos := mul_pos (show 0 < a*q*w - t*(1-b) by linarith only [e1,ht]) hX
  have neg := mul_neg_of_pos_of_neg (show 0 < b*q*t - w*(1-a) by linarith only [e2,hw]) hY
  linarith only [pos,neg,mul_neg_of_pos_of_neg hw hy,mul_pos ht hx]

#print axioms spherical_corner
end Planar
end

import Balance
import Extreme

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

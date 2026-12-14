import Align
import Split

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

import Basic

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

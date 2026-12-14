import Bags
import Rigid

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

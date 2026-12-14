import Pool
import Oblique

namespace CrystalPDD.Seven
open CrystalPDD.Shapes
open Classical

noncomputable def oriented (M : List (List ℤ)) : Finset (List Pt) :=
  (anchored M).filter admissible

theorem mem_oriented (D : List Pt) (M : List (List ℤ)) :
    D ∈ oriented M ↔ admissible D ∧ matrix D = M := by
  rw [oriented, Finset.mem_filter, mem_anchored]
  exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨h.1.1,h.2⟩,h.1⟩⟩

theorem turn_closed {D : List Pt} {M : List (List ℤ)} (h : D ∈ oriented M) :
    Shapes.flip D ∈ oriented M := by
  obtain ⟨⟨hz,hp⟩,hm⟩ := (mem_oriented D M).mp h
  refine (mem_oriented _ _).mpr ⟨⟨?_,?_⟩,(flip_matrix D).trans hm⟩
  · obtain ⟨l,rfl⟩ := List.head?_eq_some_iff.mp hz
    simp [Shapes.flip]
  · intro p h
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    have := hp q hq
    change (-q.1 + -q.2) % 3 = 0
    omega

noncomputable def countMatrix (U : Int → Int → Bool) (M : List (List ℤ)) : ℕ :=
  ∑ D ∈ oriented M, placements U D

theorem double_count (U : Int → Int → Bool) (M : List (List ℤ)) :
    (∑ D ∈ oriented M, (placements U D + placements U (Shapes.flip D))) =
    countMatrix U M + countMatrix U M := by
  rw [Finset.sum_add_distrib]
  unfold countMatrix
  congr 1
  exact Finset.sum_nbij' Shapes.flip Shapes.flip (fun _ h => turn_closed h)
    (fun _ h => turn_closed h) (fun d _ => flip_flip d) (fun d _ => flip_flip d)
    (fun _ _ => rfl)

theorem matrix_seven (M : List (List ℤ)) (h : M.length ≤ 7) :
    countMatrix S M = countMatrix T M := by
  have he : countMatrix S M + countMatrix S M = countMatrix T M + countMatrix T M := by
    rw [← double_count, ← double_count]
    refine Finset.sum_congr rfl fun D hd => ?_
    have ht := (mem_oriented D M).mp hd
    unfold placements
    rw [idx_flip D ht.1]
    apply pooled_seven
    rw [List.length_map, ← matrix_length, ht.2]
    exact h
  omega

#print axioms mem_oriented
#print axioms turn_closed
#print axioms double_count
#print axioms matrix_seven
end CrystalPDD.Seven

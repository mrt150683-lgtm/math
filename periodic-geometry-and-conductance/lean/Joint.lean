import Pool
import Six
import Bridge
import Planar
import Result

namespace CrystalPDD

namespace Bridge

theorem map_walk (f : Point → Point)
    (hs : ∀ p, Site S p → Site T (f p))
    (hd : ∀ p q, Site S p → Site S q → sqDist (f p) (f q) = sqDist p q)
    {b : Int} {p q : Point} (h : Walk S b p q) : Walk T b (f p) (f q) := by
  induction h with
  | stay hp => exact .stay (hs _ hp)
  | edge e =>
    apply Walk.edge
    refine ⟨hs _ e.1, hs _ e.2.1, ?_⟩
    rw [hd _ _ e.1 e.2.1]
    exact e.2.2
  | reverse _ ih => exact .reverse ih
  | join _ _ ih ig => exact .join ih ig

/-- No surjective distance-preserving map on the sites, including ones
    that rotate the coordinate axes. Values off the source set are immaterial. -/
theorem no_planar_isometry (f : Point → Point)
    (hs : ∀ p, Site S p → Site T (f p))
    (hd : ∀ p q, Site S p → Site S q → sqDist (f p) (f q) = sqDist p q)
    (ho : ∀ q, Site T q → ∃ p, Site S p ∧ f p = q) : False := by
  have h : Connected T 49 := by
    intro x y hx hy
    obtain ⟨p,hp,rfl⟩ := ho x hx
    obtain ⟨q,hq,rfl⟩ := ho y hy
    exact map_walk f hs hd ((bridge_S 49).mpr (by decide) p q hp hq)
  exact (by decide : ¬ (52 : Int) ≤ 49) ((bridge_T 49).mp h)

#print axioms no_planar_isometry
end Bridge

namespace Shapes

def place (x : ℕ) (p : Pt) : Pt := (x + p.1, (4 * (x : ℤ)) % 14 + p.2)

theorem placed_matrix (D : List Pt) (x : ℕ) : matrix (D.map (place x)) = matrix D := by
  simp only [matrix, List.map_map]
  refine List.map_congr_left fun p _ => ?_
  refine List.map_congr_left fun q _ => ?_
  simp only [Function.comp_apply, dist2, place, add_sub_add_left_eq_sub]

open Classical in
theorem copies_sites (U : ℤ → ℕ) (D : List Pt) :
    copies U D = ((List.range 84).filter
      (fun x => decide (∀ p ∈ D, Bridge.Site U (place x p)))).length := by
  unfold copies
  apply congrArg List.length
  apply List.filter_congr
  intro x _
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    Bridge.Site, place]
  exact forall_congr' fun p => forall_congr' fun _ => and_congr Iff.rfl (by omega)

theorem six_frequency :
    frequency S (matrix witness) = 2 ∧ frequency T (matrix witness) = 0 := by
  generalize hm : matrix witness = M
  have mem : witness ∈ realisations M :=
    (mem_realisations witness M).mpr ⟨witness_valid,hm⟩
  have cert (D : List Pt) (h : D ∈ realisations M) :=
    six_embeddings D ((mem_realisations D M).mp h).1
      (((mem_realisations D M).mp h).2.trans hm.symm)
  constructor
  · unfold frequency
    rw [Finset.sum_eq_single_of_mem witness mem]
    · exact witness_copies.1
    · intro D hd ne
      rw [(cert D hd).1, if_neg ne]
  · exact Finset.sum_eq_zero fun D hd => (cert D hd).2

/-- Signed offsets can distinguish the two arrays at order three. -/
theorem signed_triple :
    copies S [(0,0),(-8,-4),(2,-6)] = 6 ∧
    copies T [(0,0),(-8,-4),(2,-6)] = 0 := by
  decide +kernel

/-- The shape, diffraction data, connectivity and transport statements
    all refer to the very same pair of infinite periodic patterns. -/
theorem joint_contrast :
    (∀ M : List (List ℤ), M.length ≤ 5 → frequency S M = frequency T M) ∧
    witness.Nodup ∧ witness.length = 6 ∧
    frequency S (matrix witness) = 2 ∧ frequency T (matrix witness) = 0 ∧
    (∀ x : ℤ, Planar.profile S x = Planar.profile T (Planar.partner x)) ∧
    (∀ d t : ℤ, Planar.vectorCount S d t = Planar.vectorCount T d t) ∧
    (∀ b : ℤ, Bridge.Connected S b ↔ 49 ≤ b) ∧
    (∀ b : ℤ, Bridge.Connected T b ↔ 52 ≤ b) ∧
    ∀ M : ℝ, 0 < M → ∃ q : ℝ, 0 < q ∧ q ≤ 1/32 ∧ 0 < Power.KB q ∧ M < Power.KA q / Power.KB q :=
  ⟨matrix_frequency_five, witness_nodup, witness_length,
    six_frequency.1, six_frequency.2, Planar.all_squared_shells, Planar.vector_counts,
    Bridge.bridge_S, Bridge.bridge_T, Power.arbitrarily_large⟩

#print axioms placed_matrix
#print axioms copies_sites
#print axioms six_frequency
#print axioms signed_triple
#print axioms joint_contrast
end Shapes
end CrystalPDD

import SevenPool
import Eight

namespace CrystalPDD.Seven
open CrystalPDD.Shapes

theorem eight_frequency :
    countMatrix S (matrix octet) = 1 ∧ countMatrix T (matrix octet) = 0 := by
  generalize hm : matrix octet = M
  have mem : octet ∈ oriented M :=
    (mem_oriented octet M).mpr ⟨octet_valid,hm⟩
  have cert (D : List Pt) (h : D ∈ oriented M) :=
    eight_embeddings D ((mem_oriented D M).mp h).1 (((mem_oriented D M).mp h).2.trans hm.symm)
  constructor
  · unfold countMatrix
    rw [Finset.sum_eq_single_of_mem octet mem]
    · rw [(cert octet mem).1, if_pos rfl]
    · intro D hd ne
      rw [(cert D hd).1, if_neg ne]
  · exact Finset.sum_eq_zero fun D hd => (cert D hd).2

theorem sharp_seven :
    (∀ M : List (List ℤ), M.length ≤ 7 → countMatrix S M = countMatrix T M) ∧
    octet.Nodup ∧ octet.length = 8 ∧
    countMatrix S (matrix octet) = 1 ∧ countMatrix T (matrix octet) = 0 :=
  ⟨matrix_seven, by decide, by decide, eight_frequency⟩

#print axioms eight_frequency
#print axioms sharp_seven
end CrystalPDD.Seven

import Ohm
import Network

/- Select the representative of a nonvertical unordered bond that points
   right and starts in the common cell. The starting height is fixed modulo
   14 by the starting column. The vertical displacement t is signed. -/
namespace CrystalPDD.Power

theorem r2_exact (x d : ℕ) :
    (r2 (x,d) : ℤ) = (d : ℤ)^2 + (Ohm.height d)^2 := by
  change ((d^2 + (Ohm.height d * Ohm.height d).toNat : ℕ) : ℤ) = _
  rw [Nat.cast_add, Nat.cast_pow, Int.toNat_of_nonneg (mul_self_nonneg _),
    pow_two (Ohm.height d)]

/-- This holds for any short lift, even before choosing a motif. -/
theorem short_lift (m x d : ℕ) (t : ℤ) (hm : m ≤ 52) (hd : 0 < d)
    (ht : t % 14 = (4*(d : ℤ)) % 14) (hs : (d : ℤ)^2 + t^2 ≤ (m : ℤ)) :
    d ≤ 7 ∧ t = Ohm.height d ∧ (r2 (x,d) : ℤ) = (d : ℤ)^2 + t^2 := by
  rw [pow_two, pow_two] at hs
  have h := (Ohm.step_iff d t).mp ⟨by omega, ht, by omega⟩
  refine ⟨?_, h.2, ?_⟩
  · have s := h.1
    simp only [Ohm.steps, List.mem_cons, List.not_mem_nil, or_false] at s
    omega
  · rw [h.2, r2_exact]

private theorem short_raw (U : Pattern) (m x d : ℕ) :
    (x,d) ∈ short U m ↔
    x < 84 ∧ 0 < d ∧ d ≤ 7 ∧ U x = 1 ∧ U (↑(x+d : ℕ)) = 1 ∧ r2 (x,d) ≤ m := by
  rw [short, List.mem_flatMap]
  constructor
  · rintro ⟨i, hi, he⟩
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp he
    change (i,j) = (x,d) at eq
    cases eq
    simp only [List.mem_filter, List.mem_range, beq_iff_eq] at hi
    simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      List.mem_cons, List.not_mem_nil, or_false] at hj
    exact ⟨hi.1, by omega, by omega, hi.2, hj.2.1, hj.2.2⟩
  · rintro ⟨hx,hd,h7,hu,hv,hr⟩
    refine ⟨x, List.mem_filter.mpr ⟨List.mem_range.mpr hx, beq_iff_eq.mpr hu⟩,
      List.mem_map.mpr ⟨d, List.mem_filter.mpr ⟨?_,?_⟩,rfl⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      exact ⟨hv,hr⟩

/-- Through squared length 52, the energy list covers all and only the
    occupied rightward bonds with the required vertical congruence. -/
theorem short_iff (U : Pattern) (m x d : ℕ) (hm : m ≤ 52) :
    (x,d) ∈ short U m ↔
    x < 84 ∧ 0 < d ∧ U x = 1 ∧ U (↑(x+d : ℕ)) = 1 ∧
      ∃ t : ℤ, t % 14 = (4*(d : ℤ)) % 14 ∧ (d : ℤ)^2 + t^2 ≤ (m : ℤ) := by
  rw [short_raw]
  constructor
  · rintro ⟨hx,hd,_,hu,hv,hr⟩
    refine ⟨hx,hd,hu,hv,Ohm.height d,?_,?_⟩
    · unfold Ohm.height
      omega
    · rw [← r2_exact x d]
      exact Int.ofNat_le.mpr hr
  · rintro ⟨hx,hd,hu,hv,t,ht,hs⟩
    have h := short_lift m x d t hm hd ht hs
    rw [← h.2.2] at hs
    exact ⟨hx,hd,h.1,hu,hv,Int.ofNat_le.mp hs⟩

theorem short_unique (U : Pattern) (m x d : ℕ) (hm : m ≤ 52)
    (h : (x,d) ∈ short U m) :
    ∃! t : ℤ, t % 14 = (4*(d : ℤ)) % 14 ∧ (d : ℤ)^2 + t^2 ≤ (m : ℤ) := by
  obtain ⟨_,hd,_,_,t,ht,hs⟩ := (short_iff U m x d hm).mp h
  refine ⟨t,⟨ht,hs⟩,?_⟩
  rintro u ⟨hu,hv⟩
  exact (short_lift m x d u hm hd hu hv).2.1.trans
    (short_lift m x d t hm hd ht hs).2.1.symm

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem short_nodup : (short S 49).Nodup ∧ (short T 52).Nodup := by
  decide +kernel

#print axioms r2_exact
#print axioms short_lift
#print axioms short_iff
#print axioms short_unique
#print axioms short_nodup

end CrystalPDD.Power

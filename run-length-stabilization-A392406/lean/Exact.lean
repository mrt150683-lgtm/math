import Bridge
import Coverage
import ProfileProof
import Long12
import Table

namespace Runs

/-- Eventual success of Faye's test. The sharp index is A392406_formula below. -/
theorem A392406_stopping (x : List Int) (hx : 1 ≤ x.length) :
    ∃ k, StoppingCriterion (iterateSeed x k) := by
  apply settles _ x hx
  intro u hu he
  obtain ⟨p,f,hp,hd,hb,hm⟩ := binary_start hu he
  obtain ⟨w,hw,hr⟩ := cover_sound _ _ tight_covered p f hp hd hb hm
  exact exclude_extended tightAtlas tight_obstructions w hw hr

/-- The split at 12 concerns the total of a preceding list V of run
    lengths. The seed and each of its last two runs can be arbitrarily long. -/
theorem all_cases (V : List Nat) (pos : ∀ a ∈ V, 0 < a) : CasesBound V := by
  by_cases hs : 12 ≤ V.sum
  · exact long_cases12 V pos hs
  · exact checkH_sound V pos (covered_short short_table V pos (by omega))

/-- At the claimed index and forever after, the final entry is constant. -/
theorem universal_upper (x : List Int) (hx : 1 ≤ x.length) :
    ConstantFrom x (target x.length) :=
  from_upper (cases_suffice all_cases) x hx

theorem ConstantFrom.later {x : List Int} {i j : Nat}
    (hi : ConstantFrom x i) (hij : i ≤ j) : ConstantFrom x j := by
  intro k hjk
  exact (hi k (Nat.le_trans hij hjk)).trans (hi j hij).symm

/-- An index works for every seed of length n precisely when it is
    at least target n. The converse uses an attaining seed at every length. -/
theorem exact_maximum (n : Nat) (hn : 1 ≤ n) (k : Nat) :
    (∀ x : List Int, x.length = n → ConstantFrom x k) ↔ target n ≤ k := by
  constructor
  · intro h
    obtain ⟨x,hx,he⟩ := attainment n hn
    exact (he k).mp (h x hx)
  · intro h x hx
    have hu := universal_upper x (by omega)
    rw [hx] at hu
    exact hu.later h

/-- An explicit version with no named bound or constancy predicate. Index
    zero is the last seed entry, and index k counts k appended terms. -/
theorem A392406_formula (n k : Nat) (hn : 1 ≤ n) :
    (∀ x : List Int, x.length = n → ∀ j : Nat, k ≤ j →
      (iterateSeed x j).getLast? = (iterateSeed x k).getLast?) ↔
    (if n = 1 then 6 else if n = 2 then 5 else if n = 3 then 5 else
     if n = 4 then 7 else if n = 5 then 9 else max (2*n+1) (3*n-18)) ≤ k := by
  have hp := exact_maximum n hn k
  refine hp.trans ?_
  by_cases h : n ≤ 5
  · have : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl
  · rw [target, if_neg h, if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- The two lines tie at 19, so the linear formula includes the endpoint. -/
theorem A392406_linear_tail (n k : Nat) (hn : 19 ≤ n) :
    (∀ x : List Int, x.length = n → ConstantFrom x k) ↔ 3*n-18 ≤ k := by
  rw [exact_maximum n (by omega) k, target, if_neg (by omega),
      Nat.max_eq_right (by omega : 2*n+1 ≤ 3*n-18)]

#check Runs.A392406_stopping
#check Runs.A392406_linear_tail
#check Runs.universal_upper
#check Runs.exact_maximum
#check Runs.A392406_formula
#print axioms Runs.A392406_stopping
#print axioms Runs.A392406_linear_tail
#print axioms Runs.universal_upper
#print axioms Runs.attainment
#print axioms Runs.exact_maximum
#print axioms Runs.A392406_formula

end Runs

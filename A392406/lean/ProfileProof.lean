import Finite
import EngineProof
import Cases
import MinWeight

/-!
Pass from the tests on a run profile to bounds for every prefix having
that profile. We use the actual junction, even when the last run length
is represented in the test by a smaller value.
-/

namespace Runs

private theorem checked_tests {h : List Nat} (hc : checkH h = true) :
    let s := h.sum + h.length / 2
    (∀ r, 0 < r → r ≤ 3 → testAC s r (h ++ [1]) = true) ∧
    (h ≠ [] →
      (∀ r, 0 < r → r ≤ 3 → testAC s r (incrLast h) = true) ∧
      (∀ p, 0 < p → p ≤ 2 → testB s p h = true)) := by
  simp only [checkH, Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff] at hc
  obtain ⟨⟨⟨a₁,a₂⟩,a₃⟩,rest⟩ := hc
  constructor
  · intro r hr hr'
    have : r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases this with rfl | rfl | rfl <;> assumption
  · intro hn
    obtain ⟨⟨⟨⟨b₁,b₂⟩,b₃⟩,p₁⟩,p₂⟩ := rest.resolve_left hn
    constructor
    · intro r hr hr'
      have : r = 1 ∨ r = 2 ∨ r = 3 := by omega
      rcases this with rfl | rfl | rfl <;> assumption
    · intro p hp hp'
      have : p = 1 ∨ p = 2 := by omega
      rcases this with rfl | rfl <;> assumption

/-- When q is large, test its actual junction at 3 and spend at most
    two extra units of weight for each extra unit of length. -/
private theorem soundA {V w : List Nat} {s q : Nat}
    (hs : s ≤ V.sum) (hs' : V ≠ [] → 0 < s) (hq : 0 < q) (hn : 2 ≤ V.sum + q)
    (hw : Chain (V ++ [q]) w) (hc : testAC s (min q 3) (L (V ++ [q])) = true) :
    w.sum + 1 ≤ target (V.sum + q) := by
  let r := min q 3
  let d := q-3
  change testAC s r (L (V ++ [q])) = true at hc
  have hm : 2 ≤ s + r := by
    by_cases he : V = []
    · simp [he] at hn
      omega
    · have := hs' he
      omega
  have hl : (V ++ [q]).getLast? = some (expandLen r d) := by
    rw [List.getLast?_concat, expandLen]
    split <;> congr 1 <;> omega
  simp only [testAC, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
  have hf := hc.1.resolve_left (by omega)
  have hw' := fits_sound (by omega : 0 < r) hl rfl hw hf
  have hpos : 5 ≤ target (s+r) := target_mono (m := 2) (by decide) hm
  have hle := target_shift (n := V.sum + q) (d := d) hm (by omega) (by omega)
  omega

/-- In B the closing length is p+1. It is already large when p is two. -/
private theorem soundB {V w : List Nat} {s p : Nat}
    (hs : s ≤ V.sum) (hs' : 0 < s) (hp : 0 < p) (hl : V.getLast? = some p)
    (hd : R (V ++ [p]) ≠ R (V ++ [p+1])) (hw : Chain (V ++ [p+1]) w)
    (hc : testB s (min p 2) (L V) = true) : w.sum + 2 ≤ target (V.sum + p) := by
  let r := min p 2
  let d := p-2
  change testB s r (L V) = true at hc
  have hd' := (diff_eq V p hl).mp hd
  simp only [testB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, hd',
    Bool.not_true, Bool.false_eq_true, or_false] at hc
  obtain ⟨hpos,hf⟩ := hc.resolve_left (by omega)
  have hu : L (V ++ [p+1]) = L V ++ [1] := by
    rw [L_append (u := V) (v := [p+1]) (by simp [hl]), L_single]
  have hlast : (V ++ [p+1]).getLast? = some (expandLen (r+1) d) := by
    rw [List.getLast?_concat, expandLen]
    split <;> congr 1 <;> omega
  have hw' := fits_sound (by omega : 0 < r+1) hlast hu hw hf
  have hle := target_shift (m := s+r) (n := V.sum+p) (d := d) (by omega) (by omega) (by omega)
  omega

/-- In C the initial delay spends one unit of slope. The two alternative
    tests pay for the remaining chain using one or two further units. -/
private theorem soundC {V w : List Nat} {s q : Nat}
    (hs : s ≤ V.sum) (hq : 2 ≤ q)
    (hd : R (V ++ [q] ++ [q]) ≠ R (V ++ [q] ++ [1])) (hw : Chain (V ++ [q] ++ [q]) w)
    (hc : testAC s (min q 3) (L (V ++ [q])) = true) :
    q + w.sum ≤ target (V.sum + q + 1) := by
  let r := min q 3
  let d := q-3
  change testAC s r (L (V ++ [q])) = true at hc
  have hd' := (diff_other (V ++ [q]) q 1 List.getLast?_concat (by omega)).mp hd
  simp only [testAC, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, hd',
    Bool.not_true, Bool.false_eq_true, or_false] at hc
  have hu : L (V ++ [q] ++ [q]) = incrLast (L (V ++ [q])) := by
    rw [adv_eq _ q q (by simp) (by omega), advanceH, if_pos rfl]
  have hl : (V ++ [q] ++ [q]).getLast? = some (expandLen r d) := by
    rw [List.getLast?_concat, expandLen]
    split <;> congr 1 <;> omega
  rcases hc.2 with (hsmall | ⟨hpos,hf⟩) | ⟨hpos,hf⟩
  · omega
  · have hw' := fits_sound (by omega : 0 < r) hl hu hw hf
    have hle := target_shift (m := s+r+1) (n := V.sum+q+1) (d := d)
      (by omega) (by omega) (by omega)
    omega
  · have hw' := fits_sound (by omega : 0 < r) hl hu hw hf
    have hle := target_lower (V.sum+q+1)
    omega

/-- The profile floor is no greater than the true prefix weight. Both
    possible junctions are checked whenever the prefix is nonempty. -/
theorem checkH_sound (V : List Nat) (pos : ∀ a ∈ V, 0 < a) (hc : checkH (L V) = true) :
    CasesBound V := by
  let s := (L V).sum + (L V).length / 2
  have hs : s ≤ V.sum := profile_floor V pos
  have hs' (hn : V ≠ []) : 0 < s := by
    have := List.length_pos_iff.mpr hn
    unfold s
    rw [L_sum]
    omega
  obtain ⟨fresh,repeatTests⟩ := checked_tests hc
  have ac (q : Nat) (hq : 0 < q) : testAC s (min q 3) (L (V ++ [q])) = true := by
    rw [adv_eq V _ q rfl hq, advanceH]
    split
    next he =>
      have hn : V ≠ [] := by intro e; simp [e] at he; omega
      exact (repeatTests (L_ne_nil hn)).1 _ (by omega) (by omega)
    next => exact fresh _ (by omega) (by omega)
  refine ⟨?_,?_,?_⟩
  · intro q w hq hn hw
    exact soundA hs hs' hq hn hw (ac q hq)
  · intro p w hp hl hd hw
    have hn : V ≠ [] := by intro e; simp [e] at hl
    exact soundB hs (hs' hn) hp hl hd hw
      ((repeatTests (L_ne_nil hn)).2 _ (by omega) (by omega))
  · intro q w hq hd hw
    exact soundC hs hq hd hw (ac q (by omega))

end Runs

import Order7Completion
import Trimmed
import SingleLength

/-!
Part E of the order-7 proof: assembly. The two kernel computations
`search = true` and `rowsDone` are hypotheses here; Order7Final.lean
discharges them with the generated checks in Order7Run.

* `core48`: an equal-7-deck pair of length 48 whose last bits differ is
  listed in `pairs` (in one orientation).
* `trimmed7`: the census hypothesis of Trimmed.lean, `TrimmedCensus 7 48 pairs`,
  obtained by padding shorter words with a common block of zeros.
* `order7_of`: `LowerBound 7 48 ∧ Exhaustive 7 48 pairs` via `from_trimmed`.
-/

namespace SevenDeck.Order7P
open SevenDeck SevenDeck.Moments SevenDeck.Box SevenDeck.Order7

theorem deck_symm {k : Nat} {x y : Word} (h : EqualDeck k x y) : EqualDeck k y x :=
  fun p hp => (h p hp).symm

/-- One orientation: x ends in 1, y ends in 0. -/
theorem core48_10 (hs : search = true) (hr : rowsDone) {x y : Word}
    (lx : x.length = 48) (ly : y.length = 48) (hx : x.getD 47 false = true) (hy : y.getD 47 false = false)
    (h : EqualDeck 7 x y) : (x, y) ∈ pairs ∨ (y, x) ∈ pairs :=
  leaf_sound (hr _ (census_row hs lx ly hx hy h)) lx ly rfl rfl h

/-- Length-48 pairs with different last bits. -/
theorem core48 (hs : search = true) (hr : rowsDone) {x y : Word}
    (lx : x.length = 48) (ly : y.length = 48) (hne : x.getD 47 false ≠ y.getD 47 false)
    (h : EqualDeck 7 x y) : (x, y) ∈ pairs ∨ (y, x) ∈ pairs := by
  cases hxb : x.getD 47 false <;> cases hyb : y.getD 47 false
  · rw [hxb, hyb] at hne; exact absurd rfl hne
  · exact (core48_10 hs hr ly lx hyb hxb (deck_symm h)).symm
  · exact core48_10 hs hr lx ly hxb hyb h
  · rw [hxb, hyb] at hne; exact absurd rfl hne

theorem getLast_getD (l : Word) (n : Nat) (h : l.length = n + 1) : l.getLast? = some (l.getD n false) := by
  rw [List.getLast?_eq_getElem?, h, Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega)]
  rfl

theorem pairs_heads : ∀ z ∈ pairs, z.1.head? ≠ z.2.head? := by decide +kernel

theorem pad_last (u x : Word) (lu : u.length = 48 - x.length) (hk : 7 < x.length) (hn : x.length ≤ 48) :
    (u ++ x).getD 47 false = x.getD (x.length - 1) false := by
  have h1 : u.length ≤ 47 := by omega
  rw [getD_append_ge u x 47 false h1]
  have h2 : 47 - u.length = x.length - 1 := by omega
  rw [h2]

theorem trimmed7 (hs : search = true) (hr : rowsDone) : TrimmedCensus 7 48 pairs := by
  intro x y lxy hk hn _ hl h
  obtain ⟨u, lu, hu0⟩ : ∃ u : Word, u.length = 48 - x.length ∧ u = List.replicate (48 - x.length) false :=
    ⟨_, List.length_replicate, rfl⟩
  have lX : (u ++ x).length = 48 := by rw [List.length_append, lu]; omega
  have lY : (u ++ y).length = 48 := by rw [List.length_append, lu]; omega
  have eX : (u ++ x).getD 47 false = x.getD (x.length - 1) false := pad_last u x lu hk hn
  have eY : (u ++ y).getD 47 false = y.getD (x.length - 1) false := by
    rw [lxy] at lu hk hn ⊢; exact pad_last u y lu hk hn
  have hne : (u ++ x).getD 47 false ≠ (u ++ y).getD 47 false := by
    rw [eX, eY]
    intro e
    apply hl
    rw [getLast_getD x (x.length - 1) (by omega), getLast_getD y (x.length - 1) (by omega), e]
  have hdeck := prefix_preserves_deck lxy (by omega) h u
  have res := core48 hs hr lX lY hne hdeck
  by_cases hm : x.length = 48
  · have hu : u = [] := by
      rw [hu0, hm]; rfl
    rw [hu, List.nil_append, List.nil_append] at res
    exact ⟨hm, res⟩
  · exfalso
    obtain ⟨k, hk'⟩ : ∃ k, 48 - x.length = k + 1 := ⟨48 - x.length - 1, by omega⟩
    have hu : u = false :: List.replicate k false := by
      rw [hu0, hk', List.replicate_succ]
    have hhd : (u ++ x).head? = (u ++ y).head? := by rw [hu]; rfl
    rcases res with r | r
    · exact pairs_heads _ r hhd
    · exact pairs_heads _ r hhd.symm

/-- The order-7 conjuncts of `SevenDeck.Remaining`, given the two kernel
computations. -/
theorem order7_of (hs : search = true) (hr : rowsDone) :
    LowerBound 7 48 ∧ Exhaustive 7 48 pairs :=
  from_trimmed (trimmed7 hs hr) (by decide)

end SevenDeck.Order7P

import DeckThresholds

/-!
A formal bridge from an exhaustive census restricted to disagreements
at both ends, at all relevant lengths, to the fixed definitions of
minimality and completeness. The census itself is a hypothesis.
-/
namespace SevenDeck

/-- All collisions with distinct ends through length n are listed and
have length n. Words may be supplied in either orientation. -/
def TrimmedCensus (k n : Nat) (ps : List (Word × Word)) : Prop :=
  ∀ x y : Word, x.length = y.length → k < x.length → x.length ≤ n →
    x.head? ≠ y.head? → x.getLast? ≠ y.getLast? → EqualDeck k x y →
    x.length = n ∧ ((x,y) ∈ ps ∨ (y,x) ∈ ps)

namespace TrimmedProof
-- The two length facts below follow the arguments in Alphabet.lean,
-- where they are private.
private theorem longer {x p : Word} (h : x.length < p.length) : count x p = 0 := by
  induction x generalizing p with
  | nil => cases p <;> simp_all [count]
  | cons c x ih =>
    cases p with
    | nil => simp at h
    | cons d p =>
      simp only [List.length_cons] at h
      rw [count, ih (p := d :: p) (by simp only [List.length_cons]; omega),
        ih (p := p) (by omega)]
      simp

private theorem full {x p : Word} (h : x.length = p.length) :
    count x p = if x = p then 1 else 0 := by
  induction x generalizing p with
  | nil => cases p <;> simp_all [count]
  | cons c x ih =>
    cases p with
    | nil => simp at h
    | cons d p =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      rw [count, longer (x := x) (p := d :: p) (by simp [h]), ih h]
      by_cases e : c = d <;> simp [e]

private theorem classify {k n : Nat} {ps : List (Word × Word)}
    (c : TrimmedCensus k n ps) (m : Nat) (bound : m ≤ n)
    (x y : Word) (lx : x.length = m) (ly : y.length = m)
    (ne : x ≠ y) (h : Through k x y) :
    m = n ∧ ((x,y) ∈ ps ∨ (y,x) ∈ ps) := by
  induction m using Nat.strongRecOn generalizing x y with
  | ind m ih =>
    have km : k < m := by
      by_cases bad : k < m
      · exact bad
      have eq := h y (by omega)
      rw [full (lx.trans ly.symm), full (x := y) (p := y) rfl, if_neg ne, if_pos rfl] at eq
      contradiction
    have hd : x.head? ≠ y.head? := by
      intro heq
      cases x with
      | nil => simp at lx; omega
      | cons a u =>
        cases y with
        | nil => simp at ly; omega
        | cons b v =>
          have ab := Option.some.inj heq
          subst b
          simp only [List.length_cons] at lx ly
          have res := ih u.length (by omega) (by omega) u v rfl (by omega)
            (fun eq => ne (congrArg (List.cons a) eq)) (cancel_left_bit h)
          have := res.1
          omega
    have tl : x.getLast? ≠ y.getLast? := by
      intro heq
      rcases List.eq_nil_or_concat x with rfl | ⟨u,a,rfl⟩
      · simp at lx; omega
      rcases List.eq_nil_or_concat y with rfl | ⟨v,b,rfl⟩
      · simp at ly; omega
      simp only [List.concat_eq_append, List.getLast?_concat] at heq
      have ab := Option.some.inj heq
      subst b
      simp only [List.concat_eq_append,List.length_append,List.length_singleton] at lx ly ne h
      have res := ih u.length (by omega) (by omega) u v rfl (by omega)
        (fun eq => ne (congrArg (fun z => z ++ [a]) eq)) (cancel_right_bit h)
      have := res.1
      omega
    obtain ⟨en,ans⟩ := c x y (lx.trans ly.symm) (by omega) (by omega) hd tl
      (fun p hp => h p (by omega))
    exact ⟨lx.symm.trans en,ans⟩
end TrimmedProof

/-- Simultaneously exclude shorter collisions and classify all
collisions of length n, including any with a putative common end. -/
theorem from_trimmed {k n : Nat} {ps : List (Word × Word)}
    (c : TrimmedCensus k n ps) (hk : k ≤ n) : LowerBound k n ∧ Exhaustive k n ps := by
  constructor
  · rintro m hk lt ⟨_,x,y,lx,ly,ne,h⟩
    have eq := TrimmedProof.classify c m (by omega) x y lx ly ne
      (descent (lx.trans ly.symm) (by omega) h)
    exact Nat.ne_of_lt lt eq.1
  · intro x y lx ly ne h
    exact (TrimmedProof.classify c n (by omega) x y lx ly ne
        (descent (lx.trans ly.symm) (by omega) h)).2

theorem remaining_of_trimmed (s : TrimmedCensus 7 48 pairs)
    (e : TrimmedCensus 8 67 eightPairs) : Remaining :=
  ⟨(from_trimmed s (by decide)).1, (from_trimmed s (by decide)).2, from_trimmed e (by decide)⟩

#print axioms from_trimmed
#print axioms remaining_of_trimmed
end SevenDeck

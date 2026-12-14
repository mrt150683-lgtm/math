import Descent

namespace SevenDeck

private theorem count_empty (x : Word) : count x [] = 1 := by
  cases x <;> rfl

/-- Select or omit the final position. -/
theorem count_snoc (w p : Word) (b c : Bool) :
    count (w ++ [b]) (p ++ [c]) = count w (p ++ [c]) +
      (if b = c then count w p else 0) := by
  induction w generalizing p with
  | nil =>
    cases p with
    | nil => simp [count, Nat.add_comm]
    | cons x p =>
      have neq : count [] (p ++ [c]) = 0 := by cases p <;> rfl
      simp [count, neq]
  | cons x w ih =>
    cases p with
    | nil =>
      simp only [List.cons_append, List.nil_append, count, count_empty]
      have m := ih []
      simp only [List.nil_append, count_empty] at m
      split <;> split <;> simp_all <;> omega
    | cons y p =>
      have h := ih (y::p)
      simp only [List.cons_append] at h
      simp only [List.cons_append, count, h, ih p]
      split <;> split <;> simp_all <;> omega

/-- A common leading bit may be cancelled with all counts through k. -/
theorem cancel_left_bit {k : Nat} {a b : Word} {c : Bool}
    (h : Through k (c::a) (c::b)) : Through k a b := by
  intro p hp
  induction p with
  | nil => rw [count_empty, count_empty]
  | cons x p ih =>
    have eq := h (x::p) hp
    have t := ih (by simp at hp; omega)
    simp only [count, t] at eq
    exact Nat.add_right_cancel eq

private theorem snocInd {P : Word → Prop} (w : Word) (nil : P [])
    (append_singleton : ∀ (p : Word) (x : Bool), P p → P (p ++ [x])) : P w := by
  suffices h : ∀ t : Word, P t.reverse by simpa using h w.reverse
  intro t
  induction t with
  | nil => exact nil
  | cons b t ih => rw [List.reverse_cons]; exact append_singleton t.reverse b ih

theorem cancel_right_bit {k : Nat} {a b : Word} {c : Bool}
    (h : Through k (a++[c]) (b++[c])) : Through k a b := by
  intro p hp
  induction p using snocInd with
  | nil => rw [count_empty, count_empty]
  | append_singleton p x ih =>
    have eq := h (p++[x]) hp
    have t := ih (by simp at hp; omega)
    rw [count_snoc, count_snoc, t] at eq
    exact Nat.add_right_cancel eq

/-- At the first order above agreement, adding a common prefix
preserves the difference of counts. Written in Nat without subtraction. -/
theorem prefix_difference {k : Nat} {a b : Word} (h : Through k a b)
    (t p : Word) (hp : p.length ≤ k+1) :
    count (t++a) p + count b p = count (t++b) p + count a p := by
  induction t generalizing p with
  | nil => simp [Nat.add_comm]
  | cons c t ih =>
    cases p with
    | nil => simp [count_empty]
    | cons x p =>
      have q : p.length ≤ k := by simp at hp; omega
      have d := ih p (by omega)
      rw [h p q] at d
      have z := Nat.add_right_cancel d
      have big := ih (x::p) hp
      simp only [List.cons_append, count, z]
      omega

theorem suffix_difference {k : Nat} {a b : Word} (h : Through k a b)
    (s p : Word) (hp : p.length ≤ k+1) :
    count (a++s) p + count b p = count (b++s) p + count a p := by
  induction s using snocInd generalizing p with
  | nil => simp [Nat.add_comm]
  | append_singleton s c ih =>
    rcases List.eq_nil_or_concat p with hnil | ⟨q,x,rfl⟩
    · subst p; simp [count_empty]
    rw [List.concat_eq_append] at hp ⊢
    have hq : q.length ≤ k := by simp at hp; omega
    have d := ih q (by omega)
    rw [h q hq] at d
    have z := Nat.add_right_cancel d
    have big := ih (q++[x]) hp
    rw [← List.append_assoc, ← List.append_assoc, count_snoc, count_snoc, z]
    omega

/-- Order-raising overlap rule. One can separately check distinctness. -/
theorem overlap {k : Nat} {a b t s : Word} (len : a.length = b.length)
    (hk : k ≤ a.length) (h : EqualDeck k a b) (align : b++s = t++b) :
    EqualDeck (k+1) (a++s) (t++a) := by
  intro p hp
  have h0 := descent len hk h
  have q := prefix_difference h0 t p (by omega)
  have r := suffix_difference h0 s p (by omega)
  rw [align] at r
  omega

/-- For nonempty t, V ++ s = t ++ V has at most one solution of each length. -/
private theorem unique_overlap {a b t s : Word} (len : a.length = b.length)
    (pos : 0 < t.length) (ha : a++s = t++a) (hb : b++s = t++b) : a=b := by
  have agree : ∀ n : Nat, a.take n = b.take n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases hn : n ≤ a.length
      · have aux : a.take (n-t.length) = b.take (n-t.length) := by
          by_cases hz : n=0
          · simp [hz]
          · exact ih _ (by omega)
        have eq : (t++a).take n = (t++b).take n := by
          by_cases ht : n ≤ t.length
          · rw [List.take_append_of_le_length ht, List.take_append_of_le_length ht]
          · have eqn : n = t.length + (n-t.length) := by omega
            rw [eqn, List.take_append, List.take_append, aux]
        rw [← ha, ← hb, List.take_append_of_le_length hn,
          List.take_append_of_le_length (by omega : n ≤ b.length)] at eq
        exact eq
      · have eq := ih a.length (by omega)
        rw [List.take_length, len, List.take_length] at eq
        rw [eq]
  have eq := agree a.length
  rw [List.take_length, len, List.take_length] at eq
  exact eq

theorem raise_order {k : Nat} {a b t s : Word} (len : a.length = b.length)
    (hk : k ≤ a.length) (h : EqualDeck k a b) (distinct : a ≠ b)
    (align : b++s = t++b) (pos : 0 < t.length) :
    CollisionAt (k+1) (a.length+t.length) := by
  have ls := congrArg List.length align
  simp only [List.length_append] at ls
  refine ⟨by omega, a++s, t++a, ?_, ?_, ?_, overlap len hk h align⟩
  · rw [List.length_append]; omega
  · rw [List.length_append]; omega
  · exact fun eq => distinct (unique_overlap len pos eq align)

#print axioms cancel_left_bit
#print axioms cancel_right_bit
#print axioms raise_order
end SevenDeck

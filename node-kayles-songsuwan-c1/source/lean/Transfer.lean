import Core

/-! The transfer proof contains no decision by native evaluation.
    It turns a check over finitely many padded rows into all local identities. -/
namespace Fork

theorem valid_congr {a b c d A B C D : Nat} (t : ByteArray) (h : Nat)
    (s : Same a b c d A B C D) :
    valid t a b c d h = valid t A B C D h := by
  have sb :
      (if 0 < b then [table t a (b-1) c d h] else []) =
      (if 0 < B then [table t A (B-1) C D h] else []) := by
    by_cases hb : 0 < b
    · simp only [if_pos hb, if_pos (s.b_pos.mp hb), table, s.dec_b hb]
    · simp only [s.b_pos,if_neg (mt s.b_pos.mpr hb)]
  have sc :
      (if 0 < c then [table t a b (c-1) d h, table t (a+1) b (c-1) d h] else []) =
      (if 0 < C then [table t A B (C-1) D h, table t (A+1) B (C-1) D h] else []) := by
    by_cases hc : 0 < c
    · simp only [if_pos hc, if_pos (s.c_pos.mp hc), table, s.dec_c hc, s.dec_c_inc_a hc]
    · simp only [s.c_pos, if_neg (mt s.c_pos.mpr hc)]
  have sd :
      (if 0 < d then [table t a b c (d-1) h ^^^ 2, table t (a+1) b c (d-1) h,
        table t a (b+1) c (d-1) h, table t a b (c+1) (d-1) h ^^^ 1] else []) =
      (if 0 < D then [table t A B C (D-1) h ^^^ 2, table t (A+1) B C (D-1) h,
        table t A (B+1) C (D-1) h, table t A B (C+1) (D-1) h ^^^ 1] else []) := by
    by_cases hd : 0 < d
    · simp only [if_pos hd, if_pos (s.d_pos.mp hd), table, s.dec_d hd,
        s.dec_d_inc_a hd, s.dec_d_inc_b hd, s.dec_d_inc_c hd]
    · simp only [s.d_pos, if_neg (mt s.d_pos.mpr hd)]
  unfold valid opts
  dsimp only
  rw [sb, sc, sd]
  simp only [table, s.a_pos,s.b_pos,s.c_pos,s.d_pos,
    s.a_par,s.b_par,s.c_par,s.d_par,s.here]

private theorem small_cap (k p n : Nat) (hp : 0 < p) : cap k p n < k + p := by
  have := Nat.mod_lt (n-k) hp
  unfold cap
  split <;> omega

theorem all_valid (t : ByteArray) (ok : sweep t = true)
    (a b c d h : Nat) (hh : h ≤ 119) : valid t a b c d h = true := by
  simp only [sweep, List.all_eq_true, List.mem_range] at ok
  rw [valid_congr t h (same_padded a b c d)]
  let y := cap 5 2 (b-d)
  let z := cap 26 12 (d-b)
  have hy : y < 7 := small_cap _ _ _ (by decide)
  have hz : z < 38 := small_cap _ _ _ (by decide)
  have he : y = 0 ∨ z = 0 := by
    rcases Nat.le_total b d with hd|hd
    · left
      simp only [y, Nat.sub_eq_zero_of_le hd]
      rfl
    · right
      simp only [z, Nat.sub_eq_zero_of_le hd]
      rfl
  have ho := ok (cap 15 8 (min b d)) (small_cap _ _ _ (by decide))
    (37+y-z) (by omega) (cap 8 2 c) (small_cap _ _ _ (by decide))
    (cap 2 2 a) (small_cap _ _ _ (by decide)) h (by omega)
  rw [show 37+y-z-37=y by omega,show 37-(37+y-z)=z by omega] at ho
  exact ho

#print axioms all_valid
end Fork

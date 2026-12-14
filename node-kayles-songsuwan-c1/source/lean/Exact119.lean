import High

/- Optional refinement. Only two positions need to be inspected per n.
   We check the clipped table, together with the number of high options
   at the initial hub A and at the follower B of the third fork vertex. -/
namespace Fork

def prediction119 (n : Nat) : Nat :=
  if n % 2 = 0 then 1 else if n = 1 then 2 else if n = 3 then 9
  else if n = 9 ∨ (12 ≤ n ∧ n % 4 = 3) then 10 else 17

private theorem bounded119 : ∀ i : Fin 39, 0 < i.val →
    (if prediction119 i.val = 17 then
       table digits 0 0 0 i.val 119 = 16 ∧ onlyOne i.val = true ∧
       table digits 1 0 0 (i.val-1) 119 = 16 ∧ onlySmall 1 0 0 (i.val-1) 119 = true
     else table digits 0 0 0 i.val 119 = prediction119 i.val) := by native_decide

private theorem view119 (a d : Nat) (ha : a ≤ 1) :
    table digits a 0 0 d 119 = table digits a 0 0 (cap 26 12 d) 119 ∧
    opts (table digits) a 0 0 d 119 = opts (table digits) a 0 0 (cap 26 12 d) 119 := by
  have s : Same a 0 0 d (cap 2 2 a) 0 0 (cap 26 12 d) := by
    simpa only [padded,Nat.zero_min,Nat.zero_sub,Nat.sub_zero,
      show cap 15 8 0 = 0 by rfl, show cap 5 2 0 = 0 by rfl,
      show cap 8 2 0 = 0 by rfl, Nat.zero_add] using same_padded a 0 0 d
  rw [show cap 2 2 a = a by unfold cap; split <;> omega] at s
  have h := s
  have ht : table digits a 0 0 d = table digits a 0 0 (cap 26 12 d) := by
    simp only [table,h.here]
  refine ⟨congrFun ht _,?_⟩
  simp only [opts, ht, h.d_par,h.d_pos,Nat.lt_irrefl, if_false]
  by_cases hd : 0 < d
  · simp only [if_pos (h.d_pos.mp hd), table, h.dec_d hd,
      h.dec_d_inc_a hd,h.dec_d_inc_b hd,h.dec_d_inc_c hd]
  · simp only [if_neg (mt h.d_pos.mpr hd)]

private theorem cap119 (n : Nat) :
    cap 27 12 n < 39 ∧ (0 < n → 0 < cap 27 12 n) ∧
    prediction119 (cap 27 12 n) = prediction119 n ∧
    cap 26 12 (cap 27 12 n) = cap 26 12 n ∧
    cap 26 12 (cap 27 12 n - 1) = cap 26 12 (n-1) := by
  by_cases h : n < 27
  · rw [show cap 27 12 n = n from if_pos h]
    exact ⟨by omega, id, rfl, rfl, rfl⟩
  · have he : cap 27 12 n = 27 + (n-27)%12 := if_neg h
    have hx : 27 ≤ cap 27 12 n := by omega
    have eq : prediction119 (cap 27 12 n) = prediction119 n := by
      have h2 : cap 27 12 n % 2 = n%2 := by omega
      have h4 : cap 27 12 n % 4 = n%4 := by omega
      simp only [prediction119,h2,h4]
      repeat' first | rfl | omega | split
    refine ⟨by omega,by omega,eq,?_,?_⟩ <;>
      rw [he] <;> unfold cap <;> split <;> split <;> omega

theorem exact119 (n : Nat) (hn : 0 < n) :
    grundy 0 0 0 n 119 = prediction119 n := by
  obtain ⟨hb,hp,he,hc,hm⟩ := cap119 n
  have hh := bounded119 ⟨_,hb⟩ (hp hn)
  dsimp only at hh
  rw [he] at hh
  have va := view119 0 n (by decide)
  have vb := view119 1 (n-1) (by decide)
  have wa := view119 0 (cap 27 12 n) (by decide)
  have wb := view119 1 (cap 27 12 n-1) (by decide)
  rw [hc] at wa
  rw [hm] at wb
  unfold onlyOne onlySmall at hh
  rw [wa.1,wa.2,wb.1,wb.2,← va.1,← va.2,← vb.1,← vb.2] at hh
  split at hh
  · rename_i h
    rw [h]
    exact force17 n hn hh.1 hh.2.1
      (force16 _ _ _ _ _ (by decide) hh.2.2.1 hh.2.2.2)
  · have hx := from_valid digits (all_valid digits all_checked) 0 0 0 n 119 (by decide)
    rw [hh] at hx
    have hl : prediction119 n < 16 := by
      rename_i h
      unfold prediction119 at *
      repeat' first | omega | split at *
    omega

private theorem tail119 (n : Nat) (hn : 12 ≤ n) :
    grundy 0 0 0 n 119 = if n%2 = 0 then 1 else if n%4 = 3 then 10 else 17 := by
  rw [exact119 n (by omega)]
  simp [prediction119,show n ≠ 1 by omega, show n ≠ 3 by omega,show n ≠ 9 by omega, hn]

theorem periods119_iff (N k : Nat) (hk : 0 < k) :
    (∀ n, N ≤ n → grundy 0 0 0 (n+k) 119 = grundy 0 0 0 n 119) ↔
      12 ≤ N ∧ k%4 = 0 := by
  constructor
  · intro h
    have hw := h (4*N+15) (by omega)
    rw [tail119 (4*N+15+k) (by omega),tail119 (4*N+15) (by omega),
      if_neg (show (4*N+15)%2 ≠ 0 by omega),if_pos (show (4*N+15)%4 = 3 by omega)] at hw
    have hm : k%4 = 0 := by split at hw <;> first | omega | (split at hw <;> omega)
    refine ⟨?_,hm⟩
    by_cases hs : N ≤ 11
    · have he := h 11 hs
      rw [tail119 (11+k) (by omega),exact119 11 (by decide),
        if_neg (show (11+k)%2 ≠ 0 by omega),if_pos (show (11+k)%4 = 3 by omega)] at he
      simp [prediction119] at he
    · omega
  · rintro ⟨hN,hk4⟩ n hn
    rw [tail119 (n+k) (by omega), tail119 n (by omega),
      show (n+k)%2 = n%2 by omega, show (n+k)%4 = n%4 by omega]

#print axioms exact119
#print axioms periods119_iff
end Fork

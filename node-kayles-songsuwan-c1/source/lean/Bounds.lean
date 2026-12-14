import Std

/-!
A finite congruence for the four multiplicities. The shared part of
b and d is capped separately from either nonnegative excess. The larger
padding thresholds absorb the losses from any one move.
-/
namespace Fork

def cap (k p n : Nat) : Nat := if n < k then n else k + (n-k)%p

def reduce (a b c d : Nat) : Nat × Nat × Nat × Nat :=
  let u := cap 14 8 (min b d)
  (cap 1 2 a, u + cap 3 2 (b-d), cap 7 2 c, u + cap 24 12 (d-b))

def padded (a b c d : Nat) : Nat × Nat × Nat × Nat :=
  let u := cap 15 8 (min b d)
  (cap 2 2 a, u + cap 5 2 (b-d), cap 8 2 c, u + cap 26 12 (d-b))

structure Same (a b c d A B C D : Nat) : Prop where
  a_pos : 0 < a ↔ 0 < A
  b_pos : 0 < b ↔ 0 < B
  c_pos : 0 < c ↔ 0 < C
  d_pos : 0 < d ↔ 0 < D
  a_par : a%2 = A%2
  b_par : b%2 = B%2
  c_par : c%2 = C%2
  d_par : d%2 = D%2
  here : reduce a b c d = reduce A B C D
  dec_b : 0 < b → reduce a (b-1) c d = reduce A (B-1) C D
  dec_c : 0 < c → reduce a b (c-1) d = reduce A B (C-1) D
  dec_c_inc_a : 0 < c → reduce (a+1) b (c-1) d = reduce (A+1) B (C-1) D
  dec_d : 0 < d → reduce a b c (d-1) = reduce A B C (D-1)
  dec_d_inc_a : 0 < d → reduce (a+1) b c (d-1) = reduce (A+1) B C (D-1)
  dec_d_inc_b : 0 < d → reduce a (b+1) c (d-1) = reduce A (B+1) C (D-1)
  dec_d_inc_c : 0 < d → reduce a b (c+1) (d-1) = reduce A B (C+1) (D-1)

/-- Capping before a shift is harmless if the thresholds differ by
    at least the amount subtracted. -/
private theorem shift {k K p n N l L : Nat} (hN : N = cap K p n) (i j : Nat)
    (hk : k+j ≤ K) (hl : l = n+i-j) (hL : L = N+i-j) : cap k p l = cap k p L := by
  subst l L N
  by_cases hn : n < K
  · rw [show cap K p n = n from if_pos hn]
  · rw [show cap K p n = K + (n-K)%p from if_neg hn]
    unfold cap
    rw [if_neg (by omega), if_neg (by omega)]
    congr 1
    rw [show n+i-j-k = (n-K) + (K+i-j-k) by omega,
        show K + (n-K)%p+i-j-k = (n-K)%p + (K+i-j-k) by omega,
        Nat.mod_add_mod]

private theorem below_or_above {n N k p : Nat} (h : N = cap k p n) :
    (n < k ∧ N = n) ∨ (k ≤ n ∧ k ≤ N) := by
  unfold cap at h
  split at h <;> omega

private structure BD (b d B D : Nat) : Prop where
  shared : cap 14 8 (min b d) = cap 14 8 (min B D)
  left : cap 3 2 (b-d) = cap 3 2 (B-D)
  right : cap 24 12 (d-b) = cap 24 12 (D-B)

private structure MovesBD (b d B D : Nat) : Prop where
  here : BD b d B D
  dec_b : 0 < b → BD (b-1) d (B-1) D
  dec_d : 0 < d → BD b (d-1) B (D-1)
  dec_d_inc_b : 0 < d → BD (b+1) (d-1) (B+1) (D-1)

/-- Write x = min b d, y = b-d and z = d-b. At least one of y,z is zero.
    A transfer from d to b can cross the diagonal, so the gap of exactly
    one is treated separately. -/
private theorem moves_bd {x y z X Y Z : Nat} (h : y = 0 ∨ z = 0)
    (hx : X = cap 15 8 x) (hy : Y = cap 5 2 y) (hz : Z = cap 26 12 z) :
    MovesBD (x+y) (x+z) (X+Y) (X+Z) := by
  have bx := below_or_above hx
  have by' := below_or_above hy
  have bz := below_or_above hz
  constructor
  · constructor
    · apply shift hx 0 0 <;> omega
    · apply shift hy 0 0 <;> omega
    · apply shift hz 0 0 <;> omega
  · intro hb
    by_cases hleft : 0 < y
    · constructor
      · apply shift hx 0 0 <;> omega
      · apply shift hy 0 1 <;> omega
      · apply shift hz 0 0 <;> omega
    · constructor
      · apply shift hx 0 1 <;> omega
      · apply shift hy 0 0 <;> omega
      · apply shift hz 1 0 <;> omega
  · intro hd
    by_cases hright : 0 < z
    · constructor
      · apply shift hx 0 0 <;> omega
      · apply shift hy 0 0 <;> omega
      · apply shift hz 0 1 <;> omega
    · constructor
      · apply shift hx 0 1 <;> omega
      · apply shift hy 1 0 <;> omega
      · apply shift hz 0 0 <;> omega
  · intro hd
    by_cases hwide : 2 ≤ z
    · constructor
      · apply shift hx 1 0 <;> omega
      · apply shift hy 0 0 <;> omega
      · apply shift hz 0 2 <;> omega
    by_cases hone : z = 1
    · constructor
      · apply shift hx 0 0 <;> omega
      · apply shift hy 1 0 <;> omega
      · apply shift hz 0 1 <;> omega
    · constructor
      · apply shift hx 0 1 <;> omega
      · apply shift hy 2 0 <;> omega
      · apply shift hz 0 0 <;> omega

private theorem BD.result {a b c d A B C D : Nat} (h : BD b d B D)
    (ha : cap 1 2 a = cap 1 2 A) (hc : cap 7 2 c = cap 7 2 C) :
    reduce a b c d = reduce A B C D := by
  simp only [reduce, h.shared, h.left, h.right, ha, hc]

private theorem par {n N k p : Nat} (h : N = cap k p n) (hp : 2 ∣ p) :
    n%2 = N%2 := by
  subst N
  unfold cap
  split
  · rfl
  · rw [Nat.add_mod, Nat.mod_mod_of_dvd _ hp, ← Nat.add_mod, Nat.add_sub_of_le (by omega)]

private theorem same_split (a x y c z : Nat) (h : y = 0 ∨ z = 0)
    {A X Y C Z : Nat} (ha : A = cap 2 2 a) (hx : X = cap 15 8 x)
    (hy : Y = cap 5 2 y) (hc : C = cap 8 2 c) (hz : Z = cap 26 12 z) :
    Same a (x+y) c (x+z) A (X+Y) C (X+Z) := by
  have m := moves_bd h hx hy hz
  have a0 : cap 1 2 a = cap 1 2 A := shift ha 0 0 (by decide) rfl rfl
  have a1 : cap 1 2 (a+1) = cap 1 2 (A+1) := shift ha 1 0 (by decide) rfl rfl
  have c0 : cap 7 2 c = cap 7 2 C := shift hc 0 0 (by decide) rfl rfl
  have c1 : cap 7 2 (c+1) = cap 7 2 (C+1) := shift hc 1 0 (by decide) rfl rfl
  have cm : cap 7 2 (c-1) = cap 7 2 (C-1) := shift hc 0 1 (by decide) rfl rfl
  constructor
  · have := below_or_above ha
    omega
  · have h1 := below_or_above hx
    have h2 := below_or_above hy
    omega
  · have := below_or_above hc
    omega
  · have h1 := below_or_above hx
    have h2 := below_or_above hz
    omega
  · exact par ha (by decide)
  · rw [Nat.add_mod, Nat.add_mod X, par hx (by decide), par hy (by decide)]
  · exact par hc (by decide)
  · rw [Nat.add_mod, Nat.add_mod X, par hx (by decide), par hz (by decide)]
  · exact m.here.result a0 c0
  · exact fun hb => (m.dec_b hb).result a0 c0
  · exact fun _ => m.here.result a0 cm
  · exact fun _ => m.here.result a1 cm
  · exact fun hd => (m.dec_d hd).result a0 c0
  · exact fun hd => (m.dec_d hd).result a1 c0
  · exact fun hd => (m.dec_d_inc_b hd).result a0 c0
  · exact fun hd => (m.dec_d hd).result a0 c1

theorem same_padded (a b c d : Nat) :
    Same a b c d (padded a b c d).1 (padded a b c d).2.1
      (padded a b c d).2.2.1 (padded a b c d).2.2.2 := by
  have h := same_split a (min b d) (b-d) c (d-b) (by omega) rfl rfl rfl rfl rfl
  rw [show min b d + (b-d) = b by omega, show min b d + (d-b) = d by omega] at h
  exact h

end Fork

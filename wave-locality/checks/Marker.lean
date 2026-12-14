import Std

/-!
Finite marker-window certificate. Lean 4.19, Std only.

Use zero-based positions. Each block consists of L−1 blanks followed by
one marker in Fin m. The m markers occur in an arbitrary permutation.
The alphabet uses none for a blank and some p for phase label p.

For every permutation, decode is a bijection between the mL cyclic starts
and the mL pairs (marker label, location within the window). The window
at each start is exactly the one recorded by that pair. The theorem
same_law gives a window-preserving bijection of starts for two orders.
This is a counting statement. No analytic or probabilistic limit is assumed.
-/

namespace Marker

structure Order (m : Nat) where
  label : Fin m → Fin m
  block : Fin m → Fin m
  label_block : ∀ p, label (block p) = p
  block_label : ∀ b, block (label b) = b

variable {m L : Nat}

/- In this special case, the two inputs are a step and an inverse modulo m.
   Existence of such an inverse for nonzero steps modulo a prime is external. -/
def times (hm : 0 < m) (j : Nat) (p : Fin m) : Fin m :=
  ⟨(j * p.val) % m, Nat.mod_lt _ hm⟩

theorem times_inverse (hm : 0 < m) (j k : Nat) (h : j*k % m = 1) (p : Fin m) :
    times hm j (times hm k p) = p := by
  apply Fin.ext
  change j * (k * p.val % m) % m = p.val
  rw [Nat.mul_mod_mod, ← Nat.mul_assoc, ← Nat.mod_mul_mod (j*k), h,
    Nat.one_mul, Nat.mod_eq_of_lt p.isLt]

def modular (hm : 0 < m) (j k : Nat) (h : j*k % m = 1) : Order m where
  label := times hm j
  block := times hm k
  label_block := times_inverse hm j k h
  block_label := times_inverse hm k j (by rw [Nat.mul_comm k]; exact h)

def symbol (hm : 0 < m) (L : Nat) (σ : Order m) (n : Nat) : Option (Fin m) :=
  if n % L = L - 1 then some (σ.label ⟨n / L % m, Nat.mod_lt _ hm⟩) else none

theorem cyclic (hm : 0 < m) (L : Nat) (σ : Order m) (n : Nat) :
    symbol hm L σ (n % (m*L)) = symbol hm L σ n := by
  simp only [symbol, Nat.mod_mul_left_mod, Nat.mod_mul_left_div_self, Nat.mod_mod]

def window (hm : 0 < m) (σ : Order m) (n : Fin (m*L)) (i : Fin L) : Option (Fin m) :=
  symbol hm L σ (n.val + i.val)

def blockOf (hL : 0 < L) (n : Fin (m*L)) : Fin m :=
  ⟨n.val / L, (Nat.div_lt_iff_lt_mul hL).mpr n.isLt⟩

def offset (hL : 0 < L) (n : Fin (m*L)) : Fin L := ⟨n.val % L, Nat.mod_lt _ hL⟩

def decode (hL : 0 < L) (σ : Order m) (n : Fin (m*L)) : Fin m × Fin L :=
  (σ.label (blockOf hL n), (offset hL n).rev)

def encode (σ : Order m) (q : Fin m × Fin L) : Fin (m*L) :=
  ⟨L * (σ.block q.1).val + q.2.rev.val, by
    have h' := Nat.mul_le_mul_left L (σ.block q.1).isLt
    rw [Nat.mul_succ, Nat.mul_comm L m] at h'
    have hr := q.2.rev.isLt
    omega⟩

theorem decode_encode (hL : 0 < L) (σ : Order m) (q : Fin m × Fin L) :
    decode hL σ (encode σ q) = q := by
  have hb : blockOf hL (encode σ q) = σ.block q.1 := by
    apply Fin.ext
    simp only [blockOf, encode, Nat.mul_add_div hL, Nat.div_eq_of_lt q.2.rev.isLt,
      Nat.add_zero]
  have hr : offset hL (encode σ q) = q.2.rev := by
    apply Fin.ext
    simp only [offset, encode, Nat.mul_add_mod, Nat.mod_eq_of_lt q.2.rev.isLt]
  rw [decode, hb, hr, σ.label_block, Fin.rev_rev]

theorem encode_decode (hL : 0 < L) (σ : Order m) (n : Fin (m*L)) :
    encode σ (decode hL σ n) = n := by
  apply Fin.ext
  simp only [encode, decode, σ.block_label, Fin.rev_rev, blockOf, offset, Nat.div_add_mod]

/- For a starting offset r and a window position i, the sum r+i is below
   2L−1. Only the marker at L−1 can lie in this window. -/
theorem single_marker (hL : 0 < L) (r i : Fin L) :
    (r.val + i.val) % L = L - 1 ↔ i = r.rev := by
  have hr := r.isLt
  have hi := i.isLt
  by_cases h : r.val + i.val < L
  · rw [Nat.mod_eq_of_lt h, ← Fin.val_inj, Fin.val_rev]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : r.val + i.val ≥ L),
        Nat.mod_eq_of_lt (by omega : r.val + i.val - L < L),
        ← Fin.val_inj, Fin.val_rev]
    omega

def isolated (q : Fin m × Fin L) (i : Fin L) : Option (Fin m) :=
  if i = q.2 then some q.1 else none

theorem window_decode (hm : 0 < m) (hL : 0 < L) (σ : Order m) (n : Fin (m*L)) :
    window hm σ n = isolated (decode hL σ n) := by
  funext i
  have hn : n.val + i.val =
      L * (blockOf hL n).val + ((offset hL n).val + i.val) := by
    simp only [blockOf, offset, ← Nat.add_assoc, Nat.div_add_mod]
  simp only [window, symbol, hn, Nat.mul_add_mod, single_marker hL, isolated, decode]
  by_cases h : i = (offset hL n).rev
  · have hl : (offset hL n).val + i.val < L := by
      rw [h, Fin.val_rev]
      have := (offset hL n).isLt
      omega
    simp only [h, if_true]
    rw [h] at hl
    simp only [Nat.mul_add_div hL, Nat.div_eq_of_lt hl, Nat.add_zero,
      Nat.mod_eq_of_lt (blockOf hL n).isLt]
  · simp only [h, if_false]

theorem same_law (hm : 0 < m) (hL : 0 < L) (σ τ : Order m) :
    ∃ f g : Fin (m*L) → Fin (m*L),
      (∀ n, g (f n) = n) ∧ (∀ n, f (g n) = n) ∧
      (∀ n, window hm σ n = window hm τ (f n)) := by
  refine ⟨fun n => encode τ (decode hL σ n),
          fun n => encode σ (decode hL τ n), ?_, ?_, ?_⟩
  · intro n
    simp only [decode_encode, encode_decode]
  · intro n
    simp only [decode_encode, encode_decode]
  · intro n
    rw [window_decode hm hL, window_decode hm hL, decode_encode]

#print axioms times_inverse
#print axioms modular
#print axioms cyclic
#print axioms decode_encode
#print axioms encode_decode
#print axioms single_marker
#print axioms window_decode
#print axioms same_law

end Marker

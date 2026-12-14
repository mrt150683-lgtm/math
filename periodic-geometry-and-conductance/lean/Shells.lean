import Std

/- Two subsets of the integer line. The functions below are occupancy counts.
   The two layers have disjoint parity, so no site is counted twice. -/
namespace CrystalPDD

def evenLayer (x : Int) : Nat :=
  if x % 12 = 0 ∨ x % 12 = 2 ∨ x % 12 = 6 then 1 else 0

def oddLayer (x : Int) : Nat :=
  if x % 14 = 1 ∨ x % 14 = 3 ∨ x % 14 = 7 then 1 else 0

def S (x : Int) : Nat := evenLayer x + oddLayer x
def T (x : Int) : Nat := evenLayer x + oddLayer (-x)

theorem binary (x : Int) : S x ≤ 1 ∧ T x ≤ 1 := by
  unfold S T evenLayer oddLayer
  split <;> split <;> split <;> omega

theorem periodic (x : Int) : S (x + 84) = S x ∧ T (x + 84) = T x := by
  unfold S T evenLayer oddLayer
  rw [show (x + 84) % 12 = x % 12 by omega,
      show (x + 84) % 14 = x % 14 by omega,
      show (-(x + 84)) % 14 = (-x) % 14 by omega]
  exact ⟨rfl, rfl⟩

theorem involution_mod_84 (x : Int) : 13 * (13 * x) % 84 = x % 84 := by
  omega

theorem occupancy (x : Int) : T (13 * x) = S x := by
  unfold S T evenLayer oddLayer
  rw [show (13 * x) % 12 = x % 12 by omega,
      show (-(13 * x)) % 14 = x % 14 by omega]

/-- For positive d, this counts all occupied sites at distance d from x. -/
def shell (f : Int → Nat) (x d : Int) : Nat := f (x - d) + f (x + d)

theorem all_shells (x d : Int) : shell T (13 * x) d = shell S x d := by
  unfold shell S T evenLayer oddLayer
  rw [show (13 * x - d) % 12 = (x - d) % 12 by omega,
      show (13 * x + d) % 12 = (x + d) % 12 by omega,
      show (-(13 * x - d)) % 14 = (x + d) % 14 by omega,
      show (-(13 * x + d)) % 14 = (x - d) % 14 by omega]
  omega

private theorem reduce_shift (t x : Int) : T (t + x) = T (t % 84 + x) := by
  unfold T evenLayer oddLayer
  rw [show (t + x) % 12 = (t % 84 + x) % 12 by omega,
      show (-(t + x)) % 14 = (-(t % 84 + x)) % 14 by omega]

-- Three occupied sites suffice to rule out each orientation.
private theorem triples : ∀ i : Fin 84,
    (¬ (T (i.val + (1 : Int)) = 1 ∧ T (i.val + (3 : Int)) = 1 ∧
        T (i.val + (21 : Int)) = 1)) ∧
    (¬ (T (i.val + (-0 : Int)) = 1 ∧ T (i.val + (-2 : Int)) = 1 ∧
        T (i.val + (-18 : Int)) = 1)) := by
  decide +kernel

theorem no_column_isometry (t : Int) :
    (¬ ∀ x : Int, S x = T (t + x)) ∧ (¬ ∀ x : Int, S x = T (t - x)) := by
  let i : Fin 84 := ⟨(t % 84).toNat, by omega⟩
  have hi : (i.val : Int) = t % 84 := by dsimp [i]; omega
  have ht := triples i
  rw [hi] at ht
  constructor
  · intro h
    have h' (x : Int) : T (t % 84 + x) = S x := (reduce_shift t x).symm.trans (h x).symm
    apply ht.1
    rw [h', h', h']
    decide
  · intro h
    have h' (x : Int) : T (t % 84 + -x) = S x := by
      rw [← reduce_shift, ← Int.sub_eq_add_neg, ← h]
    apply ht.2
    rw [h', h', h']
    decide

#print axioms binary
#print axioms periodic
#print axioms involution_mod_84
#print axioms occupancy
#print axioms all_shells
#print axioms no_column_isometry

end CrystalPDD

import Shells

/- The shell count at zero is never used. The j-th neighbour, counting ties,
   has the smallest radius enclosing at least j other sites. -/
namespace CrystalPDD

def cumulative (f : Int → Nat) (x : Int) : Nat → Nat
  | 0 => 0
  | n + 1 => cumulative f x n + shell f x (↑n + 1)

theorem cumulative_mono (f : Int → Nat) (x : Int) {m n : Nat} (h : m ≤ n) :
    cumulative f x m ≤ cumulative f x n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [cumulative]
    exact Nat.le_trans ih (Nat.le_add_right _ _)

/-- One occupied site at each of x+84, x+168, ... already suffices. -/
theorem enough (f : Int → Nat) (x : Int) (hx : f x = 1)
    (hp : ∀ y, f (y + 84) = f y) (j : Nat) :
    j ≤ cumulative f x (84 * j) := by
  have copies (i : Nat) : f (x + ↑(84 * i : Nat)) = 1 := by
    induction i with
    | zero => simpa using hx
    | succ i ih =>
      rw [show x + ↑(84 * (i + 1) : Nat) = x + ↑(84 * i : Nat) + 84 by omega]
      exact (hp _).trans ih
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have h := copies (j + 1)
    have g := cumulative_mono f x (show 84 * j ≤ 84 * j + 83 by omega)
    rw [show 84 * (j + 1) = 84 * j + 83 + 1 by omega, cumulative, shell]
    rw [show (↑(84 * j + 83 : Nat) + 1 : Int) = ↑(84 * (j + 1) : Nat) by omega, h]
    omega

/-- Search downward inside a radius known to be sufficient. -/
def searchRadius (f : Int → Nat) (x : Int) (j : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => if j ≤ cumulative f x n then searchRadius f x j n else n + 1

private theorem search_spec (f : Int → Nat) (x : Int) (j n : Nat)
    (h : j ≤ cumulative f x n) (m : Nat) :
    searchRadius f x j n ≤ m ↔ j ≤ cumulative f x m := by
  induction n with
  | zero =>
    rw [cumulative] at h
    rw [searchRadius]
    omega
  | succ n ih =>
    rw [searchRadius]
    split
    · exact ih (by assumption)
    · constructor
      · intro hnm
        exact Nat.le_trans h (cumulative_mono f x hnm)
      · intro hj
        by_cases hmn : m ≤ n
        · have := Nat.le_trans hj (cumulative_mono f x hmn)
          contradiction
        · omega

def neighbour (f : Int → Nat) (x : Int) (j : Nat) : Nat :=
  searchRadius f x j (84 * j)

theorem neighbour_spec (f : Int → Nat) (x : Int) (hx : f x = 1)
    (hp : ∀ y, f (y + 84) = f y) (j m : Nat) :
    neighbour f x j ≤ m ↔ j ≤ cumulative f x m :=
  search_spec f x j _ (enough f x hx hp j) m

def row (f : Int → Nat) (x : Int) (k : Nat) : List Nat :=
  (List.range k).map (fun i => neighbour f x (i + 1))

theorem row_length (f : Int → Nat) (x : Int) (k : Nat) :
    (row f x k).length = k := by simp [row]

theorem row_sorted (f : Int → Nat) (x : Int) (hx : f x = 1)
    (hp : ∀ y, f (y + 84) = f y) (k : Nat) :
    (row f x k).Pairwise (· ≤ ·) := by
  rw [row, List.pairwise_map]
  apply List.pairwise_lt_range.imp
  intro i j hij
  apply (neighbour_spec f x hx hp (i + 1) _).mpr
  exact Nat.le_trans (show i + 1 ≤ j + 1 by omega)
    ((neighbour_spec f x hx hp (j + 1) _).mp (Nat.le_refl _))

theorem row_spec (f : Int → Nat) (x : Int) (hx : f x = 1)
    (hp : ∀ y, f (y + 84) = f y) (k i m : Nat) (hi : i < (row f x k).length) :
    (row f x k)[i] ≤ m ↔ i + 1 ≤ cumulative f x m := by
  simp only [row, List.getElem_map, List.getElem_range]
  exact neighbour_spec f x hx hp _ _

/-- Representatives of motif sites 0,...,83. -/
def mate (n : Nat) : Nat := ((13 * (n : Int)) % 84).toNat

theorem mate_perm : ((List.range 84).map mate).Perm (List.range 84) := by
  decide +kernel

private theorem T_reduce (x t : Int) : T (x % 84 + t) = T (x + t) := by
  unfold T evenLayer oddLayer
  rw [show (x % 84 + t) % 12 = (x + t) % 12 by omega,
      show (-(x % 84 + t)) % 14 = (-(x + t)) % 14 by omega]

theorem mate_occupied (x : Nat) : T (mate x) = S x := by
  rw [mate, Int.toNat_of_nonneg (by omega), ← occupancy]
  simpa using T_reduce (13 * x) 0

theorem mate_cumulative (x n : Nat) :
    cumulative T (mate x) n = cumulative S x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cumulative, cumulative, ih, ← all_shells]
    rw [mate, Int.toNat_of_nonneg (by omega), shell, shell,
        Int.sub_eq_add_neg, Int.sub_eq_add_neg, T_reduce, T_reduce]

theorem mate_row (x k : Nat) : row T (mate x) k = row S x k := by
  have hs (j n : Nat) :
      searchRadius T (mate x) j n = searchRadius S x j n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [searchRadius, searchRadius, ih, mate_cumulative]
  exact List.map_congr_left (fun i _ => hs (i + 1) (84 * (i + 1)))

def occupiedRow (f : Int → Nat) (k x : Nat) : Option (List Nat) :=
  if f x = 1 then some (row f x k) else none

/-- One row per occupied site in a full period. Multiplicities are retained. -/
def profiles (f : Int → Nat) (k : Nat) : List (List Nat) :=
  (List.range 84).filterMap (occupiedRow f k)

theorem profiles_perm (k : Nat) : (profiles S k).Perm (profiles T k) := by
  have h := mate_perm.filterMap (occupiedRow T k)
  have eq : occupiedRow T k ∘ mate = occupiedRow S k := by
    funext x
    simp only [Function.comp_apply, occupiedRow, mate_occupied, mate_row]
  rw [List.filterMap_map, eq] at h
  exact h

private theorem row_count {a b : List (List Nat)} (h : a.Perm b) (r : List Nat) :
    a.count r = b.count r := by
  induction h with
  | nil => rfl
  | cons a h ih => simp only [List.count_cons, ih]
  | swap a b s => simp only [List.count_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem profiles_count (k : Nat) (r : List Nat) :
    (profiles S k).count r = (profiles T k).count r :=
  row_count (profiles_perm k) r

#print axioms neighbour_spec
#print axioms row_sorted
#print axioms row_spec
#print axioms mate_perm
#print axioms mate_occupied
#print axioms mate_row
#print axioms profiles_perm
#print axioms profiles_count

end CrystalPDD


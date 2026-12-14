import Moments
import Order7Checks

/-!
Part A of the order-7 proof: equal 7-decks of words of length 48 give the
moment equations that the E and D searches use.

* `S n f` is the integer sum of f j over j < n.
* `moment_zero`: Σ_j (x_j - y_j) C(j,s) = 0 for s < 7 (from `necessary`).
* `E_target`, `D_target`: the centred even and odd sums over the 24 levels
  vanish. The polynomial identities behind them are checked pointwise for
  j < 48 by the kernel against a binomial table that is itself checked
  against the Pascal recurrence.
-/

namespace SevenDeck.Order7P
open SevenDeck SevenDeck.Moments SevenDeck.Box SevenDeck.Order7

def bz (b : Bool) : Int := if b then 1 else 0

/-- x_j - y_j for words read with default false. -/
def vv (x y : Word) (j : Nat) : Int := bz (x.getD j false) - bz (y.getD j false)

/-! ## Finite sums -/

/-- Σ_{j<n} f j. -/
def S : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => S n f + f n

theorem S_congr : ∀ (n : Nat) {f g : Nat → Int}, (∀ j, j < n → f j = g j) → S n f = S n g
  | 0, _, _, _ => rfl
  | n+1, f, g, h => by
    show S n f + f n = S n g + g n
    rw [S_congr n (fun j hj => h j (by omega)), h n (by omega)]

theorem S_add (n : Nat) (f g : Nat → Int) : S n (fun j => f j + g j) = S n f + S n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show S n (fun j => f j + g j) + (f n + g n) = (S n f + f n) + (S n g + g n)
    rw [ih]; omega

theorem S_sub (n : Nat) (f g : Nat → Int) : S n (fun j => f j - g j) = S n f - S n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show S n (fun j => f j - g j) + (f n - g n) = (S n f + f n) - (S n g + g n)
    rw [ih]; omega

theorem S_mul (n : Nat) (c : Int) (f : Nat → Int) : S n (fun j => c * f j) = c * S n f := by
  induction n with
  | zero => show (0 : Int) = c * 0; rw [Int.mul_zero]
  | succ n ih =>
    show S n (fun j => c * f j) + c * f n = c * (S n f + f n)
    rw [ih, Int.mul_add]

theorem S_zero (n : Nat) : S n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => show S n (fun _ => 0) + 0 = 0; rw [ih]; rfl

theorem S_succ' (n : Nat) (f : Nat → Int) : S (n+1) f = f 0 + S n (fun j => f (j+1)) := by
  induction n with
  | zero => show (0 : Int) + f 0 = f 0 + 0; omega
  | succ n ih =>
    show S (n+1) f + f (n+1) = f 0 + (S n (fun j => f (j+1)) + f (n+1))
    rw [ih]; omega

theorem S_split (a b : Nat) (f : Nat → Int) : S (a + b) f = S a f + S b (fun j => f (a + j)) := by
  induction b with
  | zero => show S a f = S a f + 0; omega
  | succ b ih =>
    show S (a + b) f + f (a + b) = S a f + (S b (fun j => f (a + j)) + f (a + b))
    rw [ih]; omega

theorem S_reflect (n : Nat) (f : Nat → Int) : S n f = S n (fun j => f (n - 1 - j)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [S_succ' n (fun j => f (n + 1 - 1 - j))]
    show S n f + f n = _
    rw [ih, S_congr n (g := fun j => f (n + 1 - 1 - (j + 1))) (fun j _ => by
      show f (n - 1 - j) = f (n + 1 - 1 - (j + 1)); congr 1; omega)]
    have h0 : n + 1 - 1 - 0 = n := by omega
    rw [h0]; omega

/-- Pairing j with m+m-1-j. -/
theorem S_pair (m : Nat) (f : Nat → Int) :
    S (m + m) f = S m (fun i => f i + f (m + m - 1 - i)) := by
  rw [S_split, S_reflect m (fun j => f (m + j)), S_add]
  congr 1
  apply S_congr
  intro j hj
  show f (m + (m - 1 - j)) = f (m + m - 1 - j)
  congr 1; omega

/-! ## Weighted sums as finite sums -/

theorem weighted_S (w : Word) (i r : Nat) :
    ((weighted w i r : Nat) : Int) =
      S w.length (fun j => bz (w.getD j false) * ((binom (i + j) r : Nat) : Int)) := by
  induction w generalizing i with
  | nil => rfl
  | cons b w ih =>
    rw [List.length_cons, S_succ']
    have e1 : weighted (b :: w) i r = weighted w (i+1) r + (if b then binom i r else 0) := rfl
    rw [e1, Int.natCast_add, ih (i+1)]
    have e2 : S w.length (fun j => bz (w.getD j false) * ((binom (i + 1 + j) r : Nat) : Int)) =
        S w.length (fun j => bz ((b :: w).getD (j+1) false) * ((binom (i + (j + 1)) r : Nat) : Int)) := by
      apply S_congr
      intro j _
      rw [List.getD_cons_succ]
      have : i + 1 + j = i + (j + 1) := by omega
      rw [this]
    rw [e2, List.getD_cons_zero, Nat.add_zero]
    cases b <;> simp [bz] <;> omega

/-! ## Binomial table -/

def binTab : List (List Nat) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47],
  [0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081],
  [0, 0, 0, 1, 4, 10, 20, 35, 56, 84, 120, 165, 220, 286, 364, 455, 560, 680, 816, 969, 1140, 1330, 1540, 1771, 2024, 2300, 2600, 2925, 3276, 3654, 4060, 4495, 4960, 5456, 5984, 6545, 7140, 7770, 8436, 9139, 9880, 10660, 11480, 12341, 13244, 14190, 15180, 16215],
  [0, 0, 0, 0, 1, 5, 15, 35, 70, 126, 210, 330, 495, 715, 1001, 1365, 1820, 2380, 3060, 3876, 4845, 5985, 7315, 8855, 10626, 12650, 14950, 17550, 20475, 23751, 27405, 31465, 35960, 40920, 46376, 52360, 58905, 66045, 73815, 82251, 91390, 101270, 111930, 123410, 135751, 148995, 163185, 178365],
  [0, 0, 0, 0, 0, 1, 6, 21, 56, 126, 252, 462, 792, 1287, 2002, 3003, 4368, 6188, 8568, 11628, 15504, 20349, 26334, 33649, 42504, 53130, 65780, 80730, 98280, 118755, 142506, 169911, 201376, 237336, 278256, 324632, 376992, 435897, 501942, 575757, 658008, 749398, 850668, 962598, 1086008, 1221759, 1370754, 1533939],
  [0, 0, 0, 0, 0, 0, 1, 7, 28, 84, 210, 462, 924, 1716, 3003, 5005, 8008, 12376, 18564, 27132, 38760, 54264, 74613, 100947, 134596, 177100, 230230, 296010, 376740, 475020, 593775, 736281, 906192, 1107568, 1344904, 1623160, 1947792, 2324784, 2760681, 3262623, 3838380, 4496388, 5245786, 6096454, 7059052, 8145060, 9366819, 10737573]]

/-- Entry C(j,s) of a table of rows s. -/
def tget (T : List (List Nat)) (s j : Nat) : Nat := (T.getD s []).getD j 0

/-- Pascal shape of a table: R rows, C columns. -/
def pascalB (T : List (List Nat)) (R C : Nat) : Bool :=
  (List.range C).all (fun j => tget T 0 j == 1) &&
  (List.range (R - 1)).all (fun s => tget T (s+1) 0 == 0) &&
  (List.range (R - 1)).all (fun s => (List.range (C - 1)).all fun j =>
    tget T (s+1) (j+1) == tget T (s+1) j + tget T s j)

theorem pascal_table (T : List (List Nat)) (R C : Nat) (h : pascalB T R C = true) :
    ∀ j, j < C → ∀ s, s < R → tget T s j = binom j s := by
  simp only [pascalB, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  intro j
  induction j with
  | zero =>
    intro _ s hs
    cases s with
    | zero => rw [h0 0 (by omega)]; rfl
    | succ s => rw [h1 s (by omega)]; rfl
  | succ j ih =>
    intro hj s hs
    cases s with
    | zero => rw [h0 (j+1) hj]; rfl
    | succ s =>
      rw [h2 s (by omega) j (by omega), ih (by omega) (s+1) hs, ih (by omega) s (by omega)]
      rfl

theorem binTab_pascal : pascalB binTab 7 48 = true := by decide +kernel

def bt (s j : Nat) : Nat := tget binTab s j

theorem bt_eq {s j : Nat} (hs : s < 7) (hj : j < 48) : bt s j = binom j s :=
  pascal_table binTab 7 48 binTab_pascal j hj s hs

/-! ## Moment equations -/

theorem moment_zero {x y : Word} (lx : x.length = 48) (ly : y.length = 48)
    (h : EqualDeck 7 x y) (s : Nat) (hs : s < 7) :
    S 48 (fun j => vv x y j * (bt s j : Int)) = 0 := by
  have e := necessary (lx.trans ly.symm) (by omega) h s hs
  have ex := weighted_S x 0 s
  have ey := weighted_S y 0 s
  rw [lx] at ex; rw [ly] at ey
  have : S 48 (fun j => vv x y j * (bt s j : Int)) =
      S 48 (fun j => bz (x.getD j false) * ((binom (0 + j) s : Nat) : Int)) -
      S 48 (fun j => bz (y.getD j false) * ((binom (0 + j) s : Nat) : Int)) := by
    rw [← S_sub]
    apply S_congr
    intro j hj
    rw [bt_eq hs hj, Nat.zero_add, vv, Int.sub_mul]
  rw [this, ← ex, ← ey, e, Int.sub_self]

/-- Σ_s cs[s-s0] C(j,s) using the table. -/
def lin : List Int → Nat → Nat → Int
  | [], _, _ => 0
  | c :: cs, s, j => c * (bt s j : Int) + lin cs (s+1) j

theorem lin_zero (vf : Nat → Int) (hM : ∀ s, s < 7 → S 48 (fun j => vf j * (bt s j : Int)) = 0) :
    ∀ (cs : List Int) (s : Nat), s + cs.length ≤ 7 → S 48 (fun j => vf j * lin cs s j) = 0 := by
  intro cs
  induction cs with
  | nil => intro s _; show S 48 (fun j => vf j * 0) = 0; simp only [Int.mul_zero]; exact S_zero 48
  | cons c cs ih =>
    intro s hs
    simp only [List.length_cons] at hs
    have : S 48 (fun j => vf j * lin (c :: cs) s j) =
        S 48 (fun j => c * (vf j * (bt s j : Int)) + vf j * lin cs (s+1) j) := by
      apply S_congr; intro j _
      show vf j * (c * (bt s j : Int) + lin cs (s+1) j) = _
      rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm (vf j) c, Int.mul_assoc]
    rw [this, S_add, S_mul, hM s (by omega), ih (s+1) (by omega), Int.mul_zero, Int.add_zero]

/-! ## Centred columns -/

def tj (j : Nat) : Int := ((j : Int) - 23) * ((j : Int) - 24)
def eCol (j : Nat) : List Int := [1, tj j, tj j * tj j, tj j * tj j * tj j]
def dCol (j : Nat) : List Int := [2 * (j : Int) - 47, (2 * (j : Int) - 47) * tj j,
  (2 * (j : Int) - 47) * (tj j * tj j)]

def eCoef : List (List Int) := [[1], [552, -46, 2], [304704, -48668, 6076, -528, 24],
  [168196608, -38642392, 7699304, -1279344, 166512, -15120, 720]]
def dCoef : List (List Int) := [[-47, 2], [-25944, 3174, -270, 12],
  [-14321088, 2799468, -455940, 58104, -5160, 240]]

/-- Kernel facts: polynomial identities for j < 48, the coefficient lists are
short enough, and the search columns agree with the centred columns. -/
def polyB : Bool :=
  (List.range 48).all (fun j =>
    (List.range 4).all (fun r => (eCol j).getD r 0 == lin (eCoef.getD r []) 0 j) &&
    (List.range 3).all (fun r => (dCol j).getD r 0 == lin (dCoef.getD r []) 0 j)) &&
  (List.range 4).all (fun r => decide ((eCoef.getD r []).length ≤ 7)) &&
  (List.range 3).all (fun r => decide ((dCoef.getD r []).length ≤ 7)) &&
  (List.range 24).all (fun i =>
    (List.range 4).all (fun r =>
      (((colE (23 - i)).getD r 0 : Nat) : Int) == (eCol i).getD r 0 &&
      (eCol (47 - i)).getD r 0 == (eCol i).getD r 0) &&
    (List.range 3).all (fun r =>
      (((colD (23 - i)).getD r 0 : Nat) : Int) == (dCol (47 - i)).getD r 0 &&
      (dCol i).getD r 0 == - (dCol (47 - i)).getD r 0))

theorem polyB_ok : polyB = true := by decide +kernel

theorem polyB_facts :
    (∀ j, j < 48 → ∀ r, r < 4 → (eCol j).getD r 0 = lin (eCoef.getD r []) 0 j) ∧
    (∀ j, j < 48 → ∀ r, r < 3 → (dCol j).getD r 0 = lin (dCoef.getD r []) 0 j) ∧
    (∀ r, r < 4 → (eCoef.getD r []).length ≤ 7) ∧
    (∀ r, r < 3 → (dCoef.getD r []).length ≤ 7) ∧
    (∀ i, i < 24 → ∀ r, r < 4 → (((colE (23 - i)).getD r 0 : Nat) : Int) = (eCol i).getD r 0 ∧
        (eCol (47 - i)).getD r 0 = (eCol i).getD r 0) ∧
    (∀ i, i < 24 → ∀ r, r < 3 → (((colD (23 - i)).getD r 0 : Nat) : Int) = (dCol (47 - i)).getD r 0 ∧
        (dCol i).getD r 0 = - (dCol (47 - i)).getD r 0) := by
  have h := polyB_ok
  simp only [polyB, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨fun j hj r hr => (h1 j hj).1 r hr, fun j hj r hr => (h1 j hj).2 r hr, h2, h3,
    fun i hi r hr => (h4 i hi).1 r hr, fun i hi r hr => (h4 i hi).2 r hr⟩

theorem colE_len (i r : Nat) (hr : 4 ≤ r) : (colE i).getD r 0 = 0 := by
  simp only [colE]
  match r, hr with
  | r + 4, _ => rfl

theorem colD_len (i r : Nat) (hr : 3 ≤ r) : (colD i).getD r 0 = 0 := by
  simp only [colD]
  match r, hr with
  | r + 3, _ => rfl

/-- The even target: Σ_i (v_i + v_{47-i}) colE(23-i)_r = 0 for every r. -/
theorem E_target (vf : Nat → Int) (hM : ∀ s, s < 7 → S 48 (fun j => vf j * (bt s j : Int)) = 0)
    (r : Nat) : S 24 (fun i => (vf i + vf (47 - i)) * (((colE (23 - i)).getD r 0 : Nat) : Int)) = 0 := by
  obtain ⟨hE, _, hEl, _, hcE, _⟩ := polyB_facts
  by_cases hr : r < 4
  · have e1 : S 24 (fun i => (vf i + vf (47 - i)) * (((colE (23 - i)).getD r 0 : Nat) : Int)) =
        S 24 (fun i => vf i * (eCol i).getD r 0 + vf (24 + 24 - 1 - i) * (eCol (24 + 24 - 1 - i)).getD r 0) := by
      apply S_congr; intro i hi
      have h47 : 24 + 24 - 1 - i = 47 - i := by omega
      rw [h47, (hcE i hi r hr).1, (hcE i hi r hr).2, Int.add_mul]
    rw [e1, ← S_pair 24 (fun j => vf j * (eCol j).getD r 0)]
    have e2 : S (24 + 24) (fun j => vf j * (eCol j).getD r 0) =
        S 48 (fun j => vf j * lin (eCoef.getD r []) 0 j) := by
      apply S_congr; intro j hj; rw [hE j hj r hr]
    rw [e2]
    exact lin_zero vf hM _ 0 (by have := hEl r hr; omega)
  · have : S 24 (fun i => (vf i + vf (47 - i)) * (((colE (23 - i)).getD r 0 : Nat) : Int)) =
        S 24 (fun _ => 0) := by
      apply S_congr; intro i _; rw [colE_len _ r (by omega)]; simp
    rw [this, S_zero]

/-- The odd target: Σ_i (v_{47-i} - v_i) colD(23-i)_r = 0 for every r. -/
theorem D_target (vf : Nat → Int) (hM : ∀ s, s < 7 → S 48 (fun j => vf j * (bt s j : Int)) = 0)
    (r : Nat) : S 24 (fun i => (vf (47 - i) - vf i) * (((colD (23 - i)).getD r 0 : Nat) : Int)) = 0 := by
  obtain ⟨_, hD, _, hDl, _, hcD⟩ := polyB_facts
  by_cases hr : r < 3
  · have e1 : S 24 (fun i => (vf (47 - i) - vf i) * (((colD (23 - i)).getD r 0 : Nat) : Int)) =
        S 24 (fun i => vf i * (dCol i).getD r 0 + vf (24 + 24 - 1 - i) * (dCol (24 + 24 - 1 - i)).getD r 0) := by
      apply S_congr; intro i hi
      have h47 : 24 + 24 - 1 - i = 47 - i := by omega
      rw [h47, (hcD i hi r hr).1, (hcD i hi r hr).2, Int.sub_mul, Int.mul_neg]
      omega
    rw [e1, ← S_pair 24 (fun j => vf j * (dCol j).getD r 0)]
    have e2 : S (24 + 24) (fun j => vf j * (dCol j).getD r 0) =
        S 48 (fun j => vf j * lin (dCoef.getD r []) 0 j) := by
      apply S_congr; intro j hj; rw [hD j hj r hr]
    rw [e2]
    exact lin_zero vf hM _ 0 (by have := hDl r hr; omega)
  · have : S 24 (fun i => (vf (47 - i) - vf i) * (((colD (23 - i)).getD r 0 : Nat) : Int)) =
        S 24 (fun _ => 0) := by
      apply S_congr; intro i _; rw [colD_len _ r (by omega)]; simp
    rw [this, S_zero]

end SevenDeck.Order7P

import Network

/- A uniform bound on scaled power above squared length m. The vertical
   coordinate in each summand is t = k - n, so k = 0,...,2n visits
   exactly -n,...,n. Vertical bonds have zero voltage drop. -/
namespace CrystalPDD.Power
noncomputable section

/-- Membership is independent of the voltage. A genuine bond can have zero drop. -/
def shellGuard (U : Pattern) (n x d k : ℕ) : Prop :=
  let t : ℤ := (k : ℤ) - n
  0 < d ∧ U x = 1 ∧ U (↑(x+d : ℕ)) = 1 ∧
    t % 14 = (4*(d : ℤ)) % 14 ∧ (d : ℤ)^2 + t^2 = (n : ℤ)

instance (U : Pattern) (n x d k : ℕ) : Decidable (shellGuard U n x d k) := by
  unfold shellGuard
  dsimp only
  infer_instance

def shellPower (U : Pattern) (n : ℕ) (v : Voltage) : ℝ :=
  ∑ x ∈ Finset.range 84, ∑ d ∈ Finset.range (n+1), ∑ k ∈ Finset.range (2*n+1),
    if shellGuard U n x d k then (dropV v (x,d))^2 else 0

/-- On shell n = m+1+k, dividing the original weight q^n by q^m
    gives q^(k+1). Each horizontal origin is taken in one 84-column cell. -/
def tail (U : Pattern) (m : ℕ) (q : ℝ) (v : Voltage) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, q^(k+1) * shellPower U (m+1+k) v

theorem tail_nonneg (U : Pattern) (m : ℕ) (q : ℝ) (v : Voltage) (N : ℕ)
    (hq : 0 < q) : 0 ≤ tail U m q v N := by
  unfold tail
  refine Finset.sum_nonneg fun k _ => mul_nonneg (pow_nonneg hq.le _) ?_
  unfold shellPower
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun d _ =>
    Finset.sum_nonneg fun j _ => ?_
  split
  · exact sq_nonneg _
  · exact le_rfl

private theorem drop_sq_le (v : Voltage) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1)
    (n x d : ℕ) (hx : x < 84) (hd : d < n+1) :
    (dropV v (x,d))^2 ≤ ((n : ℝ)+1)^2 := by
  have hw : wind (x,d) ≤ n := by
    simp only [wind]
    omega
  have hw' : (wind (x,d) : ℝ) ≤ n := Nat.cast_le.mpr hw
  have hw0 : (0 : ℝ) ≤ wind (x,d) := by positivity
  have hx' := hv x
  have hy' := hv (dst (x,d))
  have hu : 0 ≤ (n : ℝ)+1 - dropV v (x,d) := by
    simp only [dropV]
    linarith
  have hl : 0 ≤ (n : ℝ)+1 + dropV v (x,d) := by
    simp only [dropV]
    linarith
  nlinarith only [mul_nonneg hu hl]

private theorem range_bound (n : ℕ) (f : ℕ → ℝ) (b : ℝ)
    (h : ∀ i, i < n → f i ≤ b) :
    (∑ i ∈ Finset.range n, f i) ≤ (n : ℝ)*b := by
  simpa only [Finset.card_range, nsmul_eq_mul] using
    Finset.sum_le_card_nsmul (Finset.range n) f b
      (fun i hi => h i (Finset.mem_range.mp hi))

private theorem shell_le (U : Pattern) (n : ℕ) (v : Voltage)
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1) :
    shellPower U n v ≤ 168 * ((n : ℝ)+1)^4 := by
  calc
    shellPower U n v ≤ ((84 : ℕ) : ℝ) *
        (↑(n+1 : ℕ) * (↑(2*n+1 : ℕ) * ((n : ℝ)+1)^2)) := by
      unfold shellPower
      refine range_bound 84 _ _ fun x hx => range_bound (n+1) _ _ fun d hd =>
        range_bound (2*n+1) _ _ fun k _ => ?_
      split
      · exact drop_sq_le v hv n x d hx hd
      · exact sq_nonneg _
    _ ≤ 168 * ((n : ℝ)+1)^4 := by
      simp only [Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, Nat.cast_mul]
      have h : 0 ≤ 84 * ((n : ℝ)+1)^3 := by positivity
      linarith only [h]

private def major (m : ℕ) (q : ℝ) (k : ℕ) : ℝ :=
  q^(k+1) * (168 * ((m : ℝ)+2+k)^4)

/-- Consecutive majorants differ by a factor of at most 16q. -/
private theorem major_step (m k : ℕ) (q : ℝ) (hq : 0 < q ∧ q ≤ 1/32) :
    2 * major m q (k+1) ≤ major m q k := by
  let a : ℝ := (m : ℝ)+2+k
  have ha : 1 ≤ a := by
    dsimp [a]
    linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) k]
  have h4 : (a+1)^4 ≤ (2*a)^4 := pow_le_pow_left₀ (by linarith) (by linarith) _
  have hq0 := hq.1
  calc
    2 * major m q (k+1) = 336 * q^(k+1) * q * (a+1)^4 := by
      simp only [major, a, Nat.cast_add, Nat.cast_one, pow_succ]
      ring
    _ ≤ 336 * q^(k+1) * q * (2*a)^4 :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = 32*q * major m q k := by unfold major; dsimp [a]; ring
    _ ≤ 1 * major m q k :=
      mul_le_mul_of_nonneg_right (by linarith [hq.2]) (by unfold major; positivity)
    _ = major m q k := one_mul _

private theorem major_sum (m N : ℕ) (q : ℝ) (hq : 0 < q ∧ q ≤ 1/32) :
    (∑ k ∈ Finset.range N, major m q k) ≤ 2 * major m q 0 := by
  have h : (∑ k ∈ Finset.range N, major m q k) + 2 * major m q N ≤
      2 * major m q 0 := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith only [ih, major_step m n q hq]
  have hq0 := hq.1
  have h0 : 0 ≤ major m q N := by unfold major; positivity
  linarith only [h, h0]

theorem tail_general (U : Pattern) (m : ℕ) (q : ℝ) (v : Voltage) (N : ℕ)
    (hq : 0 < q ∧ q ≤ 1/32)
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1) :
    tail U m q v N ≤ 336 * ((m : ℝ)+2)^4 * q := by
  calc
    tail U m q v N ≤ ∑ k ∈ Finset.range N, major m q k := by
      unfold tail major
      refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq.1.le _)
      apply (shell_le U (m+1+k) v hv).trans
      simp only [Nat.cast_add, Nat.cast_one]
      apply le_of_eq
      ring
    _ ≤ 2 * major m q 0 := major_sum m N q hq
    _ = 336 * ((m : ℝ)+2)^4 * q := by simp only [major, Nat.cast_zero, pow_one]; ring

theorem tail_le (U : Pattern) (m : ℕ) (q : ℝ) (v : Voltage) (N : ℕ)
    (hm : 49 ≤ m ∧ m ≤ 52) (hq : 0 < q ∧ q ≤ 1/32)
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1) :
    tail U m q v N ≤ 3000000000 * q := by
  have hm' : (m : ℝ) ≤ 52 := by exact_mod_cast hm.2
  have h4 : ((m : ℝ)+2)^4 ≤ 54^4 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hm']) _
  calc
    tail U m q v N ≤ 336 * ((m : ℝ)+2)^4 * q := tail_general U m q v N hq hv
    _ ≤ 3000000000 * q := mul_le_mul_of_nonneg_right (by linarith only [h4]) hq.1.le

#print axioms tail_nonneg
#print axioms tail_general
#print axioms tail_le
end
end CrystalPDD.Power

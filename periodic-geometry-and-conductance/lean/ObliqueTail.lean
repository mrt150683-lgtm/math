import ObliqueCert
import Network

/- Every edge points to the right or straight up. Vertical edges can have
   nonzero voltage drop here because there are several sites per column.
   The common periods are (24,12) and (0,36). -/
namespace CrystalPDD.ObliqueCert
noncomputable section

def tailDrop (v : ℕ → ℝ) (e : Edge) : ℝ := v e.dst + (e.wind : ℝ) - v e.src

/-- A representative specified by occupied endpoints and displacement. -/
def ShellRep (rev : Bool) (n p d : ℕ) (t : ℤ) : Prop :=
  p < 864 ∧ site rev p = true ∧ site rev (edge rev p (d,t)).dst = true ∧
    (0 < d ∨ 0 < t) ∧ (d:ℤ)^2 + t^2 = (n:ℤ)

def shellGuard (rev : Bool) (n p d k : ℕ) : Prop :=
  let t : ℤ := (k:ℤ)-n
  (0 < d ∨ 0 < t) ∧ site rev p = true ∧ site rev (edge rev p (d,t)).dst = true ∧
    (d:ℤ)^2 + t^2 = (n:ℤ)

instance (rev : Bool) (n p d k : ℕ) : Decidable (shellGuard rev n p d k) := by
  unfold shellGuard
  dsimp only
  infer_instance

def Selected (rev : Bool) (n p d k : ℕ) : Prop :=
  p ∈ Finset.range 864 ∧ d ∈ Finset.range (n+1) ∧ k ∈ Finset.range (2*n+1) ∧
    shellGuard rev n p d k

private theorem bounds (d n : ℕ) (t : ℤ)
    (h : (d:ℤ)^2 + t^2 = (n:ℤ)) :
    d ≤ n ∧ -(n:ℤ) ≤ t ∧ t ≤ n := by
  have aux (z : ℤ) : z ≤ z^2 := by
    rcases le_or_gt z 0 with hz|hz
    · exact hz.trans (sq_nonneg z)
    · have hz' : 1 ≤ z := by omega
      nlinarith only [mul_le_mul_of_nonneg_left hz' hz.le]
  have a := aux d
  have b := aux t
  have c := aux (-t)
  rw [neg_sq] at c
  have ht := sq_nonneg t
  have hd := sq_nonneg (d:ℤ)
  omega

theorem selected_iff (rev : Bool) (n p d k : ℕ) :
    Selected rev n p d k ↔ ShellRep rev n p d ((k:ℤ)-n) := by
  simp only [Selected, ShellRep, shellGuard, Finset.mem_range]
  constructor
  · rintro ⟨hp,_,_,hor,hs,he,hn⟩
    exact ⟨hp,hs,he,hor,hn⟩
  · rintro ⟨hp,hs,he,hor,hn⟩
    have := bounds d n _ hn
    exact ⟨hp,by omega,by omega,hor,hs,he,hn⟩

/-- Every oriented displacement in shell n has exactly one selected index,
    independent of the voltage and including zero-power edges. -/
theorem shell_bijection (rev : Bool) (n p d : ℕ) (t : ℤ) :
    ShellRep rev n p d t ↔ ∃! k : ℕ, Selected rev n p d k ∧ (k:ℤ)-n = t := by
  constructor
  · intro h
    have := bounds d n t h.2.2.2.2
    have e : ((t+n).toNat:ℤ)-n = t := by omega
    refine ⟨(t+n).toNat,⟨?_,e⟩,fun k hk => ?_⟩
    · rwa [selected_iff,e]
    · omega
  · rintro ⟨k,⟨hs,rfl⟩,_⟩
    exact (selected_iff _ _ _ _ _).mp hs

def shellPower (rev : Bool) (n : ℕ) (v : ℕ → ℝ) : ℝ :=
  ∑ p ∈ Finset.range 864, ∑ d ∈ Finset.range (n+1), ∑ k ∈ Finset.range (2*n+1),
    if shellGuard rev n p d k then
      (tailDrop v (edge rev p (d,(k:ℤ)-n)))^2 else 0

instance (rev : Bool) (n p d : ℕ) (t : ℤ) : Decidable (ShellRep rev n p d t) := by
  unfold ShellRep
  infer_instance

/-- Rewrite the actual summands by their geometric specification. -/
theorem shellPower_spec (rev : Bool) (n : ℕ) (v : ℕ → ℝ) :
    shellPower rev n v =
    ∑ p ∈ Finset.range 864, ∑ d ∈ Finset.range (n+1), ∑ k ∈ Finset.range (2*n+1),
      if ShellRep rev n p d ((k:ℤ)-n) then
        (tailDrop v (edge rev p (d,(k:ℤ)-n)))^2 else 0 := by
  unfold shellPower
  refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun d hd =>
    Finset.sum_congr rfl fun k hk => ?_
  have h := selected_iff rev n p d k
  simp only [Selected,hp,hd,hk,true_and] at h
  simp only [h]

/-- Scaled power of shells m+1 up to and including m+N. -/
def tail (rev : Bool) (m : ℕ) (q : ℝ) (v : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, q^(k+1) * shellPower rev (m+1+k) v

theorem tail_nonneg (rev : Bool) (m : ℕ) (q : ℝ) (v : ℕ → ℝ) (N : ℕ)
    (hq : 0 < q) : 0 ≤ tail rev m q v N := by
  unfold tail
  refine Finset.sum_nonneg fun k _ => mul_nonneg (pow_nonneg hq.le _) ?_
  unfold shellPower
  refine Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun d _ =>
    Finset.sum_nonneg fun j _ => ?_
  split
  · exact sq_nonneg _
  · exact le_rfl

private theorem drop_sq_le (rev : Bool) (v : ℕ → ℝ) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1)
    (n p d : ℕ) (t : ℤ) (hp : p < 864) (hd : d < n+1) :
    (tailDrop v (edge rev p (d,t)))^2 ≤ ((n:ℝ)+1)^2 := by
  let e := edge rev p (d,t)
  have hw : e.wind ≤ n := by
    change (p/36+d)/24 ≤ n
    omega
  have hw' : (e.wind:ℝ) ≤ n := Nat.cast_le.mpr hw
  have hw0 : (0:ℝ) ≤ e.wind := by positivity
  have hx := hv e.src
  have hy := hv e.dst
  have hu : 0 ≤ (n:ℝ)+1 - tailDrop v e := by
    unfold tailDrop
    linarith only [hx.1,hy.2,hw']
  have hl : 0 ≤ (n:ℝ)+1 + tailDrop v e := by
    unfold tailDrop
    linarith only [hx.2,hy.1,hw0,hw']
  change (tailDrop v e)^2 ≤ _
  nlinarith only [mul_nonneg hu hl]

private theorem range_bound (n : ℕ) (f : ℕ → ℝ) (b : ℝ)
    (h : ∀ i, i < n → f i ≤ b) :
    (∑ i ∈ Finset.range n, f i) ≤ (n : ℝ)*b := by
  simpa only [Finset.card_range, nsmul_eq_mul] using
    Finset.sum_le_card_nsmul (Finset.range n) f b
      (fun i hi => h i (Finset.mem_range.mp hi))

private theorem shell_le (rev : Bool) (n : ℕ) (v : ℕ → ℝ)
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1) :
    shellPower rev n v ≤ 1728 * ((n : ℝ)+1)^4 := by
  calc
    shellPower rev n v ≤ ((864 : ℕ) : ℝ) *
        (↑(n+1 : ℕ) * (↑(2*n+1 : ℕ) * ((n : ℝ)+1)^2)) := by
      unfold shellPower
      refine range_bound 864 _ _ fun p hp => range_bound (n+1) _ _ fun d hd =>
        range_bound (2*n+1) _ _ fun k _ => ?_
      split
      · exact drop_sq_le rev v hv n p d ((k:ℤ)-n) hp hd
      · exact sq_nonneg _
    _ ≤ 1728 * ((n : ℝ)+1)^4 := by
      simp only [Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, Nat.cast_mul]
      have h : 0 ≤ 864 * ((n : ℝ)+1)^3 := by positivity
      linarith only [h]

private def major (m : ℕ) (q : ℝ) (k : ℕ) : ℝ :=
  q^(k+1) * (1728 * ((m : ℝ)+2+k)^4)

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
    2 * major m q (k+1) = 3456 * q^(k+1) * q * (a+1)^4 := by
      simp only [major, a, Nat.cast_add, Nat.cast_one, pow_succ]
      ring
    _ ≤ 3456 * q^(k+1) * q * (2*a)^4 :=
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

theorem tail_general (rev : Bool) (m : ℕ) (q : ℝ) (v : ℕ → ℝ) (N : ℕ)
    (hq : 0 < q ∧ q ≤ 1/32)
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1) :
    tail rev m q v N ≤ 3456 * ((m : ℝ)+2)^4 * q := by
  calc
    tail rev m q v N ≤ ∑ k ∈ Finset.range N, major m q k := by
      unfold tail major
      refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq.1.le _)
      apply (shell_le rev (m+1+k) v hv).trans
      simp only [Nat.cast_add, Nat.cast_one]
      apply le_of_eq
      ring
    _ ≤ 2 * major m q 0 := major_sum m N q hq
    _ = 3456 * ((m : ℝ)+2)^4 * q := by simp only [major, Nat.cast_zero, pow_one]; ring

theorem tail_le (rev : Bool) (m : ℕ) (q : ℝ) (v : ℕ → ℝ) (N : ℕ)
    (hm : m ≤ 9) (hq : 0 < q ∧ q ≤ 1/32)
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1) :
    tail rev m q v N ≤ 60000000 * q := by
  have hm' : (m : ℝ) ≤ 9 := by exact_mod_cast hm
  have h4 : ((m : ℝ)+2)^4 ≤ 11^4 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hm']) _
  calc
    tail rev m q v N ≤ 3456 * ((m : ℝ)+2)^4 * q := tail_general rev m q v N hq hv
    _ ≤ 60000000 * q := mul_le_mul_of_nonneg_right (by linarith only [h4]) hq.1.le

#print axioms selected_iff
#print axioms shell_bijection
#print axioms shellPower_spec
#print axioms tail_nonneg
#print axioms tail_le
end
end CrystalPDD.ObliqueCert

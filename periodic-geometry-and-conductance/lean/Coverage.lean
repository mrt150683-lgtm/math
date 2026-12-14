import Bridge
import Orbit
import Tail

/- Geometry of the summation indices. The starting site is in the
   half-open cell. The terminal site can be arbitrarily far away. -/
namespace CrystalPDD.Power
noncomputable section

def origin (x : ℕ) : Bridge.Point := (x, (4 * (x : ℤ)) % 14)

def endpoint (x d : ℕ) (t : ℤ) : Bridge.Point :=
  ((x : ℤ) + d, (origin x).2 + t)

/-- A representative of an actual rightward bond, of exact squared length n. -/
def Canonical (U : Pattern) (n x d : ℕ) (t : ℤ) : Prop :=
  x < 84 ∧ 0 < d ∧ Bridge.Bond U n (origin x) (endpoint x d t) ∧
    Bridge.sqDist (origin x) (endpoint x d t) = (n : ℤ)

instance (U : Pattern) (n x d : ℕ) (t : ℤ) : Decidable (Canonical U n x d t) := by
  unfold Canonical
  infer_instance

/-- All three finite ranges, followed by the guard used in shellPower. -/
def Selected (U : Pattern) (n x d k : ℕ) : Prop :=
  x ∈ Finset.range 84 ∧ d ∈ Finset.range (n+1) ∧ k ∈ Finset.range (2*n+1) ∧
    shellGuard U n x d k

theorem canonical_iff (U : Pattern) (n x d : ℕ) (t : ℤ) :
    Canonical U n x d t ↔
    x < 84 ∧ 0 < d ∧ U x = 1 ∧ U (↑(x+d : ℕ)) = 1 ∧
      t % 14 = (4*(d : ℤ)) % 14 ∧ (d : ℤ)^2 + t^2 = (n : ℤ) := by
  have dist : Bridge.sqDist (origin x) (endpoint x d t) = (d : ℤ)^2 + t^2 := by
    simp only [Bridge.sqDist, endpoint, origin, add_sub_cancel_left, pow_two]
  unfold Canonical Bridge.Bond
  rw [dist]
  simp only [Bridge.Site, endpoint, origin, Nat.cast_add]
  constructor
  · rintro ⟨hx,hd,⟨⟨hu,_⟩,⟨hv,ht⟩,_⟩,hn⟩
    exact ⟨hx,hd,hu,hv,by omega,hn⟩
  · rintro ⟨hx,hd,hu,hv,ht,hn⟩
    have hp : 0 < (d : ℤ)^2 + t^2 :=
      add_pos_of_pos_of_nonneg (pow_pos (by omega) _) (sq_nonneg t)
    exact ⟨hx,hd,⟨⟨hu,by omega⟩,⟨hv,by omega⟩,hp,hn.le⟩,hn⟩

private theorem shell_bounds (d n : ℕ) (t : ℤ)
    (h : (d : ℤ)^2 + t^2 = (n : ℤ)) :
    d ≤ n ∧ -(n : ℤ) ≤ t ∧ t ≤ (n : ℤ) := by
  have aux (z : ℤ) : z ≤ z^2 := by
    rcases le_or_gt z 0 with hz|hz
    · exact hz.trans (sq_nonneg z)
    · have hz' : 1 ≤ z := by omega
      nlinarith only [mul_le_mul_of_nonneg_left hz' hz.le]
  have a := aux d
  have b := aux t
  have c := aux (-t)
  rw [neg_sq] at c
  have e := sq_nonneg t
  have f := sq_nonneg (d : ℤ)
  omega

theorem selected_iff (U : Pattern) (n x d k : ℕ) :
    Selected U n x d k ↔ Canonical U n x d ((k : ℤ) - n) := by
  rw [canonical_iff]
  simp only [Selected, shellGuard, Finset.mem_range]
  constructor
  · exact fun ⟨hx,_,_,h⟩ => ⟨hx,h⟩
  · rintro ⟨hx,hd,hu,hv,ht,hn⟩
    have bounds := shell_bounds d n _ hn
    exact ⟨hx,by omega,by omega,hd,hu,hv,ht,hn⟩

/-- This equivalence concerns membership, including bonds of zero power. -/
theorem shell_bijection (U : Pattern) (n x d : ℕ) (t : ℤ) :
    Canonical U n x d t ↔
    ∃! k : ℕ, Selected U n x d k ∧ (k : ℤ) - n = t := by
  constructor
  · intro h
    have bounds := shell_bounds d n t ((canonical_iff U n x d t).mp h).2.2.2.2.2
    have he : (((t+n).toNat : ℕ) : ℤ) - n = t := by omega
    refine ⟨(t+n).toNat, ⟨?_,he⟩, ?_⟩
    · rw [selected_iff, he]
      exact h
    · rintro k ⟨_,hk⟩
      omega
  · rintro ⟨k,⟨h,rfl⟩,_⟩
    exact (selected_iff U n x d k).mp h

/-- Potential with horizontal rise one and vertical rise zero. -/
def potential (v : Voltage) (p : Bridge.Point) : ℝ :=
  v (p.1 % 84).toNat + ((p.1 / 84 : ℤ) : ℝ)

theorem potential_shift (v : Voltage) (p : Bridge.Point) (i j : ℤ) :
    potential v (Bridge.shift i j p) = potential v p + i := by
  simp only [potential, Bridge.shift]
  rw [show (p.1 + 84 * i) % 84 = p.1 % 84 by omega,
      show (p.1 + 84 * i) / 84 = p.1 / 84 + i by omega, Int.cast_add, add_assoc]

theorem vertical_zero (v : Voltage) {p q : Bridge.Point} (h : p.1 = q.1) :
    potential v q - potential v p = 0 := by
  simp only [potential,h,sub_self]

theorem canonical_drop (v : Voltage) (x d : ℕ) (t : ℤ) (hx : x < 84) :
    potential v (endpoint x d t) - potential v (origin x) = dropV v (x,d) := by
  have h1 : ((x : ℤ) % 84).toNat = x := by omega
  have h0 : (x : ℤ) / 84 = 0 := by omega
  have h2 : (((x : ℤ) + d) % 84).toNat = (x+d) % 84 := by omega
  have h3 : ((x : ℤ) + d) / 84 = ↑((x+d)/84 : ℕ) := by omega
  simp only [potential, endpoint, origin, dropV, wind, dst, h0, h1, h2, h3,
    Int.cast_zero, Int.cast_natCast, add_zero]

/-- Independent geometric specification of the power on a single shell. -/
def geometricShell (U : Pattern) (n : ℕ) (v : Voltage) : ℝ :=
  ∑ x ∈ Finset.range 84, ∑ d ∈ Finset.range (n+1), ∑ k ∈ Finset.range (2*n+1),
    if Canonical U n x d ((k : ℤ) - n) then
      (potential v (endpoint x d ((k : ℤ) - n)) - potential v (origin x))^2 else 0

theorem shellPower_geometry (U : Pattern) (n : ℕ) (v : Voltage) :
    shellPower U n v = geometricShell U n v := by
  unfold shellPower geometricShell
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun d hd =>
    Finset.sum_congr rfl fun k hk => ?_
  have e := selected_iff U n x d k
  simp only [Selected, hx, hd, hk, true_and] at e
  simp only [e, canonical_drop v x d _ (Finset.mem_range.mp hx)]

theorem tail_geometry (U : Pattern) (m : ℕ) (q : ℝ) (v : Voltage) (N : ℕ) :
    tail U m q v N =
      ∑ j ∈ Finset.range N, q^(j+1) * geometricShell U (m+1+j) v := by
  simp only [tail, shellPower_geometry]

/-- A short list entry fixes both the vertical lift and the shell. -/
def ShortIndex (U : Pattern) (m n x d : ℕ) (t : ℤ) : Prop :=
  (x,d) ∈ short U m ∧ t = Ohm.height d ∧ r2 (x,d) = n

/-- The two coordinates are the tail's shell index j and the lift index k. -/
def TailIndex (U : Pattern) (m n x d : ℕ) (t : ℤ) : Prop :=
  ∃! z : ℕ × ℕ, n = m+1+z.1 ∧ Selected U n x d z.2 ∧ (z.2 : ℤ) - n = t

theorem short_index_iff (U : Pattern) (m n x d : ℕ) (t : ℤ) (hm : m ≤ 52) :
    ShortIndex U m n x d t ↔ Canonical U n x d t ∧ n ≤ m := by
  rw [canonical_iff]
  constructor
  · rintro ⟨h,ht,hn⟩
    obtain ⟨hx,hd,hu,hv,w,hw,hs⟩ := (short_iff U m x d hm).mp h
    obtain ⟨_,he,hr⟩ := short_lift m x d w hm hd hw hs
    have e : t = w := ht.trans he.symm
    rw [e]
    exact ⟨⟨hx,hd,hu,hv,hw,by omega⟩,by omega⟩
  · rintro ⟨⟨hx,hd,hu,hv,ht,hn⟩,hs⟩
    have le : (d : ℤ)^2 + t^2 ≤ (m : ℤ) := by omega
    obtain ⟨_,he,hr⟩ := short_lift m x d t hm hd ht le
    exact ⟨(short_iff U m x d hm).mpr ⟨hx,hd,hu,hv,t,ht,le⟩, he, by omega⟩

theorem tail_index_iff (U : Pattern) (m n x d : ℕ) (t : ℤ) :
    TailIndex U m n x d t ↔ Canonical U n x d t ∧ m < n := by
  constructor
  · rintro ⟨⟨j,k⟩,⟨hn,hk,ht⟩,_⟩
    dsimp only at hn hk ht
    rw [selected_iff, ht] at hk
    exact ⟨hk,by omega⟩
  · rintro ⟨h,hn⟩
    obtain ⟨k,hk,hu⟩ := (shell_bijection U n x d t).mp h
    refine ⟨(n-(m+1),k),⟨?_,hk⟩,?_⟩
    · dsimp only
      omega
    · rintro ⟨i,l⟩ ⟨hi,hl⟩
      dsimp only at hi hl
      exact Prod.ext (by dsimp only; omega) (hu l hl)

/-- Every canonical bond occurs on exactly one side of the split.
    The short lists for the two patterns are duplicate-free by short_nodup.
    Tail uniqueness includes both the lift and the shell number. -/
theorem bond_partition (U : Pattern) (m n x d : ℕ) (t : ℤ) (hm : m ≤ 52) :
    Canonical U n x d t ↔
      (ShortIndex U m n x d t ∨ TailIndex U m n x d t) ∧
      ¬ (ShortIndex U m n x d t ∧ TailIndex U m n x d t) := by
  rw [short_index_iff U m n x d t hm, tail_index_iff]
  constructor
  · intro h
    refine ⟨?_,fun ⟨hs,hl⟩ => (Nat.not_lt_of_ge hs.2) hl.2⟩
    rcases le_or_gt n m with hh|hh
    · exact .inl ⟨h,hh⟩
    · exact .inr ⟨h,hh⟩
  · rintro ⟨h,_⟩
    exact h.elim And.left And.left

/-- One common lattice translation is applied to both endpoints. -/
def TranslatesTo (p q : Bridge.Point) (x d : ℕ) (t : ℤ) : Prop :=
  ∃ i j : ℤ, Bridge.shift i j p = origin x ∧ Bridge.shift i j q = endpoint x d t

theorem translated_drop (v : Voltage) {p q : Bridge.Point} {x d : ℕ} {t : ℤ}
    (hx : x < 84) (h : TranslatesTo p q x d t) :
    potential v q - potential v p = dropV v (x,d) := by
  obtain ⟨i,j,hp,hq⟩ := h
  have e := canonical_drop v x d t hx
  rw [← hp, ← hq, potential_shift, potential_shift] at e
  linarith only [e]

/-- Each rightward bond has exactly one representative. The starting
    column, horizontal displacement and signed vertical lift are all fixed. -/
theorem canonical_representative (U : Pattern) (per : Bridge.Periodic U)
    {p q : Bridge.Point} {b : ℤ} (h : Bridge.Bond U b p q) (right : p.1 < q.1) :
    ∃! z : ℕ × ℕ × ℤ, TranslatesTo p q z.1 z.2.1 z.2.2 ∧
      Canonical U (Bridge.sqDist p q).toNat z.1 z.2.1 z.2.2 := by
  let x := (p.1 % 84).toNat
  let d := (q.1 - p.1).toNat
  let t := q.2 - p.2
  let i := -(p.1 / 84)
  let j := -(p.2 / 14)
  have hx : x < 84 := by dsimp [x]; omega
  have hd : 0 < d := by dsimp [d]; omega
  have hp := h.1.shifted per i j
  have hq := h.2.1.shifted per i j
  have xeq : (Bridge.shift i j p).1 = (x : ℤ) := by
    dsimp [Bridge.shift, i, x]
    omega
  have yeq : (Bridge.shift i j p).2 = (4*(x : ℤ)) % 14 := by
    have hy := hp.2
    rw [xeq] at hy
    have hy' : 0 ≤ (Bridge.shift i j p).2 ∧ (Bridge.shift i j p).2 < 14 := by
      dsimp [Bridge.shift,j]
      omega
    omega
  have hpo : Bridge.shift i j p = origin x := Prod.ext xeq yeq
  have hqe : Bridge.shift i j q = endpoint x d t := by
    dsimp [Bridge.shift] at xeq yeq
    apply Prod.ext <;> dsimp [Bridge.shift,endpoint,origin,d,t] <;> omega
  refine ⟨(x,d,t), ⟨⟨i,j,hpo,hqe⟩,?_⟩,?_⟩
  · change Canonical U (Bridge.sqDist p q).toNat x d t
    unfold Canonical Bridge.Bond
    rw [← hpo, ← hqe, Bridge.shift_sqDist]
    have pos := h.2.2.1
    exact ⟨hx,hd,⟨hp,hq,pos,by omega⟩,by omega⟩
  · rintro ⟨u,w,s⟩ ⟨⟨a,c,hu,hw⟩,hc⟩
    have bound : u < 84 := hc.1
    have h1 := congrArg Prod.fst hu
    have h2 := congrArg Prod.snd hu
    have h3 := congrArg Prod.fst hw
    have h4 := congrArg Prod.snd hw
    dsimp [Bridge.shift,origin,endpoint] at h1 h2 h3 h4
    have ue : u = x := by dsimp [x]; omega
    have we : w = d := by dsimp [d]; omega
    have se : s = t := by dsimp [t]; omega
    exact Prod.ext ue (Prod.ext we se)

/-- The exact short list has no repetitions, and each rightward planar
    bond is indexed once. Vertical bonds contribute zero by vertical_zero. -/
def Coverage (U : Pattern) (m : ℕ) : Prop :=
  (short U m).Nodup ∧
    ∀ (p q : Bridge.Point) (b : ℤ), Bridge.Bond U b p q → p.1 < q.1 →
      ∃! z : ℕ × ℕ × ℤ, TranslatesTo p q z.1 z.2.1 z.2.2 ∧
        (ShortIndex U m (Bridge.sqDist p q).toNat z.1 z.2.1 z.2.2 ∨
         TailIndex U m (Bridge.sqDist p q).toNat z.1 z.2.1 z.2.2)

private theorem coverage_of_period (U : Pattern) (per : Bridge.Periodic U) (m : ℕ)
    (hm : m ≤ 52) (hn : (short U m).Nodup) : Coverage U m := by
  refine ⟨hn,?_⟩
  intro p q b h hr
  obtain ⟨z,⟨hz,hs⟩,hu⟩ := canonical_representative U per h hr
  refine ⟨z, ⟨hz, ((bond_partition U m _ _ _ _ hm).mp hs).1⟩,?_⟩
  rintro w ⟨hw,hi⟩
  apply hu w
  refine ⟨hw,?_⟩
  rw [short_index_iff U m _ _ _ _ hm, tail_index_iff] at hi
  exact hi.elim And.left And.left

theorem coverage_both : Coverage S 49 ∧ Coverage T 52 := by
  constructor
  · refine coverage_of_period S ?_ 49 (by decide) short_nodup.1
    intro x i
    unfold S evenLayer oddLayer
    rw [show (x + 84*i) % 12 = x % 12 by omega,
        show (x + 84*i) % 14 = x % 14 by omega]
  · refine coverage_of_period T ?_ 52 (by decide) short_nodup.2
    intro x i
    unfold T evenLayer oddLayer
    rw [show (x + 84*i) % 12 = x % 12 by omega,
        show (-(x + 84*i)) % 14 = (-x) % 14 by omega]

/-- The table parametrisation loses no planar voltage with the imposed rises. -/
theorem potential_complete (U : Pattern) (V : Bridge.Point → ℝ)
    (equiv : ∀ p, Bridge.Site U p → ∀ i j, V (Bridge.shift i j p) = V p + i) :
    ∃ v : Voltage, ∀ p, Bridge.Site U p → potential v p = V p := by
  refine ⟨fun x => V (origin x), ?_⟩
  intro p hp
  have hy := hp.2
  have rep : Bridge.shift (-(p.1 / 84)) (-(p.2 / 14)) p =
      origin (p.1 % 84).toNat := by
    apply Prod.ext <;> dsimp [Bridge.shift, origin] <;> omega
  dsimp only [potential]
  rw [← rep, equiv p hp, Int.cast_neg]
  ring

theorem short_energy_geometry (U : Pattern) (m : ℕ) (q : ℝ) (v : Voltage) (hm : m ≤ 52) :
    energy (short U m) m q v =
      ((short U m).map fun e =>
        let p := origin e.1
        let r := endpoint e.1 e.2 (Ohm.height e.2)
        (potential v r - potential v p)^2 / q^(m - (Bridge.sqDist p r).toNat)).sum := by
  unfold energy
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨x,d⟩ he
  have rep : ShortIndex U m (r2 (x,d)) x d (Ohm.height d) := ⟨he,rfl,rfl⟩
  have hc := ((short_index_iff U m _ _ _ _ hm).mp rep).1
  have hr := hc.2.2.2
  dsimp only
  rw [canonical_drop v x d _ hc.1, hr, Int.toNat_natCast]

#print axioms potential_complete
#print axioms short_energy_geometry
#print axioms canonical_iff
#print axioms selected_iff
#print axioms shell_bijection
#print axioms potential_shift
#print axioms vertical_zero
#print axioms canonical_drop
#print axioms shellPower_geometry
#print axioms tail_geometry
#print axioms short_index_iff
#print axioms tail_index_iff
#print axioms bond_partition
#print axioms translated_drop
#print axioms canonical_representative
#print axioms coverage_both

end
end CrystalPDD.Power

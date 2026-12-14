import Oblique
import ObliqueCert

/- Connect the integer certificate to the physical coordinates of the
   oblique crystal. There are 24 × 36 possible codes in the cell. -/
namespace CrystalPDD.ObliqueCert
open CrystalPDD.Shapes
open CrystalPDD.Seven (idx)

def loc (p : Nat) : Pt := ((p/36 : Nat), (p%36 : Nat))

def physical (rev : Bool) (p : Pt) : Prop :=
  (p.1+p.2)%3 = 0 ∧
  (if rev then Seven.T else Seven.S) (idx p).1 (idx p).2 = true

instance (rev : Bool) (p : Pt) : Decidable (physical rev p) := by
  unfold physical
  infer_instance

def shifted (p : Pt) (m n : Int) : Pt := (p.1+24*m, p.2+12*m+36*n)

theorem physical_shift (rev : Bool) (p : Pt) (m n : Int) :
    physical rev (shifted p m n) ↔ physical rev p := by
  have hi : idx (shifted p m n) = ((idx p).1-48*m+24*n, (idx p).2+24*m) := by
    apply Prod.ext <;> simp only [idx, shifted] <;> omega
  have hp : ((shifted p m n).1+(shifted p m n).2)%3 = (p.1+p.2)%3 := by
    simp only [shifted]
    omega
  unfold physical
  rw [hi, hp]
  cases rev <;> simp only [Bool.false_eq_true, if_false, if_true, Seven.S, Seven.T]
  all_goals
    rw [show ((idx p).1-48*m+24*n)%2 = (idx p).1%2 by omega]
    unfold Seven.base
    dsimp only
    rw [show (((idx p).1-48*m+24*n)/2)%12 = ((idx p).1/2)%12 by omega]
  · rw [show (((idx p).2+24*m-1)/2)%12 = (((idx p).2-1)/2)%12 by omega]
  · rw [show ((-((idx p).2+24*m)-1)/2)%12 = ((-(idx p).2-1)/2)%12 by omega]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem site_table : ∀ rev : Bool, ∀ p : Fin 864,
    site rev p.val = true ↔ physical rev (loc p.val) := by
  decide +kernel

theorem site_indexed (rev : Bool) (p : Nat) (hp : p < 864) :
    site rev p = true ↔ physical rev (loc p) :=
  site_table rev ⟨p,hp⟩

def admissibleStep (rev : Bool) (d : Nat) (t : Int) : Prop :=
  (0 < d ∨ d = 0 ∧ 0 < t) ∧ ((d : Int)+t)%3 = 0 ∧
  (d : Int)^2 + t^2 ≤ (if rev then 8 else 9)

instance (rev : Bool) (d : Nat) (t : Int) : Decidable (admissibleStep rev d t) := by
  unfold admissibleStep
  infer_instance

private theorem square (x : Int) : x^2 = x*x := by
  rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]

private theorem bound_axis (x : Int) (h : x^2 ≤ 9) : -3 ≤ x ∧ x ≤ 3 := by
  have big (a : Int) (ha : 4 ≤ a) : 16 ≤ a*a :=
    Int.mul_self_le_mul_self (a := 4) (by decide) ha
  have hn := big (-x)
  rw [Int.neg_mul_neg] at hn
  have hp := big x
  rw [square] at h
  omega

private theorem square_nonneg (x : Int) : 0 ≤ x^2 := by
  rw [square]
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · rw [← Int.neg_mul_neg]
    exact Int.mul_nonneg (by omega) (by omega)

private theorem step_table : ∀ rev : Bool, ∀ d : Fin 4, ∀ t : Fin 7,
    (d.val,(t.val : Int)-3) ∈ steps rev ↔ admissibleStep rev d.val ((t.val : Int)-3) := by
  decide +kernel

/-- Through the relevant critical length this list includes exactly the
    rightward displacements, together with the upward vertical ones. -/
theorem steps_iff (rev : Bool) (d : Nat) (t : Int) :
    (d,t) ∈ steps rev ↔ admissibleStep rev d t := by
  have inside : ((d,t) ∈ steps rev ∨ admissibleStep rev d t) → d < 4 ∧ -3 ≤ t ∧ t ≤ 3 := by
    rintro (h | h)
    · cases rev <;> simp [steps] at h <;> omega
    · have hh := h.2.2
      have hd := square_nonneg (d : Int)
      have ht := square_nonneg t
      have h₁ := bound_axis (d : Int) (by split at hh <;> omega)
      have h₂ := bound_axis t (by split at hh <;> omega)
      omega
  by_cases h : (d,t) ∈ steps rev ∨ admissibleStep rev d t
  · obtain ⟨hd,ht⟩ := inside h
    have he := step_table rev ⟨d,hd⟩ ⟨(t+3).toNat, by omega⟩
    dsimp only at he
    rw [show ((t+3).toNat : Int) - 3 = t by omega] at he
    exact he
  · exact ⟨fun hs => False.elim (h (.inl hs)), fun hs => False.elim (h (.inr hs))⟩

theorem steps_nodup (rev : Bool) : (steps rev).Nodup := by cases rev <;> decide

/-- Reduce an arbitrary integer point to its unique representative. -/
def code (q : Pt) : Nat :=
  36*(q.1%24).toNat + ((q.2-12*(q.1/24))%36).toNat

theorem code_lt (q : Pt) : code q < 864 := by unfold code; omega

theorem code_origin (p : Nat) (hp : p < 864) (m n : Int) :
    code (shifted (loc p) m n) = p := by
  have hx : ((p / 36 : Nat) : Int) < 24 := by omega
  have hy : ((p % 36 : Nat) : Int) < 36 := by omega
  simp only [code, shifted, loc]
  have em : (((p / 36 : Nat) : Int)+24*m)/24 = m := by omega
  rw [em]
  have ex : (((p / 36 : Nat) : Int)+24*m)%24 = ((p / 36 : Nat) : Int) := by omega
  have ey : (((p % 36 : Nat) : Int)+12*m+36*n-12*m)%36 = ((p % 36 : Nat) : Int) := by omega
  rw [ex, ey]
  omega

theorem recover (q : Pt) :
    shifted (loc (code q)) (q.1/24) ((q.2-12*(q.1/24))/36) = q := by
  apply Prod.ext <;> simp only [shifted, loc, code] <;> omega

theorem site_world (rev : Bool) (q : Pt) :
    site rev (code q) = true ↔ physical rev q := by
  rw [site_indexed rev _ (code_lt q), ← physical_shift rev (loc (code q))
    (q.1/24) ((q.2-12*(q.1/24))/36), recover]

def endpoint (p d : Nat) (t : Int) : Pt := ((loc p).1+d, (loc p).2+t)

/-- The edge formula reduces exactly the physical endpoint, recording the
    horizontal period crossing and the true squared bond length. -/
theorem edge_geometry (rev : Bool) (p d : Nat) (t : Int) :
    (edge rev p (d,t)).src = p ∧
    (edge rev p (d,t)).dst = code (endpoint p d t) ∧
    ((edge rev p (d,t)).wind : Int) = (endpoint p d t).1/24 ∧
    ((edge rev p (d,t)).n : Int) = (d : Int)^2 + t^2 := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp only [edge, code, endpoint, loc]
    omega
  · simp only [edge, endpoint, loc]
    omega
  · simp only [edge, Int.ofNat_add, Int.natCast_pow, square, Int.natAbs_mul_self']

theorem edge_target (rev : Bool) (p d : Nat) (t : Int) :
    site rev (edge rev p (d,t)).dst = true ↔ physical rev (endpoint p d t) := by
  rw [(edge_geometry rev p d t).2.1, site_world]

/-- Membership in the certificate is equivalent to specifying two occupied
    physical sites, the first in the cell, at a permitted displacement. -/
theorem short_physical (rev : Bool) (e : Edge) :
    e ∈ short rev ↔
      ∃ (p d : Nat) (t : Int), p < 864 ∧ physical rev (loc p) ∧
      admissibleStep rev d t ∧ physical rev (endpoint p d t) ∧ edge rev p (d,t) = e := by
  rw [mem_short]
  constructor
  · rintro ⟨p, hp, hs, ⟨d,t⟩, ha, rfl, ht⟩
    exact ⟨p,d,t,hp,(site_indexed rev p hp).mp hs,(steps_iff rev d t).mp ha,
      (edge_target rev p d t).mp ht,rfl⟩
  · rintro ⟨p,d,t,hp,hs,ha,ht,rfl⟩
    exact ⟨p,hp,(site_indexed rev p hp).mpr hs,(d,t),(steps_iff rev d t).mpr ha,
      rfl,(edge_target rev p d t).mpr ht⟩

theorem short_unique (rev : Bool) (p q d e : Nat) (t u : Int)
    (ha : admissibleStep rev d t) (hb : admissibleStep rev e u)
    (h : edge rev p (d,t) = edge rev q (e,u)) :
    p = q ∧ d = e ∧ t = u := by
  have hsrc : p = q := congrArg Edge.src h
  subst q
  have hu := step_injective rev p ((steps_iff rev d t).mpr ha)
    ((steps_iff rev e u).mpr hb) (congrArg Edge.dst h)
  exact ⟨rfl, Prod.mk.inj hu⟩


theorem cell_sites (rev : Bool) : ((List.range 864).filter (site rev)).length = 144 := by
  cases rev <;> decide +kernel

/-- Any occupied bond in the whole plane, oriented right or up, through
    the relevant cutoff occurs after reducing its origin to the cell. -/
theorem canonical_bond (rev : Bool) (x : Pt) (d : Nat) (t : Int)
    (hsrc : physical rev x) (hdst : physical rev (x.1+d,x.2+t))
    (hor : 0 < d ∨ d = 0 ∧ 0 < t)
    (hlen : (d : Int)^2 + t^2 ≤ (if rev then 8 else 9)) :
    edge rev (code x) (d,t) ∈ short rev := by
  have hc : ((d : Int)+t)%3 = 0 := by
    have a := hsrc.1
    have b := hdst.1
    dsimp only at b
    omega
  refine (short_physical rev _).mpr ⟨code x,d,t,code_lt x,?_,⟨hor,hc,hlen⟩,?_,rfl⟩
  · exact (site_indexed rev _ (code_lt x)).mp ((site_world rev x).mpr hsrc)
  · let m := x.1/24
    let n := (x.2-12*m)/36
    have eq : shifted (loc (code x)) m n = x := recover x
    have a := congrArg Prod.fst eq
    have b := congrArg Prod.snd eq
    have lift : shifted (endpoint (code x) d t) m n = (x.1+d,x.2+t) := by
      simp only [shifted] at a b
      apply Prod.ext <;> simp only [shifted, endpoint] <;> omega
    exact (physical_shift rev _ m n).mp (lift.symm ▸ hdst)

#print axioms cell_sites
#print axioms canonical_bond
#print axioms physical_shift
#print axioms site_indexed
#print axioms steps_iff
#print axioms steps_nodup
#print axioms code_lt
#print axioms code_origin
#print axioms recover
#print axioms site_world
#print axioms edge_geometry
#print axioms edge_target
#print axioms short_physical
#print axioms short_unique

end CrystalPDD.ObliqueCert

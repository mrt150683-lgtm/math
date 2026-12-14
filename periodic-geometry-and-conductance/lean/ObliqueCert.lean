import Std

/- Integer certificates on the 144-site networks. A cell point (x,y)
   has code 36*x+y. The periods are (24,12), (0,36), with rises 1,0.
   The flag rev=false selects E ∪ O and rev=true selects E ∪ (−O). -/
namespace CrystalPDD.ObliqueCert

structure Edge where
  src : Nat
  dst : Nat
  wind : Nat
  n : Nat
  flow : Int
  deriving DecidableEq

def marked (x : Nat) : Bool :=
  x == 0 || x == 1 || x == 2 || x == 4 || x == 5 || x == 9

/-- Membership at the representative (p/36,p%36). The added 108 is
    divisible by 36 and keeps the subtraction nonnegative in this cell. -/
def site (rev : Bool) (p : Nat) : Bool :=
  let x := p/36
  let j := x/2
  let r := (p%36 + 108 - 7*j)%36
  if x%2 == 0 then r%3 == 0 && marked (r/3)
  else r%3 == 2 && marked (if rev then 11-j else j)

def trial (rev : Bool) (p : Nat) : Int :=
  let x := p/36
  let y := p%36
  let yes := if rev then
      12 ≤ x || (x == 8 && (y == 4 || y == 7)) ||
      (x == 10 && [2,5,11,14].contains y)
    else
      20 ≤ x || (x == 14 && (y == 25 || y == 28)) ||
      (x == 16 && [23,26,32,35].contains y) ||
      (x == 18 && [3,6,27,30,33].contains y) ||
      (x == 19 && y != 17 && y != 20)
  if yes then 1 else 0

theorem trial_range (rev : Bool) (p : Nat) : trial rev p = 0 ∨ trial rev p = 1 := by
  unfold trial
  dsimp only
  split <;> split <;> simp

/-- Each hex digit is a signed four-bit integer flow on one outgoing
    representative, starting with the least significant digit in the
    order (0,3), (1,−1), (1,2), (2,−2), (2,1), (3,0). -/
private def wordS : Nat → Nat
  | 0 => 0x001000
  | 3 => 0x000010
  | 6 => 0x000100
  | 12 => 0x00f100
  | 27 => 0x000050
  | 38 => 0x001000
  | 44 => 0x000100
  | 50 => 0x010000
  | 62 => 0x005000
  | 68 => 0x001f00
  | 108 => 0x001000
  | 123 => 0x000100
  | 132 => 0x003200
  | 138 => 0x000010
  | 161 => 0x000100
  | 170 => 0x020000
  | 173 => 0x001000
  | 199 => 0x000100
  | 202 => 0x000030
  | 214 => 0x000010
  | 237 => 0x004000
  | 243 => 0x030000
  | 249 => 0x001000
  | 307 => 0x000040
  | 316 => 0x002f20
  | 319 => 0x000010
  | 342 => 0x004000
  | 348 => 0x002e00
  | 351 => 0x011000
  | 374 => 0x001f00
  | 412 => 0x000300
  | 418 => 0x000020
  | 421 => 0x100000
  | 424 => 0x100000
  | 444 => 0x010000
  | 450 => 0x030000
  | 453 => 0x002000
  | 517 => 0x001000
  | 523 => 0x050000
  | 529 => 0x02f000
  | 532 => 0x001000
  | 587 => 0x100000
  | 596 => 0x004001
  | 602 => 0x030000
  | 608 => 0x04c000
  | 651 => 0x04c000
  | 654 => 0x001f00
  | 666 => 0x000220
  | 675 => 0x00f400
  | 678 => 0x0000c0
  | 681 => 0x000400
  | 692 => 0x000f00
  | 695 => 0x000010
  | 698 => 0x00001f
  | 701 => 0x100000
  | 704 => 0x100001
  | 707 => 0x000100
  | 719 => 0x000400
  | 724 => 0x050000
  | 733 => 0x001000
  | 797 => 0x005000
  | 803 => 0x010000
  | 809 => 0x001000
  | 812 => 0x001000
  | _ => 0

private def wordQ : Nat → Nat
  | 12 => 0x010000
  | 85 => 0x010000
  | 158 => 0x000100
  | 161 => 0x0001f0
  | 164 => 0x0001f0
  | 170 => 0x0001f0
  | 173 => 0x0001f0
  | 202 => 0x000100
  | 205 => 0x0000f0
  | 211 => 0x000100
  | 249 => 0x010000
  | 322 => 0x010000
  | 395 => 0x001000
  | 465 => 0x000010
  | 500 => 0x010000
  | 532 => 0x000f10
  | 567 => 0x000010
  | 570 => 0x000f00
  | 573 => 0x000010
  | 602 => 0x010000
  | 675 => 0x000010
  | 710 => 0x000010
  | 745 => 0x000010
  | 780 => 0x010000
  | 853 => 0x000010
  | _ => 0

def current (rev : Bool) (p k : Nat) : Int :=
  let word := if rev then wordQ p else wordS p
  let code := (word / 16^k) % 16
  if code < 8 then code else (code : Int) - 16

def steps (rev : Bool) : List (Nat × Int) :=
  if rev then [(1,-1), (1,2), (2,-2), (2,1)]
  else [(0,3), (1,-1), (1,2), (2,-2), (2,1), (3,0)]

/-- Endpoint reduction includes the vertical shift caused by crossing
    the oblique horizontal period. The label n is the actual squared length. -/
def edge (rev : Bool) (p : Nat) (a : Nat × Int) : Edge :=
  let x := p/36 + a.1
  let w := x/24
  let y := ((p%36 : Nat) : Int) + a.2 - 12*w
  let k := if a.1 == 0 then 0 else if a.1 == 3 then 5 else
    (if a.2 < 0 then 2*a.1-1 else 2*a.1)
  ⟨p, 36*(x%24) + (y%36).toNat, w, a.1^2 + a.2.natAbs^2, current rev p k⟩

def short (rev : Bool) : List Edge :=
  ((List.range 864).filter (site rev)).flatMap fun p =>
    ((steps rev).map (edge rev p)).filter fun e => site rev e.dst

def jump (v : Nat → Int) (e : Edge) : Int := v e.dst + (e.wind : Int) - v e.src

def ends (l : List Edge) (out : Bool) : List Nat :=
  l.flatMap fun e =>
    List.replicate e.flow.toNat (if out then e.src else e.dst) ++
    List.replicate (-e.flow).toNat (if out then e.dst else e.src)

def Cert (l : List Edge) (v : Nat → Int) (m : Nat) (h b : Int) : Prop :=
  (ends l true).Perm (ends l false) ∧
  (l.map fun e => e.flow*(e.wind : Int)).sum = h ∧
  (l.map fun e => if e.n = m then e.flow^2 else 0).sum = h ∧
  (l.map fun e => if e.n = m then 0 else e.flow^2).sum = b ∧
  (l.map fun e => (jump v e)^2).sum = h ∧
  ∀ e ∈ l, e.n ≤ m ∧ (e.n = m ∨ jump v e = 0)

private def place (n : Nat) : List Nat → List Nat
  | [] => [n]
  | a :: l => if n ≤ a then n::a::l else a::place n l

private def sort : List Nat → List Nat
  | [] => []
  | a :: l => place a (sort l)

private theorem place_perm (n : Nat) (l : List Nat) : (place n l).Perm (n::l) := by
  induction l with
  | nil => exact .refl _
  | cons a l ih =>
    rw [place]
    split
    · exact .refl _
    · exact (List.Perm.cons a ih).trans (List.Perm.swap n a l)

private theorem sort_perm (l : List Nat) : (sort l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons a l ih =>
    exact (place_perm a (sort l)).trans (List.Perm.cons a ih)

private theorem establish (l : List Edge) (v : Nat → Int) (m : Nat) (h b : Int)
    (h1 : (sort (ends l true) == sort (ends l false)) = true)
    (h2 : (l.map fun e => e.flow*(e.wind : Int)).sum = h ∧
      (l.map fun e => if e.n = m then e.flow^2 else 0).sum = h ∧
      (l.map fun e => if e.n = m then 0 else e.flow^2).sum = b ∧
      (l.map fun e => (jump v e)^2).sum = h ∧
      l.all (fun e => decide (e.n ≤ m ∧ (e.n = m ∨ jump v e = 0))) = true) :
    Cert l v m h b := by
  have hx := sort_perm (ends l true)
  have hy := sort_perm (ends l false)
  rw [eq_of_beq h1] at hx
  rcases h2 with ⟨hwind,hh,hl,ht,ha⟩
  exact ⟨hx.symm.trans hy,hwind,hh,hl,ht,fun e he =>
    of_decide_eq_true (List.all_eq_true.mp ha e he)⟩

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

theorem certS : Cert (short false) (trial false) 9 8 454 := by
  apply establish <;> decide +kernel

theorem certQ : Cert (short true) (trial true) 8 1 29 := by
  apply establish <;> decide +kernel


theorem mem_short (rev : Bool) (e : Edge) :
    e ∈ short rev ↔ ∃ p : Nat, p < 864 ∧ site rev p = true ∧
      ∃ a ∈ steps rev, edge rev p a = e ∧ site rev e.dst = true := by
  rw [short, List.mem_flatMap]
  constructor
  · rintro ⟨p,hp,he⟩
    obtain ⟨hp',hs⟩ := List.mem_filter.mp hp
    obtain ⟨ha,ht⟩ := List.mem_filter.mp he
    obtain ⟨a,ha',eq⟩ := List.mem_map.mp ha
    exact ⟨p,List.mem_range.mp hp',hs,a,ha',eq,ht⟩
  · rintro ⟨p,hp,hs,a,ha,eq,ht⟩
    exact ⟨p,List.mem_filter.mpr ⟨List.mem_range.mpr hp,hs⟩,
      List.mem_filter.mpr ⟨List.mem_map.mpr ⟨a,ha,eq⟩,ht⟩⟩

private theorem step_bound {rev : Bool} {a : Nat × Int} (h : a ∈ steps rev) :
    a.1 ≤ 3 ∧ -2 ≤ a.2 ∧ a.2 ≤ 3 := by
  obtain ⟨d,t⟩ := a
  cases rev <;> simp [steps] at h ⊢ <;> omega

theorem step_injective (rev : Bool) (p : Nat) {a b : Nat × Int}
    (ha : a ∈ steps rev) (hb : b ∈ steps rev)
    (he : (edge rev p a).dst = (edge rev p b).dst) : a = b := by
  have ha' := step_bound ha
  have hb' := step_bound hb
  dsimp only [edge] at he
  apply Prod.ext <;> omega

theorem short_nodup (rev : Bool) : (short rev).Nodup := by
  have h : (steps rev).Nodup := by cases rev <;> decide
  have h' : (List.range 864).Nodup := List.nodup_range
  unfold short List.Nodup
  rw [List.pairwise_flatMap]
  constructor
  · intro p _
    apply List.Pairwise.filter
    rw [List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun ha hb hab he =>
      hab (step_injective rev p ha hb (congrArg Edge.dst he))) h
  · refine List.Pairwise.imp ?_ (List.Pairwise.filter (site rev) h')
    intro p q hn x hx y hy eq
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hx).1
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hy).1
    exact hn (congrArg Edge.src eq)

theorem short_lengths : (short false).length = 456 ∧ (short true).length = 276 := by
  decide +kernel

#print axioms mem_short
#print axioms step_injective
#print axioms short_nodup
#print axioms short_lengths

#print axioms trial_range
#print axioms certS
#print axioms certQ
end CrystalPDD.ObliqueCert

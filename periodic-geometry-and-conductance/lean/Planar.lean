import Profiles

/- An occupied column x has exactly the heights y with y ≡ 4x (mod 14).
   Shells below consist of actual displacement vectors in the integer plane.
   Counts use squared lengths and omit displacement zero. -/
namespace CrystalPDD.Planar

private theorem perm_of_mem {α : Type} [DecidableEq α] {a b : List α}
    (ha : a.Nodup) (hb : b.Nodup) (e : ∀ x, x ∈ a ↔ x ∈ b) : a.Perm b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact .nil
    | cons y ys => exact absurd ((e y).mpr (by simp)) List.not_mem_nil
  | cons y ys ih =>
    have hy := (e y).mp (by simp)
    have h : ys.Perm (b.erase y) := by
      apply ih (List.nodup_cons.mp ha).2 (hb.erase y)
      intro x
      rw [hb.mem_erase_iff, ← e, List.mem_cons]
      by_cases eq : x = y
      · subst x
        simp [(List.nodup_cons.mp ha).1]
      · simp [eq]
    exact (h.cons y).trans (List.perm_cons_erase hy).symm

private theorem nodup_inj {α β : Type} {l : List α} (hl : l.Nodup)
    (f : α → β) (hinj : ∀ a b, a ∈ l → b ∈ l → f a = f b → a = b) :
    (l.map f).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  exact List.Pairwise.imp_of_mem (fun {a b} ha hb ne h => ne (hinj a b ha hb h)) hl

def site (f : Int → Nat) (x y : Int) : Prop :=
  f x = 1 ∧ y % 14 = (4*x) % 14

def sq (v : Int × Int) : Nat :=
  v.1.natAbs * v.1.natAbs + v.2.natAbs * v.2.natAbs

private def axis : Nat → List Int
  | 0 => [0]
  | n+1 => (↑n+1) :: (-(↑n+1)) :: axis n

private theorem mem_axis (u : Int) (n : Nat) :
    u ∈ axis n ↔ u.natAbs ≤ n := by
  induction n with
  | zero => rw [axis, List.mem_singleton]; omega
  | succ n ih => rw [axis, List.mem_cons, List.mem_cons, ih]; omega

private theorem axis_nodup (n : Nat) : (axis n).Nodup := by
  induction n with
  | zero => simp [axis]
  | succ n ih =>
    rw [axis, List.nodup_cons, List.nodup_cons, List.mem_cons, mem_axis, mem_axis]
    exact ⟨by omega, by omega, ih⟩

private def box (n : Nat) : List (Int × Int) :=
  (axis n).flatMap fun u => (axis n).map fun v => (u,v)

private theorem box_nodup (n : Nat) : (box n).Nodup := by
  rw [List.Nodup, box, List.pairwise_flatMap]
  constructor
  · intro u _
    exact nodup_inj (axis_nodup n) _ (by intros; simp_all)
  · apply List.Pairwise.imp _ (axis_nodup n)
    intro u u' ne a ha b hb
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hb
    exact fun h => ne (congrArg Prod.fst h)

private theorem le_square (n : Nat) : n ≤ n*n := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n => simpa using Nat.mul_le_mul_left (n+1) (show 1 ≤ n+1 by omega)

/-- The list of vectors based at any site in column x. A square of radius n
    contains the shell with squared radius n, as proved in mem_vectors. -/
def vectors (f : Int → Nat) (x : Int) (n : Nat) : List (Int × Int) :=
  (box n).filter fun v => decide
    (0 < n ∧ sq v = n ∧ f (x+v.1) = 1 ∧ v.2 % 14 = (4*v.1) % 14)

theorem vectors_nodup (f : Int → Nat) (x : Int) (n : Nat) :
    (vectors f x n).Nodup :=
  (box_nodup n).sublist List.filter_sublist

theorem mem_vectors (f : Int → Nat) (x : Int) (n : Nat) (v : Int × Int) :
    v ∈ vectors f x n ↔
      0 < n ∧ sq v = n ∧ f (x+v.1) = 1 ∧ v.2 % 14 = (4*v.1) % 14 := by
  rw [vectors, List.mem_filter, decide_eq_true_eq]
  refine ⟨fun h => h.2, fun h => ⟨?_,h⟩⟩
  have len := h.2.1
  unfold sq at len
  have := le_square v.1.natAbs
  have := le_square v.2.natAbs
  exact List.mem_flatMap.mpr ⟨v.1, (mem_axis _ _).mpr (by omega),
    List.mem_map.mpr ⟨v.2,(mem_axis _ _).mpr (by omega),rfl⟩⟩

theorem vectors_spec (f : Int → Nat) (x y : Int) (h : site f x y)
    (n : Nat) (v : Int × Int) :
    v ∈ vectors f x n ↔ 0 < n ∧ sq v = n ∧ site f (x+v.1) (y+v.2) := by
  rw [mem_vectors, site]
  have hy := h.2
  rw [show (y+v.2) % 14 = (4*(x+v.1)) % 14 ↔ v.2 % 14 = (4*v.1) % 14 by omega]

def partner (x : Int) : Int := (13*x) % 84

private theorem even_pair (a b : Int) (ha : a % 2 = 0) (hb : b % 2 = 0)
    (hab : b % 12 = a % 12) : T b = S a := by
  have eo (z : Int) (hz : z % 2 = 0) : oddLayer z = 0 := by
    unfold oddLayer
    rw [if_neg (by omega)]
  rw [T, S, eo a ha, eo (-b) (by omega)]
  unfold evenLayer
  rw [hab]

private theorem odd_pair (a b : Int) (ha : a % 2 ≠ 0) (hb : b % 2 ≠ 0)
    (hab : (-b) % 14 = a % 14) : T b = S a := by
  have oe (z : Int) (hz : z % 2 ≠ 0) : evenLayer z = 0 := by
    unfold evenLayer
    rw [if_neg (by omega)]
  rw [T, S, oe a ha, oe b hb]
  unfold oddLayer
  rw [hab]

theorem partner_occupied (x : Int) : T (partner x) = S x := by
  unfold partner
  by_cases h : x % 2 = 0
  · apply even_pair <;> omega
  · apply odd_pair <;> omega

/-- Keep the vector to an even endpoint and reverse the vector to an odd one. -/
def matchVector (x : Int) (v : Int × Int) : Int × Int :=
  if (x+v.1) % 2 = 0 then v else (-v.1,-v.2)

theorem match_involutive (x : Int) (v : Int × Int) :
    matchVector x (matchVector x v) = v := by
  by_cases h : (x+v.1) % 2 = 0
  · simp [matchVector, h]
  · have hn : (x + -v.1) % 2 ≠ 0 := by omega
    simp [matchVector,h,hn]

theorem match_mem (x : Int) (n : Nat) (v : Int × Int) :
    matchVector x v ∈ vectors T (partner x) n ↔ v ∈ vectors S x n := by
  rw [mem_vectors, mem_vectors, matchVector]
  unfold partner
  split
  · rw [even_pair (x+v.1) ((13*x)%84+v.1) (by omega) (by omega) (by omega)]
  · simp only [sq, Int.natAbs_neg]
    rw [odd_pair (x+v.1) ((13*x)%84 + -v.1) (by omega) (by omega) (by omega),
        show (-v.2)%14 = (4 * -v.1)%14 ↔ v.2%14 = (4*v.1)%14 by omega]

theorem vectors_perm (x : Int) (n : Nat) :
    ((vectors S x n).map (matchVector x)).Perm (vectors T (partner x) n) := by
  apply perm_of_mem _ (vectors_nodup _ _ _)
  · intro v
    constructor
    · intro hv
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      exact (match_mem x n w).mpr hw
    · intro hv
      refine List.mem_map.mpr ⟨matchVector x v, ?_, match_involutive x v⟩
      rw [← match_mem, match_involutive]
      exact hv
  · apply nodup_inj (vectors_nodup _ _ _)
    intro a b _ _ h
    simpa only [match_involutive] using congrArg (matchVector x) h

/-- The complete profile assigns each positive squared length its multiplicity. -/
def profile (f : Int → Nat) (x : Int) (n : Nat) : Nat :=
  (vectors f x n).length

theorem all_squared_shells (x : Int) :
    profile S x = profile T (partner x) := by
  funext n
  simpa only [profile, List.length_map] using (vectors_perm x n).length_eq

private def atColumn (f : Int → Nat) (x : Nat) : Option (Nat → Nat) :=
  if f x = 1 then some (profile f x) else none

/-- Whole infinite profiles with one occurrence per occupied column. -/
def motifProfiles (f : Int → Nat) : List (Nat → Nat) :=
  (List.range 84).filterMap (atColumn f)

theorem profiles_perm : (motifProfiles S).Perm (motifProfiles T) := by
  have h := mate_perm.filterMap (atColumn T)
  have eq : atColumn T ∘ mate = atColumn S := by
    funext x
    have e : (mate x : Int) = partner x := by
      rw [mate, Int.toNat_of_nonneg (by omega), partner]
    simp only [Function.comp_apply, atColumn, e, partner_occupied, all_squared_shells]
  rw [List.filterMap_map, eq] at h
  exact h

theorem profiles_size : (motifProfiles S).length = 39 ∧
    (motifProfiles T).length = 39 := by
  have hs : (motifProfiles S).length = 39 := by
    rw [motifProfiles, List.length_filterMap_eq_countP]
    decide +kernel
  exact ⟨hs, profiles_perm.length_eq.symm.trans hs⟩

/-- The multiplicity agrees for each complete function. Dividing by the
    common total 39 gives identical weights for all collapsed rows. -/
theorem profiles_count (r : Nat → Nat) [DecidableEq (Nat → Nat)] :
    (motifProfiles S).count r = (motifProfiles T).count r :=
  profiles_perm.count_eq r

/-- One representative per column in the common 84 by 14 cell. -/
def height (x : Int) : Int := (4*x) % 14

def cell (f : Int → Nat) (x y : Int) : Prop :=
  0 ≤ x ∧ x < 84 ∧ 0 ≤ y ∧ y < 14 ∧ site f x y

theorem cell_spec (f : Int → Nat) (x y : Int) :
    cell f x y ↔ 0 ≤ x ∧ x < 84 ∧ f x = 1 ∧ y = height x := by
  unfold cell site height
  omega

/-- For each vector class (d,e), record the starting column of each ordered
    motif pair. Its two points have coordinates (x,height x) and (b,height b),
    where b = (x+d) % 84. This includes self-pairs. -/
def starts (f : Int → Nat) (d e : Int) : List Int :=
  ((List.range 84).map fun i : Nat => (i : Int)).filter fun x =>
    let b := (x+d) % 84
    decide (f x = 1 ∧ f b = 1 ∧ (height b - height x) % 14 = e % 14)

theorem starts_nodup (f : Int → Nat) (d e : Int) :
    (starts f d e).Nodup := by
  unfold starts
  apply List.Nodup.sublist List.filter_sublist
  apply nodup_inj List.nodup_range
  intro a b _ _ h
  omega

private theorem starts_mem (f : Int → Nat) (d e x : Int) :
    x ∈ starts f d e ↔ 0 ≤ x ∧ x < 84 ∧
      f x = 1 ∧ f ((x+d) % 84) = 1 ∧ (4*d) % 14 = e % 14 := by
  simp only [starts, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq,
    height]
  have bounds : (∃ a : Nat, a < 84 ∧ (a : Int) = x) ↔ 0 ≤ x ∧ x < 84 := by
    constructor
    · rintro ⟨a,ha,he⟩
      omega
    · intro h
      exact ⟨x.toNat, by omega, by omega⟩
  rw [bounds]
  omega

/-- The recorded starts correspond exactly to ordered motif pairs of
    the specified vector difference. The second column and both heights are
    forced, so one start identifies exactly one ordered pair. -/
theorem ordered_pairs_spec (f : Int → Nat) (d e x y u v : Int) :
    (cell f x y ∧ cell f u v ∧ (u-x) % 84 = d % 84 ∧ (v-y) % 14 = e % 14) ↔
    (x ∈ starts f d e ∧ y = height x ∧ u = (x+d) % 84 ∧ v = height u) := by
  rw [cell_spec, cell_spec, starts_mem]
  unfold height
  constructor
  · rintro ⟨⟨hx,hx',hfx,hy⟩,⟨hu,hu',hfu,hv⟩,hdu,hdv⟩
    have eu : u = (x+d)%84 := by omega
    rw [eu] at hfu
    exact ⟨⟨hx,hx',hfx,hfu,by omega⟩,hy,eu,hv⟩
  · rintro ⟨⟨hx,hx',hfx,hfu,he⟩,hy,rfl,hv⟩
    exact ⟨⟨hx,hx',hfx,hy⟩, ⟨by omega,by omega,hfu,hv⟩,by omega,by omega⟩

/-- A different matching for each directed difference. Even/even pairs stay
    fixed, odd/odd pairs reverse their ends and reflect, and a mixed pair
    uses a simultaneous residue change. These are maps of ordered pairs,
    not a single global isometry. -/
def matchStart (d x : Int) : Int :=
  (if x % 2 = 0 then
      if (x+d) % 2 = 0 then x else 13*x+12*d
   else
      if (x+d) % 2 = 0 then 13*x else -x-d) % 84

private theorem start_twice (d x : Int) :
    matchStart d (matchStart d x) = x % 84 := by
  unfold matchStart
  split <;> split <;> split <;> split <;> omega

private theorem endpoints (d x : Int) :
    (T (matchStart d x) = 1 ∧ T ((matchStart d x+d)%84) = 1) ↔
    (S x = 1 ∧ S ((x+d)%84) = 1) := by
  unfold matchStart
  split <;> split
  · rw [even_pair x (x%84) (by omega) (by omega) (by omega),
        even_pair ((x+d)%84) ((x%84+d)%84) (by omega) (by omega) (by omega)]
  · rw [even_pair x ((13*x+12*d)%84) (by omega) (by omega) (by omega),
        odd_pair ((x+d)%84) (((13*x+12*d)%84+d)%84) (by omega) (by omega) (by omega)]
  · rw [odd_pair x ((13*x)%84) (by omega) (by omega) (by omega),
        even_pair ((x+d)%84) (((13*x)%84+d)%84) (by omega) (by omega) (by omega)]
  · rw [odd_pair ((x+d)%84) ((-x-d)%84) (by omega) (by omega) (by omega),
        odd_pair x (((-x-d)%84+d)%84) (by omega) (by omega) (by omega), and_comm]

private theorem match_start_mem (d e x : Int) (hx : 0 ≤ x) (hu : x < 84) :
    matchStart d x ∈ starts T d e ↔ x ∈ starts S d e := by
  rw [starts_mem, starts_mem]
  have h : 0 ≤ matchStart d x ∧ matchStart d x < 84 := by
    unfold matchStart
    omega
  simp only [h.1, h.2, hx, hu, true_and]
  rw [← and_assoc, endpoints, and_assoc]

theorem ordered_pairs_perm (d e : Int) :
    ((starts S d e).map (matchStart d)).Perm (starts T d e) := by
  apply perm_of_mem _ (starts_nodup _ _ _)
  · intro x
    constructor
    · intro hx
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
      have b := (starts_mem _ _ _ _).mp hw
      exact (match_start_mem d e w b.1 b.2.1).mpr hw
    · intro hx
      have b := (starts_mem _ _ _ _).mp hx
      have back : matchStart d (matchStart d x) = x := by rw [start_twice]; omega
      have h : 0 ≤ matchStart d x ∧ matchStart d x < 84 := by
        unfold matchStart
        omega
      refine List.mem_map.mpr ⟨matchStart d x,?_,back⟩
      rw [← match_start_mem _ _ _ h.1 h.2, back]
      exact hx
  · apply nodup_inj (starts_nodup _ _ _)
    intro a b ha hb eq
    have ba := (starts_mem _ _ _ _).mp ha
    have bb := (starts_mem _ _ _ _).mp hb
    have h := congrArg (matchStart d) eq
    rw [start_twice, start_twice] at h
    omega

/-- The coefficient of each vector class in the cyclic autocorrelation. -/
def vectorCount (f : Int → Nat) (d e : Int) : Nat :=
  (starts f d e).length

theorem vector_counts (d e : Int) : vectorCount S d e = vectorCount T d e := by
  simpa only [vectorCount, List.length_map] using (ordered_pairs_perm d e).length_eq

/-- The same number of complete profiles satisfy any chosen Boolean test. -/
theorem profiles_test (test : (Nat → Nat) → Bool) :
    (motifProfiles S).countP test = (motifProfiles T).countP test :=
  profiles_perm.countP_eq test

/-- Cumulative number of neighbours through squared length m. -/
def through (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m+1 => through r m + r (m+1)

private theorem through_mono (r : Nat → Nat) {m n : Nat} (h : m ≤ n) :
    through r m ≤ through r n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [through]
    exact Nat.le_trans ih (Nat.le_add_right _ _)

private def bound (j : Nat) := (14*j)*(14*j)

/-- The first j upward vertical copies suffice at squared radius (14j)². -/
theorem through_enough (f : Int → Nat) (x : Int) (hx : f x = 1) (j : Nat) :
    j ≤ through (profile f x) (bound j) := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have lt : bound j < bound (j+1) := by
      unfold bound
      have inc := Nat.mul_le_mul_left (14*j) (show 14*j ≤ 14*(j+1) by omega)
      have inc' := Nat.mul_le_mul_right (14*(j+1)) (show 14*j+1 ≤ 14*(j+1) by omega)
      rw [Nat.add_mul, Nat.one_mul] at inc'
      omega
    have mem : (0,↑(14*(j+1) : Nat)) ∈ vectors f x (bound (j+1)) := by
      rw [mem_vectors]
      refine ⟨by omega, ?_, by simpa using hx, ?_⟩
      · change 0 * 0 + (14*(j+1))*(14*(j+1)) = bound (j+1)
        simp [bound]
      · dsimp
        omega
    have pos : 0 < profile f x (bound (j+1)) := by
      exact List.length_pos_of_mem mem
    have g := through_mono (profile f x) (show bound j ≤ bound (j+1)-1 by omega)
    generalize bound (j+1) = m at *
    cases m with
    | zero => omega
    | succ m =>
      rw [Nat.add_sub_cancel] at g
      rw [through]
      omega

private def search (r : Nat → Nat) (j : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => if j ≤ through r m then search r j m else m+1

private theorem search_spec (r : Nat → Nat) (j n m : Nat)
    (h : j ≤ through r n) : search r j n ≤ m ↔ j ≤ through r m := by
  induction n with
  | zero =>
    rw [through] at h
    rw [search]
    omega
  | succ n ih =>
    rw [search]
    split
    · exact ih (by assumption)
    · constructor
      · intro hnm
        exact Nat.le_trans h (through_mono r hnm)
      · intro hj
        by_cases hmn : m ≤ n
        · have := Nat.le_trans hj (through_mono r hmn)
          contradiction
        · omega

def sortedRow (k : Nat) (r : Nat → Nat) : List Nat :=
  (List.range k).map fun i => search r (i+1) (bound (i+1))

theorem sortedRow_length (k : Nat) (r : Nat → Nat) :
    (sortedRow k r).length = k := by simp [sortedRow]

/-- Entry i (zero-based) is at most m exactly when the closed ball contains
    at least i+1 other sites. Ties are counted with their full multiplicity. -/
theorem sortedRow_spec (f : Int → Nat) (x : Int) (hx : f x = 1) (k i m : Nat)
    (hi : i < (sortedRow k (profile f x)).length) :
    (sortedRow k (profile f x))[i] ≤ m ↔ i+1 ≤ through (profile f x) m := by
  simp only [sortedRow, List.getElem_map, List.getElem_range]
  exact search_spec _ _ _ _ (through_enough f x hx _)

theorem sortedRow_mono (f : Int → Nat) (x : Int) (hx : f x = 1) (k : Nat) :
    (sortedRow k (profile f x)).Pairwise (· ≤ ·) := by
  rw [sortedRow, List.pairwise_map]
  apply List.pairwise_lt_range.imp
  intro i j hij
  apply (search_spec _ _ _ _ (through_enough f x hx (i+1))).mpr
  exact Nat.le_trans (show i+1 ≤ j+1 by omega)
    ((search_spec _ _ _ _ (through_enough f x hx (j+1))).mp (Nat.le_refl _))

/-- Actual multiplicities of each sorted length-k row among the 39 sites. -/
theorem sortedRows_count (k : Nat) (r : List Nat) :
    ((motifProfiles S).map (sortedRow k)).count r =
    ((motifProfiles T).map (sortedRow k)).count r := by
    have count {a b : List (List Nat)} (h : a.Perm b) : a.count r = b.count r := by
      induction h with
      | nil => rfl
      | cons a h ih => simp only [List.count_cons, ih]
      | swap a b s => simp only [List.count_cons]; omega
      | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact count (profiles_perm.map (sortedRow k))

#print axioms through_enough
#print axioms sortedRow_length
#print axioms sortedRow_spec
#print axioms sortedRow_mono
#print axioms sortedRows_count

#print axioms profiles_test
#print axioms vectors_nodup
#print axioms vectors_spec
#print axioms partner_occupied
#print axioms match_involutive
#print axioms vectors_perm
#print axioms all_squared_shells
#print axioms profiles_perm
#print axioms profiles_size
#print axioms profiles_count
#print axioms starts_nodup
#print axioms ordered_pairs_spec
#print axioms ordered_pairs_perm
#print axioms vector_counts

end CrystalPDD.Planar

import Five

/- Two periodic layers on the lattice of equal-parity index pairs. The
   occupied even layer tests u and the odd layer tests v. The T pattern
   reverses only the odd layer. Coordinates in the cell run from 0 to 23. -/
namespace CrystalPDD.Seven

def base (i : Int) : Bool :=
  let z := i % 12
  z == 0 || z == 1 || z == 2 || z == 4 || z == 5 || z == 9

def S (u v : Int) : Bool :=
  if u % 2 = 0 then base (u / 2) else base ((v-1) / 2)

def T (u v : Int) : Bool :=
  if u % 2 = 0 then base (u / 2) else base ((-v-1) / 2)

def roots (r : Int) : List (Int × Int) :=
  (List.range 12).flatMap fun (i : Nat) =>
    (List.range 12).map fun (j : Nat) => (2*(i:Int)+r, 2*(j:Int)+r)

def fits (U : Int → Int → Bool) (D : List (Int × Int)) (x : Int × Int) : Bool :=
  D.all fun p => p.1%2 == p.2%2 && U (x.1+p.1) (x.2+p.2)

def copies (U : Int → Int → Bool) (D : List (Int × Int)) : Nat :=
  (((roots 0) ++ (roots 1)).filter (fits U D)).length


private def neg (L : List Int) := L.map (fun d => -d)

private def checkAt (L : List Int) (x : Int) :=
  L.all fun d => base ((x+d)/2)

private def count (r : Int) (L : List Int) : Nat :=
  ((List.range 12).filter fun (i : Nat) => checkAt L (2*(i:Int)+r)).length

private def move (b : Bool) (c : Int) (i : Nat) : Nat :=
  (((if b then -(i:Int) else (i:Int)) + c) % 12).toNat

private theorem reindex (b : Bool) (c : Int) (f g : Nat → Bool)
    (h : ∀ i : Nat, f i = g (move b c i)) :
    ((List.range 12).filter f).length = ((List.range 12).filter g).length := by
  have tab : ∀ s : Bool, ∀ j : Fin 12,
      ((List.range 12).map (move s j.val)).Perm (List.range 12) := by decide +kernel
  have he : move b c = move b ((c%12).toNat) := by
    funext i
    unfold move
    omega
  have hp : ((List.range 12).map (move b c)).Perm (List.range 12) := by
    rw [he]
    exact tab b ⟨(c%12).toNat,by omega⟩
  have e := (hp.filter g).length_eq
  rw [List.filter_map, List.length_map] at e
  rw [show f = g ∘ move b c by funext i; exact h i]
  exact e

private theorem check_eq (a b : Int) (h : a%24 = b%24) :
    base (a/2) = base (b/2) := by
  unfold base
  rw [show (a/2)%12 = (b/2)%12 by omega]

private theorem normalise (r z : Int) (L : List Int) (hz : (r+z)%2 = 0) :
    count r L = count 0 (L.map fun d => (d-z)%24) := by
  unfold count
  apply reindex false ((r+z)/2)
  intro i
  apply Bool.eq_iff_iff.mpr
  simp only [checkAt,List.all_eq_true,List.forall_mem_map]
  apply forall_congr'
  intro d
  have he : base ((2*(i:Int)+r+d)/2) =
      base ((2*(move false ((r+z)/2) i : Int)+0+(d-z)%24)/2) := by
    apply check_eq
    simp only [move, Bool.false_eq_true, if_false]
    omega
  rw [he]

private theorem reflect (r : Int) (L : List Int) :
    ((List.range 12).filter (fun (i : Nat) =>
      checkAt L (-(2*(i:Int)+r)-1))).length = count (r-1) L := by
  unfold count
  apply reindex true (-r)
  intro i
  apply Bool.eq_iff_iff.mpr
  simp only [checkAt,List.all_eq_true]
  apply forall_congr'
  intro d
  have he : base ((-(2*(i:Int)+r)-1+d)/2) =
      base ((2*(move true (-r) i : Int)+(r-1)+d)/2) := by
    apply check_eq
    simp only [move,if_true]
    omega
  rw [he]

/- After choosing one test as origin the remaining two tests have
   12 possible even offsets each. Check all ordered choices, with repeats. -/
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem triple : ∀ a b : Fin 12,
    count 0 [0,2*(a.val:Int),2*(b.val:Int)] =
    count 0 [0,(-2*(a.val:Int))%24,(-2*(b.val:Int))%24] := by
  decide +kernel

private theorem residue (u : Int) (h : u%2 = 0) :
    ∃ i : Fin 12, u%24 = 2*(i.val:Int) ∧ (-u)%24 = (-2*(i.val:Int))%24 := by
  refine ⟨⟨((u%24)/2).toNat,by omega⟩,?_⟩
  dsimp only
  omega

private theorem small (r : Int) (L : List Int) (hp : ∀ d ∈ L, (r+d)%2 = 0)
    (h : L.length ≤ 3) : count r L = count r (neg L) := by
  cases L with
  | nil => rfl
  | cons z rest =>
    have hz := hp z (by simp)
    rw [normalise r z _ hz,normalise r (-z) _ (by omega)]
    cases rest with
    | nil => simp only [neg, List.map_cons,List.map_nil, Int.sub_self, Int.zero_emod]
    | cons d tail =>
      have hd := hp d (by simp)
      obtain ⟨i,hi,hi'⟩ := residue (d-z) (by omega)
      cases tail with
      | nil =>
        have h2 := triple i i
        simp only [neg, List.map_cons,List.map_nil, Int.sub_self, Int.zero_emod,
          show -d - -z = -(d-z) by omega, hi, hi']
        simpa [count,checkAt] using h2
      | cons e t =>
        have he := hp e (by simp)
        have et : t = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at h; omega)
        subst t
        obtain ⟨j,hj,hj'⟩ := residue (e-z) (by omega)
        simp only [neg, List.map_cons,List.map_nil, Int.sub_self, Int.zero_emod,
          show -d - -z = -(d-z) by omega,show -e - -z = -(e-z) by omega, hi, hi',hj,hj']
        exact triple i j

private def Compatible (D : List (Int × Int)) := ∀ p ∈ D, p.1%2 = p.2%2

private def evenTest (r : Int) (p : Int × Int) := (r+p.1)%2 == 0
private def first (r : Int) (D : List (Int × Int)) :=
  (D.filter (evenTest r)).map Prod.fst
private def second (r : Int) (D : List (Int × Int)) :=
  (D.filter (fun p => !(evenTest r p))).map Prod.snd

private theorem compatible_flip {D : List (Int × Int)} :
    Compatible (Shapes.flip D) ↔ Compatible D := by
  simp only [Compatible,Shapes.flip,List.forall_mem_map]
  exact forall_congr' fun p => forall_congr' fun _ => by omega

private theorem first_flip (r : Int) (D : List (Int × Int)) :
    first r (Shapes.flip D) = neg (first r D) := by
  let f (p : Int × Int) := (-p.1,-p.2)
  have h : evenTest r ∘ f = evenTest r := by
    funext p
    apply Bool.eq_iff_iff.mpr
    simp only [f, Function.comp_apply, evenTest,beq_iff_eq]
    omega
  change ((D.map f).filter (evenTest r)).map Prod.fst = _
  rw [List.filter_map, h, List.map_map, neg, first, List.map_map]
  rfl

private theorem second_flip (r : Int) (D : List (Int × Int)) :
    second r (Shapes.flip D) = neg (second r D) := by
  let f (p : Int × Int) := (-p.1,-p.2)
  have h : (fun p => !(evenTest r p)) ∘ f = fun p => !(evenTest r p) := by
    funext p
    apply Bool.eq_iff_iff.mpr
    simp [f, evenTest]
    omega
  change ((D.map f).filter (fun p => !(evenTest r p))).map Prod.snd = _
  rw [List.filter_map, h, List.map_map, neg, second, List.map_map]
  rfl

private theorem prod_count (r : Int) (f : Int × Int → Bool) (p q : Nat → Bool)
    (h : ∀ i j : Nat, f (2*(i:Int)+r,2*(j:Int)+r) = (p i && q j)) :
    ((roots r).filter f).length =
      ((List.range 12).filter p).length * ((List.range 12).filter q).length := by
  let row (i : Nat) := (List.range 12).map fun (j : Nat) => (2*(i:Int)+r,2*(j:Int)+r)
  have aux (l : List Nat) : ((l.flatMap row).filter f).length =
      (l.filter p).length * ((List.range 12).filter q).length := by
    induction l with
    | nil => simp
    | cons i is ih =>
      rw [List.flatMap_cons,List.filter_append,List.length_append,ih,List.filter_cons]
      unfold row
      rw [List.filter_map,List.length_map]
      cases hi : p i <;> simp [Function.comp_def,h,hi,Nat.succ_mul,Nat.add_comm]
  exact aux _

private theorem fits_S (r : Int) (D : List (Int × Int)) (hp : Compatible D)
    (i j : Nat) :
    fits S D (2*(i:Int)+r,2*(j:Int)+r) =
      (checkAt (first r D) (2*(i:Int)+r) && checkAt (second r D) (2*(j:Int)+r-1)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [fits, checkAt, first, second, List.all_eq_true, Bool.and_eq_true,
    beq_iff_eq, List.forall_mem_map, List.forall_mem_filter, evenTest]
  constructor
  · intro h
    constructor
    · intro p he hh
      have := (h p he).2
      simpa only [S, if_pos (show (2*(i:Int)+r+p.1)%2 = 0 by omega)] using this
    · intro p he hh
      have hn : (r+p.1)%2 ≠ 0 := by simpa using hh
      have := (h p he).2
      simpa only [S, if_neg (show (2*(i:Int)+r+p.1)%2 ≠ 0 by omega),
        show 2*(j:Int)+r+p.2-1 = 2*(j:Int)+r-1+p.2 by omega] using this
  · rintro ⟨a,b⟩ p he
    refine ⟨hp p he,?_⟩
    unfold S
    split
    · exact a p he (by omega)
    · rw [show 2*(j:Int)+r+p.2-1 = 2*(j:Int)+r-1+p.2 by omega]
      exact b p he (by simp; omega)

private theorem fits_T (r : Int) (D : List (Int × Int)) (hp : Compatible D)
    (i j : Nat) :
    fits T D (2*(i:Int)+r,2*(j:Int)+r) =
      (checkAt (first r D) (2*(i:Int)+r) &&
       checkAt (neg (second r D)) (-(2*(j:Int)+r)-1)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [fits, checkAt, first, second, neg, List.all_eq_true, Bool.and_eq_true,
    beq_iff_eq, List.forall_mem_map, List.forall_mem_filter, evenTest]
  constructor
  · intro h
    constructor
    · intro p he hh
      have := (h p he).2
      simpa only [T, if_pos (show (2*(i:Int)+r+p.1)%2 = 0 by omega)] using this
    · intro p he hh
      have hn : (r+p.1)%2 ≠ 0 := by simpa using hh
      have := (h p he).2
      simpa only [T, if_neg (show (2*(i:Int)+r+p.1)%2 ≠ 0 by omega),
        show -(2*(j:Int)+r+p.2)-1 = -(2*(j:Int)+r)-1+ -p.2 by omega] using this
  · rintro ⟨a,b⟩ p he
    refine ⟨hp p he,?_⟩
    unfold T
    split
    · exact a p he (by omega)
    · rw [show -(2*(j:Int)+r+p.2)-1 = -(2*(j:Int)+r)-1+ -p.2 by omega]
      exact b p he (by simp; omega)

private theorem factor_S (r : Int) (D : List (Int × Int)) (hp : Compatible D) :
    ((roots r).filter (fits S D)).length =
      count r (first r D) * count (r-1) (second r D) := by
  unfold count
  apply prod_count
  intro i j
  rw [fits_S r D hp, show 2*(j:Int)+r-1 = 2*(j:Int)+(r-1) by omega]

private theorem factor_T (r : Int) (D : List (Int × Int)) (hp : Compatible D) :
    ((roots r).filter (fits T D)).length =
      count r (first r D) * count (r-1) (neg (second r D)) := by
  rw [← reflect]
  exact prod_count r (fits T D) (fun i => checkAt (first r D) (2*(i:Int)+r))
    (fun j => checkAt (neg (second r D)) (-(2*(j:Int)+r)-1)) (fits_T r D hp)

private theorem parity_count (r : Int) (D : List (Int × Int))
    (hp : Compatible D) (hl : D.length ≤ 7) :
    ((roots r).filter (fits S D)).length +
      ((roots r).filter (fits S (Shapes.flip D))).length =
    ((roots r).filter (fits T D)).length +
      ((roots r).filter (fits T (Shapes.flip D))).length := by
  have hp' := compatible_flip.mpr hp
  rw [factor_S r D hp, factor_S r _ hp',factor_T r D hp,factor_T r _ hp',
    first_flip,second_flip,show neg (neg (second r D)) = second r D by
      simp [neg,Function.comp_def]]
  have hsz : (first r D).length + (second r D).length = D.length := by
    have e := (List.filter_append_perm (evenTest r) D).length_eq
    rw [List.length_append] at e
    simpa only [first,second,List.length_map] using e
  by_cases hf : (first r D).length ≤ 3
  · have hk : ∀ d ∈ first r D, (r+d)%2 = 0 := by
      simp only [first, List.forall_mem_map, List.forall_mem_filter,evenTest,beq_iff_eq]
      exact fun _ _ h => h
    rw [small r _ hk hf,Nat.add_comm]
  · have hk : ∀ d ∈ second r D, (r-1+d)%2 = 0 := by
      simp only [second, List.forall_mem_map, List.forall_mem_filter,evenTest]
      intro p hm he
      have hh := hp p hm
      have hn : (r+p.1)%2 ≠ 0 := by simpa using he
      omega
    rw [small _ _ hk (by omega)]

private theorem incompatible (U : Int → Int → Bool) (D : List (Int × Int))
    (h : ¬Compatible D) : copies U D = 0 := by
  suffices (((roots 0) ++ (roots 1)).filter (fits U D)) = [] by
    rw [copies, this]; rfl
  refine List.filter_eq_nil_iff.mpr fun x _ hx => h ?_
  intro p hp
  exact beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hx p hp) |>.1)

/-- Every ordered pattern of at most seven displacements including the
    anchor has identical per-cell counts after pooling the half-turn. -/
theorem pooled_seven (D : List (Int × Int)) (h : D.length ≤ 7) :
    copies S D + copies S (Shapes.flip D) = copies T D + copies T (Shapes.flip D) := by
  by_cases hp : Compatible D
  · have p0 := parity_count 0 D hp h
    have p1 := parity_count 1 D hp h
    simp only [copies, List.filter_append, List.length_append]
    omega
  · have hp' : ¬Compatible (Shapes.flip D) := fun he => hp (compatible_flip.mp he)
    rw [incompatible S _ hp,incompatible S _ hp',incompatible T _ hp,incompatible T _ hp']


private theorem small_parity_count (r : Int) (D : List (Int × Int))
    (hp : Compatible D) (hl : D.length ≤ 3) :
    ((roots r).filter (fits S D)).length = ((roots r).filter (fits T D)).length := by
  rw [factor_S r D hp, factor_T r D hp]
  have hk : ∀ d ∈ second r D, (r-1+d)%2 = 0 := by
    simp only [second, List.forall_mem_map, List.forall_mem_filter,evenTest]
    intro p hm he
    have hh := hp p hm
    have hn : (r+p.1)%2 ≠ 0 := by simpa using he
    omega
  have hsz : (second r D).length ≤ 3 := by
    rw [second,List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _) hl
  rw [small _ _ hk hsz]

/-- Through three points the directed counts themselves agree. -/
theorem directed_three (D : List (Int × Int)) (h : D.length ≤ 3) :
    copies S D = copies T D := by
  by_cases hp : Compatible D
  · simp only [copies,List.filter_append,List.length_append,small_parity_count _ D hp h]
  · rw [incompatible S _ hp, incompatible T _ hp]

#print axioms directed_three
#print axioms pooled_seven
end CrystalPDD.Seven


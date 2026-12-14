import Shells

/- Horizontal test counts for all relative positions in an ordered template.
   The first point is usually (0,0). The proof allows repetitions, arbitrary
   displacements in both axes and even the empty list. -/
namespace CrystalPDD.Shapes

def copies (U : Int → Nat) (D : List (Int × Int)) : Nat :=
  ((List.range 84).filter (fun (x : Nat) => D.all (fun p =>
    U ((x : Int) + p.1) == 1 && p.2 % 14 == (4*p.1) % 14))).length

def flip (D : List (Int × Int)) := D.map (fun p => (-p.1, -p.2))


theorem flip_flip (D : List (Int × Int)) : flip (flip D) = D := by
  simp [flip, Function.comp_def]

private def matchesAt (U : Int → Nat) (D : List (Int × Int)) (x : Nat) : Bool :=
  D.all fun p => U ((x : Int) + p.1) == 1 && p.2 % 14 == (4*p.1) % 14

private def byParity (U : Int → Nat) (D : List (Int × Int)) (r : Int) : Nat :=
  ((List.range 84).filter (fun (x : Nat) =>
    (x : Int) % 2 == r && matchesAt U D x)).length

private theorem split_copies (U : Int → Nat) (D : List (Int × Int)) :
    copies U D = byParity U D 0 + byParity U D 1 := by
  have h := (List.filter_append_perm (fun (x : Nat) => (x : Int) % 2 == 0)
    ((List.range 84).filter (matchesAt U D))).length_eq
  rw [List.length_append, List.filter_filter, List.filter_filter] at h
  have e (x : Nat) : (!((x : Int) % 2 == 0)) = ((x : Int) % 2 == 1) := by
    apply Bool.eq_iff_iff.mpr
    simp
    omega
  simp only [e] at h
  exact h.symm

/- The affine reindexing x ↦ 13x + c is a permutation of the 84 roots. -/
private def move (c : Int) (x : Nat) := ((13*(x : Int)+c) % 84).toNat

private theorem one_count (l : List Nat) (a : Nat) (hn : l.Nodup) (ha : a ∈ l) :
    l.count a = 1 := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.nodup_cons] at hn
    by_cases h : x = a
    · subst x
      simp [List.count_eq_zero_of_not_mem hn.1]
    · have m : a ∈ xs := (List.mem_cons.mp ha).resolve_left (Ne.symm h)
      simp [List.count_cons, h, ih hn.2 m]

private theorem move_perm (c : Int) :
    ((List.range 84).map (move c)).Perm (List.range 84) := by
  have nd : ((List.range 84).map (move c)).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ List.nodup_range
    intro a b ha hb ne eq
    rw [List.mem_range] at ha hb
    unfold move at eq
    omega
  apply List.perm_iff_count.mpr
  intro y
  by_cases hy : y ∈ List.range 84
  · have hm : y ∈ (List.range 84).map (move c) := by
      rw [List.mem_range] at hy
      refine List.mem_map.mpr ⟨((13*((y : Int)-c)) % 84).toNat,
        List.mem_range.mpr (by omega), ?_⟩
      unfold move
      omega
    rw [one_count _ _ nd hm, one_count _ _ List.nodup_range hy]
  · rw [List.count_eq_zero_of_not_mem hy, List.count_eq_zero]
    intro hm
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hm
    exact hy (List.mem_range.mpr (by unfold move; omega))

/- At a fixed root parity r, choose one of the two target layers q. Its
   horizontal offsets are symmetric under d ↦ u-d whenever it has at most
   two tests. A repeated offset is allowed. -/
private def Mirror (L : List Int) (r q u : Int) : Prop :=
  u % 2 = 0 ∧ ∀ d ∈ L, (r+d) % 2 = q → u-d ∈ L

private theorem small_mirror (A : List Int) (r q : Int)
    (hp : ∀ d ∈ A, (r+d) % 2 = q) (hl : A.length ≤ 2) :
    ∃ u : Int, u % 2 = 0 ∧ ∀ d ∈ A, u-d ∈ A := by
  cases A with
  | nil => exact ⟨0, by decide, by simp⟩
  | cons a rest =>
    cases rest with
    | nil =>
      refine ⟨a+a, by omega, ?_⟩
      simp [show a+a-a = a by omega]
    | cons b rest =>
      have e : rest = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hl; omega)
      subst rest
      have ha := hp a (by simp)
      have hb := hp b (by simp)
      refine ⟨a+b, by omega, ?_⟩
      intro d hd
      simp at hd ⊢
      omega

private theorem choose_mirror (L : List Int) (r : Int) (h : L.length ≤ 5) :
    ∃ q u : Int, (q = 0 ∨ q = 1) ∧ Mirror L r q u := by
  let p (d : Int) := (r+d) % 2 == 0
  have len := (List.filter_append_perm p L).length_eq
  rw [List.length_append] at len
  by_cases h0 : (L.filter p).length ≤ 2
  · obtain ⟨u,hu,hs⟩ := small_mirror (L.filter p) r 0 (fun d hd =>
      beq_iff_eq.mp (List.mem_filter.mp hd).2) h0
    refine ⟨0,u,Or.inl rfl,hu,fun d hd he => ?_⟩
    exact (List.mem_filter.mp (hs d (List.mem_filter.mpr ⟨hd,beq_iff_eq.mpr he⟩))).1
  · have h1 : (L.filter (fun x => !p x)).length ≤ 2 := by omega
    have he (d : Int) : (!p d) = true ↔ (r+d) % 2 = 1 := by
      simp [p]
      omega
    obtain ⟨u,hu,hs⟩ := small_mirror (L.filter (fun x => !p x)) r 1
      (fun d hd => (he d).mp (List.mem_filter.mp hd).2) h1
    refine ⟨1,u,Or.inr rfl,hu,fun d hd hq => ?_⟩
    exact (List.mem_filter.mp (hs d (List.mem_filter.mpr ⟨hd,(he d).mpr hq⟩))).1


private theorem mirror_flip {D : List (Int × Int)} {r q u : Int}
    (h : Mirror (D.map Prod.fst) r q u) :
    Mirror ((flip D).map Prod.fst) r q (-u) := by
  have mem (d : Int) : d ∈ (flip D).map Prod.fst ↔ -d ∈ D.map Prod.fst := by
    simp only [flip, List.map_map, Function.comp_apply, List.mem_map]
    constructor
    · rintro ⟨p,hp,e⟩
      exact ⟨p,hp,by omega⟩
    · rintro ⟨p,hp,e⟩
      exact ⟨p,hp,by omega⟩
  have hu := h.1
  refine ⟨by omega,fun d hd hq => (mem _).mpr ?_⟩
  rw [show -(-u-d) = u - -d by omega]
  exact h.2 (-d) ((mem d).mp hd) (by omega)

private def swap (r q u d : Int) : Int := if (r+d) % 2 = q then u-d else d

private theorem swap_mem {L : List Int} {r q u : Int}
    (h : Mirror L r q u) {d : Int} (hd : d ∈ L) : swap r q u d ∈ L := by
  unfold swap
  split
  · exact h.2 d hd (by assumption)
  · exact hd

private theorem swap_twice (r q u d : Int) (h : u % 2 = 0) :
    swap r q u (swap r q u d) = d := by
  by_cases he : (r+d) % 2 = q
  · have e : (r+(u-d)) % 2 = q := by omega
    simp [swap, he, e, show u - (u-d) = d by omega]
  · simp [swap, he]

private def turn (q d : Int) := if q = 0 then -d else d
private def shift (q u : Int) := if q = 0 then 7*u else 6*u

private theorem parity_move (q u : Int) (x : Nat) (hu : u % 2 = 0) :
    ((move (shift q u) x : Nat) : Int) % 2 = (x : Int) % 2 := by
  unfold move shift
  split <;> omega

private theorem even_test (x y : Int) (h : x % 2 = 0) (he : y % 12 = x % 12) :
    T y = S x := by
  unfold T S evenLayer oddLayer
  rw [he, if_neg (show ¬ ((-y)%14 = 1 ∨ (-y)%14 = 3 ∨ (-y)%14 = 7) by omega),
    if_neg (show ¬ (x%14 = 1 ∨ x%14 = 3 ∨ x%14 = 7) by omega)]

private theorem odd_test (x y : Int) (h : x % 2 = 1) (he : (-y) % 14 = x % 14) :
    T y = S x := by
  unfold T S evenLayer oddLayer
  rw [he, if_neg (show ¬ (y%12 = 0 ∨ y%12 = 2 ∨ y%12 = 6) by omega),
    if_neg (show ¬ (x%12 = 0 ∨ x%12 = 2 ∨ x%12 = 6) by omega)]

/- If the small layer is even, turn the entire template by half a turn,
   then swap the small layer's tests. If it is odd, only swap its tests. -/
private theorem column_test (r q u d : Int) (x : Nat) (hx : (x : Int) % 2 = r)
    (hq : q = 0 ∨ q = 1) (hu : u % 2 = 0) :
    T ((move (shift q u) x : Int) + turn q d) = S ((x : Int) + swap r q u d) := by
  rcases hq with rfl | rfl
  · simp only [move, turn, shift, if_true, swap]
    split
    · apply even_test <;> omega
    · apply odd_test <;> omega
  · simp only [move, turn, shift, if_neg (show (1:Int) ≠ 0 by decide), swap]
    split
    · apply odd_test <;> omega
    · apply even_test <;> omega

private theorem plain_test (U : Int → Nat) (D : List (Int × Int)) (x : Nat) :
    matchesAt U D x = true ↔
      (∀ p ∈ D, p.2 % 14 = (4*p.1) % 14) ∧
      ∀ d ∈ D.map Prod.fst, U ((x : Int) + d) = 1 := by
  simp only [matchesAt, List.all_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · intro h
    refine ⟨fun p hp => (h p hp).2,?_⟩
    intro d hd
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hd
    exact (h p hp).1
  · rintro ⟨hv,hx⟩ p hp
    exact ⟨hx _ (List.mem_map.mpr ⟨p,hp,rfl⟩),hv p hp⟩

private theorem turned_test (D : List (Int × Int)) (x : Nat) (q : Int) :
    matchesAt T (if q = 0 then flip D else D) x = true ↔
      (∀ p ∈ D, p.2 % 14 = (4*p.1) % 14) ∧
      ∀ d ∈ D.map Prod.fst, T ((x : Int) + turn q d) = 1 := by
  by_cases h : q = 0
  · simp only [h, if_true, turn, plain_test, flip, List.map_map, List.forall_mem_map,
      Function.comp_apply]
    apply and_congr _ Iff.rfl
    exact forall_congr' fun p => forall_congr' fun _ => by omega
  · simp only [h, if_false, plain_test, turn]

private theorem layer_count (D : List (Int × Int)) (r q u : Int)
    (hq : q = 0 ∨ q = 1) (hm : Mirror (D.map Prod.fst) r q u) :
    byParity S D r = byParity T (if q = 0 then flip D else D) r := by
  unfold byParity
  let p (y : Nat) := (y : Int) % 2 == r &&
    matchesAt T (if q = 0 then flip D else D) y
  have reorder := ((move_perm (shift q u)).filter p).length_eq
  rw [List.filter_map, List.length_map] at reorder
  refine Eq.trans ?_ reorder
  apply congrArg List.length
  apply List.filter_congr
  intro x _
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply, p, parity_move q u x hm.1, Bool.and_eq_true,
    beq_iff_eq]
  refine and_congr_right fun hx => ?_
  rw [turned_test, plain_test]
  apply and_congr Iff.rfl
  constructor
  · intro h d hd
    rw [column_test r q u d x hx hq hm.1]
    exact h _ (swap_mem hm hd)
  · intro h d hd
    have hh := h _ (swap_mem hm hd)
    rw [column_test r q u _ x hx hq hm.1, swap_twice r q u d hm.1] at hh
    exact hh

private theorem pooled_parity (D : List (Int × Int)) (r : Int) (h : D.length ≤ 5) :
    byParity S D r + byParity S (flip D) r =
    byParity T D r + byParity T (flip D) r := by
  obtain ⟨q,u,hq,hm⟩ := choose_mirror (D.map Prod.fst) r (by simpa using h)
  rw [layer_count D r q u hq hm, layer_count (flip D) r q (-u) hq (mirror_flip hm)]
  split
  · rw [flip_flip, Nat.add_comm]
  · rfl

/-- Every template of at most five points has the same number of translates
    after summing its orientation and its half-turn. The counts are per common
    cell, even for templates much larger than the cell. -/
theorem pooled_five (D : List (Int × Int)) (h : D.length ≤ 5) :
    copies S D + copies S (flip D) = copies T D + copies T (flip D) := by
  rw [split_copies, split_copies, split_copies, split_copies]
  have p0 := pooled_parity D 0 h
  have p1 := pooled_parity D 1 h
  omega

#print axioms flip_flip
#print axioms pooled_five

end CrystalPDD.Shapes


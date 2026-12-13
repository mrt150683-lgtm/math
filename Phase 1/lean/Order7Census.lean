import Order7Moments
import Order7Search

/-!
Part B of the order-7 proof. For words x, y of length 48 with x_47 = 1,
y_47 = 0 and equal 7-decks, the actual values of x - y select one child on
every E level and every D level. The kernel facts `validE`, `validFullD`,
`repE_ok`, `repD_ok`, `coverE_ok`, `coverD_ok` and the moment equations of
Part A show that this choice is a branch that `search` must accept, and
the path it records is exactly the difference (posW x y, negW x y).
Conclusion (`census_row`): `search = true` puts that difference in `rowsList`.
-/

namespace SevenDeck.Order7P
open SevenDeck SevenDeck.Moments SevenDeck.Box SevenDeck.Order7

/-! ## Generic list facts -/

section lists
variable {β : Type}

theorem getD_append_lt (l m : List β) (j : Nat) (d : β) (h : j < l.length) :
    (l ++ m).getD j d = l.getD j d := by
  induction l generalizing j with
  | nil => simp at h
  | cons a l ih =>
    cases j with
    | zero => rfl
    | succ j =>
      simp only [List.cons_append, List.getD_cons_succ]
      exact ih j (by simp at h; omega)

theorem getD_append_ge (l m : List β) (j : Nat) (d : β) (h : l.length ≤ j) :
    (l ++ m).getD j d = m.getD (j - l.length) d := by
  induction l generalizing j with
  | nil => simp
  | cons a l ih =>
    cases j with
    | zero => simp at h
    | succ j =>
      simp only [List.cons_append, List.getD_cons_succ, List.length_cons]
      rw [ih j (by simp at h; omega)]
      congr 1; omega

theorem getD_reverse (l : List β) (j : Nat) (d : β) (h : j < l.length) :
    l.reverse.getD j d = l.getD (l.length - 1 - j) d := by
  induction l generalizing j with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.reverse_cons, List.length_cons] at h ⊢
    by_cases hj : j < l.length
    · rw [getD_append_lt _ _ _ _ (by simp; omega), ih j hj]
      have : l.length + 1 - 1 - j = (l.length - 1 - j) + 1 := by omega
      rw [this, List.getD_cons_succ]
    · have hj' : j = l.length := by omega
      subst hj'
      rw [getD_append_ge _ _ _ _ (by simp)]
      simp

theorem getD_ext (d : β) : ∀ (l m : List β), l.length = m.length →
    (∀ j, j < l.length → l.getD j d = m.getD j d) → l = m
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: l, b :: m, h, e => by
    have h0 := e 0 (by simp)
    simp only [List.getD_cons_zero] at h0
    rw [h0, getD_ext d l m (by simpa using h) (fun j hj => by
      have := e (j+1) (by simp; omega)
      simpa only [List.getD_cons_succ] using this)]

theorem getD_zipWith {γ δ : Type} (f : β → γ → δ) (d : δ) (dl : β) (dm : γ) :
    ∀ (l : List β) (m : List γ) (i : Nat), i < l.length → i < m.length →
    (List.zipWith f l m).getD i d = f (l.getD i dl) (m.getD i dm)
  | [], _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: l, b :: m, 0, _, _ => rfl
  | a :: l, b :: m, i+1, h1, h2 => by
    simp only [List.zipWith_cons_cons, List.getD_cons_succ]
    exact getD_zipWith f d dl dm l m i (by simp at h1; omega) (by simp at h2; omega)

theorem find_sel {l : List β} {p : β → Bool} (d : β) (h : l.any p = true) :
    (l.find? p).getD d ∈ l ∧ p ((l.find? p).getD d) = true := by
  cases hf : l.find? p with
  | none =>
    have : (l.find? p).isSome = true := List.find?_isSome.mpr (List.any_eq_true.mp h)
    rw [hf] at this; cases this
  | some a => exact ⟨List.mem_of_find?_eq_some hf, List.find?_some hf⟩

end lists

/-- [o, o+1, ..., o+n-1]. -/
def idxs : Nat → Nat → List Nat
  | _, 0 => []
  | o, n+1 => o :: idxs (o+1) n

theorem idxs_length : ∀ (o n : Nat), (idxs o n).length = n
  | _, 0 => rfl
  | o, n+1 => by simp [idxs, idxs_length (o+1) n]

theorem getD_map_idxs {β : Type} (f : Nat → β) (d : β) : ∀ (o n j : Nat), j < n →
    ((idxs o n).map f).getD j d = f (o + j)
  | _, 0, _, h => by omega
  | o, n+1, 0, _ => by simp [idxs]
  | o, n+1, j+1, h => by
    simp only [idxs, List.map_cons, List.getD_cons_succ]
    rw [getD_map_idxs f d (o+1) n j (by omega)]
    congr 1; omega

theorem map_idxs_congr {β : Type} {f g : Nat → β} : ∀ (o n : Nat), (∀ i, i < n → f (o+i) = g (o+i)) →
    (idxs o n).map f = (idxs o n).map g
  | _, 0, _ => rfl
  | o, n+1, h => by
    have h0 : f o = g o := h 0 (by omega)
    have ih := map_idxs_congr (f := f) (g := g) (o+1) n (fun i hi => by
      have e : o + 1 + i = o + (i + 1) := by omega
      rw [e]; exact h (i+1) (by omega))
    simp only [idxs, List.map_cons, h0, ih]

/-! ## Following one child per level -/

def defL {α : Type} : Level α := ⟨[], []⟩

theorem choice_map {α : Type} (sel : Nat → Child α) : ∀ (Ls : List (Level α)) (o : Nat),
    (∀ i, i < Ls.length → sel (o+i) ∈ (Ls.getD i defL).kids) →
    Choice Ls ((idxs o Ls.length).map sel)
  | [], _, _ => trivial
  | L :: Ls, o, h => by
    show sel o ∈ L.kids ∧ Choice Ls ((idxs (o+1) Ls.length).map sel)
    refine ⟨by simpa using h 0 (by simp), choice_map sel Ls (o+1) (fun i hi => ?_)⟩
    have := h (i+1) (by simp; omega)
    rw [List.getD_cons_succ, show o + (i+1) = o + 1 + i by omega] at this
    exact this

/-- Net change of entry r along a list of children. -/
def net {α : Type} : List (Child α) → Nat → Int
  | [], _ => 0
  | k :: ks, r => ((get k.dp r : Nat) : Int) - ((get k.dn r : Nat) : Int) + net ks r

theorem st_net {α : Type} (r : Nat) : ∀ (ks : List (Child α)) (sp sn : List Nat),
    ((get (stP sp ks) r : Nat) : Int) - ((get (stN sn ks) r : Nat) : Int) =
      ((get sp r : Nat) : Int) - ((get sn r : Nat) : Int) + net ks r
  | [], sp, sn => by simp [stP, stN, net]
  | k :: ks, sp, sn => by
    show ((get (stP (addN sp k.dp) ks) r : Nat) : Int) - ((get (stN (addN sn k.dn) ks) r : Nat) : Int) = _
    rw [st_net r ks, get_addN, get_addN, net]
    omega

theorem net_map {α : Type} (sel : Nat → Child α) (r : Nat) : ∀ (o n : Nat),
    net ((idxs o n).map sel) r =
      S n (fun i => ((get (sel (o+i)).dp r : Nat) : Int) - ((get (sel (o+i)).dn r : Nat) : Int))
  | _, 0 => rfl
  | o, n+1 => by
    rw [S_succ']
    show _ + net ((idxs (o+1) n).map sel) r = _
    rw [net_map sel r (o+1) n]
    congr 1
    apply S_congr; intro j _
    rw [show o + 1 + j = o + (j + 1) by omega]

theorem eqN_of_net {α : Type} (ks : List (Child α)) (h : ∀ r, net ks r = 0) :
    eqN (stP [] ks) (stN [] ks) = true := by
  rw [eqN_iff]; intro r
  have e := st_net r ks [] []
  rw [h r] at e
  simp only [get_nil] at e
  omega

theorem tagsOf_eq {α : Type} : ∀ (ks : List (Child α)) (path : List α),
    tagsOf path ks = (ks.map Child.tag).reverse ++ path
  | [], _ => rfl
  | k :: ks, path => by
    show tagsOf (k.tag :: path) ks = _
    rw [tagsOf_eq ks]; simp

/-! ## Representation of a child's change -/

theorem get_map_mul (b : Nat) : ∀ (l : List Nat) (r : Nat), get (l.map (b * ·)) r = b * get l r
  | [], _ => by simp
  | a :: l, 0 => rfl
  | a :: l, r+1 => by simp only [List.map_cons, get_cons_succ]; exact get_map_mul b l r

theorem repKid_spec {a b : Nat} {col dp dn : List Nat} (h : repKid a b col dp dn = true) (r : Nat) :
    ((get dp r : Nat) : Int) - ((get dn r : Nat) : Int) = ((a : Int) - b) * ((get col r : Nat) : Int) := by
  have e := (eqN_iff _ _).mp h r
  rw [get_addN, get_addN, get_map_mul, get_map_mul] at e
  have e' : ((get dp r + b * get col r : Nat) : Int) = ((get dn r + a * get col r : Nat) : Int) := by
    rw [e]
  push_cast at e'
  rw [Int.sub_mul]; omega

/-! ## The actual branch -/

theorem vv_range (x y : Word) (j : Nat) : vv x y j = -1 ∨ vv x y j = 0 ∨ vv x y j = 1 := by
  unfold vv bz
  cases x.getD j false <;> cases y.getD j false <;> simp

def tagE (x y : Word) (i : Nat) : Nat := (vv x y i + vv x y (47 - i) + 2).toNat

theorem tagE_val (x y : Word) (i : Nat) : ((tagE x y i : Nat) : Int) = vv x y i + vv x y (47 - i) + 2 := by
  unfold tagE
  rw [Int.toNat_of_nonneg]
  rcases vv_range x y i with h | h | h <;> rcases vv_range x y (47 - i) with h' | h' | h' <;> omega

def dummyN : Child Nat := ⟨0, [], [], [], []⟩

def selE (x y : Word) (i : Nat) : Child Nat :=
  ((levelsE.getD i defL).kids.find? (fun c => decide (c.tag = tagE x y i))).getD dummyN

def dtagI (x y : Word) (i : Nat) : DTag := dtag (vv x y i) (vv x y (47 - i))

def defT : DTab := ⟨[], [], []⟩

def dummyD : Child DTag := ⟨(false, false, false, false), [], [], [], []⟩

def selD (x y : Word) (i : Nat) : Child DTag :=
  (((tablesD.getD i defT).var.getD (tagE x y i) []).find?
    (fun c => decide (c.tag = dtagI x y i))).getD dummyD

def ksE (x y : Word) : List (Child Nat) := (idxs 0 24).map (selE x y)
def ksD (x y : Word) : List (Child DTag) := (idxs 0 24).map (selD x y)

/-- Positive and negative parts of x - y. -/
def posW (x y : Word) : List Bool := List.zipWith (fun a b => a && !b) x y
def negW (x y : Word) : List Bool := List.zipWith (fun a b => !a && b) x y

theorem small_mem (t : Nat) (h : t ≤ 4) : t ∈ [0, 1, 2, 3, 4] := by
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 by omega) with h | h | h | h | h <;>
    subst h <;> simp

theorem small_mem0 (t : Nat) (h1 : 2 ≤ t) (h : t ≤ 4) : t ∈ [2, 3, 4] := by
  rcases (show t = 2 ∨ t = 3 ∨ t = 4 by omega) with h | h | h <;> subst h <;> simp

theorem selE_spec (x y : Word) (h47 : vv x y 47 = 1) (i : Nat) (hi : i < 24) :
    selE x y i ∈ (levelsE.getD i defL).kids ∧ (selE x y i).tag = tagE x y i := by
  have cov := coverE_ok
  simp only [coverE, List.all_eq_true, List.mem_range] at cov
  have tv := tagE_val x y i
  have r1 := vv_range x y i
  have r2 := vv_range x y (47 - i)
  have hany := cov i hi (tagE x y i) (by
    by_cases h0 : i = 0
    · subst h0
      simp only [if_pos rfl]
      apply small_mem0 <;> (simp only [Nat.sub_zero] at r2 tv; rw [h47] at tv; omega)
    · simp only [if_neg h0]
      apply small_mem; omega)
  have := find_sel dummyN hany
  exact ⟨this.1, by simpa using this.2⟩

theorem selE_net (x y : Word) (h47 : vv x y 47 = 1) (i : Nat) (hi : i < 24) (r : Nat) :
    ((get (selE x y i).dp r : Nat) : Int) - ((get (selE x y i).dn r : Nat) : Int) =
      (vv x y i + vv x y (47 - i)) * (((colE (23 - i)).getD r 0 : Nat) : Int) := by
  obtain ⟨hm, ht⟩ := selE_spec x y h47 i hi
  have rep := repE_ok
  simp only [repE, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at rep
  obtain ⟨hle, hrep⟩ := rep i hi _ hm
  rw [repKid_spec hrep r, ht]
  have tv := tagE_val x y i
  have hle' : tagE x y i ≤ 4 := ht ▸ hle
  have e1 : ((tagE x y i - 2 : Nat) : Int) - ((2 - tagE x y i : Nat) : Int) =
      vv x y i + vv x y (47 - i) := by omega
  rw [e1]; rfl

theorem branchE_ok {x y : Word} (lx : x.length = 48) (ly : y.length = 48)
    (h47 : vv x y 47 = 1) (h : EqualDeck 7 x y) (hs : search = true) :
    checkD (tagsOf [] (ksE x y)) = true := by
  have hM := moment_zero lx ly h
  have valid := validB_sound levelsE validE
  have choice : Choice levelsE (ksE x y) :=
    choice_map (selE x y) levelsE 0 (fun i hi => by
      rw [Nat.zero_add]; exact (selE_spec x y h47 i (by rw [lenE] at hi; exact hi)).1)
  have zero : eqN (stP [] (ksE x y)) (stN [] (ksE x y)) = true := by
    apply eqN_of_net
    intro r
    unfold ksE
    rw [net_map]
    rw [S_congr 24 (g := fun i => (vv x y i + vv x y (47 - i)) * (((colE (23 - i)).getD r 0 : Nat) : Int))
      (fun i hi => by rw [Nat.zero_add]; exact selE_net x y h47 i hi r)]
    exact E_target (vv x y) hM r
  have b := check_sound baseE levelsE (ksE x y) valid choice [] [] [] zero hs
  unfold baseE at b
  rw [zero] at b
  simpa using b

theorem epath_rev (x y : Word) (h47 : vv x y 47 = 1) :
    (tagsOf [] (ksE x y)).reverse = (idxs 0 24).map (tagE x y) := by
  rw [tagsOf_eq, List.append_nil, List.reverse_reverse, ksE, List.map_map]
  apply map_idxs_congr
  intro i hi
  exact (selE_spec x y h47 (0 + i) (by omega)).2

theorem levelsD_getD (x y : Word) (h47 : vv x y 47 = 1) (i : Nat) (hi : i < 24) :
    (levelsD (tagsOf [] (ksE x y))).getD i defL = mkD (tablesD.getD i defT) (tagE x y i) := by
  unfold levelsD
  rw [epath_rev x y h47]
  rw [getD_zipWith mkD defL defT 0 tablesD _ i (by rw [show tablesD.length = 24 from rfl]; exact hi)
    (by rw [List.length_map, idxs_length]; exact hi)]
  rw [getD_map_idxs _ _ 0 24 i hi, Nat.zero_add]

theorem dtag_net (l r : Int) (hl : l = -1 ∨ l = 0 ∨ l = 1) (hr : r = -1 ∨ r = 0 ∨ r = 1) :
    ((bi (dtag l r).2.2.1 + bi (dtag l r).2.1 : Nat) : Int) - ((bi (dtag l r).1 + bi (dtag l r).2.2.2 : Nat) : Int)
      = r - l := by
  rcases hl with h | h | h <;> rcases hr with h' | h' | h' <;> subst h <;> subst h' <;> decide

theorem selD_spec (x y : Word) (h47 : vv x y 47 = 1) (i : Nat) (hi : i < 24) :
    selD x y i ∈ (tablesD.getD i defT).var.getD (tagE x y i) [] ∧ (selD x y i).tag = dtagI x y i := by
  have cov := coverD_ok
  simp only [coverD, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at cov
  have r1 := vv_range x y i
  have r2 := vv_range x y (47 - i)
  have hl : vv x y i ∈ ([-1, 0, 1] : List Int) := by rcases r1 with h | h | h <;> rw [h] <;> decide
  have hr : vv x y (47 - i) ∈ ([-1, 0, 1] : List Int) := by rcases r2 with h | h | h <;> rw [h] <;> decide
  have c := cov i hi _ hl _ hr
  have hany : ((tablesD.getD i defT).var.getD (tagE x y i) []).any
      (fun c => decide (c.tag = dtagI x y i)) = true := by
    rcases c with c | c
    · exfalso; apply c; intro h0; subst h0; exact h47
    · exact c
  have := find_sel dummyD hany
  exact ⟨this.1, by simpa using this.2⟩

theorem selD_net (x y : Word) (h47 : vv x y 47 = 1) (i : Nat) (hi : i < 24) (r : Nat) :
    ((get (selD x y i).dp r : Nat) : Int) - ((get (selD x y i).dn r : Nat) : Int) =
      (vv x y (47 - i) - vv x y i) * (((colD (23 - i)).getD r 0 : Nat) : Int) := by
  obtain ⟨hm, ht⟩ := selD_spec x y h47 i hi
  have rep := repD_ok
  simp only [repD, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at rep
  have te : tagE x y i < 5 := by
    have := tagE_val x y i
    have := vv_range x y i
    have := vv_range x y (47 - i)
    omega
  obtain ⟨⟨_, hk⟩, _⟩ := rep i hi (tagE x y i) te _ hm
  unfold repDKid at hk
  simp only [Bool.and_eq_true] at hk
  rw [repKid_spec hk.2 r, ht]
  unfold dtagI
  rw [dtag_net _ _ (vv_range x y i) (vv_range x y (47 - i))]
  rfl

theorem sub_zip : ∀ (ts : List DTab) (es : List Nat), es.length = ts.length →
    (∀ i, i < ts.length → ∀ k ∈ (ts.getD i defT).var.getD (es.getD i 0) [], k ∈ (ts.getD i defT).full) →
    Sub (List.zipWith mkD ts es) (ts.map fun t => (⟨t.cuts, t.full⟩ : Level DTag))
  | [], [], _, _ => trivial
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | t :: ts, e :: es, hl, h => by
    show (mkD t e).cuts = t.cuts ∧ (∀ k ∈ (mkD t e).kids, k ∈ t.full) ∧ _
    refine ⟨rfl, fun k hk => h 0 (by simp) k hk, sub_zip ts es (by simpa using hl) (fun i hi k hk => ?_)⟩
    have := h (i+1) (by simp; omega) k
    simp only [List.getD_cons_succ] at this
    exact this hk

theorem branchD_ok {x y : Word} (lx : x.length = 48) (ly : y.length = 48)
    (h47 : vv x y 47 = 1) (h : EqualDeck 7 x y) (hd : checkD (tagsOf [] (ksE x y)) = true) :
    rowMem (pOf (tagsOf [] (ksD x y))) (qOf (tagsOf [] (ksD x y))) = true := by
  have hM := moment_zero lx ly h
  have lenL : (levelsD (tagsOf [] (ksE x y))).length = 24 := by
    unfold levelsD; rw [epath_rev x y h47]; simp [idxs_length]; rfl
  have valid : Valid (levelsD (tagsOf [] (ksE x y))) := by
    apply Valid_sub _ fullD _ (validB_sound fullD validFullD)
    unfold levelsD fullD
    rw [epath_rev x y h47]
    apply sub_zip
    · simp [idxs_length]; rfl
    · intro i hi k hk
      have hi' : i < 24 := by rw [show tablesD.length = 24 from rfl] at hi; exact hi
      rw [getD_map_idxs _ _ 0 24 i hi', Nat.zero_add] at hk
      have rep := repD_ok
      simp only [repD, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at rep
      have te : tagE x y i < 5 := by
        have := tagE_val x y i
        have := vv_range x y i
        have := vv_range x y (47 - i)
        omega
      exact (rep i hi' (tagE x y i) te k hk).1.1
  have choice : Choice (levelsD (tagsOf [] (ksE x y))) (ksD x y) := by
    have := choice_map (selD x y) (levelsD (tagsOf [] (ksE x y))) 0 (fun i hi => by
      rw [lenL] at hi
      rw [levelsD_getD x y h47 i hi, Nat.zero_add]
      exact (selD_spec x y h47 i hi).1)
    rw [lenL] at this; exact this
  have zero : eqN (stP [] (ksD x y)) (stN [] (ksD x y)) = true := by
    apply eqN_of_net
    intro r
    unfold ksD
    rw [net_map]
    rw [S_congr 24 (g := fun i => (vv x y (47 - i) - vv x y i) * (((colD (23 - i)).getD r 0 : Nat) : Int))
      (fun i hi => by rw [Nat.zero_add]; exact selD_net x y h47 i hi r)]
    exact D_target (vv x y) hM r
  have b := check_sound baseD _ (ksD x y) valid choice [] [] [] zero hd
  unfold baseD at b
  rw [zero] at b
  simpa using b

/-! ## The recorded path is the difference x - y -/

theorem dpath_eq (x y : Word) (h47 : vv x y 47 = 1) :
    tagsOf [] (ksD x y) = ((idxs 0 24).map (dtagI x y)).reverse := by
  rw [tagsOf_eq, List.append_nil, ksD, List.map_map]
  congr 1
  apply map_idxs_congr
  intro i hi
  exact (selD_spec x y h47 (0 + i) (by omega)).2

theorem vv_pos (x y : Word) (j : Nat) : (vv x y j == 1) = (x.getD j false && !y.getD j false) := by
  unfold vv bz; cases x.getD j false <;> cases y.getD j false <;> decide

theorem vv_neg (x y : Word) (j : Nat) : (vv x y j == -1) = (!x.getD j false && y.getD j false) := by
  unfold vv bz; cases x.getD j false <;> cases y.getD j false <;> decide

theorem split48 {β : Type} (f g : Nat → β) (h : Nat → β) (d : β)
    (hf : ∀ j, j < 24 → f j = h j) (hg : ∀ j, j < 24 → g j = h (47 - j)) :
    ∀ j, j < 48 → ((idxs 0 24).map f ++ ((idxs 0 24).map g).reverse).getD j d = h j := by
  intro j hj
  by_cases hj' : j < 24
  · rw [getD_append_lt _ _ _ _ (by simp [idxs_length]; exact hj'), getD_map_idxs _ _ 0 24 j hj',
      Nat.zero_add, hf j hj']
  · rw [getD_append_ge _ _ _ _ (by simp [idxs_length]; omega), List.length_map, idxs_length,
      getD_reverse _ _ _ (by simp [idxs_length]; omega), List.length_map, idxs_length,
      getD_map_idxs _ _ 0 24 _ (by omega), Nat.zero_add, hg _ (by omega)]
    congr 1; omega

theorem pOf_eq {x y : Word} (lx : x.length = 48) (ly : y.length = 48) (h47 : vv x y 47 = 1) :
    pOf (tagsOf [] (ksD x y)) = posW x y := by
  unfold pOf
  rw [dpath_eq x y h47, List.map_reverse, List.reverse_reverse, List.map_reverse, List.map_map,
    List.map_map]
  apply getD_ext false
  · simp [posW, idxs_length, lx, ly]
  · intro j hj
    simp only [List.length_append, List.length_reverse, List.length_map, idxs_length] at hj
    rw [split48 ((fun x => x.fst) ∘ dtagI x y) ((fun x => x.snd.snd.fst) ∘ dtagI x y)
      (fun j => vv x y j == 1) false (fun j _ => rfl) (fun j _ => rfl) j hj]
    rw [posW, getD_zipWith _ false false false x y j (by omega) (by omega), vv_pos]

theorem qOf_eq {x y : Word} (lx : x.length = 48) (ly : y.length = 48) (h47 : vv x y 47 = 1) :
    qOf (tagsOf [] (ksD x y)) = negW x y := by
  unfold qOf
  rw [dpath_eq x y h47, List.map_reverse, List.reverse_reverse, List.map_reverse, List.map_map,
    List.map_map]
  apply getD_ext false
  · simp [negW, idxs_length, lx, ly]
  · intro j hj
    simp only [List.length_append, List.length_reverse, List.length_map, idxs_length] at hj
    rw [split48 ((fun x => x.snd.fst) ∘ dtagI x y) ((fun x => x.snd.snd.snd) ∘ dtagI x y)
      (fun j => vv x y j == -1) false (fun j _ => rfl) (fun j _ => rfl) j hj]
    rw [negW, getD_zipWith _ false false false x y j (by omega) (by omega), vv_neg]

/-- Census of differences: `search = true` lists the difference of every
equal-7-deck pair of length 48 with x_47 = 1, y_47 = 0. -/
theorem census_row (hs : search = true) {x y : Word} (lx : x.length = 48) (ly : y.length = 48)
    (hx : x.getD 47 false = true) (hy : y.getD 47 false = false) (h : EqualDeck 7 x y) :
    (posW x y, negW x y) ∈ rowsList := by
  have h47 : vv x y 47 = 1 := by unfold vv bz; rw [hx, hy]; decide
  have b := branchD_ok lx ly h47 h (branchE_ok lx ly h47 h hs)
  rw [pOf_eq lx ly h47, qOf_eq lx ly h47] at b
  unfold rowMem at b
  obtain ⟨r, hr, e⟩ := List.any_eq_true.mp b
  rw [decide_eq_true_eq] at e
  exact e ▸ hr

end SevenDeck.Order7P

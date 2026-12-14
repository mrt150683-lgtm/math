import Order7TwoSlot
import Order7Comp

/-!
Part D of the order-7 proof: soundness of the completion `leafC`.

For x, y of equal length, p = posW x y and q = negW x y, the shared ones
m = mW x y are the unknown bits u of the completion. `forms_inv` shows that
`formsAll p q` computes, for every two-slot sum (a, b), an affine form in m
whose value is two x a b - two y a b. `build_inv` shows that following the
child with tag u_h at each shared position is a choice of the completion
levels, that its tags are the shared bits, and that the final state is twice
the six two-slot differences. With `two_deck` the final state is zero, so
`leafC p q = true` forces (x, y) or (y, x) into `pairs` (`leaf_sound`).
-/

namespace SevenDeck.Order7P
open SevenDeck SevenDeck.Moments SevenDeck.Box SevenDeck.Order7

/-! ## Small list facts -/

theorem get_tail : ∀ (l : List Nat) (j : Nat), get l.tail j = get l (j+1)
  | [], _ => rfl
  | _ :: _, _ => rfl

theorem getD_out {β : Type} : ∀ (l : List β) (r : Nat) (d : β), l.length ≤ r → l.getD r d = d
  | [], _, _, _ => rfl
  | _ :: _, 0, _, h => by simp at h
  | _ :: l, r+1, d, h => by rw [List.getD_cons_succ]; exact getD_out l r d (by simp at h; omega)

theorem getD_map_gen {β γ : Type} (f : β → γ) (d : β) : ∀ (l : List β) (r : Nat),
    (l.map f).getD r (f d) = f (l.getD r d)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, r+1 => by simp only [List.map_cons, List.getD_cons_succ]; exact getD_map_gen f d l r

theorem addN_tail : ∀ (c d : List Nat), (addN c d).tail = addN c.tail d.tail
  | [], d => by rw [addN_nil, List.tail_nil, addN_nil]
  | a :: c, [] => by rw [addN_nil_right, List.tail_nil, addN_nil_right]
  | a :: c, b :: d => by rw [addN_cons]; rfl

/-! ## Coefficient sums over the shared ones -/

def mW (x y : Word) : List Bool := List.zipWith (fun a b => a && b) x y

/-- Σ_h m_h c_h. -/
def msum : List Bool → List Nat → Int
  | [], _ => 0
  | b :: m, c => (if b then ((get c 0 : Nat) : Int) else 0) + msum m c.tail

theorem msum_nil_right : ∀ (m : List Bool), msum m [] = 0
  | [] => rfl
  | b :: m => by
    show (if b then ((get [] 0 : Nat) : Int) else 0) + msum m [] = 0
    rw [msum_nil_right m]; cases b <;> rfl

theorem msum_addN : ∀ (m : List Bool) (c d : List Nat), msum m (addN c d) = msum m c + msum m d
  | [], _, _ => rfl
  | b :: m, c, d => by
    show (if b then ((get (addN c d) 0 : Nat) : Int) else 0) + msum m (addN c d).tail =
      ((if b then ((get c 0 : Nat) : Int) else 0) + msum m c.tail) +
      ((if b then ((get d 0 : Nat) : Int) else 0) + msum m d.tail)
    rw [get_addN, addN_tail, msum_addN m]
    cases b <;> simp <;> omega

theorem msum_cons_zero (b : Bool) (m : List Bool) (c : List Nat) : msum (b :: m) (0 :: c) = msum m c := by
  show (if b then ((0 : Nat) : Int) else 0) + msum m c = msum m c
  cases b <;> simp

theorem msum_cons (b : Bool) (m : List Bool) (a : Nat) (c : List Nat) :
    msum (b :: m) (a :: c) = (if b then (a : Int) else 0) + msum m c := rfl

theorem msum_row (B : Nat) : ∀ (m : List Bool) (i : Nat) (L : List Nat),
    (∀ j, j < m.length → get L j = binom (i + j) B) → msum m L = ((weighted m i B : Nat) : Int)
  | [], _, _, _ => rfl
  | b :: m, i, L, h => by
    show (if b then ((get L 0 : Nat) : Int) else 0) + msum m L.tail =
      ((weighted m (i+1) B + (if b then binom i B else 0) : Nat) : Int)
    rw [msum_row B m (i+1) L.tail (fun j hj => by
      rw [get_tail, h (j+1) (by simp; omega)]; congr 1; omega)]
    rw [h 0 (by simp), Nat.add_zero]
    cases b <;> simp <;> omega

theorem msum_take : ∀ (m w : List Bool) (L : List Nat), m.length ≤ w.length →
    msum m (takeLike w L) = msum m L
  | [], _, _, _ => rfl
  | _ :: _, [], _, h => by simp at h
  | b :: m, c :: w, [], h => by
    show msum (b :: m) [] = msum (b :: m) []
    rfl
  | b :: m, c :: w, a :: L, h => by
    show msum (b :: m) (a :: takeLike w L) = msum (b :: m) (a :: L)
    rw [msum_cons, msum_cons, msum_take m w L (by simp at h; omega)]

theorem posW_cons (a b : Bool) (x y : Word) : posW (a :: x) (b :: y) = (a && !b) :: posW x y := rfl
theorem negW_cons (a b : Bool) (x y : Word) : negW (a :: x) (b :: y) = (!a && b) :: negW x y := rfl
theorem mW_cons (a b : Bool) (x y : Word) : mW (a :: x) (b :: y) = (a && b) :: mW x y := rfl

theorem weighted_x : ∀ (x y : Word) (i B : Nat), x.length = y.length →
    weighted x i B = weighted (posW x y) i B + weighted (mW x y) i B
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: x, b :: y, i, B, h => by
    rw [posW_cons, mW_cons]
    show weighted x (i+1) B + _ = (weighted (posW x y) (i+1) B + _) + (weighted (mW x y) (i+1) B + _)
    rw [weighted_x x y (i+1) B (by simpa using h)]
    cases a <;> cases b <;> simp <;> omega

theorem weighted_y : ∀ (x y : Word) (i B : Nat), x.length = y.length →
    weighted y i B = weighted (negW x y) i B + weighted (mW x y) i B
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: x, b :: y, i, B, h => by
    rw [negW_cons, mW_cons]
    show weighted y (i+1) B + _ = (weighted (negW x y) (i+1) B + _) + (weighted (mW x y) (i+1) B + _)
    rw [weighted_y x y (i+1) B (by simpa using h)]
    cases a <;> cases b <;> simp <;> omega

theorem len_posW (x y : Word) : (posW x y).length = min x.length y.length := List.length_zipWith
theorem len_negW (x y : Word) : (negW x y).length = min x.length y.length := List.length_zipWith
theorem len_mW (x y : Word) : (mW x y).length = min x.length y.length := List.length_zipWith

/-! ## Binomial rows of the completion -/

theorem Brows_pascal : pascalB Brows 6 48 = true := by decide +kernel

theorem Brows_eq {B j : Nat} (hB : B < 6) (hj : j < 48) : get (Brows.getD B []) j = binom j B :=
  pascal_table Brows 6 48 Brows_pascal j hj B hB

/-! ## Semantics of the forms -/

def fval (m : List Bool) (f : Form) : Int :=
  (f.kp : Int) - (f.kn : Int) + msum m f.cp - msum m f.cn

def Sem (x y : Word) (a b : Nat) (f : Form) : Prop :=
  ((two x a b : Nat) : Int) - ((two y a b : Nat) : Int) = fval (mW x y) f

theorem sem_stepUp (c d : Bool) (x y : Word) (a B : Nat) (f g : Form)
    (hf : Sem x y (a+1) B f) (hg : Sem x y a B g) : Sem (c :: x) (d :: y) (a+1) B (stepUp f g) := by
  unfold Sem fval at *
  rw [mW_cons]
  show ((two x (a+1) B + two x a B : Nat) : Int) - ((two y (a+1) B + two y a B : Nat) : Int) =
    ((Nat.add f.kp g.kp : Nat) : Int) - ((Nat.add f.kn g.kn : Nat) : Int) +
      msum ((c && d) :: mW x y) (0 :: addN f.cp g.cp) - msum ((c && d) :: mW x y) (0 :: addN f.cn g.cn)
  rw [msum_cons_zero, msum_cons_zero, msum_addN, msum_addN]
  simp only [Nat.add_eq]
  push_cast
  omega

theorem step0_ff (cx cy : Nat) (P : List Nat) (f : Form) :
    step0 false false cx cy P f = ⟨f.kp, f.kn, cx :: f.cp, cy :: f.cn⟩ := rfl
theorem step0_t (c : Bool) (cx cy : Nat) (P : List Nat) (f : Form) :
    step0 true c cx cy P f = ⟨Nat.add f.kp cx, f.kn, 0 :: addN f.cp P, 0 :: f.cn⟩ := rfl
theorem step0_ft (cx cy : Nat) (P : List Nat) (f : Form) :
    step0 false true cx cy P f = ⟨f.kp, Nat.add f.kn cy, 0 :: f.cp, 0 :: addN f.cn P⟩ := rfl

theorem sem_step0 (c d : Bool) (x y : Word) (B : Nat) (hB : B < 6) (lxy : x.length = y.length)
    (l48 : x.length < 48) (f : Form) (hf : Sem x y 0 B f) :
    Sem (c :: x) (d :: y) 0 B (step0 (c && !d) (!c && d) (weighted (posW x y) 0 B)
      (weighted (negW x y) 0 B) (takeLike (posW x y) (Brows.getD B [])) f) := by
  have hP : msum (mW x y) (takeLike (posW x y) (Brows.getD B [])) = ((weighted (mW x y) 0 B : Nat) : Int) := by
    rw [msum_take _ _ _ (by rw [len_mW, len_posW]; exact Nat.le_refl _)]
    apply msum_row
    intro j hj
    rw [len_mW] at hj
    rw [Brows_eq hB (by omega), Nat.zero_add]
  have wx := weighted_x x y 0 B lxy
  have wy := weighted_y x y 0 B lxy
  unfold Sem fval at *
  rw [mW_cons]
  show ((two x 0 B + (if c then weighted x 0 B else 0) : Nat) : Int) -
    ((two y 0 B + (if d then weighted y 0 B else 0) : Nat) : Int) = _
  cases c <;> cases d
  · simp only [Bool.not_false, Bool.and_true, Bool.and_false, step0_ff, msum_cons]
    simp; omega
  · simp only [Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_and,
      Bool.true_and, step0_ft, msum_cons_zero, msum_addN]
    rw [hP]; simp only [Nat.add_eq]; simp; omega
  · simp only [Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_and,
      Bool.true_and, step0_t, msum_cons_zero, msum_addN]
    rw [hP]; simp only [Nat.add_eq]; simp; omega
  · simp only [Bool.not_true, Bool.and_true, Bool.and_false, step0_ff, msum_cons]
    simp; omega

/-! ## Structure of the chains -/

theorem upd_length : ∀ (prev : Form) (rest : List Form), (upd prev rest).length = rest.length
  | _, [] => rfl
  | prev, f :: rest => by
    show (stepUp f prev :: upd f rest).length = _
    simp [upd_length f rest]

theorem upd_getD : ∀ (rest : List Form) (prev : Form) (i : Nat), i < rest.length →
    (upd prev rest).getD i zeroForm = stepUp (rest.getD i zeroForm) ((prev :: rest).getD i zeroForm)
  | [], _, _, h => by simp at h
  | f :: rest, prev, 0, _ => rfl
  | f :: rest, prev, i+1, h => by
    show (upd f rest).getD i zeroForm = _
    rw [upd_getD rest f i (by simp at h; omega)]
    rfl

theorem chain_length (b c : Bool) (cx cy : Nat) (P : List Nat) :
    ∀ (F : List Form), (chainStep b c cx cy P F).length = F.length
  | [] => rfl
  | f0 :: fs => by
    show (step0 b c cx cy P f0 :: upd f0 fs).length = _
    simp [upd_length]

theorem chain_getD0 (b c : Bool) (cx cy : Nat) (P : List Nat) (f0 : Form) (fs : List Form) :
    (chainStep b c cx cy P (f0 :: fs)).getD 0 zeroForm = step0 b c cx cy P f0 := rfl

theorem chain_getDs (b c : Bool) (cx cy : Nat) (P : List Nat) (f0 : Form) (fs : List Form)
    (a : Nat) (ha : a < fs.length) :
    (chainStep b c cx cy P (f0 :: fs)).getD (a+1) zeroForm =
      stepUp ((f0 :: fs).getD (a+1) zeroForm) ((f0 :: fs).getD a zeroForm) := by
  show (upd f0 fs).getD a zeroForm = _
  rw [upd_getD fs f0 a ha]
  rfl

theorem formsStep_spec (b c : Bool) (p' : List Bool) : ∀ (rows : List (List Nat)) (sp sq : List Nat)
    (FF : List (List Form)) (B : Nat), B < rows.length → B < sp.length → B < sq.length → B < FF.length →
    (formsStep b c p' rows sp sq FF).getD B [] =
      chainStep b c (sp.getD B 0) (sq.getD B 0) (takeLike p' (rows.getD B [])) (FF.getD B [])
  | [], _, _, _, _, h, _, _, _ => by simp at h
  | _ :: _, [], _, _, _, _, h, _, _ => by simp at h
  | _ :: _, _ :: _, [], _, _, _, _, h, _ => by simp at h
  | _ :: _, _ :: _, _ :: _, [], _, _, _, _, h => by simp at h
  | R :: rows, s :: sp, t :: sq, F :: FF, 0, _, _, _, _ => rfl
  | R :: rows, s :: sp, t :: sq, F :: FF, B+1, h1, h2, h3, h4 => by
    show (formsStep b c p' rows sp sq FF).getD B [] = _
    rw [formsStep_spec b c p' rows sp sq FF B (by simp at h1; omega) (by simp at h2; omega)
      (by simp at h3; omega) (by simp at h4; omega)]
    rfl

theorem formsStep_length (b c : Bool) (p' : List Bool) : ∀ (rows : List (List Nat)) (sp sq : List Nat)
    (FF : List (List Form)), rows.length ≤ sp.length → rows.length ≤ sq.length → rows.length ≤ FF.length →
    (formsStep b c p' rows sp sq FF).length = rows.length
  | [], _, _, _, _, _, _ => rfl
  | _ :: _, [], _, _, h, _, _ => by simp at h
  | _ :: _, _ :: _, [], _, _, h, _ => by simp at h
  | _ :: _, _ :: _, _ :: _, [], _, _, h => by simp at h
  | R :: rows, s :: sp, t :: sq, F :: FF, h1, h2, h3 => by
    show (chainStep b c s t (takeLike p' R) F :: formsStep b c p' rows sp sq FF).length = _
    rw [List.length_cons, formsStep_length b c p' rows sp sq FF (by simp at h1; omega)
      (by simp at h2; omega) (by simp at h3; omega)]
    rfl

/-! ## The binomial sums of the parts -/

def SP (w : List Bool) : List Nat :=
  [weighted w 0 0, weighted w 0 1, weighted w 0 2, weighted w 0 3, weighted w 0 4, weighted w 0 5]

theorem SP_getD (w : List Bool) (B : Nat) (hB : B < 6) : (SP w).getD B 0 = weighted w 0 B := by
  rcases (show B = 0 ∨ B = 1 ∨ B = 2 ∨ B = 3 ∨ B = 4 ∨ B = 5 by omega) with h|h|h|h|h|h <;>
    subst h <;> rfl

theorem weighted_zero_shift : ∀ (w : List Bool) (i j : Nat), weighted w i 0 = weighted w j 0
  | [], _, _ => rfl
  | b :: w, i, j => by
    show weighted w (i+1) 0 + (if b then binom i 0 else 0) = weighted w (j+1) 0 + (if b then binom j 0 else 0)
    rw [weighted_zero_shift w (i+1) (j+1)]
    cases i <;> cases j <;> rfl

theorem weighted_shift : ∀ (w : List Bool) (i r : Nat),
    weighted w (i+1) (r+1) = weighted w i (r+1) + weighted w i r
  | [], _, _ => rfl
  | b :: w, i, r => by
    show weighted w (i+1+1) (r+1) + (if b then binom (i+1) (r+1) else 0) =
      (weighted w (i+1) (r+1) + (if b then binom i (r+1) else 0)) +
      (weighted w (i+1) r + (if b then binom i r else 0))
    rw [weighted_shift w (i+1) r]
    have : binom (i+1) (r+1) = binom i (r+1) + binom i r := rfl
    cases b <;> simp [this] <;> omega

theorem weighted_head0 (b : Bool) (w : List Bool) : weighted (b :: w) 0 0 = Nat.add (weighted w 0 0) (bitN b) := by
  show weighted w 1 0 + (if b then binom 0 0 else 0) = _
  rw [weighted_zero_shift w 1 0]
  cases b <;> rfl

theorem weighted_headS (b : Bool) (w : List Bool) (r : Nat) :
    weighted (b :: w) 0 (r+1) = Nat.add (weighted w 0 (r+1)) (weighted w 0 r) := by
  show weighted w 1 (r+1) + (if b then binom 0 (r+1) else 0) = _
  rw [weighted_shift w 0 r]
  cases b <;> rfl

theorem pstep_SP (b : Bool) (w : List Bool) : pstep (bitN b) (SP w) = SP (b :: w) := by
  show [Nat.add (weighted w 0 0) (bitN b), Nat.add (weighted w 0 1) (weighted w 0 0),
    Nat.add (weighted w 0 2) (weighted w 0 1), Nat.add (weighted w 0 3) (weighted w 0 2),
    Nat.add (weighted w 0 4) (weighted w 0 3), Nat.add (weighted w 0 5) (weighted w 0 4)] = _
  rw [SP, weighted_head0, weighted_headS b w 0, weighted_headS b w 1, weighted_headS b w 2,
    weighted_headS b w 3, weighted_headS b w 4]

/-! ## The forms invariant -/

def FFok (x y : Word) (FF : List (List Form)) : Prop :=
  FF.length = 6 ∧ ∀ B, B < 6 → (FF.getD B []).length = 6 - B ∧
    ∀ a, a < 6 - B → Sem x y a B ((FF.getD B []).getD a zeroForm)

theorem formsAll_cons (bp bq : Bool) (p' q' : List Bool) :
    formsAll (bp :: p') (bq :: q') =
      ⟨formsStep bp bq p' Brows (formsAll p' q').sp (formsAll p' q').sq (formsAll p' q').FF,
        pstep (bitN bp) (formsAll p' q').sp, pstep (bitN bq) (formsAll p' q').sq⟩ := by
  show fLN (formsAll p' q').sp (fun sp => fLN (formsAll p' q').sq fun sq =>
    (⟨formsStep bp bq p' Brows sp sq (formsAll p' q').FF, pstep (bitN bp) sp, pstep (bitN bq) sq⟩ : FData)) = _
  rw [fLN_eq, fLN_eq]

theorem getD_replicate_zero : ∀ (n a : Nat), (List.replicate n zeroForm).getD a zeroForm = zeroForm
  | 0, _ => rfl
  | _+1, 0 => rfl
  | n+1, a+1 => by rw [List.replicate_succ, List.getD_cons_succ]; exact getD_replicate_zero n a

theorem forms_inv : ∀ (x y : Word), x.length = y.length → x.length ≤ 48 →
    (formsAll (posW x y) (negW x y)).sp = SP (posW x y) ∧
    (formsAll (posW x y) (negW x y)).sq = SP (negW x y) ∧
    FFok x y (formsAll (posW x y) (negW x y)).FF
  | [], [], _, _ => by
    refine ⟨rfl, rfl, rfl, fun B hB => ?_⟩
    have hsem : ∀ a, Sem [] [] a B zeroForm := fun a => by
      show ((two [] a B : Nat) : Int) - ((two [] a B : Nat) : Int) = 0 - 0 + msum [] [] - msum [] []
      simp [msum]
    have hrep : (formsAll (posW [] []) (negW [] [])).FF.getD B [] = List.replicate (6 - B) zeroForm := by
      rcases (show B = 0 ∨ B = 1 ∨ B = 2 ∨ B = 3 ∨ B = 4 ∨ B = 5 by omega) with h|h|h|h|h|h <;>
        subst h <;> rfl
    rw [hrep]
    exact ⟨by simp, fun a _ => by rw [getD_replicate_zero]; exact hsem a⟩
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | c :: x, d :: y, hl, h48 => by
    have hl' : x.length = y.length := by simpa using hl
    have h48' : x.length < 48 := by simp at h48; omega
    obtain ⟨isp, isq, ⟨iFl, iF⟩⟩ := forms_inv x y hl' (by omega)
    rw [posW_cons, negW_cons, formsAll_cons, isp, isq]
    refine ⟨pstep_SP _ _, pstep_SP _ _, ?_, ?_⟩
    · show (formsStep (c && !d) (!c && d) (posW x y) Brows (SP (posW x y)) (SP (negW x y))
        (formsAll (posW x y) (negW x y)).FF).length = 6
      rw [formsStep_length _ _ _ Brows _ _ _ (Nat.le_refl _) (Nat.le_refl _) (by rw [iFl]; exact Nat.le_refl _)]; rfl
    · intro B hB
      show ((formsStep (c && !d) (!c && d) (posW x y) Brows (SP (posW x y)) (SP (negW x y))
        (formsAll (posW x y) (negW x y)).FF).getD B []).length = 6 - B ∧ _
      rw [formsStep_spec _ _ _ Brows _ _ _ B (by show B < 6; exact hB) (by show B < 6; exact hB)
        (by show B < 6; exact hB) (by rw [iFl]; exact hB), SP_getD _ B hB, SP_getD _ B hB]
      obtain ⟨hlen, hsem⟩ := iF B hB
      obtain ⟨f0, fs, hF⟩ : ∃ f0 fs, (formsAll (posW x y) (negW x y)).FF.getD B [] = f0 :: fs := by
        cases e : (formsAll (posW x y) (negW x y)).FF.getD B [] with
        | nil => rw [e] at hlen; simp at hlen; omega
        | cons f0 fs => exact ⟨f0, fs, rfl⟩
      rw [hF] at hlen hsem ⊢
      refine ⟨by rw [chain_length]; exact hlen, fun a ha => ?_⟩
      cases a with
      | zero =>
        rw [chain_getD0]
        exact sem_step0 c d x y B hB hl' h48' f0 (hsem 0 (by omega))
      | succ a =>
        rw [chain_getDs _ _ _ _ _ f0 fs a (by simp at hlen; omega)]
        exact sem_stepUp c d x y a B _ _ (hsem (a+1) ha) (hsem a (by omega))

theorem forms_sem (x y : Word) (hl : x.length = y.length) (h48 : x.length ≤ 48) :
    (forms (posW x y) (negW x y)).length = 6 ∧
    ∀ a, a < 6 → Sem x y a (5 - a) ((forms (posW x y) (negW x y)).getD a zeroForm) := by
  obtain ⟨_, _, ⟨hFl, hF⟩⟩ := forms_inv x y hl h48
  unfold forms
  refine ⟨by simp [hFl], fun a ha => ?_⟩
  rw [getD_reverse _ _ _ (by simp [hFl]; exact ha), List.length_map, hFl]
  have e : ((formsAll (posW x y) (negW x y)).FF.map fun F => F.getLastD zeroForm).getD (6 - 1 - a) zeroForm =
      ((formsAll (posW x y) (negW x y)).FF.getD (6 - 1 - a) []).getLastD zeroForm :=
    getD_map_gen (fun F => F.getLastD zeroForm) [] _ _
  rw [e]
  obtain ⟨hlen, hsem⟩ := hF (6 - 1 - a) (by omega)
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, ← List.getD_eq_getElem?_getD, hlen]
  have e2 : 6 - (6 - 1 - a) - 1 = a := by omega
  have e3 : 6 - 1 - a = 5 - a := by omega
  rw [e2]
  have := hsem a (by omega)
  rw [e3] at this
  exact this

/-! ## The completion levels -/

def zbits : Word → Word → List Bool
  | a :: x, b :: y => if a = b then a :: zbits x y else zbits x y
  | _, _ => []

theorem rebuild_eq : ∀ (x y : Word), x.length = y.length → rebuild (posW x y) (negW x y) (zbits x y) = (x, y)
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: x, b :: y, h => by
    have ih := rebuild_eq x y (by simpa using h)
    rw [posW_cons, negW_cons]
    cases a <;> cases b <;> simp [rebuild, zbits, ih]

def heads_length : ∀ (ls : List (List Nat)), (heads ls).length = ls.length
  | [] => rfl
  | l :: ls => by show (_ :: heads ls).length = _; simp [heads_length ls]

theorem tails_length : ∀ (ls : List (List Nat)), (tails ls).length = ls.length
  | [] => rfl
  | l :: ls => by show (_ :: tails ls).length = _; simp [tails_length ls]

theorem get_heads : ∀ (ls : List (List Nat)) (r : Nat), get (heads ls) r = get (ls.getD r []) 0
  | [], _ => rfl
  | [] :: _, 0 => rfl
  | (_ :: _) :: _, 0 => rfl
  | _ :: ls, r+1 => by show get (heads ls) r = _; rw [get_heads ls r]; rfl

theorem tails_getD : ∀ (ls : List (List Nat)) (r : Nat), (tails ls).getD r [] = (ls.getD r []).tail
  | [], _ => rfl
  | [] :: _, 0 => rfl
  | (_ :: _) :: _, 0 => rfl
  | _ :: ls, r+1 => by show (tails ls).getD r [] = _; rw [tails_getD ls r]; rfl

theorem subN_diff : ∀ (l m : List Nat), l.length = m.length → ∀ r,
    ((get (subN l m) r : Nat) : Int) - ((get (subN m l) r : Nat) : Int) =
      ((get l r : Nat) : Int) - ((get m r : Nat) : Int)
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: l, b :: m, h, 0 => by
    show (((Nat.sub a b) : Nat) : Int) - ((Nat.sub b a : Nat) : Int) = (a : Int) - b
    simp only [Nat.sub_eq]; omega
  | a :: l, b :: m, h, r+1 => by
    show ((get (subN l m) r : Nat) : Int) - ((get (subN m l) r : Nat) : Int) = _
    rw [subN_diff l m (by simpa using h) r]; rfl

theorem Choice_append {α : Type} : ∀ (A B : List (Level α)) (ka kb : List (Child α)),
    Choice A ka → Choice B kb → Choice (A ++ B) (ka ++ kb)
  | [], _, [], _, _, hb => hb
  | [], _, _ :: _, _, ha, _ => ha.elim
  | _ :: _, _, [], _, ha, _ => ha.elim
  | _ :: A, B, _ :: ka, kb, ha, hb => ⟨ha.1, Choice_append A B ka kb ha.2 hb⟩

theorem net_append {α : Type} (r : Nat) : ∀ (ka kb : List (Child α)), net (ka ++ kb) r = net ka r + net kb r
  | [], _ => by simp [net]
  | k :: ka, kb => by
    show _ + net (ka ++ kb) r = (_ + net ka r) + net kb r
    rw [net_append r ka kb]; omega

theorem build_nil (q : List Bool) (CP CN : List (List Nat)) (acc : Acc) : build [] q CP CN acc = acc := rfl

theorem build_t (p q : List Bool) (c : Bool) (CP CN : List (List Nat)) (acc : Acc) :
    build (true :: p) (c :: q) CP CN acc = build p q (tails CP) (tails CN) acc := rfl

theorem build_ft (p q : List Bool) (CP CN : List (List Nat)) (acc : Acc) :
    build (false :: p) (true :: q) CP CN acc = build p q (tails CP) (tails CN) acc := rfl

theorem build_ff (p q : List Bool) (CP CN : List (List Nat)) (acc : Acc) :
    build (false :: p) (false :: q) CP CN acc =
      build p q (tails CP) (tails CN)
        ⟨⟨cutsOf acc.S, [⟨true, subN (heads CP) (heads CN), subN (heads CN) (heads CP),
            subN (heads CP) (heads CN), subN (heads CN) (heads CP)⟩,
          ⟨false, subN (heads CN) (heads CP), subN (heads CP) (heads CN),
            subN (heads CN) (heads CP), subN (heads CP) (heads CN)⟩]⟩ :: acc.lv,
         addN acc.S (addN (subN (heads CP) (heads CN)) (subN (heads CN) (heads CP))),
         addN acc.zp (subN (heads CP) (heads CN)), addN acc.zn (subN (heads CN) (heads CP))⟩ := by
  show fLN (heads CP) (fun cp => fLN (heads CN) fun cn =>
    fLN (subN cp cn) fun dp => fLN (subN cn cp) fun dn =>
    fLN (addN acc.S (addN dp dn)) fun S' => fLN (addN acc.zp dp) fun zp' =>
    fLN (addN acc.zn dn) fun zn' =>
    build p q (tails CP) (tails CN)
      ⟨⟨cutsOf acc.S, [⟨true, dp, dn, dp, dn⟩, ⟨false, dn, dp, dn, dp⟩]⟩ :: acc.lv, S', zp', zn'⟩) = _
  simp only [fLN_eq]

theorem msum_cons' (b : Bool) (m : List Bool) (L : List Nat) :
    msum (b :: m) L = (if b then ((get L 0 : Nat) : Int) else 0) + msum m L.tail := rfl

/-- The two children of a completion level, and the level. -/
noncomputable def kidT (CP CN : List (List Nat)) : Child Bool :=
  ⟨true, subN (heads CP) (heads CN), subN (heads CN) (heads CP),
    subN (heads CP) (heads CN), subN (heads CN) (heads CP)⟩
noncomputable def kidF (CP CN : List (List Nat)) : Child Bool :=
  ⟨false, subN (heads CN) (heads CP), subN (heads CP) (heads CN),
    subN (heads CN) (heads CP), subN (heads CP) (heads CN)⟩

theorem build_inv : ∀ (x y : Word) (CP CN : List (List Nat)) (acc : Acc),
    x.length = y.length → CP.length = CN.length →
    ∃ (new : List (Level Bool)) (ks : List (Child Bool)),
      (build (posW x y) (negW x y) CP CN acc).lv = new ++ acc.lv ∧ Choice new ks ∧
      (ks.map Child.tag).reverse = zbits x y ∧
      ∀ r, ((get (build (posW x y) (negW x y) CP CN acc).zp r : Nat) : Int) -
          ((get (build (posW x y) (negW x y) CP CN acc).zn r : Nat) : Int) + net ks r =
        ((get acc.zp r : Nat) : Int) - ((get acc.zn r : Nat) : Int) +
          2 * (msum (mW x y) (CP.getD r []) - msum (mW x y) (CN.getD r []))
  | [], [], CP, CN, acc, _, _ => by
    refine ⟨[], [], rfl, trivial, rfl, fun r => ?_⟩
    show _ = _ + 2 * (msum [] _ - msum [] _)
    simp [net, msum]; rfl
  | [], _ :: _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, h, _ => by simp at h
  | a :: x, b :: y, CP, CN, acc, hl, hc => by
    have hl' : x.length = y.length := by simpa using hl
    have hc' : (tails CP).length = (tails CN).length := by rw [tails_length, tails_length, hc]
    have hd := subN_diff (heads CP) (heads CN) (by rw [heads_length, heads_length, hc])
    rw [posW_cons, negW_cons, mW_cons]
    cases a <;> cases b
    · -- shared zero
      simp only [Bool.not_false, Bool.and_true, Bool.and_false, Bool.false_and]
      rw [build_ff]
      obtain ⟨new, ks, hlv, hch, htag, hnet⟩ := build_inv x y _ _ _ hl' hc'
      refine ⟨new ++ [⟨cutsOf acc.S, [kidT CP CN, kidF CP CN]⟩], ks ++ [kidF CP CN], ?_, ?_, ?_, ?_⟩
      · rw [hlv]; simp [kidT, kidF]
      · exact Choice_append _ _ _ _ hch ⟨by simp, trivial⟩
      · simp [htag, zbits, kidF]
      · intro r
        have e1 := hnet r
        rw [get_addN, get_addN, tails_getD, tails_getD] at e1
        have e2 := hd r
        rw [get_heads, get_heads] at e2
        rw [net_append, msum_cons', msum_cons']
        simp only [net, kidF, if_false, Bool.false_eq_true]
        push_cast at e1 e2 ⊢
        omega
    · -- x = 0, y = 1
      simp only [Bool.not_false, Bool.and_true, Bool.and_false, Bool.false_and, Bool.true_and]
      rw [build_ft]
      obtain ⟨new, ks, hlv, hch, htag, hnet⟩ := build_inv x y _ _ _ hl' hc'
      refine ⟨new, ks, hlv, hch, by simp [htag, zbits], fun r => ?_⟩
      have e1 := hnet r
      rw [tails_getD, tails_getD] at e1
      rw [msum_cons', msum_cons']
      simp only [if_false, Bool.false_eq_true]
      omega
    · -- x = 1, y = 0
      simp only [Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_and,
        Bool.true_and]
      rw [build_t]
      obtain ⟨new, ks, hlv, hch, htag, hnet⟩ := build_inv x y _ _ _ hl' hc'
      refine ⟨new, ks, hlv, hch, by simp [htag, zbits], fun r => ?_⟩
      have e1 := hnet r
      rw [tails_getD, tails_getD] at e1
      rw [msum_cons', msum_cons']
      simp only [if_false, Bool.false_eq_true]
      omega
    · -- shared one
      simp only [Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_and]
      rw [build_ff]
      obtain ⟨new, ks, hlv, hch, htag, hnet⟩ := build_inv x y _ _ _ hl' hc'
      refine ⟨new ++ [⟨cutsOf acc.S, [kidT CP CN, kidF CP CN]⟩], ks ++ [kidT CP CN], ?_, ?_, ?_, ?_⟩
      · rw [hlv]; simp [kidT, kidF]
      · exact Choice_append _ _ _ _ hch ⟨by simp, trivial⟩
      · simp [htag, zbits, kidT]
      · intro r
        have e1 := hnet r
        rw [get_addN, get_addN, tails_getD, tails_getD] at e1
        have e2 := hd r
        rw [get_heads, get_heads] at e2
        rw [net_append, msum_cons', msum_cons']
        simp only [net, kidT, if_true]
        push_cast at e1 e2 ⊢
        omega

/-! ## Soundness of one row -/

def acc0 : Acc := ⟨[], [0, 0, 0, 0, 0, 0], [], []⟩

theorem leaf_sound {p q : List Bool} (hrow : leafC p q = true) {x y : Word}
    (lx : x.length = 48) (ly : y.length = 48) (hp : posW x y = p) (hq : negW x y = q)
    (h : EqualDeck 7 x y) : (x, y) ∈ pairs ∨ (y, x) ∈ pairs := by
  subst hp hq
  have hl : x.length = y.length := lx.trans ly.symm
  obtain ⟨hFl, hF⟩ := forms_sem x y hl (by omega)
  have hm : mkComp (posW x y) (negW x y) =
      (addN (dbl ((forms (posW x y) (negW x y)).map Form.kp))
          (build (posW x y) (negW x y) ((forms (posW x y) (negW x y)).map Form.cp)
            ((forms (posW x y) (negW x y)).map Form.cn) acc0).zp,
        addN (dbl ((forms (posW x y) (negW x y)).map Form.kn))
          (build (posW x y) (negW x y) ((forms (posW x y) (negW x y)).map Form.cp)
            ((forms (posW x y) (negW x y)).map Form.cn) acc0).zn,
        (build (posW x y) (negW x y) ((forms (posW x y) (negW x y)).map Form.cp)
            ((forms (posW x y) (negW x y)).map Form.cn) acc0).lv) := rfl
  unfold leafC at hrow
  rw [hm, band_eq, Bool.and_eq_true] at hrow
  obtain ⟨hv, hc⟩ := hrow
  obtain ⟨new, ks, hlv, hch, htag, hnet⟩ :=
    build_inv x y ((forms (posW x y) (negW x y)).map Form.cp) ((forms (posW x y) (negW x y)).map Form.cn)
      acc0 hl (by simp)
  have hlv' : (build (posW x y) (negW x y) ((forms (posW x y) (negW x y)).map Form.cp)
      ((forms (posW x y) (negW x y)).map Form.cn) acc0).lv = new := by rw [hlv]; simp [acc0]
  simp only [] at hv hc
  rw [hlv'] at hv hc
  have valid := validB_sound new hv
  -- every two-slot difference vanishes
  have hz : ∀ r, fval (mW x y) ((forms (posW x y) (negW x y)).getD r zeroForm) = 0 := by
    intro r
    by_cases hr : r < 6
    · rw [← hF r hr, two_deck h r (by omega)]; omega
    · rw [getD_out _ _ _ (by omega)]
      show (0 : Int) - 0 + msum (mW x y) [] - msum (mW x y) [] = 0
      rw [msum_nil_right]; rfl
  have zero : eqN (stP (addN (dbl ((forms (posW x y) (negW x y)).map Form.kp))
          (build (posW x y) (negW x y) ((forms (posW x y) (negW x y)).map Form.cp)
            ((forms (posW x y) (negW x y)).map Form.cn) acc0).zp) ks)
      (stN (addN (dbl ((forms (posW x y) (negW x y)).map Form.kn))
          (build (posW x y) (negW x y) ((forms (posW x y) (negW x y)).map Form.cp)
            ((forms (posW x y) (negW x y)).map Form.cn) acc0).zn) ks) = true := by
    rw [eqN_iff]
    intro r
    have e := st_net r ks
      (addN (dbl ((forms (posW x y) (negW x y)).map Form.kp))
          (build (posW x y) (negW x y) ((forms (posW x y) (negW x y)).map Form.cp)
            ((forms (posW x y) (negW x y)).map Form.cn) acc0).zp)
      (addN (dbl ((forms (posW x y) (negW x y)).map Form.kn))
          (build (posW x y) (negW x y) ((forms (posW x y) (negW x y)).map Form.cp)
            ((forms (posW x y) (negW x y)).map Form.cn) acc0).zn)
    have n := hnet r
    have z := hz r
    have gd : ∀ (l : List Nat) (r : Nat), get (dbl l) r = get l r + get l r := fun l r => get_addN l l r
    simp only [get_addN, gd] at e
    have gkp : get ((forms (posW x y) (negW x y)).map Form.kp) r =
        ((forms (posW x y) (negW x y)).getD r zeroForm).kp :=
      getD_map_gen Form.kp zeroForm _ r
    have gkn : get ((forms (posW x y) (negW x y)).map Form.kn) r =
        ((forms (posW x y) (negW x y)).getD r zeroForm).kn :=
      getD_map_gen Form.kn zeroForm _ r
    have gcp : ((forms (posW x y) (negW x y)).map Form.cp).getD r [] =
        ((forms (posW x y) (negW x y)).getD r zeroForm).cp :=
      getD_map_gen Form.cp zeroForm _ r
    have gcn : ((forms (posW x y) (negW x y)).map Form.cn).getD r [] =
        ((forms (posW x y) (negW x y)).getD r zeroForm).cn :=
      getD_map_gen Form.cn zeroForm _ r
    rw [gkp, gkn] at e
    rw [gcp, gcn] at n
    unfold fval at z
    have z1 : get acc0.zp r = 0 := rfl
    have z2 : get acc0.zn r = 0 := rfl
    rw [z1, z2] at n
    push_cast at e n
    omega
  have b := check_sound (baseC (posW x y) (negW x y)) new ks valid hch _ _ [] zero hc
  unfold baseC at b
  rw [zero, tagsOf_eq, List.append_nil, htag, rebuild_eq x y hl] at b
  simp only [bor_eq, bnot_eq, Bool.not_true, Bool.false_or] at b
  simp only [pairOK, decide_eq_true_eq] at b
  exact b

end SevenDeck.Order7P

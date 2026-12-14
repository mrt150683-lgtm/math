/-!
A generic, kernel-oriented depth-first search over a box of choices with
linear pruning, together with its soundness theorem.

Every integer is represented by a pair of natural numbers (p, n) whose value
is p - n, so the inner loop only uses kernel-accelerated `Nat` operations.
The searched functions are written with raw recursors (`List.rec`,
`Nat.casesOn`, `Bool.rec`), because the kernel evaluates those much faster
than functions compiled through `brecOn`. They are therefore
`noncomputable`: they are only ever evaluated by the kernel (`decide +kernel`),
never by compiled code, so no native code enters any proof.

Nothing in this file is specific to decks. Soundness (`check_sound`) states:
if `check` returns `true`, every admissible choice of one child per level
whose final state is zero reaches the leaf test `base`, and that test is true.
Pruning is justified only by the hypothesis `Valid`, which is itself checked
by the Boolean function `validB` (`validB_sound`).
-/

noncomputable section

namespace SevenDeck.Box

universe u

/-! ## Strictness helpers -/

/-- Force a natural number to a literal before continuing. -/
@[reducible] def fN {α : Sort u} (x : Nat) (k : Nat → α) : α :=
  Nat.casesOn (motive := fun _ => α) x (k 0) (fun m => k (Nat.succ m))

theorem fN_eq {α : Sort u} (x : Nat) (k : Nat → α) : fN x k = k x := by
  cases x <;> rfl

/-- Force every entry of a list. -/
def fLN {α : Sort u} (l : List Nat) : (List Nat → α) → α :=
  List.rec (motive := fun _ => (List Nat → α) → α) (fun k => k [])
    (fun a _ ih k => fN a (fun a' => ih (fun as' => k (a' :: as')))) l

theorem fLN_eq {α : Sort u} (l : List Nat) (k : List Nat → α) : fLN l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons a as ih =>
    show fN a (fun a' => fLN as (fun as' => k (a' :: as'))) = k (a :: as)
    rw [fN_eq, ih]

/-! ## Boolean and list primitives -/

def band (a b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) false b a
def bor (a b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) b true a
def bnot (a : Bool) : Bool := Bool.rec (motive := fun _ => Bool) true false a

@[simp] theorem band_eq (a b : Bool) : band a b = (a && b) := by cases a <;> rfl
@[simp] theorem bor_eq (a b : Bool) : bor a b = (a || b) := by cases a <;> rfl
@[simp] theorem bnot_eq (a : Bool) : bnot a = !a := by cases a <;> rfl

/-- Dot product; the shorter list is padded with zeros. -/
def dotN (l : List Nat) : List Nat → Nat :=
  List.rec (motive := fun _ => List Nat → Nat) (fun _ => 0)
    (fun a _ ih m => List.casesOn (motive := fun _ => Nat) m 0
      (fun b bs => Nat.add (Nat.mul a b) (ih bs))) l

/-- Entrywise sum; the shorter list is padded with zeros. -/
def addN (l : List Nat) : List Nat → List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun m => m)
    (fun a as ih m => List.casesOn (motive := fun _ => List Nat) m (a :: as)
      (fun b bs => Nat.add a b :: ih bs)) l

def allZero (l : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun a _ ih => band (Nat.beq a 0) ih) l

/-- Entrywise equality; the shorter list is padded with zeros. -/
def eqN (l : List Nat) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun m => allZero m)
    (fun a as ih m => List.casesOn (motive := fun _ => Bool) m (allZero (a :: as))
      (fun b bs => band (Nat.beq a b) (ih bs))) l

/-- Entry r, zero beyond the end. -/
def get (l : List Nat) (r : Nat) : Nat := l.getD r 0

theorem beq_iff (a b : Nat) : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

@[simp] theorem get_nil (r : Nat) : get [] r = 0 := rfl
@[simp] theorem get_cons_zero (a : Nat) (l : List Nat) : get (a :: l) 0 = a := rfl
@[simp] theorem get_cons_succ (a : Nat) (l : List Nat) (r : Nat) :
    get (a :: l) (r+1) = get l r := rfl

theorem dotN_nil (m : List Nat) : dotN [] m = 0 := rfl
theorem dotN_nil_right (l : List Nat) : dotN l [] = 0 := by cases l <;> rfl
theorem dotN_cons (a b : Nat) (as bs : List Nat) :
    dotN (a :: as) (b :: bs) = a * b + dotN as bs := rfl
theorem addN_nil (m : List Nat) : addN [] m = m := rfl
theorem addN_nil_right (l : List Nat) : addN l [] = l := by cases l <;> rfl
theorem addN_cons (a b : Nat) (as bs : List Nat) :
    addN (a :: as) (b :: bs) = (a + b) :: addN as bs := rfl

theorem get_addN (l m : List Nat) (r : Nat) : get (addN l m) r = get l r + get m r := by
  induction l generalizing m r with
  | nil => simp [addN_nil]
  | cons a as ih =>
    cases m with
    | nil => simp [addN_nil_right]
    | cons b bs =>
      rw [addN_cons]
      cases r with
      | zero => simp
      | succ r => simp [ih]

theorem allZero_iff (l : List Nat) : allZero l = true ↔ ∀ r, get l r = 0 := by
  induction l with
  | nil => simp [allZero]
  | cons a as ih =>
    show band (Nat.beq a 0) (allZero as) = true ↔ _
    rw [band_eq, Bool.and_eq_true, ih, beq_iff]
    constructor
    · rintro ⟨h0, h⟩ r
      cases r with
      | zero => simpa using h0
      | succ r => simpa using h r
    · intro h
      exact ⟨by simpa using h 0, fun r => by simpa using h (r+1)⟩

theorem eqN_iff (l m : List Nat) : eqN l m = true ↔ ∀ r, get l r = get m r := by
  induction l generalizing m with
  | nil =>
    show allZero m = true ↔ _
    rw [allZero_iff]
    exact ⟨fun h r => by simp [h r], fun h r => by simp [← h r]⟩
  | cons a as ih =>
    cases m with
    | nil =>
      show allZero (a :: as) = true ↔ _
      rw [allZero_iff]
      exact ⟨fun h r => by simp [h r], fun h r => by simp [h r]⟩
    | cons b bs =>
      show band (Nat.beq a b) (eqN as bs) = true ↔ _
      rw [band_eq, Bool.and_eq_true, ih, beq_iff]
      constructor
      · rintro ⟨h0, h⟩ r
        cases r with
        | zero => simpa using h0
        | succ r => simpa using h r
      · intro h
        exact ⟨by simpa using h 0, fun r => by simpa using h (r+1)⟩

theorem dotN_addN (w a b : List Nat) : dotN w (addN a b) = dotN w a + dotN w b := by
  induction w generalizing a b with
  | nil => rfl
  | cons c cs ih =>
    cases a with
    | nil => rw [addN_nil, dotN_nil_right, Nat.zero_add]
    | cons x xs =>
      cases b with
      | nil => rw [addN_nil_right, dotN_nil_right, Nat.add_zero]
      | cons y ys =>
        rw [addN_cons, dotN_cons, dotN_cons, dotN_cons, ih, Nat.mul_add]
        omega

theorem dotN_congr (w : List Nat) {a b : List Nat} (h : ∀ r, get a r = get b r) :
    dotN w a = dotN w b := by
  induction w generalizing a b with
  | nil => rfl
  | cons c cs ih =>
    have tail : ∀ l : List Nat, dotN (c :: cs) l = c * get l 0 + dotN cs l.tail := by
      intro l
      cases l with
      | nil => simp [dotN_nil_right]
      | cons x xs => rfl
    have gt : ∀ (l : List Nat) (r : Nat), get l.tail r = get l (r+1) := by
      intro l r; cases l <;> rfl
    rw [tail, tail, h 0, ih (a := a.tail) (b := b.tail)]
    intro r
    rw [gt, gt]
    exact h (r+1)

/-! ## Search data -/

/-- A linear cut: weight vector wp - wn and a bound on the remaining part. -/
structure Cut where
  wp : List Nat
  wn : List Nat
  lim : Nat
deriving DecidableEq

/-- A child: a tag recorded on the path, its change dp - dn of the state,
and precomputed changes cp - cn of the cut values of its level. -/
structure Child (α : Type) where
  tag : α
  dp : List Nat
  dn : List Nat
  cp : List Nat
  cn : List Nat
deriving DecidableEq

structure Level (α : Type) where
  cuts : List Cut
  kids : List (Child α)

variable {α : Type}

/-- Positive parts of the cut values of the state (sp, sn). -/
def cutP (sp sn : List Nat) (cs : List Cut) : List Nat :=
  List.rec (motive := fun _ => List Nat) []
    (fun c _ ih => Nat.add (dotN c.wp sp) (dotN c.wn sn) :: ih) cs

/-- Negative parts of the cut values of the state (sp, sn). -/
def cutN (sp sn : List Nat) (cs : List Cut) : List Nat :=
  List.rec (motive := fun _ => List Nat) []
    (fun c _ ih => Nat.add (dotN c.wp sn) (dotN c.wn sp) :: ih) cs

/-- Every cut keeps |(a + p) - (b + q)| ≤ lim. Missing entries do not prune. -/
def okCuts (cs : List Cut) : List Nat → List Nat → List Nat → List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → List Nat → List Nat → List Nat → Bool)
    (fun _ _ _ _ => true)
    (fun c _ ih as bs ps qs =>
      List.casesOn (motive := fun _ => Bool) as true fun a as =>
      List.casesOn (motive := fun _ => Bool) bs true fun b bs =>
      List.casesOn (motive := fun _ => Bool) ps true fun p ps =>
      List.casesOn (motive := fun _ => Bool) qs true fun q qs =>
      band (Nat.ble (Nat.add a p) (Nat.add (Nat.add b q) c.lim))
        (band (Nat.ble (Nat.add b q) (Nat.add (Nat.add a p) c.lim)) (ih as bs ps qs))) cs

/-- Loop over the children of one level. -/
def kids (cuts : List Cut) (rec : List Nat → List Nat → List α → Bool)
    (ap an sp sn : List Nat) (path : List α) (cs : List (Child α)) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun c _ ih => band (bor (bnot (okCuts cuts ap an c.cp c.cn))
        (fLN (addN sp c.dp) fun sp' => fLN (addN sn c.dn) fun sn' =>
          rec sp' sn' (c.tag :: path))) ih) cs

/-- The search. `base` is evaluated on every unpruned leaf. -/
def check (base : List Nat → List Nat → List α → Bool) (Ls : List (Level α)) :
    List Nat → List Nat → List α → Bool :=
  List.rec (motive := fun _ => List Nat → List Nat → List α → Bool)
    (fun sp sn path => base sp sn path)
    (fun L _ ih sp sn path =>
      fLN (cutP sp sn L.cuts) fun ap => fLN (cutN sp sn L.cuts) fun an =>
      kids L.cuts ih ap an sp sn path L.kids) Ls

theorem check_nil (base : List Nat → List Nat → List α → Bool) (sp sn : List Nat)
    (path : List α) : check base [] sp sn path = base sp sn path := rfl

theorem check_cons (base : List Nat → List Nat → List α → Bool) (L : Level α)
    (Ls : List (Level α)) (sp sn : List Nat) (path : List α) :
    check base (L :: Ls) sp sn path =
      kids L.cuts (check base Ls) (cutP sp sn L.cuts) (cutN sp sn L.cuts) sp sn path L.kids := by
  show fLN (cutP sp sn L.cuts) (fun ap => fLN (cutN sp sn L.cuts) fun an =>
      kids L.cuts (check base Ls) ap an sp sn path L.kids) = _
  rw [fLN_eq, fLN_eq]

theorem kids_cons (cuts : List Cut) (rec : List Nat → List Nat → List α → Bool)
    (ap an sp sn : List Nat) (path : List α) (c : Child α) (cs : List (Child α)) :
    kids cuts rec ap an sp sn path (c :: cs) =
      ((!(okCuts cuts ap an c.cp c.cn) || rec (addN sp c.dp) (addN sn c.dn) (c.tag :: path))
        && kids cuts rec ap an sp sn path cs) := by
  show band (bor (bnot (okCuts cuts ap an c.cp c.cn))
      (fLN (addN sp c.dp) fun sp' => fLN (addN sn c.dn) fun sn' => rec sp' sn' (c.tag :: path)))
      (kids cuts rec ap an sp sn path cs) = _
  rw [fLN_eq, fLN_eq, band_eq, bor_eq, bnot_eq]

theorem kids_mem {cuts : List Cut} {rec : List Nat → List Nat → List α → Bool}
    {ap an sp sn : List Nat} {path : List α} {cs : List (Child α)}
    (h : kids cuts rec ap an sp sn path cs = true) {c : Child α} (hc : c ∈ cs)
    (ok : okCuts cuts ap an c.cp c.cn = true) :
    rec (addN sp c.dp) (addN sn c.dn) (c.tag :: path) = true := by
  induction cs with
  | nil => cases hc
  | cons d ds ih =>
    rw [kids_cons] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    rcases List.mem_cons.mp hc with rfl | hc
    · rcases h.1 with bad | good
      · rw [ok] at bad; cases bad
      · exact good
    · exact ih h.2 hc

/-! ## Composition and monotonicity in the leaf test -/

theorem check_append (base : List Nat → List Nat → List α → Bool) (A B : List (Level α)) :
    ∀ sp sn path, check base (A ++ B) sp sn path = check (check base B) A sp sn path := by
  induction A with
  | nil => intro sp sn path; rfl
  | cons L A ih =>
    intro sp sn path
    rw [List.cons_append, check_cons, check_cons]
    have : check base (A ++ B) = check (check base B) A := by
      funext sp sn path; exact ih sp sn path
    rw [this]

theorem kids_mono {cuts : List Cut} {r1 r2 : List Nat → List Nat → List α → Bool}
    (hr : ∀ sp sn path, r1 sp sn path = true → r2 sp sn path = true)
    {ap an sp sn : List Nat} {path : List α} {cs : List (Child α)}
    (h : kids cuts r1 ap an sp sn path cs = true) : kids cuts r2 ap an sp sn path cs = true := by
  induction cs with
  | nil => rfl
  | cons d ds ih =>
    rw [kids_cons] at h ⊢
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    refine ⟨?_, ih h.2⟩
    rcases h.1 with bad | good
    · exact Or.inl bad
    · exact Or.inr (hr _ _ _ good)

theorem check_mono {b1 b2 : List Nat → List Nat → List α → Bool}
    (hb : ∀ sp sn path, b1 sp sn path = true → b2 sp sn path = true) (Ls : List (Level α)) :
    ∀ sp sn path, check b1 Ls sp sn path = true → check b2 Ls sp sn path = true := by
  induction Ls with
  | nil => exact hb
  | cons L Ls ih =>
    intro sp sn path h
    rw [check_cons] at h ⊢
    exact kids_mono ih h

/-! ## Semantics -/

/-- The value of a cut on the state (sp, sn). -/
def F (c : Cut) (sp sn : List Nat) : Int :=
  ((dotN c.wp sp + dotN c.wn sn : Nat) : Int) - ((dotN c.wp sn + dotN c.wn sp : Nat) : Int)

theorem F_add (c : Cut) (sp sn a b : List Nat) :
    F c (addN sp a) (addN sn b) = F c sp sn + F c a b := by
  unfold F
  rw [dotN_addN, dotN_addN, dotN_addN, dotN_addN]
  omega

theorem F_zero (c : Cut) {sp sn : List Nat} (h : eqN sp sn = true) : F c sp sn = 0 := by
  have e := (eqN_iff sp sn).mp h
  unfold F
  rw [dotN_congr c.wp e, dotN_congr c.wn e]
  omega

/-- One child per level. -/
def Choice : List (Level α) → List (Child α) → Prop
  | [], [] => True
  | L :: Ls, k :: ks => k ∈ L.kids ∧ Choice Ls ks
  | _, _ => False

/-- States and path after following a list of children. -/
def stP (sp : List Nat) (ks : List (Child α)) : List Nat := ks.foldl (fun s k => addN s k.dp) sp
def stN (sn : List Nat) (ks : List (Child α)) : List Nat := ks.foldl (fun s k => addN s k.dn) sn
def tagsOf (path : List α) (ks : List (Child α)) : List α := ks.foldl (fun p k => k.tag :: p) path

/-- Sum of the cut values of the children. -/
def Fsum (c : Cut) : List (Child α) → Int
  | [] => 0
  | k :: ks => F c k.dp k.dn + Fsum c ks

theorem F_st (c : Cut) (ks : List (Child α)) :
    ∀ sp sn, F c (stP sp ks) (stN sn ks) = F c sp sn + Fsum c ks := by
  induction ks with
  | nil => intro sp sn; simp [stP, stN, Fsum]
  | cons k ks ih =>
    intro sp sn
    show F c (stP (addN sp k.dp) ks) (stN (addN sn k.dn) ks) = _
    rw [ih, F_add, Fsum]
    omega

/-- The precomputed cut changes of a child agree with its state change. -/
def kidOK : List Cut → List Nat → List Nat → List Nat → List Nat → Bool
  | c :: cs, p :: ps, q :: qs, dp, dn =>
      (p + (dotN c.wp dn + dotN c.wn dp) == q + (dotN c.wp dp + dotN c.wn dn)) &&
        kidOK cs ps qs dp dn
  | _, _, _, _, _ => true

/-- Admissible levels: correct precomputed cut changes, and every cut bound
covers every choice in the remaining levels. -/
def Valid : List (Level α) → Prop
  | [] => True
  | L :: Ls =>
      (∀ k ∈ L.kids, kidOK L.cuts k.cp k.cn k.dp k.dn = true) ∧
      (∀ c ∈ L.cuts, ∀ ks, Choice Ls ks → (Fsum c ks).natAbs ≤ c.lim) ∧
      Valid Ls

theorem okCuts_of (sp sn dp dn : List Nat) :
    ∀ (cuts : List Cut) (cp cn : List Nat), kidOK cuts cp cn dp dn = true →
    (∀ c ∈ cuts, (F c (addN sp dp) (addN sn dn)).natAbs ≤ c.lim) →
    okCuts cuts (cutP sp sn cuts) (cutN sp sn cuts) cp cn = true := by
  intro cuts
  induction cuts with
  | nil => intro _ _ _ _; rfl
  | cons c cs ih =>
    intro cp cn hk hb
    cases cp with
    | nil => rfl
    | cons p ps =>
      cases cn with
      | nil => rfl
      | cons q qs =>
        simp only [kidOK, Bool.and_eq_true, beq_iff_eq] at hk
        have hc := hb c List.mem_cons_self
        rw [F_add] at hc
        unfold F at hc
        have rest := ih ps qs hk.2 (fun c' hc' => hb c' (List.mem_cons_of_mem _ hc'))
        show band (Nat.ble (Nat.add (Nat.add (dotN c.wp sp) (dotN c.wn sn)) p)
            (Nat.add (Nat.add (Nat.add (dotN c.wp sn) (dotN c.wn sp)) q) c.lim))
          (band (Nat.ble (Nat.add (Nat.add (dotN c.wp sn) (dotN c.wn sp)) q)
            (Nat.add (Nat.add (Nat.add (dotN c.wp sp) (dotN c.wn sn)) p) c.lim))
            (okCuts cs (cutP sp sn cs) (cutN sp sn cs) ps qs)) = true
        rw [rest, band_eq, band_eq, Bool.and_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]
        have h1 := hk.1
        simp only [Nat.add_eq] at *
        omega

/-- Soundness of the search. -/
theorem check_sound (base : List Nat → List Nat → List α → Bool) :
    ∀ (Ls : List (Level α)) (ks : List (Child α)), Valid Ls → Choice Ls ks →
    ∀ sp sn path, eqN (stP sp ks) (stN sn ks) = true →
    check base Ls sp sn path = true →
    base (stP sp ks) (stN sn ks) (tagsOf path ks) = true := by
  intro Ls
  induction Ls with
  | nil =>
    intro ks _ hc sp sn path _ h
    cases ks with
    | nil => exact h
    | cons => exact hc.elim
  | cons L Ls ih =>
    intro ks hv hc sp sn path hz h
    cases ks with
    | nil => exact hc.elim
    | cons k ks =>
      obtain ⟨hmem, hc⟩ := hc
      obtain ⟨hkid, hlim, hv⟩ := hv
      rw [check_cons] at h
      have ok : okCuts L.cuts (cutP sp sn L.cuts) (cutN sp sn L.cuts) k.cp k.cn = true := by
        apply okCuts_of sp sn k.dp k.dn L.cuts k.cp k.cn (hkid k hmem)
        intro c hcut
        have z := F_zero c hz
        have st := F_st c ks (addN sp k.dp) (addN sn k.dn)
        have e : F c (stP sp (k :: ks)) (stN sn (k :: ks)) =
            F c (stP (addN sp k.dp) ks) (stN (addN sn k.dn) ks) := rfl
        have b := hlim c hcut ks hc
        omega
      exact ih ks hv hc (addN sp k.dp) (addN sn k.dn) (k.tag :: path) hz (kids_mem h hmem ok)

/-! ## Checking `Valid` by computation -/

/-- |F c k| computed with natural numbers. -/
def absF (c : Cut) (k : Child α) : Nat :=
  (dotN c.wp k.dp + dotN c.wn k.dn - (dotN c.wp k.dn + dotN c.wn k.dp)) +
  (dotN c.wp k.dn + dotN c.wn k.dp - (dotN c.wp k.dp + dotN c.wn k.dn))

theorem absF_eq (c : Cut) (k : Child α) : absF c k = (F c k.dp k.dn).natAbs := by
  unfold absF F; omega

def maxAbs (c : Cut) : List (Child α) → Nat
  | [] => 0
  | k :: ks => max (absF c k) (maxAbs c ks)

def need (c : Cut) : List (Level α) → Nat
  | [] => 0
  | L :: Ls => maxAbs c L.kids + need c Ls

def validB : List (Level α) → Bool
  | [] => true
  | L :: Ls =>
      L.kids.all (fun k => kidOK L.cuts k.cp k.cn k.dp k.dn) &&
      L.cuts.all (fun c => decide (need c Ls ≤ c.lim)) && validB Ls

theorem le_maxAbs (c : Cut) {ks : List (Child α)} {k : Child α} (h : k ∈ ks) :
    absF c k ≤ maxAbs c ks := by
  induction ks with
  | nil => cases h
  | cons d ds ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp only [maxAbs]; omega
    · have := ih h; simp only [maxAbs]; omega

theorem Fsum_le_need (c : Cut) :
    ∀ (Ls : List (Level α)) (ks : List (Child α)), Choice Ls ks → (Fsum c ks).natAbs ≤ need c Ls := by
  intro Ls
  induction Ls with
  | nil => intro ks hc; cases ks with
    | nil => simp [Fsum]
    | cons => exact hc.elim
  | cons L Ls ih =>
    intro ks hc
    cases ks with
    | nil => exact hc.elim
    | cons k ks =>
      have h1 := le_maxAbs c hc.1
      rw [absF_eq] at h1
      have h2 := ih ks hc.2
      have h3 := Int.natAbs_add_le (F c k.dp k.dn) (Fsum c ks)
      simp only [Fsum, need]
      omega

theorem validB_sound : ∀ Ls : List (Level α), validB Ls = true → Valid Ls := by
  intro Ls
  induction Ls with
  | nil => intro; trivial
  | cons L Ls ih =>
    intro h
    simp only [validB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    refine ⟨h.1.1, ?_, ih h.2⟩
    intro c hc ks hks
    exact Nat.le_trans (Fsum_le_need c Ls ks hks) (h.1.2 c hc)

/-! ## Sub-levels: fewer children, same cuts -/

def Sub : List (Level α) → List (Level α) → Prop
  | [], [] => True
  | L :: Ls, M :: Ms => L.cuts = M.cuts ∧ (∀ k ∈ L.kids, k ∈ M.kids) ∧ Sub Ls Ms
  | _, _ => False

theorem Choice_sub : ∀ (Ls Ms : List (Level α)) (ks : List (Child α)),
    Sub Ls Ms → Choice Ls ks → Choice Ms ks := by
  intro Ls
  induction Ls with
  | nil => intro Ms ks hs hc; cases Ms with
    | nil => exact hc
    | cons => exact hs.elim
  | cons L Ls ih =>
    intro Ms ks hs hc
    cases Ms with
    | nil => exact hs.elim
    | cons M Ms =>
      cases ks with
      | nil => exact hc.elim
      | cons k ks => exact ⟨hs.2.1 k hc.1, ih Ms ks hs.2.2 hc.2⟩

theorem Valid_sub : ∀ (Ls Ms : List (Level α)), Sub Ls Ms → Valid Ms → Valid Ls := by
  intro Ls
  induction Ls with
  | nil => intro _ _ _; trivial
  | cons L Ls ih =>
    intro Ms hs hv
    cases Ms with
    | nil => exact hs.elim
    | cons M Ms =>
      obtain ⟨hcuts, hkids, hs⟩ := hs
      obtain ⟨vk, vl, vv⟩ := hv
      refine ⟨fun k hk => hcuts ▸ vk k (hkids k hk), fun c hc ks hks => ?_, ih Ms hs vv⟩
      exact vl c (hcuts ▸ hc) ks (Choice_sub Ls Ms ks hs hks)

end SevenDeck.Box

namespace SevenDeck.Box

/-! ## Splitting one search into many kernel checks -/

/-- Membership of a state-and-path triple in a list, by decidable equality. -/
def memB {α : Type} [DecidableEq α] (rs : List (List Nat × List Nat × List α))
    (sp sn : List Nat) (path : List α) : Bool :=
  rs.any (fun r => decide (r = (sp, sn, path)))

theorem memB_sound {α : Type} [DecidableEq α] {rs : List (List Nat × List Nat × List α)}
    {sp sn : List Nat} {path : List α} (h : memB rs sp sn path = true) : (sp, sn, path) ∈ rs := by
  unfold memB at h
  rw [List.any_eq_true] at h
  obtain ⟨r, hr, e⟩ := h
  rw [decide_eq_true_eq] at e
  exact e ▸ hr

/-- A list of facts, one per element. -/
def Forall {β : Type} (P : β → Prop) : List β → Prop
  | [] => True
  | b :: bs => P b ∧ Forall P bs

theorem Forall_mem {β : Type} {P : β → Prop} : ∀ {l : List β}, Forall P l → ∀ b ∈ l, P b
  | [], _, _, hb => by cases hb
  | c :: cs, h, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h.1
    · exact Forall_mem h.2 b hb

/-- Check one level in the kernel; every child listed in `heavy` is
discharged by a separate fact, every other child is searched in place. -/
theorem composeDrop {α : Type} [DecidableEq α] {base : List Nat → List Nat → List α → Bool}
    (Ls : List (Level α)) (d : Nat) (hd : d < Ls.length)
    (heavy : List (List Nat × List Nat × List α)) {sp sn : List Nat} {path : List α}
    (top : check (fun a b c => memB heavy a b c || check base (Ls.drop (d+1)) a b c)
      [Ls[d]] sp sn path = true)
    (all : Forall (fun r => check base (Ls.drop (d+1)) r.1 r.2.1 r.2.2 = true) heavy) :
    check base (Ls.drop d) sp sn path = true := by
  rw [List.drop_eq_getElem_cons hd, check_cons]
  rw [check_cons] at top
  refine kids_mono ?_ top
  intro a b c h
  rw [check_nil] at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · exact Forall_mem all _ (memB_sound h)
  · exact h

end SevenDeck.Box

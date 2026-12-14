import Transport

/- Connectivity in the actual integer plane. The cutoff b is a squared
   Euclidean distance. A Walk is a finite derivation built from actual
   bonds, with no identification of vertices modulo the periods. -/
namespace CrystalPDD.Bridge

abbrev Point := Int × Int

def Site (f : Int → Nat) (p : Point) : Prop :=
  f p.1 = 1 ∧ p.2 % 14 = (4 * p.1) % 14

def sqDist (p q : Point) : Int :=
  (q.1 - p.1) * (q.1 - p.1) + (q.2 - p.2) * (q.2 - p.2)

def Bond (f : Int → Nat) (b : Int) (p q : Point) : Prop :=
  Site f p ∧ Site f q ∧ 0 < sqDist p q ∧ sqDist p q ≤ b

instance (f : Int → Nat) (p : Point) : Decidable (Site f p) := by
  unfold Site
  infer_instance

instance (f : Int → Nat) (b : Int) (p q : Point) : Decidable (Bond f b p q) := by
  unfold Bond
  infer_instance

inductive Walk (f : Int → Nat) (b : Int) : Point → Point → Prop where
  | stay {p} (hp : Site f p) : Walk f b p p
  | edge {p q} (h : Bond f b p q) : Walk f b p q
  | reverse {p q} (h : Walk f b p q) : Walk f b q p
  | join {p q r} (h : Walk f b p q) (g : Walk f b q r) : Walk f b p r

def Connected (f : Int → Nat) (b : Int) : Prop :=
  ∀ p q : Point, Site f p → Site f q → Walk f b p q

variable {f : Int → Nat} {b c : Int} {p q : Point}

theorem Walk.ends (h : Walk f b p q) : Site f p ∧ Site f q := by
  induction h with
  | stay hp => exact ⟨hp, hp⟩
  | edge e => exact ⟨e.1, e.2.1⟩
  | reverse _ ih => exact ih.symm
  | join _ _ ih ig => exact ⟨ih.1, ig.2⟩

theorem Walk.mono (h : Walk f b p q) (hbc : b ≤ c) : Walk f c p q := by
  induction h with
  | stay hp => exact .stay hp
  | edge e => exact .edge ⟨e.1, e.2.1, e.2.2.1, Int.le_trans e.2.2.2 hbc⟩
  | reverse _ ih => exact ih.reverse
  | join _ _ ih ig => exact ih.join ig

def shift (i j : Int) (p : Point) : Point := (p.1 + 84 * i, p.2 + 14 * j)

def Periodic (f : Int → Nat) : Prop := ∀ x i : Int, f (x + 84 * i) = f x

private theorem periodS : Periodic S := by
  intro x i
  unfold S evenLayer oddLayer
  rw [show (x + 84 * i) % 12 = x % 12 by omega,
      show (x + 84 * i) % 14 = x % 14 by omega]

private theorem periodT : Periodic T := by
  intro x i
  unfold T evenLayer oddLayer
  rw [show (x + 84 * i) % 12 = x % 12 by omega,
      show (-(x + 84 * i)) % 14 = (-x) % 14 by omega]

theorem Site.shifted (h : Site f p) (hf : Periodic f) (i j : Int) :
    Site f (shift i j p) := by
  obtain ⟨hx, hy⟩ := h
  unfold Site shift
  dsimp
  rw [hf, hx]
  exact ⟨rfl, by omega⟩

theorem shift_sqDist (p q : Point) (i j : Int) :
    sqDist (shift i j p) (shift i j q) = sqDist p q := by
  simp only [sqDist, shift]
  rw [show q.1 + 84 * i - (p.1 + 84 * i) = q.1 - p.1 by omega,
      show q.2 + 14 * j - (p.2 + 14 * j) = q.2 - p.2 by omega]

theorem Walk.shifted (h : Walk f b p q) (hf : Periodic f) (i j : Int) :
    Walk f b (shift i j p) (shift i j q) := by
  induction h with
  | stay hp => exact .stay (hp.shifted hf i j)
  | edge e =>
    apply Walk.edge
    rw [Bond, shift_sqDist]
    exact ⟨e.1.shifted hf i j, e.2.1.shifted hf i j, e.2.2⟩
  | reverse _ ih => exact ih.reverse
  | join _ _ ih ig => exact ih.join ig

private theorem integer_steps (P : Int → Prop) (hz : P 0)
    (h : ∀ n : Int, P n ↔ P (n + 1)) (n : Int) : P n := by
  have pos (a : Nat) : P a := by
    induction a with
    | zero => exact hz
    | succ a ih => exact (h a).mp ih
  have neg (a : Nat) : P (- (a : Int)) := by
    induction a with
    | zero => simpa using hz
    | succ a ih =>
      apply (h _).mpr
      rw [show -(↑(a+1 : Nat) : Int) + 1 = -(a : Int) by omega]
      exact ih
  cases n with
  | ofNat a => exact pos a
  | negSucc a =>
    rw [Int.negSucc_eq]
    exact neg (a+1)

private theorem vertical (hf : Periodic f) (v : Walk f b (0,0) (0,14)) (j : Int) :
    Walk f b (0,0) (0,14 * j) := by
  apply integer_steps (fun n => Walk f b (0,0) (0,14 * n)) _ _ j
  · simpa using Walk.stay (b := b) v.ends.1
  · intro n
    have g : Walk f b (0,14 * n) (0,14 * (n + 1)) := by
      rw [show 14 * (n + 1) = 14 + 14 * n by omega]
      simpa [shift] using v.shifted hf 0 n
    exact ⟨fun w => w.join g, fun w => w.join g.reverse⟩

private theorem horizontal (hf : Periodic f) (u : Walk f b (0,0) (84,0)) (i : Int) :
    Walk f b (0,0) (84 * i,0) := by
  apply integer_steps (fun n => Walk f b (0,0) (84 * n,0)) _ _ i
  · simpa using Walk.stay (b := b) u.ends.1
  · intro n
    have g : Walk f b (84 * n,0) (84 * (n + 1),0) := by
      rw [show 84 * (n + 1) = 84 + 84 * n by omega]
      simpa [shift] using u.shifted hf n 0
    exact ⟨fun w => w.join g, fun w => w.join g.reverse⟩

/- A finite walk starting at the origin witnesses the winding in height and
   reaches at least one representative of every occupied column in [a,a+84).
   Lists below include repeated vertices. The walk need not be simple. -/
private def checkPath (f : Int → Nat) (b : Int) (p : Point) : List Point → Bool
  | [] => true
  | q :: qs => decide (Bond f b p q) && checkPath f b q qs

private theorem checkPath_sound {xs : List Point}
    (hp : Walk f b (0,0) p) (ok : checkPath f b p xs = true) (mem : q ∈ xs) :
    Walk f b (0,0) q := by
  induction xs generalizing p with
  | nil => simp at mem
  | cons r rs ih =>
    rw [checkPath, Bool.and_eq_true, decide_eq_true_eq] at ok
    have hr := hp.join (.edge ok.1)
    rcases List.mem_cons.mp mem with eq | tail
    · exact eq.symm ▸ hr
    · exact ih hr ok.2 tail

private structure Window (f : Int → Nat) (b a : Int) (xs : List Point) : Prop where
  origin : Site f (0,0)
  path : checkPath f b (0,0) xs = true
  up : (0,14) ∈ xs
  covers : ∀ u : Fin 84, f (a + u.val) = 1 → a + (u.val : Int) ∈ xs.map Prod.fst

private def tourS : List Point :=
  [(1,4), (2,8), (0,14), (2,8), (3,12), (2,8), (1,4),
   (0,0), (7,0), (6,-4), (7,0), (14,0), (15,4), (17,-2),
   (18,2), (17,-2), (15,4), (14,0), (12,6), (14,0), (21,0),
   (24,-2), (26,-8), (24,-2), (31,-2), (30,-6), (29,-10), (30,-6),
   (31,-2), (38,-2), (36,4), (35,0), (36,4), (38,-2), (45,-2),
   (43,4), (42,0), (43,4), (45,-2), (49,0), (48,-4), (49,0),
   (50,4), (57,4), (54,6), (57,4), (59,-2), (60,2), (62,-4),
   (63,0), (62,-4), (60,2), (59,-2), (66,-2), (73,-2), (72,-6),
   (71,-10), (72,-6), (73,-2), (74,2), (73,-2), (77,0), (78,4),
   (77,0), (84,0)]

private def tourT : List Point :=
  [(-7,0), (-10,2), (-17,2), (-24,2), (-31,2), (-35,0), (-42,0),
   (-49,0), (-48,4), (-49,0), (-42,0), (-46,-2), (-42,0), (-45,2),
   (-42,0), (-43,-4), (-42,0), (-35,0), (-36,-4), (-35,0), (-31,2),
   (-34,4), (-31,2), (-30,6), (-31,2), (-29,-4), (-31,2), (-24,2),
   (-22,-4), (-24,2), (-17,2), (-21,0), (-17,2), (-18,-2), (-17,2),
   (-15,-4), (-17,2), (-10,2), (-12,8), (-10,2), (-7,0), (-6,4),
   (-7,0), (0,0), (-3,2), (0,0), (-1,-4), (6,-4), (13,-4),
   (6,-4), (-1,-4), (0,0), (2,-6), (0,0), (7,0), (11,2),
   (12,6), (13,10), (6,10), (-1,10), (0,14), (-1,10), (6,10),
   (13,10), (12,6), (11,2), (18,2), (25,2), (26,6), (30,8),
   (26,6), (25,2), (27,-4), (25,2), (18,2), (11,2), (7,0),
   (14,0), (21,0), (24,-2)]

private theorem tourS_ok : Window S 49 0 tourS := by
  constructor <;> decide +kernel

private theorem tourT_ok : Window T 49 (-53) tourT := by
  constructor <;> decide +kernel

private theorem across_S : Walk S 49 (0,0) (84,0) :=
  checkPath_sound (.stay tourS_ok.origin) tourS_ok.path (by decide +kernel)

private theorem Window.local_reach {xs : List Point} {a : Int}
    (w : Window f b a xs) (hf : Periodic f) (hp : Site f p)
    (lo : a ≤ p.1) (hi : p.1 < a + 84) : Walk f b (0,0) p := by
  let u : Fin 84 := ⟨(p.1 - a).toNat, by omega⟩
  have hu : a + (u.val : Int) = p.1 := by dsimp [u]; omega
  have m := w.covers u (by rw [hu]; exact hp.1)
  rw [hu, List.mem_map] at m
  obtain ⟨q, hq, he⟩ := m
  have g := checkPath_sound (Walk.stay w.origin) w.path hq
  have h := checkPath_sound (Walk.stay w.origin) w.path w.up
  let j := (p.2 - q.2) / 14
  have e : shift 0 j q = p := by
    have hy := hp.2
    have hq' := g.ends.2.2
    apply Prod.ext
    · simp [shift, he]
    · dsimp [shift, j]
      omega
  have t := g.shifted hf 0 j
  rw [e, show shift 0 j (0,0) = (0,14 * j) by simp [shift]] at t
  exact (vertical hf h j).join t

private theorem Window.cell_reach {xs : List Point} {a : Int}
    (w : Window f b a xs) (hf : Periodic f) (hp : Site f p)
    (i : Int) (lo : a + 84 * i ≤ p.1) (hi : p.1 < a + 84 * (i+1)) :
    Walk f b (84 * i,0) p := by
  have g := w.local_reach hf (hp.shifted hf (-i) 0)
    (by dsimp [shift]; omega) (by dsimp [shift]; omega)
  have t := g.shifted hf i 0
  rw [show shift i 0 (0,0) = (84 * i,0) by simp [shift],
      show shift i 0 (shift (-i) 0 p) = p by apply Prod.ext <;> dsimp [shift] <;> omega] at t
  exact t

private theorem Window.connected {xs : List Point} {a : Int}
    (w : Window f b a xs) (hf : Periodic f) (hbc : b ≤ c)
    (right : Walk f c (0,0) (84,0)) : Connected f c := by
  have reach (p : Point) (hp : Site f p) : Walk f c (0,0) p := by
    let i := (p.1 - a) / 84
    have g := w.cell_reach hf hp i (by dsimp [i]; omega) (by dsimp [i]; omega)
    exact (horizontal hf right i).join (g.mono hbc)
  intro p q hp hq
  exact (reach p hp).reverse.join (reach q hq)

/-- The only extra edge needed joins two copies of the 49-cutoff strip. -/
private theorem across_T : Walk T 52 (0,0) (84,0) := by
  have left : Walk T 49 (0,0) (30,8) :=
    tourT_ok.local_reach periodT (by decide) (by decide) (by decide)
  have right : Walk T 49 (84,0) (36,4) :=
    tourT_ok.cell_reach periodT (p := (36,4)) (by decide) 1 (by decide) (by decide)
  have link : Walk T 52 (30,8) (36,4) := .edge (by decide +kernel)
  exact ((left.mono (by decide)).join link).join (right.reverse.mono (by decide))

theorem connected_S : Connected S 49 :=
  tourS_ok.connected periodS (by decide) across_S

theorem connected_T : Connected T 52 :=
  tourT_ok.connected periodT (by decide) across_T

/- A cut is an invariant of every finite walk if no single edge crosses it.
   The inequalities below quantify over all possible height differences. -/
private theorem sq_symm (p q : Point) : sqDist p q = sqDist q p := by
  unfold sqDist
  rw [← Int.neg_sub p.1 q.1, ← Int.neg_sub p.2 q.2, Int.neg_mul_neg, Int.neg_mul_neg]

theorem Bond.reverse (h : Bond f b p q) : Bond f b q p := by
  rw [Bond, sq_symm]
  exact ⟨h.2.1, h.1, h.2.2⟩

private theorem no_cross {u : Int}
    (cut : ∀ r s, Bond f b r s → r.1 ≤ u → u < s.1 → False)
    (h : Walk f b p q) : p.1 ≤ u ↔ q.1 ≤ u := by
  induction h with
  | stay => exact Iff.rfl
  | edge e =>
    have hf := cut _ _ e
    have hr := cut _ _ e.reverse
    exact ⟨fun a => Int.not_lt.mp (hf a), fun a => Int.not_lt.mp (hr a)⟩
  | reverse _ ih => exact ih.symm
  | join _ _ ih ig => exact ih.trans ig

private theorem square_lower {d t : Int} (pos : 0 ≤ t)
    (bound : t ≤ d ∨ d ≤ -t) : t * t ≤ d * d := by
  rcases bound with h | h
  · exact Int.mul_self_le_mul_self pos h
  · have hh := Int.mul_self_le_mul_self pos (show t ≤ -d by omega)
    rw [Int.neg_mul_neg] at hh
    exact hh

private theorem wide {t : Int} (pos : 0 ≤ t) (h : t ≤ q.1 - p.1) :
    t * t ≤ sqDist p q := by
  have a := square_lower pos (d := q.1 - p.1) (.inl h)
  have z := square_lower (t := 0) (d := q.2 - p.2) (by decide) (by omega)
  unfold sqDist
  omega

private theorem weak_lower (hp : Site f p) (hq : Site f q)
    (d : weakStep (q.1 - p.1)) : 52 ≤ sqDist p q := by
  have a := hp.2
  have b' := hq.2
  unfold sqDist
  rcases d with five | six
  · have g := square_lower (t := 6) (d := q.2 - p.2) (by decide) (by omega)
    rw [five]
    omega
  · have g := square_lower (t := 4) (d := q.2 - p.2) (by decide) (by omega)
    rw [six]
    omega

theorem S_cut (hb : b < 49) (h : Walk S b p q) : p.1 ≤ 7 ↔ q.1 ≤ 7 := by
  apply no_cross _ h
  intro r s e hr hs
  have len := e.2.2.2
  by_cases far : 7 ≤ s.1 - r.1
  · have := wide (by decide) far
    omega
  have d : weakStep (s.1 - r.1) := by
    have occupied := e.2.1.1
    unfold S evenLayer oddLayer at occupied
    unfold weakStep
    split at occupied <;> split at occupied <;> omega
  have := weak_lower e.1 e.2.1 d
  omega

theorem T_cut (hb : b < 52) (n : Int) (h : Walk T b p q) :
    p.1 ≤ 30 + 84 * n ↔ q.1 ≤ 30 + 84 * n := by
  apply no_cross _ h
  intro r s e hr hs
  have len := e.2.2.2
  by_cases far : 8 ≤ s.1 - r.1
  · have := wide (by decide) far
    omega
  have d := crossing_is_weak n r.1 s.1 hr hs e.1.1 e.2.1.1 (by omega)
  have := weak_lower e.1 e.2.1 d.1
  omega

theorem bridge_S (b : Int) : Connected S b ↔ 49 ≤ b := by
  constructor
  · intro h
    have w := h (0,0) (84,0) (by decide) (by decide)
    by_cases hb : b < 49
    · have c := S_cut hb w
      exact absurd c (by decide)
    · omega
  · intro h p q hp hq
    exact (connected_S p q hp hq).mono h

theorem bridge_T (b : Int) : Connected T b ↔ 52 ≤ b := by
  constructor
  · intro h
    have w := h (0,0) (84,0) (by decide) (by decide)
    by_cases hb : b < 52
    · have c := T_cut hb 0 w
      exact absurd c (by decide)
    · omega
  · intro h p q hp hq
    exact (connected_T p q hp hq).mono h

/-- The strip containing p has horizontal extent [-53+84n, 30+84n]. -/
def strip (p : Point) : Int := (p.1 + 53) / 84

/-- Throughout the intermediate range the strips are precisely the connected
    components. The proof constructs a walk inside each one and rules out
    all inter-strip walks, including ones with arbitrarily many bonds. -/
theorem strip_components (lo : 49 ≤ b) (hi : b < 52) (hp : Site T p) (hq : Site T q) :
    Walk T b p q ↔ strip p = strip q := by
  constructor
  · intro h
    have a := T_cut hi (strip p) h
    have c := T_cut hi (strip q) h
    unfold strip at *
    omega
  · intro eq
    have h₁ := tourT_ok.cell_reach periodT hp (strip p)
      (by unfold strip; omega) (by unfold strip; omega)
    have h₂ := tourT_ok.cell_reach periodT hq (strip q)
      (by unfold strip; omega) (by unfold strip; omega)
    rw [eq] at h₁
    exact (h₁.reverse.join h₂).mono lo

/-- Every integer labels a nonempty strip, witnessed by its translated origin. -/
theorem strip_nonempty (n : Int) : ∃ p, Site T p ∧ strip p = n := by
  refine ⟨shift n 0 (0,0), tourT_ok.origin.shifted periodT n 0, ?_⟩
  dsimp [shift, strip]
  omega

#print axioms bridge_S
#print axioms bridge_T
#print axioms strip_components
#print axioms strip_nonempty

end CrystalPDD.Bridge

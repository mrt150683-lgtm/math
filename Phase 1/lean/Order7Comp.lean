import Order7Data
import Order7Rows
import Witnesses

/-!
Completion of one row (p, q), the positive and negative parts of x - y.
The shared bits u (where p = q = false) are searched against six linear
equations, the differences of the two-slot sums of the 7-deck; every
solution must rebuild a pair in `pairs`. The meaning is established in
Order7Proof.lean.
-/

noncomputable section

namespace SevenDeck.Order7
open SevenDeck.Box

/-! ## Completion: affine forms of the six two-slot differences -/

/-- Sum of the entries of B at the 1-positions of w. -/
def selSum (w : List Bool) (B : List Nat) : Nat :=
  List.rec (motive := fun _ => List Nat → Nat) (fun _ => 0)
    (fun b _ ih B => List.casesOn (motive := fun _ => Nat) B 0
      (fun c cs => Bool.rec (motive := fun _ => Nat) (ih cs) (Nat.add c (ih cs)) b)) w B

/-- The first |w| entries of B. -/
def takeLike (w : List Bool) (B : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun _ => [])
    (fun _ _ ih B => List.casesOn (motive := fun _ => List Nat) B [] (fun c cs => c :: ih cs)) w B

/-- The affine form (kp - kn) + Σ_h (cp_h - cn_h) u_h. -/
structure Form where
  kp : Nat
  kn : Nat
  cp : List Nat
  cn : List Nat

def zeroForm : Form := ⟨0, 0, [], []⟩

/-- Order a+1 on b :: w from orders a+1 (f) and a (g) on w. -/
def stepUp (f g : Form) : Form :=
  ⟨Nat.add f.kp g.kp, Nat.add f.kn g.kn, 0 :: addN f.cp g.cp, 0 :: addN f.cn g.cn⟩

def upd (prev : Form) (rest : List Form) : List Form :=
  List.rec (motive := fun _ => Form → List Form) (fun _ => [])
    (fun f _ ih prev => stepUp f prev :: ih f) rest prev

/-- Order 0 on (b, c) :: (p, q), where cx, cy are the C(j,b) sums of p, q and
P is the C(j,b) row of the suffix. -/
def step0 (b c : Bool) (cx cy : Nat) (P : List Nat) (f : Form) : Form :=
  Bool.rec (motive := fun _ => Form)
    (Bool.rec (motive := fun _ => Form)
      ⟨f.kp, f.kn, cx :: f.cp, cy :: f.cn⟩
      ⟨f.kp, Nat.add f.kn cy, 0 :: f.cp, 0 :: addN f.cn P⟩ c)
    ⟨Nat.add f.kp cx, f.kn, 0 :: addN f.cp P, 0 :: f.cn⟩ b

def forceForm {β : Sort u} (f : Form) (k : Form → β) : β :=
  fN f.kp fun a => fN f.kn fun b => fLN f.cp fun c => fLN f.cn fun d => k ⟨a, b, c, d⟩

def forceForms {β : Sort u} (fs : List Form) : (List Form → β) → β :=
  List.rec (motive := fun _ => (List Form → β) → β) (fun k => k [])
    (fun f _ ih k => forceForm f fun f' => ih fun fs' => k (f' :: fs')) fs

/-- One step of the chain [F(0,b), ..., F(len-1,b)] of forms for a fixed b. -/
def chainStep (b c : Bool) (cx cy : Nat) (P : List Nat) (F : List Form) : List Form :=
  List.casesOn (motive := fun _ => List Form) F [] (fun f0 fs => step0 b c cx cy P f0 :: upd f0 fs)

/-- One step for every row B (one chain per row); sp, sq hold the C(j,b)
sums of the suffixes p', q' for b = 0..5. -/
def formsStep (b c : Bool) (p' : List Bool) (rows : List (List Nat)) :
    List Nat → List Nat → List (List Form) → List (List Form) :=
  List.rec (motive := fun _ => List Nat → List Nat → List (List Form) → List (List Form))
    (fun _ _ _ => [])
    (fun B _ ih sp sq FF =>
      List.casesOn (motive := fun _ => List (List Form)) sp [] fun x sp' =>
      List.casesOn (motive := fun _ => List (List Form)) sq [] fun y sq' =>
      List.casesOn (motive := fun _ => List (List Form)) FF [] fun F FF' =>
        chainStep b c x y (takeLike p' B) F :: ih sp' sq' FF') rows

/-- Pascal update of the sums C(j,b), b = 0..5, when a bit is put in front. -/
def pstep (prev : Nat) (v : List Nat) : List Nat :=
  List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun a _ ih prev => Nat.add a prev :: ih a) v prev

def bitN (b : Bool) : Nat := Bool.rec (motive := fun _ => Nat) 0 1 b

/-- Forms data of a suffix: chains, and the C(j,b) sums of its p and q parts. -/
structure FData where
  FF : List (List Form)
  sp : List Nat
  sq : List Nat

/-- Chains for b = 0..5 of lengths 6 - b; chain b ends with the form for
the two-slot sum with a = 5 - b symbols before the first 1 and b between. -/
def formsAll (p : List Bool) : List Bool → FData :=
  List.rec (motive := fun _ => List Bool → FData)
    (fun _ => ⟨[List.replicate 6 zeroForm, List.replicate 5 zeroForm, List.replicate 4 zeroForm,
      List.replicate 3 zeroForm, List.replicate 2 zeroForm, List.replicate 1 zeroForm],
      [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]⟩)
    (fun b p' ih q => List.casesOn (motive := fun _ => FData) q ⟨[], [], []⟩
      (fun c q' => let D := ih q'
        fLN D.sp fun sp => fLN D.sq fun sq =>
        ⟨formsStep b c p' Brows sp sq D.FF, pstep (bitN b) sp, pstep (bitN c) sq⟩)) p

/-- The six forms, a = 0..5 (b = 5 - a). -/
def forms (p q : List Bool) : List Form :=
  ((formsAll p q).FF.map fun F => F.getLastD zeroForm).reverse

def heads (ls : List (List Nat)) : List Nat :=
  List.rec (motive := fun _ => List Nat) []
    (fun l _ ih => List.casesOn (motive := fun _ => Nat) l 0 (fun a _ => a) :: ih) ls

def tails (ls : List (List Nat)) : List (List Nat) :=
  List.rec (motive := fun _ => List (List Nat)) []
    (fun l _ ih => List.casesOn (motive := fun _ => List Nat) l [] (fun _ t => t) :: ih) ls

/-- Truncated entrywise difference. -/
def subN (l : List Nat) : List Nat → List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun _ => [])
    (fun a _ ih m => List.casesOn (motive := fun _ => List Nat) m (a :: ih [])
      (fun b bs => Nat.sub a b :: ih bs)) l

def unitVecs : List (List Nat) := [[1], [0, 1], [0, 0, 1], [0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1]]

def cutsOf (S : List Nat) : List Cut :=
  List.zipWith (fun w s => ⟨w, [], s⟩) unitVecs S

structure Acc where
  lv : List (Level Bool)
  S : List Nat
  zp : List Nat
  zn : List Nat

/-- Visit positions left to right; each shared position becomes a level with
children u = true (+c) and u = false (-c). Levels end up in descending order. -/
def build (p : List Bool) : List Bool → List (List Nat) → List (List Nat) → Acc → Acc :=
  List.rec (motive := fun _ => List Bool → List (List Nat) → List (List Nat) → Acc → Acc)
    (fun _ _ _ acc => acc)
    (fun b _ ih q CP CN acc => List.casesOn (motive := fun _ => Acc) q acc fun c q' =>
      Bool.rec (motive := fun _ => Acc)
        (Bool.rec (motive := fun _ => Acc)
          (fLN (heads CP) fun cp => fLN (heads CN) fun cn =>
           fLN (subN cp cn) fun dp => fLN (subN cn cp) fun dn =>
           fLN (addN acc.S (addN dp dn)) fun S' => fLN (addN acc.zp dp) fun zp' =>
           fLN (addN acc.zn dn) fun zn' =>
           ih q' (tails CP) (tails CN)
             ⟨⟨cutsOf acc.S, [⟨true, dp, dn, dp, dn⟩, ⟨false, dn, dp, dn, dp⟩]⟩ :: acc.lv, S', zp', zn'⟩)
          (ih q' (tails CP) (tails CN) acc) c)
        (ih q' (tails CP) (tails CN) acc) b) p

def dbl (l : List Nat) : List Nat := addN l l

/-- Initial state (positive part, negative part) and levels of the completion. -/
def mkComp (p q : List Bool) : List Nat × List Nat × List (Level Bool) :=
  let F := forms p q
  let acc := build p q (F.map Form.cp) (F.map Form.cn) ⟨[], [0, 0, 0, 0, 0, 0], [], []⟩
  (addN (dbl (F.map Form.kp)) acc.zp, addN (dbl (F.map Form.kn)) acc.zn, acc.lv)

/-- Recover (x, y) from the parts p, q and the shared bits in ascending order. -/
def rebuild : List Bool → List Bool → List Bool → Word × Word
  | b :: p, c :: q, us =>
    if b then let r := rebuild p q us; (true :: r.1, false :: r.2)
    else if c then let r := rebuild p q us; (false :: r.1, true :: r.2)
    else match us with
      | u :: us' => let r := rebuild p q us'; (u :: r.1, u :: r.2)
      | [] => let r := rebuild p q []; (false :: r.1, false :: r.2)
  | _, _, _ => ([], [])

def pairOK (x y : Word) : Bool := decide ((x, y) ∈ pairs ∨ (y, x) ∈ pairs)

/-- At a zero final state the rebuilt pair must be listed. -/
def baseC (p q : List Bool) (sp sn : List Nat) (us : List Bool) : Bool :=
  bor (bnot (eqN sp sn)) (pairOK (rebuild p q us).1 (rebuild p q us).2)

def leafC (p q : List Bool) : Bool :=
  let m := mkComp p q
  band (validB m.2.2) (check (baseC p q) m.2.2 m.1 m.2.1 [])

/-- Every listed row has only listed completions. -/
def rowsDone : Prop := ∀ r ∈ rowsList, leafC r.1 r.2 = true

end SevenDeck.Order7

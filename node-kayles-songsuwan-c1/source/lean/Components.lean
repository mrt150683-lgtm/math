import Core

/-!
Independent finite checks for the branch calculations in Section 1.
The hub is external. Vertex 1 is the point of attachment. For a move
away from vertex 1, the report gives the vertices still connected to
the hub and the Grundy value of everything detached from the hub.
The theorem opts_eq_local checks these calculations against Core.lean.
-/
namespace Fork.Components

abbrev Edges := List (Nat × Nat)
abbrev Live := List Nat

def near (e : Edges) (v w : Nat) : Bool :=
  e.contains (v,w) || e.contains (w,v)

def play (e : Edges) (xs : Live) (v : Nat) :=
  xs.filter fun w => w != v && !(near e v w)

def game (e : Edges) : Nat → Live → Nat
  | 0, _ => 0
  | fuel+1, xs => mex (xs.map fun v => game e fuel (play e xs v))

def value (e : Edges) (xs : Live) := game e (xs.length+1) xs

private theorem drops (e : Edges) (xs : Live) (v : Nat) (hv : v ∈ xs) :
    (play e xs v).length < xs.length := by
  induction xs with
  | nil => simp at hv
  | cons x xs ih =>
    unfold play
    rw [List.filter_cons]
    rcases List.mem_cons.mp hv with h|h
    · subst x
      simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true,
        if_false, List.length_cons]
      exact Nat.lt_succ_of_le (List.length_filter_le _ _)
    · have ht := ih h
      unfold play at ht
      split <;> simp only [List.length_cons] <;> omega

private theorem stable (e : Edges) {m n : Nat} (xs : Live)
    (hm : xs.length < m) (hn : xs.length < n) : game e m xs = game e n xs := by
  induction m generalizing n xs with
  | zero => omega
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [game,game]
      apply congrArg mex
      apply List.map_congr_left
      intro v hv
      have h := drops e xs v hv
      exact ih _ (by omega) (by omega)

theorem value_eq (e : Edges) (xs : Live) :
    value e xs = mex (xs.map fun v => value e (play e xs v)) := by
  unfold value
  rw [game]
  apply congrArg mex
  apply List.map_congr_left
  intro v hv
  exact stable e _ (drops _ _ _ hv) (Nat.lt_succ_self _)

def stem : Edges := [(1,2),(2,3)]
def branch : Edges := stem ++ [(3,4),(4,5),(4,6)]
def allSix : Live := [1,2,3,4,5,6]

def triple (e : Edges) (xs : Live) :=
  (value e xs, value e (xs.erase 1), value e (play e xs 1))

/-- Intact, first vertex removed, and first vertex played. -/
theorem detached_table :
    triple [] [1] = (1,0,0) ∧
    triple [(1,2)] [1,2] = (1,1,0) ∧
    triple stem [1,2,3] = (2,1,1) ∧
    triple branch allSix = (0,3,1) := by decide +kernel

/-- Each input below is a tree with the listed vertex set. Grow the
    remaining component of vertex 1 for as many steps as vertices.
    The bounded iteration is evaluated on the explicit small graphs. -/
def residual (e : Edges) (xs : Live) (v : Nat) : Live × Nat :=
  let ys := play e xs v
  let expand := fun part : Live => ys.filter fun w =>
    w == 1 || part.any (near e w)
  let keep := (List.range xs.length).foldl (fun part _ => expand part) []
  (keep, value e (ys.filter fun w => !(keep.contains w)))

theorem internal_table :
    residual [(1,2)] [1,2] 2 = ([],0) ∧
    [2,3].map (residual stem [1,2,3]) = [([],0),([1],0)] ∧
    [2,3,4,5,6].map (residual branch allSix) =
      [([],2),([1],0),([1,2],0),([1,2,3],1),([1,2,3],1)] := by
  decide +kernel

/-- Playing the first vertex removes the intact arm and leaves the
    position after that play. Its XOR difference uses both entries. -/
def delta (t : Nat × Nat × Nat) : Nat := t.1 ^^^ t.2.2

/-- List the possible first-vertex changes in the order A, B, D, C,
    coalescing equal changes before applying the common XOR. -/
def firstOptions (a b c d off h : Nat) : List Nat :=
  let xs :=
    (if 0 < a then [delta (triple [] [1])] else []) ++
    (if 0 < b then [delta (triple [(1,2)] [1,2])] else []) ++
    (if 0 < d then [delta (triple branch allSix)] else []) ++
    (if 0 < c then [delta (triple stem [1,2,3])] else [])
  xs.eraseDups.map fun k => off ^^^ k ^^^ path h

theorem firstOptions_eq (a b c d off h : Nat) :
    firstOptions a b c d off h =
      (if 0 < a ∨ 0 < b ∨ 0 < d then [off ^^^ 1 ^^^ path h] else []) ++
      (if 0 < c then [off ^^^ 3 ^^^ path h] else []) := by
  obtain ⟨A,B,C,D⟩ := detached_table
  unfold firstOptions
  rw [A,B,C,D]
  by_cases ha : 0 < a <;> by_cases hb : 0 < b <;>
    by_cases hd : 0 < d <;> by_cases hc : 0 < c <;>
    simp only [ha,hb,hd,hc,true_or,or_true,false_or,or_false,if_true,if_false] <;>
    rfl

/-- These are all internal choices on each arm with internal vertices.
    The two fork leaves give the same pair and contribute one option. -/
def changes (e : Edges) (xs : Live) : List (Live × Nat) :=
  ((xs.erase 1).map (residual e xs)).eraseDups

theorem changes_eq :
    changes [(1,2)] [1,2] = [([],0)] ∧
    changes stem [1,2,3] = [([],0),([1],0)] ∧
    changes branch allSix = [([],2),([1],0),([1,2],0),([1,2,3],1)] := by
  decide +kernel

/-- The old arm has already been subtracted. Restore the surviving prefix
    of length 0, 1, 2 or 3, then XOR in the detached value. The explicit
    lists in changes_eq exhaust the prefixes used here. -/
def restore (f : Val) (a b c d h : Nat) (p : Live × Nat) : Nat :=
  let next := match p.1.length with
    | 0 => f a b c d h
    | 1 => f (a+1) b c d h
    | 2 => f a (b+1) c d h
    | _ => f a b (c+1) d h
  next ^^^ p.2

/-- Rebuild the option list using the four explicit branch graphs. The
    hub and handle rules and the use of XOR are the rules derived in the
    paper. This construction does not evaluate the entire tree. -/
def localOpts (f : Val) (a b c d h : Nat) : List Nat :=
  let A := triple [] [1]
  let B := triple [(1,2)] [1,2]
  let C := triple stem [1,2,3]
  let D := triple branch allSix
  let off := A.1*(a%2) ^^^ B.1*(b%2) ^^^ C.1*(c%2) ^^^ D.1*(d%2)
  let hub := A.2.1*(a%2) ^^^ B.2.1*(b%2) ^^^ C.2.1*(c%2) ^^^ D.2.1*(d%2)
  [hub ^^^ path (h-1)] ++
  (if 0 < h then [off ^^^ path (h-2)] else []) ++
  firstOptions a b c d off h ++
  (if 0 < b then (changes [(1,2)] [1,2]).map (restore f a (b-1) c d h) else []) ++
  (if 0 < c then (changes stem [1,2,3]).map (restore f a b (c-1) d h) else []) ++
  (if 0 < d then (changes branch allSix).map (restore f a b c (d-1) h) else []) ++
  (List.range (h-1)).map fun r => f a b c d r ^^^ path (h-3-r)

/-- The specialised option list agrees exactly with the local graph
    calculation for every continuation, multiplicity and handle length. -/
theorem opts_eq_local (f : Val) (a b c d h : Nat) :
    opts f a b c d h = localOpts f a b c d h := by
  obtain ⟨A,B,C,D⟩ := detached_table
  obtain ⟨X,Y,Z⟩ := changes_eq
  simp only [opts,localOpts,A,B,C,D,X,Y,Z,firstOptions_eq,Nat.one_mul,
    Nat.zero_mul,Nat.zero_xor,Nat.xor_zero,List.map_cons,List.map_nil,
    restore,List.length_cons,List.length_nil,List.append_assoc]

#print axioms firstOptions_eq
#print axioms changes_eq
#print axioms opts_eq_local

#print axioms value_eq
#print axioms detached_table
#print axioms internal_table
end Fork.Components

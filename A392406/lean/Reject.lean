import Prefix
import Edges
namespace Runs

/- A refutation at a node means that no common nonempty prefix can
   separate all of the required pairs of suffixes. -/
def forced : Nat → List Nat → List Nat → Bool
  | 0, x, y => x == y
  | k+1, x, y => match x, y with
    | [], [] => true
    | a :: u, b :: v =>
      a == b && (L (a::u)).headD 0 == (L (b::v)).headD 0 &&
      forced k (L (a::u)).tail (L (b::v)).tail
    | _, _ => false

private theorem stepR {q x : List Nat} (hq : q ≠ []) (hx : x ≠ []) :
    R (q ++ x) = R (L (q ++ x)) + 1 := by
  apply R_step
  have := List.length_pos_iff.mpr hq
  have := List.length_pos_iff.mpr hx
  simp only [List.length_append]
  omega

theorem forced_sound (k : Nat) (x y q : List Nat) (hq : q ≠ [])
    (hf : forced k x y) : R (q ++ x) = R (q ++ y) := by
  induction k generalizing x y q with
  | zero => simp [forced] at hf; rw [hf]
  | succ k ih =>
    cases x <;> cases y <;> simp [forced] at hf ⊢
    rename_i a u b v
    obtain ⟨⟨rfl, eq⟩, recH⟩ := hf
    obtain ⟨s, ha, he, hn, ht⟩ := decompose (a::u) a rfl
    obtain ⟨t, _, he', hn', ht'⟩ := decompose (a::v) a rfl
    have eq : (L (a::u)).headD 0 = (L (a::v)).headD 0 := by simpa using eq
    rw [← eq] at he'
    rw [stepR hq (List.cons_ne_nil a u), stepR hq (List.cons_ne_nil a v)]
    rw [ht, ht'] at recH
    conv => lhs; rw [he, strip q a _ ha s hn]
    conv => rhs; rw [he', strip q a _ ha t hn']
    exact congrArg (· + 1) (ih _ _ _ (L_ne_nil (by simp [hq])) recH)

def words (ps : List Edge) : List (List Nat) := ps.map Prod.fst ++ ps.map Prod.snd

def Valid (ps : List Edge) : Prop := ∀ x ∈ words ps, x ≠ []

theorem endpoints {ps : List Edge} {e : Edge} (he : e ∈ ps) :
    e.1 ∈ words ps ∧ e.2 ∈ words ps :=
  ⟨List.mem_append_left _ (List.mem_map_of_mem he),
    List.mem_append_right _ (List.mem_map_of_mem he)⟩

def liftEdges (f : List Nat → List Nat) (ps : List Edge) : List Edge :=
  ps.map fun e => (f e.1, f e.2)

theorem valid_lift {ps : List Edge} {f : List Nat → List Nat}
    (h : ∀ x ∈ words ps, f x ≠ []) : Valid (liftEdges f ps) := by
  intro x hx
  simp only [words, liftEdges, List.mem_append, List.mem_map] at hx
  rcases hx with ⟨_, ⟨e, he, rfl⟩, rfl⟩ | ⟨_, ⟨e, he, rfl⟩, rfl⟩
  · exact h _ (endpoints he).1
  · exact h _ (endpoints he).2

theorem sep_lift {ps : List Edge} {f : List Nat → List Nat} {q q' : List Nat}
    (hs : Sep q ps) (k : Nat)
    (h : ∀ x ∈ words ps, R (q ++ x) = R (q' ++ f x) + k) :
    Sep q' (liftEdges f ps) := by
  intro z hz
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hz
  have hn := hs e he
  rw [h _ (endpoints he).1, h _ (endpoints he).2] at hn
  exact fun H => hn (congrArg (· + k) H)

def heads (ps : List Edge) : List Nat := (words ps).map (·.headD 0)

def locked (p : Nat) (e : Edge) : Bool :=
  match e with
  | ([a],[b]) => p != a && p != b
  | _ => false

private theorem not_locked {ps : List Edge} {q : List Nat} {p : Nat}
    (h : q.getLast? = some p) (hq : q ≠ []) (hs : Sep q ps)
    {e : Edge} (he : e ∈ ps) : locked p e ≠ true := by
  rcases e with ⟨_ | ⟨a, _ | ⟨c,s⟩⟩, _ | ⟨b, _ | ⟨d,t⟩⟩⟩ <;> simp [locked]
  intro ha
  apply Classical.byContradiction
  intro hb
  apply hs _ he
  change R (q ++ [a]) = R (q ++ [b])
  rw [stepR hq (by simp), stepR hq (by simp : [b] ≠ []),
      L_append (by simp [h, ha] : q.getLast? ≠ [a].head?),
      L_append (by simp [h, hb] : q.getLast? ≠ [b].head?)]
  rfl

def ceiling (ns : List Nat) : Nat := ns.foldr max 0

theorem below {n : Nat} {ns : List Nat} (h : n ∈ ns) : n ≤ ceiling ns := by
  induction ns with
  | nil => simp at h
  | cons a ns ih =>
    rw [List.mem_cons] at h
    change n ≤ max a (ceiling ns)
    rcases h with rfl | hs
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hs) (Nat.le_max_right _ _)

def bound (p : Nat) (ps : List Edge) :=
  ceiling ((words ps).flatMap fun x => (splitAtRun p x).2)

private theorem cap {q : List Nat} {ps : List Edge} {p b : Nat}
    (hb : 0 < b) (hs : Sep q (liftEdges (tr p b) ps)) :
    ∃ a : Nat, 0 < a ∧ a ≤ bound p ps + 1 ∧
      ∃ q' : List Nat, Sep q' (liftEdges (tr p a) ps) := by
  by_cases small : b ≤ bound p ps + 1
  · exact ⟨b,hb,small,q,hs⟩
  let K := ceiling ((words ps).map fun x => (splitAtRun p x).1)
  obtain ⟨q', _, h⟩ := normalize q b (bound p ps) K (by omega)
  refine ⟨_, Nat.succ_pos _, Nat.le_refl _, q', ?_⟩
  have heq (x : List Nat) (hx : x ∈ words ps) :
      R (q ++ tr p b x) = R (q' ++ tr p (bound p ps + 1) x) :=
    h _ _ (below (List.mem_map_of_mem hx)) (fun i hi =>
      below (List.mem_flatMap.mpr ⟨x, hx, hi⟩))
  intro z hz
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hz
  have hn := hs _ (List.mem_map_of_mem (f := fun e : Edge => (tr p b e.1, tr p b e.2)) he)
  change R (q ++ tr p b e.1) ≠ R (q ++ tr p b e.2) at hn
  rw [heq _ (endpoints he).1, heq _ (endpoints he).2] at hn
  exact hn


def hopeless (more : List Edge → Bool) (ps : List Edge) : Bool :=
  ps.any (fun e => forced e.1.length e.1 e.2) ||
  ((ps.any (fun e => e.1.length == 1 && e.2.length == 1) ||
    more (liftEdges L ps)) &&
   (heads ps).all (fun p =>
     ps.any (locked p) ||
     (List.range (bound p ps + 1)).all (fun a =>
       let t := liftEdges (tr p (a+1)) ps
       more t && t.any (fun e => R e.1 == R e.2))))

def Sound (test : List Edge → Bool) : Prop :=
  ∀ (ps : List Edge), Valid ps → test ps = true → ∀ q, q ≠ [] → ¬ Sep q ps

private theorem one_level {more : List Edge → Bool} (ih : Sound more) :
    Sound (hopeless more) := by
  intro ps hv hh q hq hs
  obtain ⟨d,p,b,hb,hd,rfl⟩ := last_run hq
  have hl : (d ++ List.replicate b p).getLast? = some p := by
    simp [List.getLast?_append, List.getLast?_replicate, Nat.ne_of_gt hb]
  simp only [hopeless, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true,
    List.any_eq_true, beq_iff_eq] at hh
  rcases hh with ⟨e, he, hf⟩ | ⟨miss, hit⟩
  · exact hs _ he (forced_sound _ _ _ _ hq hf)
  by_cases hm : p ∈ heads ps
  · rcases hit p hm with ⟨e, he, hk⟩ | h
    · exact not_locked hl hq hs he hk
    have sep := sep_lift (q' := L d) (f := tr p b) hs 1 (by
      intro x hx
      rw [stepR hq (hv x hx), transform d p b hb hd])
    obtain ⟨a, ha, hle, q', hsep⟩ := cap hb sep
    cases a with
    | zero => omega
    | succ k =>
      obtain ⟨hmore, ⟨e, he, her⟩⟩ := h k (List.mem_range.mpr (by omega))
      by_cases hn : q' = []
      · subst q'
        exact hsep _ he her
      · exact ih _ (valid_lift (fun _ _ => List.cons_ne_nil _ _)) hmore q' hn hsep
  · have diff (x : List Nat) (hx : x ∈ words ps) :
        (d ++ List.replicate b p).getLast? ≠ x.head? := by
      rw [hl]
      intro hh'
      apply hm
      exact List.mem_map.mpr ⟨x,hx,by simp [← hh']⟩
    have sep := sep_lift (q' := L (d ++ List.replicate b p)) (f := L) hs 1 (by
      intro x hx
      rw [stepR hq (hv x hx), L_append (diff x hx)])
    rcases miss with ⟨e, he, hx, hy⟩ | hmore
    · obtain ⟨a, hax⟩ := List.length_eq_one_iff.mp hx
      obtain ⟨b, hby⟩ := List.length_eq_one_iff.mp hy
      apply sep _ (List.mem_map_of_mem (f := fun e : Edge => (L e.1, L e.2)) he)
      simp [hax, hby]
    · exact ih _ (valid_lift (fun x hx => L_ne_nil (hv x hx))) hmore _ (L_ne_nil hq) sep

def reject : Nat → List Edge → Bool
  | 0 => hopeless (fun _ => false)
  | k+1 => hopeless (reject k)

theorem reject_sound (k : Nat) : Sound (reject k) := by
  induction k with
  | zero => exact one_level (by intro _ _ h; cases h)
  | succ _ ih => exact one_level ih

end Runs

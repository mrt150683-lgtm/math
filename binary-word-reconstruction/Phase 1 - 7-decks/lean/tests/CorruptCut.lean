import Order7Completion

/-!
Corruption tests (not part of the proof). A cut is only used if `validB` proves its bound,
and every child's precomputed cut change is re-checked. Here the completion levels of the row
of the first listed pair are corrupted in two ways, and `validB` rejects both:
* the bound of the first cut of the first level is set one below the proved requirement
  `need` (so it would prune a branch that can still reach zero);
* the precomputed cut change `cp` of the first child of the first level is increased by one.
-/

open SevenDeck SevenDeck.Order7 SevenDeck.Box SevenDeck.Order7P

/-- Lower the bound of the first cut of the first level to `need - 1`. -/
noncomputable def tightenFirst : List (Level Bool) → List (Level Bool)
  | [] => []
  | L :: Ls => match L.cuts with
    | [] => L :: Ls
    | c :: cs => { L with cuts := { c with lim := need c Ls - 1 } :: cs } :: Ls

/-- Add one to the first precomputed cut change of the first child of the first level. -/
noncomputable def bumpFirstKid : List (Level Bool) → List (Level Bool)
  | [] => []
  | L :: Ls => match L.kids with
    | [] => L :: Ls
    | k :: ks => match k.cp with
      | [] => L :: Ls
      | a :: as => { L with kids := { k with cp := (a + 1) :: as } :: ks } :: Ls

noncomputable def lv1 : List (Level Bool) := (mkComp (posW x1 y1) (negW x1 y1)).2.2

/-- The real levels pass. -/
theorem real_valid : validB lv1 = true := by decide +kernel

/-- The first cut really prunes something: its requirement is positive. -/
theorem need_pos : (match lv1 with
    | L :: Ls => (match L.cuts with | c :: _ => decide (0 < need c Ls) | [] => false)
    | [] => false) = true := by decide +kernel

theorem tightened_rejected : validB (tightenFirst lv1) = false := by decide +kernel

theorem bumped_rejected : validB (bumpFirstKid lv1) = false := by decide +kernel

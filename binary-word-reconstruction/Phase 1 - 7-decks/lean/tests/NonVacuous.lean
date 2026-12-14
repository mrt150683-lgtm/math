import Order7Completion

/-!
Mutation tests (not part of the proof). They show that the checks are not vacuous:
* the difference of the first listed pair is one of the 647 rows;
* in the completion of that row a zero final state is reached, so replacing the
  leaf test by "state nonzero" makes the check fail;
* the completion check with the real leaf test succeeds on that row;
* if the leaf test rejected every completion, the row would fail.
-/

open SevenDeck SevenDeck.Order7 SevenDeck.Box SevenDeck.Order7P

theorem row_listed : (posW x1 y1, negW x1 y1) ∈ rowsList := by decide +kernel

theorem zero_state_reached :
    check (fun sp sn _ => bnot (eqN sp sn)) (mkComp (posW x1 y1) (negW x1 y1)).2.2
      (mkComp (posW x1 y1) (negW x1 y1)).1 (mkComp (posW x1 y1) (negW x1 y1)).2.1 [] = false := by
  decide +kernel

theorem leaf_ok : leafC (posW x1 y1) (negW x1 y1) = true := by decide +kernel

theorem leaf_fails_without_pairs :
    check (fun sp sn _ => bnot (eqN sp sn)) (mkComp (posW x1 y1) (negW x1 y1)).2.2
      (mkComp (posW x1 y1) (negW x1 y1)).1 (mkComp (posW x1 y1) (negW x1 y1)).2.1 [] ≠ true := by
  rw [zero_state_reached]; decide

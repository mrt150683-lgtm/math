import Order7Split

/-!
Hand-written helper for rows whose completion is too large for one kernel check:
split a check after the first D levels. Proved for arbitrary data.
-/

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem composeTake {α : Type} [DecidableEq α] {base : List Nat → List Nat → List α → Bool}
    (Ls : List (Level α)) (D : Nat) (nodes : List (List Nat × List Nat × List α))
    {sp sn : List Nat} {path : List α}
    (top : check (fun a b c => memB nodes a b c) (Ls.take D) sp sn path = true)
    (all : Forall (fun r => check base (Ls.drop D) r.1 r.2.1 r.2.2 = true) nodes) :
    check base Ls sp sn path = true := by
  rw [← List.take_append_drop D Ls, check_append]
  exact check_mono (fun a b c h => Forall_mem all _ (memB_sound h)) _ _ _ _ top

theorem Forall_of_all {β : Type} {P : β → Bool} :
    ∀ {l : List β}, l.all P = true → Forall (fun r => P r = true) l
  | [], _ => trivial
  | b :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact ⟨h.1, Forall_of_all h.2⟩

end SevenDeck.Order7.Run

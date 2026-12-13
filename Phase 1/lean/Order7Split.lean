import Order7Search

/-!
Wrappers that let `search = true` and `rowsDone` be assembled from many
small kernel checks (generated files Order7Run*.lean and Order7Row*.lean).
-/

noncomputable section

namespace SevenDeck.Order7
open SevenDeck.Box

/-- The E search below a node at depth d. -/
def nodeE (d : Nat) (sp sn : List Nat) (path : List Nat) : Bool :=
  check baseE (levelsE.drop d) sp sn path

/-- The D search for the E path ep below a node at depth d. -/
def nodeD (ep : List Nat) (d : Nat) (sp sn : List Nat) (path : List DTag) : Bool :=
  check baseD ((levelsD ep).drop d) sp sn path

theorem lenE : levelsE.length = 24 := rfl

theorem lenD (ep : List Nat) (h : ep.length = 24) : (levelsD ep).length = 24 := by
  simp [levelsD, List.length_zipWith, h]
  rfl

theorem nodeE_split (d : Nat) (hd : d < 24) (heavy : List (List Nat × List Nat × List Nat))
    {sp sn : List Nat} {path : List Nat}
    (top : check (fun a b c => memB heavy a b c || nodeE (d+1) a b c)
      [levelsE[d]'(lenE ▸ hd)] sp sn path = true)
    (all : Forall (fun r => nodeE (d+1) r.1 r.2.1 r.2.2 = true) heavy) :
    nodeE d sp sn path = true :=
  composeDrop levelsE d (lenE ▸ hd) heavy top all

theorem nodeD_split (ep : List Nat) (hep : ep.length = 24) (d : Nat) (hd : d < 24)
    (heavy : List (List Nat × List Nat × List DTag))
    {sp sn : List Nat} {path : List DTag}
    (top : check (fun a b c => memB heavy a b c || nodeD ep (d+1) a b c)
      [(levelsD ep)[d]'(lenD ep hep ▸ hd)] sp sn path = true)
    (all : Forall (fun r => nodeD ep (d+1) r.1 r.2.1 r.2.2 = true) heavy) :
    nodeD ep d sp sn path = true :=
  composeDrop (levelsD ep) d (lenD ep hep ▸ hd) heavy top all

theorem nodeE_leaf {sp sn : List Nat} {path : List Nat} (h : nodeD path 0 [] [] [] = true) :
    nodeE 24 sp sn path = true := by
  have e : levelsE.drop 24 = [] := rfl
  unfold nodeE
  rw [e, check_nil]
  unfold baseE checkD
  rw [bor_eq]
  exact Bool.or_eq_true_iff.mpr (Or.inr h)

theorem search_of_root (h : nodeE 0 [] [] [] = true) : search = true := h

theorem Forall_append {β : Type} {P : β → Prop} :
    ∀ {l m : List β}, Forall P l → Forall P m → Forall P (l ++ m)
  | [], _, _, hm => hm
  | _ :: _, _, hl, hm => ⟨hl.1, Forall_append hl.2 hm⟩

end SevenDeck.Order7

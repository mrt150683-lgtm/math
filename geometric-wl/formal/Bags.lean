import Basic

namespace Planar

/-- A bijection of occurrences, including all ties in the two multisets. -/
theorem match_bag {ι α : Type} [Fintype ι] (f g : ι → α)
    (h : (Finset.univ : Finset ι).val.map f = (Finset.univ : Finset ι).val.map g) :
    ∃ e : Equiv.Perm ι, ∀ i, f i = g (e i) := by
  classical
  have cards (y : α) :
      Fintype.card {i // f i = y} = Fintype.card {i // g i = y} := by
    have e := congrArg (fun s : Multiset α => (s.filter (· = y)).card) h
    simp only [Multiset.filter_map, Multiset.card_map] at e
    simp only [Fintype.card_subtype, Finset.card_def, Finset.filter_val]
    exact e
  let fibres (y : α) : {i // f i = y} ≃ {i // g i = y} :=
    Fintype.equivOfCardEq (cards y)
  let e := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight fibres).trans (Equiv.sigmaFiberEquiv g))
  exact ⟨e, fun i => (fibres (f i) ⟨i, rfl⟩).property.symm⟩

#print axioms match_bag
end Planar

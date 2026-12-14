import Pairs
import Reject

namespace Runs

structure Obstruction where
  word : List Nat
  indices : List Nat
  depth : Nat

def validate (o : Obstruction) : Bool :=
  let ps := o.indices.filterMap (fun i => (pairs o.word)[i]?)
  (words ps).all (fun x => !x.isEmpty) && reject o.depth ps

theorem validate_sound (o : Obstruction) (ho : validate o) : ¬ RealBlock o.word := by
  intro h
  obtain ⟨q, hq, hs⟩ := pairs_sound h
  simp only [validate, Bool.and_eq_true, List.all_eq_true] at ho
  apply reject_sound _ _ _ ho.2 q hq
  · intro e he
    obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp he
    exact hs _ (List.mem_of_getElem? hi)
  · intro x hx
    have H := ho.1 x hx
    intro he
    simp [he] at H

theorem exclude_all (os : List Obstruction) (ho : os.all validate) :
    ∀ w ∈ os.map Obstruction.word, ¬ RealBlock w := by
  intro w hw
  obtain ⟨o, h, rfl⟩ := List.mem_map.mp hw
  exact validate_sound o (List.all_eq_true.mp ho _ h)

end Runs

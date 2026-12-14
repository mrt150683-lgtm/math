import Finite
namespace Runs

theorem check_split {k free : Nat} {h : List Nat}
    (a : checkH h = true)
    (b : (List.range (free - h.length % 2)).all (fun i =>
      treeH k (free - h.length % 2 - (i+1)) ((i+1)::h)) = true) :
    treeH (k+1) free h = true := by
  rw [treeH, Bool.and_eq_true]
  exact ⟨a,b⟩

theorem all_split {n : Nat} {f : Nat → Bool}
    (a : (List.range n).all f = true) (b : f n = true) :
    (List.range (n+1)).all f = true := by
  rw [List.range_succ, List.all_append, a, List.all_cons, b]
  rfl

end Runs

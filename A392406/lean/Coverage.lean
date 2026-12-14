import Finite
import MinWeight

namespace Runs

private def price (h : List Nat) := h.sum + h.length / 2

private theorem price_cons (x : Nat) (h : List Nat) :
    price (x :: h) = price h + (h.length % 2 + x) := by
  unfold price
  rw [List.sum_cons, List.length_cons]
  omega

private theorem subtree {k free : Nat} {h : List Nat} (ht : treeH k free h = true)
    {x : Nat} (hx : 0 < x) (ha : price (x :: h) ≤ price h + free) :
    ∃ k' free', treeH k' free' (x :: h) = true ∧
      price (x :: h) + free' = price h + free := by
  rw [price_cons] at ha ⊢
  cases k with
  | zero => rw [treeH] at ht; cases ht
  | succ k =>
    obtain ⟨y,rfl⟩ : ∃ y, x = y+1 := ⟨x-1, by omega⟩
    rw [treeH, Bool.and_eq_true, List.all_eq_true] at ht
    exact ⟨k, _, ht.2 y (List.mem_range.mpr (by omega)), by omega⟩

private theorem all_suffixes (table : treeH 12 11 [] = true)
    (h : List Nat) (pos : ∀ a ∈ h, 0 < a) (hp : price h ≤ 11) :
    ∃ k free, treeH k free h = true ∧ price h + free = 11 := by
  induction h with
  | nil => exact ⟨12, 11, table, rfl⟩
  | cons x h ih =>
    rw [List.forall_mem_cons] at pos
    have le : price h ≤ price (x::h) := by rw [price_cons]; omega
    obtain ⟨k, free, ht, he⟩ := ih pos.2 (Nat.le_trans le hp)
    obtain ⟨k', free', ht', he'⟩ := subtree ht pos.1 (by rw [he]; exact hp)
    exact ⟨k', free', ht', he'.trans he⟩

theorem covered_short (table : treeH 12 11 [] = true)
    (V : List Nat) (pos : ∀ a ∈ V, 0 < a) (hs : V.sum ≤ 11) :
    checkH (L V) = true := by
  have hprice : price (L V) ≤ 11 := Nat.le_trans (profile_floor V pos) hs
  obtain ⟨k, free, ht, _⟩ := all_suffixes table (L V) (fun _ h => L_pos h) hprice
  cases k with
  | zero => rw [treeH] at ht; cases ht
  | succ k =>
    rw [treeH, Bool.and_eq_true] at ht
    exact ht.1

end Runs

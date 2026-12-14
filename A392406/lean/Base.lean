import Std

namespace Runs

variable {α : Type} [DecidableEq α]

/-- The open run consists of `n` copies of `a`. Scan the remaining input. -/
def scan (a : α) (n : Nat) : List α → List Nat
  | [] => [n]
  | b :: xs => if a = b then scan b (n+1) xs else n :: scan b 1 xs

/-- Lengths of the maximal runs, in order. -/
def L : List α → List Nat
  | [] => []
  | a :: xs => scan a 1 xs

@[simp] theorem L_nil : L ([] : List α) = [] := rfl
@[simp] theorem L_single (a : α) : L [a] = [1] := rfl

private theorem scan_sum (a : α) (n : Nat) (xs : List α) :
    (scan a n xs).sum = n + xs.length := by
  induction xs generalizing a n with
  | nil => simp [scan]
  | cons b xs ih =>
    by_cases h : a = b <;> simp [scan, h, ih] <;> omega

theorem L_sum (x : List α) : (L x).sum = x.length := by
  cases x with
  | nil => rfl
  | cons a xs => simp [L, scan_sum, Nat.add_comm]

private theorem scan_pos (a : α) (n : Nat) (xs : List α) (hn : 0 < n) :
    ∀ b ∈ scan a n xs, 0 < b := by
  induction xs generalizing a n with
  | nil => simpa [scan]
  | cons p xs ih =>
    by_cases h : a = p
    · simpa [scan, h] using ih p (n+1) (by omega)
    · simpa [scan, h, hn] using ih p 1 (by omega)

theorem L_pos {x : List α} {n : Nat} (h : n ∈ L x) : 0 < n := by
  cases x with
  | nil => simp at h
  | cons a xs => exact scan_pos a 1 xs (by decide) n h

private theorem pos_sum (y : List Nat) (h : ∀ n ∈ y, 0 < n) :
    y.length ≤ y.sum ∧ (y.length = y.sum → y = List.replicate y.length 1) := by
  induction y with
  | nil => simp
  | cons n ys ih =>
    simp only [List.forall_mem_cons] at h
    obtain ⟨hle, heq⟩ := ih h.2
    simp only [List.length_cons, List.sum_cons, List.replicate_succ, List.cons.injEq]
    exact ⟨by omega, fun _ => ⟨by omega, heq (by omega)⟩⟩

theorem L_length_le (x : List α) : (L x).length ≤ x.length := by
  simpa only [L_sum] using (pos_sum (L x) (fun _ h => L_pos h)).1

theorem L_length_eq {x : List α} (h : (L x).length = x.length) :
    L x = List.replicate x.length 1 := by
  simpa only [h] using (pos_sum (L x) (fun _ h => L_pos h)).2 (by rw [L_sum, h])

theorem L_ne_nil {x : List α} (h : x ≠ []) : L x ≠ [] := by
  intro he
  have hs := L_sum x
  rw [he] at hs
  exact h (List.length_eq_zero_iff.mp hs.symm)

private theorem scan_append (a : α) (n : Nat) (xs ys : List α)
    (h : (a :: xs).getLast? ≠ ys.head?) :
    scan a n (xs ++ ys) = scan a n xs ++ L ys := by
  induction xs generalizing a n with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b ys =>
      have hab : a ≠ b := by simpa using h
      simp [scan, hab, L]
  | cons b xs ih =>
    have hb : (b :: xs).getLast? ≠ ys.head? := h
    by_cases hab : a = b <;> simp [scan, hab, ih b _ hb]

theorem L_append {u v : List α} (h : u.getLast? ≠ v.head?) :
    L (u ++ v) = L u ++ L v := by
  cases u with
  | nil => rfl
  | cons a xs => exact scan_append a 1 xs v h

private theorem scan_rep (a : α) (n k : Nat) :
    scan a n (List.replicate k a) = [n+k] := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, scan, ih] <;> omega

theorem L_rep (a : α) {n : Nat} (h : 0 < n) :
    L (List.replicate n a) = [n] := by
  cases n with
  | zero => contradiction
  | succ k => simp [List.replicate_succ, L, scan_rep, Nat.add_comm]

theorem last_run {x : List α} (h : x ≠ []) :
    ∃ (d : List α) (p : α) (b : Nat),
      0 < b ∧ d.getLast? ≠ some p ∧ x = d ++ List.replicate b p := by
  rw [← List.reverse_reverse x] at h ⊢
  generalize x.reverse = y at h ⊢
  induction y with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.reverse_cons]
    by_cases hxa : xs.reverse.getLast? = some a
    · obtain ⟨d,p,b,hb,hd,he⟩ := ih (by intro e; simp [e] at hxa)
      have hp : p = a := by
        cases b with
        | zero => contradiction
        | succ b =>
          rw [he, List.replicate_succ', ← List.append_assoc] at hxa
          simpa using hxa
      subst p
      exact ⟨d,a,b+1,by omega,hd,by rw [he, List.replicate_succ', List.append_assoc]⟩
    · exact ⟨xs.reverse,a,1,by decide,hxa,rfl⟩

/-- If the first step preserves length, it produces only ones. -/
theorem L_twice_lt (x : List α) (h : 2 ≤ x.length) :
    (L (L x)).length < x.length := by
  rcases Nat.lt_or_eq_of_le (L_length_le x) with hlt | he
  · exact Nat.lt_of_le_of_lt (L_length_le (L x)) hlt
  · rw [L_length_eq he, L_rep 1 (by omega)]
    exact h

def fuel : Nat → List Nat → Nat
  | 0, _ => 0
  | k+1, x => if x.length < 2 then 0 else fuel k (L x) + 1

/-- Resistance until reaching one entry. We also set the empty case to zero. -/
def R (x : List α) : Nat :=
  if x.length < 2 then 0 else fuel (2*x.length+1) (L x) + 1

@[simp] theorem R_nil : R ([] : List α) = 0 := rfl
@[simp] theorem R_single (a : α) : R [a] = 0 := rfl

/-- Every two steps strictly shorten a list or reach the stopping condition. -/
private theorem fuel_agree (x : List Nat) (f g : Nat)
    (hf : 2*x.length ≤ f) (hg : 2*x.length ≤ g) : fuel f x = fuel g x := by
  induction hx : x.length using Nat.strongRecOn generalizing x f g with
  | ind n ih =>
    by_cases h : x.length < 2
    · cases f <;> cases g <;> simp [fuel, h]
    obtain ⟨i,rfl⟩ : ∃ i, f = i+1+1 := ⟨f-2,by omega⟩
    obtain ⟨j,rfl⟩ : ∃ j, g = j+1+1 := ⟨g-2,by omega⟩
    have hlt := L_twice_lt x (by omega)
    have he := ih (L (L x)).length (by omega) (L (L x)) i j (by omega) (by omega) rfl
    simp only [fuel, he]

theorem R_step (x : List α) (h : 2 ≤ x.length) : R x = R (L x) + 1 := by
  have hle := L_length_le x
  have he := fuel_agree (L (L x)) (2*x.length) (2*(L x).length+1)
    (by have := L_length_le (L x); omega) (by have := L_length_le (L x); omega)
  simp only [R, if_neg (Nat.not_lt.mpr h), fuel, he]

end Runs

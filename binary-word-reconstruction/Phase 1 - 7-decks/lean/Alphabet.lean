import SevenDeck

/-! General alphabet reduction for scattered subsequences. -/
namespace SevenDeck.Alphabet

variable {α : Type} [DecidableEq α]

/-- Number of embeddings of the second word in the first. -/
def occ : List α → List α → Nat
  | [], [] => 1
  | [], _ :: _ => 0
  | _ :: _, [] => 1
  | a :: w, b :: p => occ w (b :: p) + if a = b then occ w p else 0

def Through (k : Nat) (x y : List α) : Prop :=
  ∀ p : List α, p.length ≤ k → occ x p = occ y p

/-- Erase all but a and b, encoding those by false and true. -/
def project (a b : α) : List α → Word
  | [] => []
  | c :: w => if c = a then false :: project a b w
      else if c = b then true :: project a b w else project a b w

def decode (a b : α) (p : Word) : List α :=
  p.map (fun d => if d then b else a)

theorem project_count {a b : α} (ab : a ≠ b) (w : List α) (p : Word) :
    count (project a b w) p = occ w (decode a b p) := by
  induction w generalizing p with
  | nil => cases p <;> simp [project, count, occ, decode]
  | cons c w ih =>
    cases p with
    | nil => cases h : project a b (c :: w) <;> rfl
    | cons d p =>
      by_cases ca : c = a
      · subst c
        cases d <;> simp [project, count, ih, decode, occ, ab]
      by_cases cb : c = b
      · subst c
        cases d <;> simp [project, count, ih, decode, occ, ca]
      cases d <;> simp [project, count, ih, decode, occ, ca, cb]

theorem length_le (a b : α) (w : List α) : (project a b w).length ≤ w.length := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons c w ih =>
    simp only [project]
    split <;> simp only [List.length_cons]
    · omega
    · split <;> first | omega | simp only [List.length_cons]; omega

theorem retained {a b : α} {w : List α} (h : (project a b w).length = w.length) :
    ∀ c ∈ w, c = a ∨ c = b := by
  induction w with
  | nil => simp
  | cons c w ih =>
    have l := length_le a b w
    by_cases ca : c = a
    · simp [project,ca] at h
      simpa [ca] using ih h
    by_cases cb : c = b
    · have ba : b ≠ a := by rw [← cb]; exact ca
      simp [project,cb,ba] at h
      simpa [cb] using ih h
    simp [project,ca,cb] at h
    omega

theorem distinguish {x y : List α} (len : x.length = y.length) (ne : x ≠ y) :
    ∃ a b : α, a ≠ b ∧ project a b x ≠ project a b y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all
  | cons c x ih =>
    cases y with
    | nil => simp at len
    | cons d y =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      by_cases eq : c = d
      · subst d
        obtain ⟨a,b,ab,h⟩ := ih len (by intro e; exact ne (by rw [e]))
        refine ⟨a,b,ab,?_⟩
        by_cases ca : c = a
        · simp [project,ca,h]
        by_cases cb : c = b <;> simp [project,ca,cb,h,Ne.symm ab]
      · exact ⟨c,d,eq,by simp [project,Ne.symm eq]⟩

private theorem singletons (x : Word) :
    count x [false] + count x [true] = x.length := by
  induction x with
  | nil => rfl
  | cons c x ih =>
    have emp : count x [] = 1 := by cases x <;> rfl
    cases c <;> simp [count,emp] <;> omega

private theorem longer {x p : Word} (h : x.length < p.length) : count x p = 0 := by
  induction x generalizing p with
  | nil => cases p <;> simp_all [count]
  | cons c x ih =>
    cases p with
    | nil => simp at h
    | cons d p =>
      simp only [List.length_cons] at h
      rw [count, ih (p := d :: p) (by simp only [List.length_cons]; omega),
        ih (p := p) (by omega)]
      simp

private theorem full {x p : Word} (h : x.length = p.length) :
    count x p = if x = p then 1 else 0 := by
  induction x generalizing p with
  | nil => cases p <;> simp_all [count]
  | cons c x ih =>
    cases p with
    | nil => simp at h
    | cons d p =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      rw [count, longer (x := x) (p := d :: p) (by simp [h]), ih h]
      by_cases e : c = d <;> simp [e]

theorem reduction {k : Nat} {x y : List α} (kp : 0 < k)
    (len : x.length = y.length) (ne : x ≠ y) (h : Through k x y) :
    ∃ a b : α, a ≠ b ∧ (project a b x).length = (project a b y).length ∧
      CollisionAt k (project a b x).length := by
  obtain ⟨a,b,ab,diff⟩ := distinguish len ne
  have agree : ∀ p : Word, p.length ≤ k →
      count (project a b x) p = count (project a b y) p := by
    intro p hp
    rw [project_count ab, project_count ab]
    exact h _ (by simpa [decode] using hp)
  have same : (project a b x).length = (project a b y).length := by
    rw [← singletons, ← singletons (project a b y),
        agree [false] kp, agree [true] kp]
  have long : k ≤ (project a b x).length := by
    apply Nat.le_of_not_gt; intro hn
    have e := agree (project a b y) (by omega)
    rw [full same, full (x:=project a b y) (p:=project a b y) rfl] at e
    simp [diff] at e
  exact ⟨a,b,ab,same,long,project a b x,project a b y,rfl,same.symm,diff,
    fun p hp => agree p (Nat.le_of_eq hp)⟩

theorem minimal_uses_two {k n : Nat} {x y : List α} (kp : 0 < k)
    (first : FirstCollision k n) (lx : x.length = n) (ly : y.length = n)
    (ne : x ≠ y) (h : Through k x y) :
    ∃ a b : α, a ≠ b ∧ (∀ c ∈ x, c = a ∨ c = b) ∧ (∀ c ∈ y, c = a ∨ c = b) := by
  obtain ⟨a,b,ab,e,collision⟩ := reduction kp (lx.trans ly.symm) ne h
  have lo : n ≤ (project a b x).length := by
    apply Nat.le_of_not_gt; intro bad
    exact first.2 _ collision.1 (by omega) collision
  have hi := length_le a b x
  exact ⟨a,b,ab,retained (by omega),retained (by omega)⟩


private theorem support (w : List α) :
    ∃ l : List α, l.Nodup ∧ ∀ a ∈ w, a ∈ l := by
  induction w with
  | nil => exact ⟨[],by simp⟩
  | cons c w ih =>
    obtain ⟨l,nd,h⟩ := ih
    by_cases e : c ∈ l
    · exact ⟨l,nd,by simpa [e] using h⟩
    · refine ⟨c :: l,by simpa [List.nodup_cons,e],?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | q
      · simp
      · exact List.mem_cons_of_mem c (h a q)

/-- Sum a function over all insertions of one letter at one marked position. -/
private def headSum (l p : List α) (f : List α → Nat) :=
  (l.map fun c => f (c::p)).sum

private def insertions (l : List α) : List α → (List α → Nat) → Nat
  | [], f => headSum l [] f
  | c :: p, f => headSum l (c::p) f + insertions l p (fun q => f (c::q))

omit [DecidableEq α] in
private theorem ins_add (l p : List α) (f g : List α → Nat) :
    insertions l p (fun q => f q + g q) = insertions l p f + insertions l p g := by
  have a (f g : List α → Nat) (r : List α) : headSum l r (fun q => f q + g q) = headSum l r f + headSum l r g := by
    induction l with
    | nil => simp [headSum]
    | cons c l ih =>
      simp only [headSum,List.map_cons,List.sum_cons] at *
      omega
  induction p generalizing f g with
  | nil => exact a f g []
  | cons c p ih =>
    rw [insertions,insertions,insertions,a, ih (fun q => f (c::q)) (fun q => g (c::q))]
    omega

private theorem ih_front (x : α) (w p l : List α) (nd : l.Nodup) :
    headSum l p (occ (x::w)) =
      headSum l p (occ w) + if x ∈ l then occ w p else 0 := by
  induction l with
  | nil => simp [headSum]
  | cons c l ih =>
    rw [List.nodup_cons] at nd
    specialize ih nd.2
    simp only [headSum,List.map_cons,List.sum_cons,occ,List.mem_cons] at *
    by_cases eq : x = c
    · subst c; simp [nd.1] at *; omega
    · simp only [eq,false_or,if_false]; omega

omit [DecidableEq α] in
private theorem ins_ext (l p : List α) (f g : List α → Nat)
    (h : ∀ q : List α, q.length = p.length + 1 → f q = g q) :
    insertions l p f = insertions l p g := by
  have a : headSum l p f = headSum l p g := by
    unfold headSum
    rw [List.map_congr_left (l:=l) (f:=fun c => f (c::p)) (g:=fun c => g (c::p)) (fun c _ => h (c::p) rfl)]
  induction p generalizing f g with
  | nil => exact a
  | cons c p ih =>
    rw [insertions, insertions,a]
    congr 1
    have h' : ∀ q : List α, q.length = p.length+1 → f (c::q) = g (c::q) :=
      fun q e => h _ (by simp [e])
    apply ih _ _ h'
    unfold headSum
    rw [List.map_congr_left (l:=l) (f:=fun d => f (c::d::p)) (g:=fun d => g (c::d::p)) (fun d _ => h _ rfl)]

private theorem double_count (l w p : List α) (nd : l.Nodup) (hs : ∀ x ∈ w, x ∈ l) :
    insertions l p (occ w) + p.length * occ w p = w.length * occ w p := by
  induction w generalizing p with
  | nil =>
    have zeros : (l.map (fun _ => (0 : Nat))).sum = 0 := by
      clear nd; induction l <;> simp_all
    induction p with
    | nil =>
      simp [insertions, headSum, occ, zeros]
    | cons c p ih =>
      have u : insertions l p (fun q => occ ([] : List α) (c :: q)) = 0 := by
        rw [ins_ext l p _ (occ ([] : List α)) (by intro q h; cases q <;> simp_all [occ])]
        cases p <;> simp_all [occ]
      rw [insertions,u]
      simp [headSum,occ,zeros]
  | cons c w ih =>
    have mem := hs c (by simp)
    have hs' : ∀ x ∈ w, x ∈ l := fun x hx => hs _ (List.mem_cons_of_mem c hx)
    have first := ih p hs'
    cases p with
    | nil =>
      rw [insertions,ih_front c w [] l nd, if_pos mem]
      rw [insertions] at first
      have emp : occ w [] = 1 := by cases w <;> rfl
      simp [emp,occ] at first ⊢
      omega
    | cons d p =>
      rw [insertions, ih_front c w _ l nd, if_pos mem, occ]
      rw [insertions] at first
      by_cases cd : c = d
      · subst d
        simp only [occ,if_true,List.length_cons,Nat.succ_mul,Nat.mul_add] at first ⊢
        rw [ins_add l p (fun q => occ w (c::q)) (occ w)]
        have second := ih p hs'
        omega
      · simp only [occ,cd,if_false,Nat.add_zero,List.length_cons,Nat.succ_mul] at first ⊢
        omega


def EqualAt (k : Nat) (x y : List α) : Prop :=
  ∀ p : List α, p.length = k → occ x p = occ y p

/-- The insertion argument works on the finite support of the inputs,
even when the ambient type is infinite. -/
theorem descent {k : Nat} {x y : List α} (len : x.length = y.length)
    (hk : k ≤ x.length) (h : EqualAt k x y) : Through k x y := by
  obtain ⟨l,nd,both⟩ := support (x ++ y)
  have hx : ∀ a ∈ x, a ∈ l := fun a ha => both a (by simp [ha])
  have hy : ∀ a ∈ y, a ∈ l := fun a ha => both a (by simp [ha])
  induction k with
  | zero =>
    intro p hp
    exact h p (by omega)
  | succ k ih =>
    have lower : EqualAt k x y := by
      intro p hp
      have eq := ins_ext l p (occ x) (occ y) (fun q e => h _ (by omega))
      have formula (w : List α) (hw : ∀ a ∈ w, a ∈ l) :
          insertions l p (occ w) = (w.length - p.length) * occ w p := by
        rw [Nat.sub_mul, ← double_count l w p nd hw, Nat.add_sub_cancel]
      rw [formula x hx, formula y hy, ← len] at eq
      exact Nat.eq_of_mul_eq_mul_left (by omega) eq
    intro p hp
    by_cases eq : p.length = k+1
    · exact h p eq
    · exact ih (by omega) lower p (by omega)

/-- At the binary minimum length, every collision over any alphabet
uses only the two symbols at a first discrepancy. -/
theorem exact_minimal_uses_two {k n : Nat} {x y : List α} (kp : 0 < k)
    (first : FirstCollision k n) (lx : x.length = n) (ly : y.length = n)
    (ne : x ≠ y) (h : EqualAt k x y) :
    ∃ a b : α, a ≠ b ∧ (∀ c ∈ x, c = a ∨ c = b) ∧ (∀ c ∈ y, c = a ∨ c = b) :=
  minimal_uses_two kp first lx ly ne
    (descent (lx.trans ly.symm) (lx.symm ▸ first.1.1) h)

/-- No larger alphabet can have an earlier collision than the binary one. -/
theorem no_shorter {k n : Nat} (kp : 0 < k) (first : FirstCollision k n)
    {x y : List α} (len : x.length = y.length)
    (hk : k ≤ x.length) (lt : x.length < n) (h : EqualAt k x y) : x = y := by
  apply Decidable.byContradiction
  intro ne
  obtain ⟨a,b,_,_,col⟩ := reduction kp len ne (descent len hk h)
  exact first.2 _ col.1 (Nat.lt_of_le_of_lt (length_le a b x) lt) col

#print axioms exact_minimal_uses_two
#print axioms no_shorter

private theorem project_decode {a b : α} (ab : a ≠ b) (w : Word) :
    project a b (decode a b w) = w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    cases c <;> simp [decode,project, Ne.symm ab] at ih ⊢ <;> assumption

private theorem image_or_zero {a b : α} (p : List α) :
    (∃ z : Word, decode a b z = p) ∨ ∀ w : Word, occ (decode a b w) p = 0 := by
  induction p with
  | nil => exact Or.inl ⟨[],rfl⟩
  | cons d p ih =>
    by_cases good : (d = a ∨ d = b) ∧ ∃ z : Word, decode a b z = p
    · obtain ⟨e,z,rfl⟩ := good
      rcases e with rfl | rfl
      · exact Or.inl ⟨false :: z,rfl⟩
      · exact Or.inl ⟨true :: z,rfl⟩
    right
    intro w
    induction w with
    | nil => rfl
    | cons c w hw =>
      have ha : a = d → occ (decode a b w) p = 0 := by
        intro e
        exact (ih.resolve_left (fun h => good ⟨Or.inl e.symm,h⟩)) w
      have hb : b = d → occ (decode a b w) p = 0 := by
        intro e
        exact (ih.resolve_left (fun h => good ⟨Or.inr e.symm,h⟩)) w
      cases c
      · change occ (a :: decode a b w) (d::p) = 0
        rw [occ,hw]; split <;> simp_all
      · change occ (b :: decode a b w) (d::p) = 0
        rw [occ,hw]; split <;> simp_all

theorem lift_equal {k : Nat} {x y : Word} {a b : α} (ab : a ≠ b)
    (h : EqualDeck k x y) : EqualAt k (decode a b x) (decode a b y) := by
  intro p hp
  rcases image_or_zero (a := a) (b := b) p with ⟨z,rfl⟩ | hz
  · rw [← project_count ab, ← project_count ab, project_decode ab, project_decode ab]
    exact h z (by simpa [decode] using hp)
  · rw [hz x,hz y]

/-- The threshold over an arbitrary alphabet with two distinct symbols is
the binary threshold. Its existence is conditional on the binary theorem. -/
theorem threshold {k n : Nat} {a b : α} (ab : a ≠ b) (kp : 0 < k)
    (first : FirstCollision k n) :
    (∃ x y : List α, x.length = n ∧ y.length = n ∧ x ≠ y ∧ EqualAt k x y) ∧
    ∀ x y : List α, x.length = y.length → k ≤ x.length → x.length < n →
      EqualAt k x y → x = y := by
  constructor
  · obtain ⟨x,y,lx,ly,ne,h⟩ := first.1.2
    refine ⟨decode a b x,decode a b y,by simp [decode,lx],by simp [decode,ly],?_,lift_equal ab h⟩
    intro eq
    have q := congrArg (project a b) eq
    rw [project_decode ab,project_decode ab] at q
    exact ne q
  · exact fun _ _ len hk lt h => no_shorter kp first len hk lt h

#print axioms threshold

private theorem decode_retained {a b : α} (w : List α) (keep : ∀ c ∈ w, c = a ∨ c = b) :
    decode a b (project a b w) = w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    specialize ih (fun d h => keep d (List.mem_cons_of_mem c h))
    by_cases ca : c = a
    · rw [project, if_pos ca, ca]
      change a :: decode a b (project a b w) = a :: w
      rw [ih]
    · have cb := (keep c (by simp)).resolve_left ca
      rw [project, if_neg ca, if_pos cb, cb]
      change b :: decode a b (project a b w) = b :: w
      rw [ih]

/-- Every minimum pair is the image of a binary minimum pair.
The two letters can be chosen separately for each pair. -/
theorem classify {k n : Nat} {x y : List α} (kp : 0 < k)
    (first : FirstCollision k n) (lx : x.length = n) (ly : y.length = n)
    (ne : x ≠ y) (h : EqualAt k x y) :
    ∃ a b : α, a ≠ b ∧ ∃ u v : Word, u.length = n ∧ v.length = n ∧
      u ≠ v ∧ EqualDeck k u v ∧ decode a b u = x ∧ decode a b v = y := by
  obtain ⟨a,b,ab,ax,ay⟩ := exact_minimal_uses_two kp first lx ly ne h
  have dx := decode_retained x ax
  have dy := decode_retained y ay
  refine ⟨a,b,ab,project a b x,project a b y,?_,?_,?_,?_,dx,dy⟩
  · simpa [decode,lx] using congrArg List.length dx
  · simpa [decode,ly] using congrArg List.length dy
  · intro eq
    rw [eq,dy] at dx
    exact ne dx.symm
  · intro p hp
    rw [project_count ab,project_count ab]
    exact h _ (by simp [decode,hp])

#print axioms classify
end SevenDeck.Alphabet

import SevenDeck

/-! A length-163 binary ten-deck collision. -/
namespace SevenDeck
set_option maxHeartbeats 120000000
set_option maxRecDepth 40000
set_option Elab.async false

def left10 := bits "1000110101011000110101100011100011100011010101011000110101011000111000111000110101010110001110001110001101010110001101010101100011100011100011010110001101010110001"
def right10 := bits "0110001110001101010110001101010110001101100011100011100011010101010110001110001101011000111000110101010101100011100011100011011000110101011000110101011000111000110"

private def tailCheck (q : Word) : Bool :=
  allWords 7 (fun p => Nat.beq (count left10 (p ++ q)) (count right10 (p ++ q)))

private theorem block0 : tailCheck [false,false,false] = true := by decide +kernel
private theorem block1 : tailCheck [false,false,true] = true := by decide +kernel
private theorem block2 : tailCheck [false,true,false] = true := by decide +kernel
private theorem block3 : tailCheck [false,true,true] = true := by decide +kernel
private theorem block4 : tailCheck [true,false,false] = true := by decide +kernel
private theorem block5 : tailCheck [true,false,true] = true := by decide +kernel
private theorem block6 : tailCheck [true,true,false] = true := by decide +kernel
private theorem block7 : tailCheck [true,true,true] = true := by decide +kernel

private theorem and_ok {a b : Bool} (ha : a = true) (hb : b = true) :
    (a && b) = true := by rw [ha, hb]; rfl

private theorem all_three (f : Word → Bool)
    (h0 : f [false,false,false] = true) (h1 : f [false,false,true] = true)
    (h2 : f [false,true,false] = true) (h3 : f [false,true,true] = true)
    (h4 : f [true,false,false] = true) (h5 : f [true,false,true] = true)
    (h6 : f [true,true,false] = true) (h7 : f [true,true,true] = true) :
    allWords 3 f = true :=
  and_ok (and_ok (and_ok h0 h4) (and_ok h2 h6)) (and_ok (and_ok h1 h5) (and_ok h3 h7))

private theorem tailProof : allWords 3 tailCheck = true :=
  all_three tailCheck block0 block1 block2 block3 block4 block5 block6 block7

private theorem split_length {w : Word} {n m : Nat} (h : w.length = n + m) :
    ∃ p q : Word, p.length = n ∧ q.length = m ∧ w = p ++ q := by
  induction n generalizing w with
  | zero => exact ⟨[], w, rfl, h.trans (Nat.zero_add _), rfl⟩
  | succ n ih =>
    cases w with
    | nil => rw [Nat.succ_add] at h; nomatch h
    | cons b w =>
      rw [Nat.succ_add] at h
      obtain ⟨p, q, hp, hq, he⟩ := ih (w := w) (Nat.succ.inj h)
      exact ⟨b :: p, q, congrArg Nat.succ hp, hq, congrArg (fun r => b :: r) he⟩

theorem pair10 : EqualDeck 10 left10 right10 := by
  intro w h
  obtain ⟨p, q, hp, hq, he⟩ := split_length (n := 7) (m := 3) h
  have ok := allWords_sound (k := 3) (test := tailCheck) tailProof q hq
  have yes := allWords_sound (k := 7) (test := fun r =>
    Nat.beq (count left10 (r ++ q)) (count right10 (r ++ q))) ok p hp
  rw [he]
  exact Nat.eq_of_beq_eq_true yes

theorem upperBound10 : CollisionAt 10 163 := by
  refine ⟨by decide, left10, right10, rfl, rfl, ?_, pair10⟩
  intro h
  have bad : (some true : Option Bool) = some false := congrArg List.head? h
  contradiction

#print axioms upperBound10
end SevenDeck

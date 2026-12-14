import Basic

namespace Planar

/- For r = (a,b), p = (c,t) on the upper semicircle with p strictly
   to the left of r, the chord r-p has positive projection on r and
   on its clockwise quarter turn (b,-a). -/
private theorem chord {a b c t : ℝ} (hb : 0 < b) (ht : 0 < t)
    (he : c ^ 2 + t ^ 2 = a ^ 2 + b ^ 2)
    (hle : c ≤ a) (hne : c = a → t = b → False) :
    0 < a * (a - c) + b * (b - t) ∧ 0 < a * t - b * c := by
  have hbt := add_pos hb ht
  have hac : 0 < a - c := by
    apply sub_pos.mpr
    apply lt_of_le_of_ne hle
    intro heq
    apply hne heq
    rw [heq] at he
    have hz : (b + t) * (t - b) = 0 := by linarith only [he]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (ne_of_gt hbt))
  constructor
  · linarith only [he, sq_pos_of_pos hac, sq_nonneg (b - t)]
  · have hsum : 0 < a ^ 2 + b ^ 2 + a * c + b * t := by
      linarith only [he, sq_nonneg (a + c), sq_pos_of_pos hbt]
    apply (mul_pos_iff_of_pos_left hbt).mp
    have hmul : (b + t) * (a * t - b * c) =
        (a - c) * (a ^ 2 + b ^ 2 + a * c + b * t) := by
      have he' : a * (c ^ 2 + t ^ 2) = a * (a ^ 2 + b ^ 2) := by rw [he]
      linarith only [he']
    rw [hmul]
    exact mul_pos hac hsum

/- The chords from p and q to r have positive dot product. Consequently
   the fourth corner p+q-r lies strictly outside the circle. -/
private theorem corner {a b c t e f : ℝ} (hb : 0 < b) (ht : 0 < t) (hf : 0 < f)
    (hp : c ^ 2 + t ^ 2 = a ^ 2 + b ^ 2)
    (hq : e ^ 2 + f ^ 2 = a ^ 2 + b ^ 2)
    (hc : c ≤ a) (he : e ≤ a)
    (hnc : c = a → t = b → False) (hne : e = a → f = b → False) :
    a ^ 2 + b ^ 2 < (c + e - a) ^ 2 + (t + f - b) ^ 2 := by
  obtain ⟨hpr, hps⟩ := chord hb ht hp hc hnc
  obtain ⟨hqr, hqs⟩ := chord hb hf hq he hne
  have hr : 0 < a ^ 2 + b ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_pos hb)
  have hd : 0 < (a - c) * (a - e) + (b - t) * (b - f) := by
    apply (mul_pos_iff_of_pos_left hr).mp
    linarith only [add_pos (mul_pos hpr hqr) (mul_pos hps hqs)]
  linarith only [hd, hp, hq]

theorem extreme {x y u v : Pt} (hx : 0 < x.2) (hy : 0 < y.2)
    (hu : 0 < u.2) (hv : 0 < v.2) (hne : x ≠ u) (hne' : y ≠ v)
    (hp : d x (R v) = d x (R y)) (hq : d u (R y) = d x (R y))
    (h1 : y.1 ≤ v.1) (h2 : u.1 ≤ x.1) : d x (R y) < d u (R v) := by
  simp only [d, R, sub_neg_eq_add] at hp hq ⊢
  have hm := corner (add_pos hx hy) (add_pos hx hv) (add_pos hu hy) hp hq
    (by linarith only [h1]) (by linarith only [h2])
    (by
      intro h k
      exact hne' (Prod.ext (by linarith only [h]) (by linarith only [k])))
    (by
      intro h k
      exact hne (Prod.ext (by linarith only [h]) (by linarith only [k])))
  linarith only [hm]

#print axioms extreme

end Planar

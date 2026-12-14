import Basic

/- Algebra at a putative four-point obstruction on the unit sphere.
   In an orthonormal normal direction n to the span of x,y write
     y' = y + a(qx - y) + t n,   x' = x + b(qy - x) + w n.
   Here q = x dot y, s = 1 - q^2. The two square equations express that
   the new vectors are unit. X,Y,N are values of the separating functional
   at x,y,n. The conclusion says that x' dot y' - q is strictly positive.
   This lemma checks the scalar step only, not the reduction to the sphere. -/
namespace Planar

theorem spherical_corner {a b t w q s X Y N : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hw : 0 < w) (hs : 0 < s)
    (hX : 0 < X) (hY : Y < 0)
    (hy : a*q*X + (1-a)*Y + t*N < 0)
    (hx : 0 < (1-b)*X + b*q*Y + w*N)
    (et : t^2 = a*(2-a)*s) (ew : w^2 = b*(2-b)*s) :
    0 < t*w - a*b*q*s := by
  by_contra! h
  have e1 : t*(2-b) ≤ a*q*w := by
    apply le_of_mul_le_mul_left _ (mul_pos hb hs)
    calc
      b*s*(t*(2-b)) = t*w*w := by rw [mul_assoc t w, ← sq, ew]; ring
      _ ≤ a*b*q*s*w := mul_le_mul_of_nonneg_right (sub_nonpos.mp h) hw.le
      _ = b*s*(a*q*w) := by ring
  have e2 : w*(2-a) ≤ b*q*t := by
    apply le_of_mul_le_mul_left _ (mul_pos ha hs)
    calc
      a*s*(w*(2-a)) = t*w*t := by
        rw [show t*w*t = w*t^2 by ring, et]
        ring
      _ ≤ a*b*q*s*t := mul_le_mul_of_nonneg_right (sub_nonpos.mp h) ht.le
      _ = a*s*(b*q*t) := by ring
  have pos := mul_pos (show 0 < a*q*w - t*(1-b) by linarith only [e1,ht]) hX
  have neg := mul_neg_of_pos_of_neg (show 0 < b*q*t - w*(1-a) by linarith only [e2,hw]) hY
  linarith only [pos,neg,mul_neg_of_pos_of_neg hw hy,mul_pos ht hx]

#print axioms spherical_corner
end Planar

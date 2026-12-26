import Erdos917.CoupledCubic
import Erdos917.CoupledBoundary

/-!
# Eliminating the correction for vertices missing all three anchors

Subtract half their number from the common-neighborhood size.
The stronger lower bound on the sum of the shore sizes exactly
compensates for this substitution. No positivity of the modified
size is needed in the cubic certificate.
-/

namespace Erdos917

theorem coupled_bound {n a b d u z A δ M : ℝ} (hn : 0 < n) (ha : 0 ≤ a)
    (hab : a ≤ b) (hbd : b ≤ d) (room : a+b < n) (hz : 0 ≤ z) (pos : 0 ≤ δ)
    (base : a^2+b^2+(n-a-b)*d ≤ M)
    (old : a^2+b^2+(n-a-b)*d+u*(1.6*n-(a+b)-2*d)+δ ≤ M)
    (new : a^2+b^2+(n-a-b)*d+u*((5/3)*n-(a+b)-2*d-z/3)+δ ≤ M)
    (low : 4*n-3*(a+b+d)-4*u+2*z ≤ A)
    (key : 0 < 1.6*n-(a+b)-2*d →
      (1.6*n-(a+b)-2*d)*(A^2+2*u*(2*n-(a+b+d)+z)-5.5*u^2-(a^2+b^2+d^2)) ≤
        (4*d+6*(1.6*n-(a+b)-2*d))*δ) :
    0.3682*n^2 ≤ M := by
  rcases le_or_gt ((5/3)*n-(a+b)-2*d) (0.113*n) with small | large
  · linarith only [coupled_small room.le small,base,sq_nonneg (a-b)]
  by_cases bad : 1.5*((5/3)*n-(a+b)-2*d) ≤ u ∨ 2*n-(a+b)-d ≤ 3.5*u ∨
      4*n-3*(a+b+d) ≤ 4*u
  · linarith only [coupled_boundary hn.le large.le bad,old,pos,sq_nonneg (a-b)]
  push Not at bad
  let s := u-z/2
  have hs : 0 < 1.6*n-(a+b)-2*d := by linarith only [large,hn]
  have total : a^2+b^2+(n-a-b)*d+s*((5/3)*n-(a+b)-2*d)+δ ≤ M := by
    unfold s
    linarith only [new,mul_le_mul_of_nonneg_left bad.1.le hz]
  have compare : (4*n-3*(a+b+d)-4*s)^2 + 2*s*(2*n-(a+b)-d) - 5.5*s^2 ≤
      A^2+2*u*(2*n-(a+b+d)+z)-5.5*u^2 := by
    have non : 0 ≤ 4*n-3*(a+b+d)-4*s := by unfold s; linarith only [bad.2.2,hz]
    have inc : 4*n-3*(a+b+d)-4*s ≤ A := by unfold s; linarith only [low]
    have h := pow_le_pow_left₀ non inc 2
    unfold s at h ⊢
    linarith only [h,mul_le_mul_of_nonneg_left bad.2.1.le hz,sq_nonneg z]
  have cert := coupled_cubic (u := s) hn.le (by linarith only [hab,hbd] : a+b ≤ 2*d) large.le
  have kp : 0 < 4*d+6*(1.6*n-(a+b)-2*d) := by linarith only [hs,ha,hab,hbd]
  have gap : 0 ≤ 4*d+5*(1.6*n-(a+b)-2*d) := by linarith only [hs,ha,hab,hbd]
  apply le_of_mul_le_mul_left _ kp
  linarith only [cert,key hs,mul_le_mul_of_nonneg_left total kp.le,
    mul_le_mul_of_nonneg_left compare hs.le,mul_nonneg gap (sq_nonneg (a-b))]

end Erdos917

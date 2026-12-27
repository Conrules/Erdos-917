import Erdos917.SharedQuadratic

/-!
# A continuous range of weights for the shared-color count

The common-neighbor term may be multiplied by any k at least
one because the other excess D is nonnegative. The unused
part of the third shore contributes with its actual coefficient.
-/

namespace Erdos917

theorem weighted_shared {u e p z A r b D L F k : ℝ}
    (hu : 0 ≤ u) (hp : 0 ≤ p) (fit : z ≤ r)
    (count : A-e ≤ p+z) (zero : 0 ≤ D)
    (charge : p*(3*p/2+z-b) ≤ D)
    (budget : u*e+D ≤ L) (loss : F = u*(r-z)) (hk : 1 ≤ k) :
    0 ≤ 6*k*L-k*u*(6*A-2*r-4*b)+(k*u+r-b)*(k*u+r-b)-2*k*F := by
  have pos : 0 ≤ k := le_trans zero_le_one hk
  have raw : k*u*e+D ≤ k*L := by
    linarith only [mul_le_mul_of_nonneg_left budget pos,mul_le_mul_of_nonneg_right hk zero]
  have low : 3*(A-e)-z-2*b ≤ 3*p+2*z-2*b := by linarith only [count]
  have term : p*(3*(A-e)-z-2*b) ≤ 2*D := by
    linarith only [charge,mul_le_mul_of_nonneg_left low hp]
  rw [loss]
  have sq := sq_nonneg (k*u+r-b)
  by_cases test : 0 ≤ 3*(A-e)-z-2*b
  · rcases le_total (2*k*u) (3*p) with big | small
    · linarith only [term,raw,sq,mul_le_mul_of_nonneg_right big test]
    have lim : 3*(A-e)-z-2*b ≤ 3*p+2*r-2*b := by linarith only [low,fit]
    have product := mul_le_mul_of_nonneg_left lim (sub_nonneg.mpr small)
    linarith only [term,raw,product,sq_nonneg (k*u-3*p-r+b)]
  have neg := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg pos hu) (not_le.mp test).le
  linarith only [neg,raw,zero,sq]

end Erdos917

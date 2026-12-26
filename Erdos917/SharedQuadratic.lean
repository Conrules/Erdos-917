import Erdos917.RealAccounts

/-!
# Eliminating the mass of the two exterior families

Let p be their combined mass and let z count reached points on
the third shore. The estimates give p+z ≥ A-e and z ≤ r. Here e
is the minimum excess of a common neighbor and u is the number of
common neighbors. A single square eliminates p without a case
split in the final certificate.
-/

namespace Erdos917

theorem shared_quadratic {u e p z A r b D L : ℝ}
    (hu : 0 ≤ u) (hp : 0 ≤ p) (fit : z ≤ r)
    (count : A-e ≤ p+z) (zero : 0 ≤ D)
    (charge : p*(3*p/2+z-b) ≤ D)
    (budget : u*e+D ≤ L) :
    0 ≤ 6*L-u*(6*A-2*r-4*b)+(u+r-b)*(u+r-b) := by
  have low : 3*(A-e)-r-2*b ≤ 3*p+2*z-2*b := by linarith only [count,fit]
  have term : p*(3*(A-e)-r-2*b) ≤ 2*D := by
    linarith only [charge,mul_le_mul_of_nonneg_left low hp]
  have sq := sq_nonneg (u+r-b)
  by_cases test : 0 ≤ 3*(A-e)-r-2*b
  · rcases le_total (2*u) (3*p) with big | small
    · linarith only [term,budget,sq,mul_le_mul_of_nonneg_right big test]
    have lim : 3*(A-e)-r-2*b ≤ 3*p+2*r-2*b := by linarith only [low,fit]
    have product := mul_le_mul_of_nonneg_left lim (sub_nonneg.mpr small)
    linarith only [term,budget,product,sq_nonneg (u-3*p-r+b)]
  have neg := mul_nonpos_of_nonneg_of_nonpos hu (not_le.mp test).le
  linarith only [neg,budget,zero,sq]

end Erdos917

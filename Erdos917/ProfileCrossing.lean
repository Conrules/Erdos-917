import Erdos917.ProfileJointCost

/-!
# Keeping the two additional rectangles nonnegative
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

variable {a b c d u v g t e i j p z w M : ℝ}

/-- In one order of the two shifts, one rectangle pays at full rate.
Only a shortfall in its width needs to be charged to the other. -/
theorem crossing_side (hz : 2*z ≤ b)
    (left : a-p ≤ c) (right : b ≤ d) (vd : 2*v ≤ d)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (cross : b ≤ 2*(z+v))
    (one : u*(d-z-v) ≤ w) (both : u*(d-z-v)+v*(c-p-u) ≤ w) :
    (a-2*p)*(b-2*z) ≤ 2*w := by
  have l : 0 ≤ b-2*z := by linarith only [hz]
  have k : 0 ≤ 2*(d-z-v)-(b-2*z) := by linarith only [right,vd]
  rcases le_total (a-2*p) u with hi|lo
  · linarith only [one,mul_nonneg hu k,mul_nonneg (sub_nonneg.mpr hi) l]
  · linarith only [both,mul_nonneg hu k,mul_nonneg hv (sub_nonneg.mpr left),
      mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr cross)]

theorem crossing_price (pi : i ≤ p) (zi : e-i ≤ z)
    (lo : 0 ≤ j) (hi : j ≤ e) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (pa : 2*p ≤ g+i) (zb : 2*z ≤ t+e-i)
    (uc : 2*u ≤ g+j) (vd : 2*v ≤ t+e-j)
    (ep : g+i ≤ 2*(p+u)) (ez : t+e-i ≤ 2*(z+v))
    (one : u*(t+e-j-z-v) ≤ w) (two : v*(g+j-p-u) ≤ w)
    (both : u*(t+e-j-z-v)+v*(g+j-p-u) ≤ w) :
    (g+i)*(t+e-i) ≤ 2*(p*(t+e-i-z)+z*(g+i-p)+w) := by
  rcases le_total j i with h|h
  · have a := crossing_side zb (show g+i-p ≤ g+j by linarith only [pi,lo])
      (by linarith only [h]) vd hu hv ez one both
    linarith only [a]
  · have a := crossing_side pa (show t+e-i-z ≤ t+e-j by linarith only [zi,hi])
      (by linarith only [h]) uc hv hu ep two (by linarith only [both])
    linarith only [a]

theorem no_full_crossing (few : 2*M < (g+i)*(t+e-i))
    (pi : i ≤ p) (zi : e-i ≤ z) (lo : 0 ≤ j) (hi : j ≤ e)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (pa : 2*p ≤ g+i) (zb : 2*z ≤ t+e-i)
    (uc : 2*u ≤ g+j) (vd : 2*v ≤ t+e-j)
    (base : p*(t+e-i-z)+z*(g+i-p)+w ≤ M)
    (one : u*(t+e-j-z-v) ≤ w) (two : v*(g+j-p-u) ≤ w)
    (both : u*(t+e-j-z-v)+v*(g+j-p-u) ≤ w)
    (cross : g+i ≤ 2*(p+u) ↔ t+e-i ≤ 2*(z+v)) :
    2*(p+u) < g+i ∧ 2*(z+v) < t+e-i := by
  have small : 2*(p+u) < g+i := by
    by_contra! h
    have b := crossing_price pi zi lo hi hu hv pa zb uc vd h (cross.mp h) one two both
    linarith only [b,base,few]
  exact ⟨small,lt_of_not_ge (fun h => not_lt.mpr (cross.mpr h) small)⟩

end Erdos917.Profile

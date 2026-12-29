import Erdos917.PriceDemand
import Erdos917.RowShare

/-!
# An edge price and a double price for a triangle

Both prices scale by the same multiplier. This avoids any lower bound
on the triple price in terms of the total mass.
-/

namespace Erdos917.Concentration
open Finset SimpleGraph
open scoped Classical

variable {x y z u v w p : ℝ}

theorem double_aux (hz : 0 ≤ z) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (edge : p ≤ u+v) (tri : p+p ≤ u+v+w) (small : z ≤ x) (small' : z ≤ y) :
    3*(x*y+x*z+y*z-(x*u+y*v+z*w)) ≤ (x+y+z-p)^2 := by
  rcases le_total x y with h|h
  · linarith only [mul_le_mul_of_nonneg_left edge (sub_nonneg.mpr small),
      mul_le_mul_of_nonneg_left tri hz,mul_le_mul_of_nonneg_right h hv,
      sq_nonneg (2*y-2*p-x-z),sq_nonneg (x-z)]
  linarith only [mul_le_mul_of_nonneg_left edge (sub_nonneg.mpr small'),
    mul_le_mul_of_nonneg_left tri hz,mul_le_mul_of_nonneg_right h hu,
    sq_nonneg (2*x-2*p-y-z),sq_nonneg (y-z)]

theorem double_price (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (uv : p ≤ u+v) (uw : p ≤ u+w) (vw : p ≤ v+w)
    (tri : p+p ≤ u+v+w) :
    3*(x*y+x*z+y*z-(x*u+y*v+z*w)) ≤ (x+y+z-p)^2 := by
  rcases le_total x y with l | l
  · rcases le_total z x with h | h
    · exact double_aux hz hu hv uv tri h (h.trans l)
    have t : p+p ≤ v+w+u := by linarith only [tri]
    linarith only [double_aux hx hv hw vw t l h]
  rcases le_total z y with h | h
  · exact double_aux hz hu hv uv tri (h.trans l) h
  have t : p+p ≤ u+w+v := by linarith only [tri]
  linarith only [double_aux hy hu hw uw t l h]

end Erdos917.Concentration
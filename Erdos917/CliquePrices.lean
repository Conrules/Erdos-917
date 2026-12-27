import Erdos917.Internal

/-!
# The scalar calculation on supports of size two and three
-/

namespace Erdos917.Concentration

variable {x y z u v w p : ℝ}

theorem price_pair (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (edge : p ≤ u+v) :
    4*(x*y-(x*u+y*v)) ≤ (x+y-p)^2 := by
  rcases le_total x y with h | h
  · linarith only [mul_le_mul_of_nonneg_left edge hx,
      mul_le_mul_of_nonneg_right h hv,sq_nonneg (x-y+p)]
  linarith only [mul_le_mul_of_nonneg_left edge hy,
    mul_le_mul_of_nonneg_right h hu,sq_nonneg (y-x+p)]

theorem price_three_aux (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (edge : p ≤ u+v)
    (tri : p+(x+y+z) ≤ u+v+w) (small : z ≤ x) (small' : z ≤ y) :
    4*(x*y+x*z+y*z-(x*u+y*v+z*w)) ≤ (x+y+z-p)^2 := by
  rcases le_total x y with h | h
  · linarith only [mul_le_mul_of_nonneg_left edge (sub_nonneg.mpr small),
      mul_le_mul_of_nonneg_left tri hz,mul_le_mul_of_nonneg_right h hv,
      sq_nonneg (x-y-z+p),sq_nonneg z,mul_nonneg hx hz]
  linarith only [mul_le_mul_of_nonneg_left edge (sub_nonneg.mpr small'),
    mul_le_mul_of_nonneg_left tri hz,mul_le_mul_of_nonneg_right h hu,
    sq_nonneg (y-x-z+p),sq_nonneg z,mul_nonneg hy hz]

theorem price_three (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (uv : p ≤ u+v) (uw : p ≤ u+w) (vw : p ≤ v+w)
    (tri : p+(x+y+z) ≤ u+v+w) :
    4*(x*y+x*z+y*z-(x*u+y*v+z*w)) ≤ (x+y+z-p)^2 := by
  rcases le_total x y with l | l
  · rcases le_total z x with h | h
    · exact price_three_aux hx hy hz hu hv uv tri h (h.trans l)
    have t : p+(y+z+x) ≤ v+w+u := by linarith only [tri]
    linarith only [price_three_aux hy hz hx hv hw vw t l h]
  rcases le_total z y with h | h
  · exact price_three_aux hx hy hz hu hv uv tri (h.trans l) h
  have t : p+(x+z+y) ≤ u+w+v := by linarith only [tri]
  linarith only [price_three_aux hx hz hy hu hw uw t l h]

end Erdos917.Concentration
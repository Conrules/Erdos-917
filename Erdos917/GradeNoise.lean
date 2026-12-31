import Erdos917.GradeUnits

/-!
# Uniform error terms in a directional rectangle inequality
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {a b e E U p j m g t w J z R S : ℝ}

theorem first_noise (z0 : 0 ≤ z) (ha : 0 < a) (u0 : 0 ≤ U)
    (cap : e+U ≤ a^2) (pmax : p ≤ w*a) (ww : w ≤ 1) :
    z*e+(1+z)*(p/a)*U ≤ w*U+z*a^2 := by
  have c := (div_le_iff₀ ha).mpr pmax
  have c1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c u0)
    (by positivity : 0 ≤ 1+z)
  have c2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ww u0) z0
  have c3 := mul_le_mul_of_nonneg_left cap z0
  linarith only [c1,c2,c3]

theorem second_noise (z0 : 0 ≤ z) (z1 : z ≤ 1) (ha : 0 < a) (cap : e ≤ a^2)
    (j0 : 0 ≤ j) (jmax : j ≤ J*a) (jj : J ≤ 2)
    (t0 : 0 ≤ t) (t1 : t ≤ 1) {d : ℝ} (dd : 0 ≤ d) :
    t^2*((1+z)*e+(1+z)^2*a*(j+2*d)) ≤
      t^2*(e+J*a^2)+7*z*a^2+8*a*d := by
  have aj := mul_le_mul_of_nonneg_left jmax ha.le
  have sj := mul_le_mul_of_nonneg_left jj (sq_nonneg a)
  have lim : a*j ≤ 2*a^2 := by linarith only [aj,sj]
  have a1 := mul_le_mul_of_nonneg_left cap z0
  have small : (1+z)^2 ≤ 1+3*z := by
    linarith only [mul_le_mul_of_nonneg_left z1 z0]
  have big : (1+z)^2 ≤ 4 := by linarith only [small,z1]
  have a2 := mul_le_mul_of_nonneg_right small (mul_nonneg ha.le j0)
  have a3 := mul_le_mul_of_nonneg_left lim z0
  have a4 := mul_le_mul_of_nonneg_right big (mul_nonneg ha.le dd)
  have sum : (1+z)*e+(1+z)^2*a*(j+2*d) ≤
      e+J*a^2+7*z*a^2+8*a*d := by linarith only [aj,a1,a2,a3,a4]
  have t2 : t^2 ≤ 1 := by linarith only [mul_le_mul_of_nonneg_left t1 t0,t1]
  have err := mul_le_mul_of_nonneg_right t2
    (by positivity : 0 ≤ 7*z*a^2+8*a*d)
  linarith only [mul_le_mul_of_nonneg_left sum (sq_nonneg t),err]


end Erdos917.ColumnElim

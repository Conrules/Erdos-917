import Erdos917.ProfileResidualCorners

/-!
# The cost of crossing both size thresholds in a union
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

variable {a b c d u v g t e i j p z x y M : ℝ}

theorem combined_cross_cost (pa : 2*p ≤ a) (zb : 2*z ≤ b)
    (uc : 2*u ≤ c) (vd : 2*v ≤ d)
    (ep : a ≤ 2*(p+u)) (ez : b ≤ 2*(z+v))
    (eu : c ≤ 2*(p+u)) (ev : d ≤ 2*(z+v)) :
    2*a*b+2*c*d-a*d-b*c ≤
      4*(p*(b-z)+z*(a-p)+u*(d-z-v)+v*(c-p-u)) := by
  linarith only [
    mul_nonneg (sub_nonneg.mpr pa) (sub_nonneg.mpr ez),
    mul_nonneg (sub_nonneg.mpr zb) (sub_nonneg.mpr ep),
    mul_nonneg (sub_nonneg.mpr uc) (sub_nonneg.mpr ev),
    mul_nonneg (sub_nonneg.mpr vd) (sub_nonneg.mpr eu),
    mul_nonneg (sub_nonneg.mpr pa) (sub_nonneg.mpr vd),
    mul_nonneg (sub_nonneg.mpr zb) (sub_nonneg.mpr uc)]

theorem shifted_product (gt : t ≤ g) (lo : 0 ≤ i) (hi : i ≤ e) :
    (g+e)*t ≤ (g+i)*(t+e-i) := by
  linarith only [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ g+i-t by linarith only [gt,lo])]

theorem shifted_pair (gt : t ≤ g) (il : 0 ≤ i) (iu : i ≤ e) (jl : 0 ≤ j) (ju : j ≤ e) :
    2*(g+e)*t-e^2 ≤
      2*(g+i)*(t+e-i)+2*(g+j)*(t+e-j)-(g+i)*(t+e-j)-(t+e-i)*(g+j) := by
  linarith only [shifted_product gt il iu, shifted_product gt jl ju,
    mul_nonneg (show 0 ≤ e-i+j by linarith only [iu,jl])
      (show 0 ≤ e-j+i by linarith only [ju,il])]

theorem no_threshold_jump (gt : t ≤ g) (il : 0 ≤ i) (iu : i ≤ e)
    (jl : 0 ≤ j) (ju : j ≤ e) (few : 4*M < 2*(g+e)*t-e^2)
    (pa : 2*p ≤ g+i) (zb : 2*z ≤ t+e-i)
    (uc : 2*u ≤ g+j) (vd : 2*v ≤ t+e-j)
    (cost : p*(t+e-i-z)+z*(g+i-p)+u*(t+e-j-z-v)+v*(g+j-p-u) ≤ M)
    (first : g+i ≤ 2*(p+u) ↔ t+e-i ≤ 2*(z+v))
    (second : g+j ≤ 2*(p+u) ↔ t+e-j ≤ 2*(z+v)) :
    2*(p+u) < g+i ∧ 2*(z+v) < t+e-i := by
  have lp : 2*(p+u) < g+i := by
    by_contra! ep
    have ez := first.mp ep
    have eu : g+j ≤ 2*(p+u) := by
      rcases le_total i j with le|ge
      · exact second.mpr (by linarith only [ez,le])
      · linarith only [ep,ge]
    have b := combined_cross_cost pa zb uc vd ep ez eu (second.mp eu)
    linarith only [b,cost,few,shifted_pair gt il iu jl ju]
  exact ⟨lp,lt_of_not_ge (fun h => not_lt.mpr (first.mpr h) lp)⟩

theorem shifted_sides (few : 2*M < a*b)
    (cost : p*(b-z)+z*(a-p) ≤ M) :
    a ≤ 2*p ↔ b ≤ 2*z := by
  constructor
  · intro h
    by_contra! fail
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr fail.le),few,cost]
  · intro h
    by_contra! fail
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr fail.le),few,cost]

end Erdos917.Profile

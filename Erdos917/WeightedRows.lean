import Erdos917.ClippedWeights

/-!
# Combining the excess cost of a vertex with two payments
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {T v e p d m U n : ℝ}

/-- The tangent is exact when v + t = 1 and the vertex uses its whole discount. -/
theorem weighted_excess (pe : 0 ≤ e) (nv : 0 ≤ v)
    (pay : v = 0 ∨ 0 < T ∧ T*v ≤ T-e) (t : ℝ) :
    v*e ≤ (1-t)^2*e+v*(t^2*T) := by
  rcases pay with z|⟨pos,bill⟩
  · rw [z,zero_mul,zero_mul,add_zero]
    exact mul_nonneg (sq_nonneg _) pe
  rcases le_total v ((1-t)^2) with low|high
  · exact (mul_le_mul_of_nonneg_right low pe).trans
      (le_add_of_nonneg_right (mul_nonneg nv (mul_nonneg (sq_nonneg _) pos.le)))
  have bound : e ≤ T*(1-v) := by linarith only [bill]
  linarith only [mul_le_mul_of_nonneg_left bound (sub_nonneg.mpr high),
    mul_nonneg pos.le (sq_nonneg (v+t-1))]

theorem RowPrice.weighted (r : RowPrice m d T e U)
    (share : RowShare T U n p) (hm : 0 ≤ m) (len : d ≤ n)
    (nv : 0 ≤ v) (top : v ≤ 1) (pay : v = 0 ∨ 0 < T ∧ T*v ≤ T-e) :
    v*(d-m) ≤ p := by
  rcases pay with z|⟨pos,bill⟩
  · rw [z,zero_mul]
    exact share.non
  rcases share.full with all|⟨_,up⟩
  · have hn := share.non.trans_eq all
    rw [all]
    exact (mul_le_mul_of_nonneg_left ((sub_le_self d hm).trans len) nv).trans
      ((mul_le_mul_of_nonneg_right top hn).trans_eq (one_mul _))
  apply le_of_mul_le_mul_left _ pos
  linarith only [r (T*v) (mul_nonneg pos.le nv) (by linarith only [bill]),up]

theorem RowPrice.discounted {l b μ i : ℝ} (r : RowPrice m d T e U)
    (share : RowShare T U n p) (hm : 0 ≤ m) (len : d ≤ n)
    (nv : 0 ≤ v) (top : v ≤ 1) (pay : v = 0 ∨ 0 < T ∧ T*v ≤ T-e)
    (pe : 0 ≤ e) (cost : l ≤ e+b+d-m+i) (width : l ≤ μ) (t : ℝ) :
    l ≤ (1-t)^2*e+v*(t^2*T+b-μ)+(p+μ)+v*i := by
  linarith only [weighted_excess pe nv pay t,r.weighted share hm len nv top pay,
    mul_le_mul_of_nonneg_left cost nv,mul_le_mul_of_nonneg_left width (sub_nonneg.mpr top)]

end Erdos917

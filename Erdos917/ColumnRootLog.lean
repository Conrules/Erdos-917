import Erdos917.VariationConflict

/-!
# The linear logarithmic test at the square root scale
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

open Real Filter Variation
variable {n L x k η K : ℝ}

theorem log_bound_sqrt (hn : 0 < n) : log n ≤ √n := by
  have hs : 0 < √n := sqrt_pos.mpr hn
  have lt := log_le_sub_one_of_pos (sqrt_pos.mpr hs)
  rw [log_sqrt hs.le,log_sqrt hn.le] at lt
  linarith only [lt,sq_nonneg (√(√n)-2),Real.sq_sqrt hs.le]

theorem exp_times_width (hn : 0 < n)
    (width : k^2 ≤ n*log n) (h : x ≤ 1/4*log n) :
    exp x*k ≤ n := by
  have e : (exp x)^2 ≤ √n := by
    rw [sq,← exp_add,← log_le_log_iff (exp_pos _) (sqrt_pos.mpr hn),log_exp,log_sqrt hn.le]
    linarith only [h]
  have b := mul_le_mul_of_nonneg_left (log_bound_sqrt hn) hn.le
  have u := mul_le_mul e (width.trans b) (sq_nonneg k) (sqrt_nonneg n)
  have v : (exp x*k)^2 ≤ n^2 := by
    rw [mul_pow]
    refine u.trans_eq ?_
    rw [← mul_assoc,mul_comm (√n) n,mul_assoc,← sq,Real.sq_sqrt hn.le,sq]
  exact le_of_sq_le_sq v hn.le

noncomputable def allowance (L η : ℝ) := min 1 (min η (1/4)/(2*linearRate L*(1+35840*L^2)))

theorem allowance_pos (hL : 1 ≤ L) (hp : 0 < η) : 0 < allowance L η := by
  have u := linear_pos hL
  unfold allowance
  positivity

theorem linear_stage (hn : 0 < n) (hL : 1 ≤ L) (hp : 0 < η)
    (hk : 0 < k) (low : n ≤ k^2) (upper : k^2 ≤ allowance L η*n*log n)
    (small : x ≤ k) :
    stage L x k n*k ≤ n ∧ stage L x k n ≤ exp (η*log n) := by
  have ll := linear_pos hL
  have p := allowance_pos hL hp
  have lp : 0 ≤ log n := le_of_mul_le_mul_left
    (show allowance L η*n*0 ≤ allowance L η*n*log n by
      rw [mul_zero]; exact hn.le.trans (low.trans upper)) (by positivity)
  have u : 2*linearRate L*(1+35840*L^2)*allowance L η ≤ min η (1/4) :=
    (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
  have cost : linearRate L*(1+35840*L^2*x*k/n) ≤ min η (1/4)*log n := by
    apply le_of_mul_le_mul_right _ hn
    have a := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right small hk.le)
      (show 0 ≤ linearRate L*(35840*L^2) by positivity)
    have b := mul_le_mul_of_nonneg_left low ll.le
    have c := mul_le_mul_of_nonneg_left upper
      (show 0 ≤ 2*linearRate L*(1+35840*L^2) by positivity)
    have d := mul_le_mul_of_nonneg_right u (mul_nonneg lp hn.le)
    have f : 0 ≤ linearRate L*(1+35840*L^2)*k^2 := by positivity
    rw [mul_assoc,add_mul,div_mul_cancel₀ _ hn.ne']
    linarith only [a,b,c,d,f]
  constructor
  · apply exp_times_width hn
    · have e : allowance L η ≤ 1 := min_le_left _ _
      exact upper.trans (by linarith only [mul_le_mul_of_nonneg_right e (mul_nonneg hn.le lp)])
    exact cost.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) lp)
  exact exp_le_exp.mpr (cost.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) lp))

end Erdos917.ColumnElim

import Erdos917.DrawLog

/-!
# A matching-dependent choice of the sampling scale
-/

namespace Erdos917.Draw
open Finset SimpleGraph
open scoped Classical

open Real

variable {d n k m s : ℝ}


/-- The column count still grows like the square root of log n.
The scale in the covariance estimate can grow much more slowly. -/
noncomputable def spread (n k : ℝ) := min (log n) (1+n/(1+k))

noncomputable def allowance (d : ℝ) := min (rate d) (d^4/3840)

theorem allowance_pos (hd : 0 < d) : 0 < allowance d :=
  lt_min (rate_pos hd) (by positivity)

theorem spread_gt (l : 1 < log n) (np : 0 < n) (kp : 0 ≤ k) :
    1 < spread n k := lt_min l (lt_add_of_pos_right _ (by positivity))

theorem spread_mul (np : 0 < n) (kp : 0 ≤ k) (upper : k ≤ n) :
    spread n k * (30*k) ≤ 60*n := by
  have h : n/(1+k)*k ≤ n := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  have v := mul_le_mul_of_nonneg_right (min_le_right (log n) (1+n/(1+k))) kp
  unfold spread
  linarith

theorem root_log (sp : 0 < s) : sqrt s * log s ≤ 2*s := by
  have b := log_le_self (sqrt_nonneg s)
  rw [log_sqrt sp.le] at b
  linarith only [mul_le_mul_of_nonneg_left b (sqrt_nonneg s),sq_sqrt sp.le]

theorem spread_overlap (dp : 0 < d) (np : 0 < n) (sp : 0 < s)
    (kp : 0 ≤ k) (sk : s*k ≤ 60*n) (prod : m*k ≤ allowance d*n*log s)
    (lp : 0 ≤ log s) : 32*sqrt s*m*k^2 ≤ (d^2*n)^2 := by
  have b : allowance d ≤ d^4/3840 := min_le_right _ _
  have p : m*k ≤ d^4/3840*n*log s :=
    prod.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right b np.le) lp)
  calc
    _ = 32*sqrt s*k*(m*k) := by ring
    _ ≤ 32*sqrt s*k*(d^4/3840*n*log s) := by gcongr
    _ = (d^4*n*k/120)*(sqrt s*log s) := by ring
    _ ≤ (d^4*n*k/120)*(2*s) := mul_le_mul_of_nonneg_left (root_log sp) (by positivity)
    _ = (d^4*n/60)*(s*k) := by ring
    _ ≤ (d^4*n/60)*(60*n) := by gcongr
    _ = _ := by ring

end Erdos917.Draw

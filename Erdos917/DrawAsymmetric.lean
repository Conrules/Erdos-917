import Erdos917.DrawScale
import Erdos917.DrawBudget

/-!
# The product of two different private bounds
-/

namespace Erdos917.Draw
open Finset SimpleGraph
open scoped Classical

open Real Filter

variable {d n k m s : ℝ}


theorem asymmetric (dp : 0 < d) (np : 0 < n) (mp : 0 < m) (mk : m ≤ k)
    (u1 : 20 ≤ sqrt (log n)) (big : 10*|log (d^2)| ≤ sqrt (log n))
    (s1 : 1 < s) (small : s ≤ log n) (charge : s*k ≤ 60*n)
    (prod : m*k ≤ allowance d*n*log s) :
    Window n d m k (log s/8) ⌈4*sqrt (log n)⌉₊ := by
  have sp : 0 < s := by linarith
  have cp := log_pos s1
  have logp := sp.trans_le small
  have E : exp (4*(log s/8)) = sqrt s := by
    rw [show 4*(log s/8) = log s/2 by ring,exp_half,exp_log sp]
  have mv : m^2 ≤ n*(sqrt (log n))^2 := by
    rw [sq_sqrt logp.le,sq m]
    apply (mul_le_mul_of_nonneg_left mk mp.le).trans
    apply prod.trans
    have b : allowance d ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
    exact mul_le_mul (mul_le_of_le_one_left np.le b)
      ((log_le_self sp.le).trans small) cp.le np.le
  refine ⟨dp,mp,by positivity,?_,?_,?_,?_⟩
  · rw [E]
    exact (mul_le_mul_of_nonneg_left (sqrt_le_sqrt small) (show (0:ℝ) ≤ 4 by norm_num)).trans
      (Nat.le_ceil _)
  · have ex : exp ((sqrt (log n))^2) = n := by rw [sq_sqrt logp.le,exp_log np]
    exact bulk dp np ex u1 big (Nat.ceil_lt_add_one (by positivity)).le mv
  · have a : allowance d ≤ d^2/512 := (min_le_left _ _).trans (min_le_right _ _)
    have b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a np.le) cp.le
    linarith only [b,prod]
  rw [E]
  exact spread_overlap dp np sp (mp.le.trans mk) charge prod cp.le

theorem eventual_pass (dp : 0 < d) :
    ∀ᶠ n : ℕ in atTop, ∀ r k : ℕ, r ≤ k → k ≤ n →
      (r:ℝ)*k ≤ allowance d/900*n*log (spread n k) →
      Pass n d (30*r) (30*k) := by
  have a : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have b : Tendsto (fun n : ℕ => sqrt (log (n:ℝ))) atTop atTop := tendsto_sqrt_atTop.comp a
  filter_upwards [eventually_gt_atTop 0,b.eventually (eventually_ge_atTop 20),
    b.eventually (eventually_ge_atTop (10*|log (d^2)|)),
    a.eventually (eventually_gt_atTop 1)] with n np h l lg r v rv vn q
  by_cases z : r = 0
  · subst r
    left
    simp only [mul_zero,Nat.cast_zero,zero_mul]
    positivity
  have rp := Nat.pos_of_ne_zero z
  have sp := spread_gt lg (Nat.cast_pos.mpr np) (Nat.cast_nonneg v)
  have sk := spread_mul (Nat.cast_pos.mpr np) (Nat.cast_nonneg v) (Nat.cast_le.mpr vn)
  right
  refine ⟨_,_,asymmetric dp (Nat.cast_pos.mpr np) (by positivity)
    (Nat.cast_le.mpr (Nat.mul_le_mul_left 30 rv)) h l sp (min_le_left _ _) ?_ ?_⟩
  · push_cast
    exact sk
  push_cast
  linarith only [q]

end Erdos917.Draw

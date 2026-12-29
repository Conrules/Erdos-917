import Erdos917.DrawLaw

/-!
# Exponential scale for the number of column samples
-/

namespace Erdos917.Draw
open Finset SimpleGraph
open scoped Classical

open Real

variable {d n u m k : ℝ} {t : ℕ}


theorem exp_cost (dp : 0 < d) (u1 : 1 ≤ u) (big : 10 * |log (d^2)| ≤ u)
    (length : (t:ℝ) ≤ 4*u + 1) :
    exp (u^2/2) ≤ exp (u^2) * (d^2)^t := by
  have low := neg_le_abs (log (d^2))
  have c : -(t:ℝ)*log (d^2) ≤ u^2/2 := by
    have h₁ := mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α:=ℝ) t)
    have h₂ := mul_le_mul_of_nonneg_right
      (show (t:ℝ) ≤ 5*u by linarith) (abs_nonneg (log (d^2)))
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left big (show 0 ≤ u by linarith)]
  have eq : (d^2)^t = exp (t*log (d^2)) := by
    rw [exp_nat_mul,exp_log (by positivity)]
  rw [eq,← exp_add,exp_le_exp]
  linarith

theorem bulk (dp : 0 < d) (np : 0 < n) (eq : exp (u^2) = n) (u1 : 20 ≤ u)
    (big : 10*|log (d^2)| ≤ u) (len : (t:ℝ) ≤ 4*u+1) (mv : m^2 ≤ n*u^2) :
    32*m^2 < n^2*(d^2)^t := by
  have b := pow_div_factorial_le_exp (u^2/2) (by positivity) 2
  norm_num [Nat.factorial] at b
  have up : 32*u^2 < exp (u^2/2) := by
    have h : 256 < u^2 := by nlinarith
    linarith only [b,mul_lt_mul_of_pos_left h (show 0 < u^2 by nlinarith)]
  have fat := exp_cost dp (by linarith) big len
  rw [eq] at fat
  linarith only [mv,mul_lt_mul_of_pos_left (up.trans_le fat) np]

theorem wide (dp : 0 < d) (np : 0 < n) (eq : exp (u^2) = n)
    (big : 122880/d^8 ≤ u^2) (mv : m^2 ≤ n*u^2) (kv : k^2 ≤ n*u^2) :
    32*u*m*k^2 ≤ (d^2*n)^2 := by
  have q : 122880 ≤ d^8*u^2 := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp big
  have e := pow_div_factorial_le_exp (u^2) (by positivity) 5
  rw [eq] at e
  norm_num [Nat.factorial] at e
  have enough : 1024*u^8 ≤ d^8*n := by
    linarith only [mul_le_mul_of_nonneg_right q (show 0 ≤ u^8 by positivity),
      mul_le_mul_of_nonneg_left e (show 0 ≤ d^8 by positivity)]
  have bound : (32*u*m*k^2)^2 ≤ ((d^2*n)^2)^2 := by
    calc
      _ = 1024*u^2*m^2*(k^2)^2 := by ring
      _ ≤ 1024*u^2*(n*u^2)*(n*u^2)^2 := by gcongr
      _ = 1024*u^8*n^3 := by ring
      _ ≤ d^8*n*n^3 := mul_le_mul_of_nonneg_right enough (by positivity)
      _ = _ := by ring
  exact le_of_sq_le_sq bound (sq_nonneg _)

end Erdos917.Draw

import Erdos917.Score

/-!
# Linear estimates from the degree deviation

A tangent bound in the shifted missing degree avoids square roots
when the three vertices are chosen in succession. All numerical
constants in this file are rational.
-/

namespace Erdos917
open Finset SimpleGraph

variable {V : Type*} [Fintype V] (F : SimpleGraph V)

theorem score_tangent (x : V) (t : ℝ) :
    (rowLoss F x : ℝ) + scaleN V / 5 *
      ((9 - t^2) * cost F 2 x + (2*t - 6) * scaleN V) ≤ anchorScore F x := by
  have h : (9 - t^2) * cost F 2 x + (2*t - 6) * scaleN V ≤ deviation F x := by
    unfold deviation
    rw [le_div_iff₀ (cost_pos F (by norm_num) x)]
    linarith only [sq_nonneg (t * cost F 2 x - scaleN V)]
  exact add_le_add_right (mul_le_mul_of_nonneg_left h
    (div_nonneg (scaleN_pos V).le (by norm_num))) _

theorem first_cost (x : V) (small : anchorScore F x ≤ 0.00231 * scaleN V ^ 2) :
    0.30 * scaleN V ≤ cost F 2 x ∧ cost F 2 x ≤ 0.36 * scaleN V := by
  have p := scaleN_pos V
  have h : (0 : ℝ) ≤ rowLoss F x := Nat.cast_nonneg _
  constructor
  · apply le_of_mul_le_mul_left _ p
    linarith only [score_tangent F x (10/3),h,small,sq_nonneg (scaleN V)]
  · apply le_of_mul_le_mul_left _ p
    linarith only [score_tangent F x 2.75,h,small,sq_nonneg (scaleN V)]

theorem second_cost (x : V) (small : anchorScore F x ≤ 0.00435 * scaleN V ^ 2) :
    0.30 * scaleN V ≤ cost F 2 x ∧ cost F 2 x ≤ 0.365 * scaleN V := by
  have p := scaleN_pos V
  have h : (0 : ℝ) ≤ rowLoss F x := Nat.cast_nonneg _
  constructor
  · apply le_of_mul_le_mul_left _ p
    linarith only [score_tangent F x (10/3),h,small,sq_nonneg (scaleN V)]
  · apply le_of_mul_le_mul_left _ p
    linarith only [score_tangent F x 2.75,h,small,sq_nonneg (scaleN V)]

theorem last_cost (x : V) :
    0.27 * scaleN V ^ 2 ≤ scaleN V * cost F 2 x + 0.5 * anchorScore F x := by
  have c : 0 ≤ scaleN V * cost F 2 x :=
    mul_nonneg (scaleN_pos V).le (cost_pos F (by norm_num) x).le
  linarith only [c,Nat.cast_nonneg (α := ℝ) (rowLoss F x),score_tangent F x 4.35]

end Erdos917

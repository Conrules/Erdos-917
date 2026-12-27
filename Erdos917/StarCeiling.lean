import Erdos917.PairStar
import Erdos917.ShiftedGreedy

/-!
# Compatibility of the triangle price with the marked pair price

The unshifted greedy lower bound already controls the sum of the
three costs. This avoids a minimum of two linear functions.
-/

namespace Erdos917
open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {F : SimpleGraph V} {a b c : V} {τ : ℕ}

theorem GreedyTriangle.sum_ceiling (h : GreedyTriangle F a b c)
    (low : totalCost F 4 < 0.398*(Fintype.card V : ℝ)^2) :
    cost F 4 a+cost F 4 b+cost F 4 c < 1.22*(Fintype.card V : ℝ) := by
  let n : ℝ := Fintype.card V
  let S := cost F 4 a+cost F 4 b+cost F 4 c
  have high : S ≤ 2.78*n := by
    unfold S n
    linarith only [h.room,h.last_bound low,Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
  by_contra! bad
  have non : 0 ≤ (S-1.22*n)*(2.78*n-S) :=
    mul_nonneg (sub_nonneg.mpr bad) (sub_nonneg.mpr high)
  have sq := sq_nonneg (3*(cost F 4 a+cost F 4 b)-(S+n))
  unfold S n at sq non
  linarith only [h.base,low,sq,non,sq_nonneg (cost F 4 a-cost F 4 b),
    sq_nonneg (Fintype.card V : ℝ)]

theorem GreedyTriangle.star_ceiling (h : GreedyTriangle F a b c)
    (low : totalCost F 4 < 0.398*(Fintype.card V : ℝ)^2) (lim : τ ≤ 780) :
    (τ : ℝ)/1000*(Fintype.card V+2) ≤
      2*((Fintype.card V : ℝ)+2)-(cost F 4 a+cost F 4 b+cost F 4 c) := by
  have cap : (τ : ℝ) ≤ 780 := by exact_mod_cast lim
  linarith only [h.sum_ceiling low,mul_le_mul_of_nonneg_right cap
    (show 0 ≤ (Fintype.card V : ℝ)+2 by positivity)]

end Erdos917

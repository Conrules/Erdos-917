import Erdos917.WingLinear

/-!
# A two-vertex obstruction

The common-neighbor count cancels after charging the two endpoints.
This gives a constraint using just the endpoints of a retained edge.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {F G : SimpleGraph V} {a b : V} {s t : ℝ}

theorem cross_absorb (F : SimpleGraph V) (a b : V) {u k : ℝ}
    (hu : 0 ≤ u) (uk : u ≤ k) :
    k * (crossLoss F a b : ℝ) + u * innerLoss F a b ≤ k * rowLoss F a := by
  have h : 0 ≤ innerLoss F a b := sum_nonneg fun _ _ => Nat.cast_nonneg _
  linarith only [mul_le_mul_of_nonneg_left (inner_budget F a b) (hu.trans uk),
    mul_le_mul_of_nonneg_right uk h]

/-- Separate thresholds for the two endpoints, both capped by the
number of common neighbors. -/
theorem Narrow.edge_product (nar : Narrow G F) (crit : EdgeCritical G 5) (le : F ≤ G)
    (ab : F.Adj a b)
    (sa : s + 2 * overlap F a b + 8 ≤ cost F 2 a)
    (tb : t + 2 * overlap F b a + 8 ≤ cost F 2 b)
    (sk : s ≤ ((outNbr F a ∩ outNbr F b).card : ℝ))
    (tk : t ≤ ((outNbr F a ∩ outNbr F b).card : ℝ)) :
    max 0 s * max 0 t ≤ 2 * ((rowLoss F a : ℝ) + rowLoss F b) := by
  rcases le_or_gt s 0 with hs | hs
  · rw [max_eq_left hs,zero_mul]
    positivity
  rcases le_or_gt t 0 with ht | ht
  · rw [max_eq_left ht,mul_zero]
    positivity
  rw [max_eq_right hs.le,max_eq_right ht.le]
  apply le_of_mul_le_mul_left _ (hs.trans_le sk)
  have h := nar.wing_total crit le ab hs.le ht.le sa tb
  have x := cross_absorb F a b ht.le tk
  have y := cross_absorb F b a hs.le sk
  rw [crossLoss_symm] at y
  linarith only [h,x,y]

/-- A lower support line with arbitrary nonnegative slope. -/
theorem Narrow.edge_line (nar : Narrow G F) (crit : EdgeCritical G 5) (le : F ≤ G)
    (ab : F.Adj a b) {u : ℝ} (hu : 0 ≤ u)
    (sa : s + 2 * overlap F a b + 8 ≤ cost F 2 a)
    (sb : s + 2 * overlap F a b + 8 ≤ cost F 2 b)
    (sk : s ≤ scaleN V - cost F 2 a - cost F 2 b) :
    u * s ≤ (rowLoss F a : ℝ) + rowLoss F b + u^2 / 2 := by
  rw [overlap_symm] at sb
  have h := sk.trans (common_count F a b)
  have pay := nar.edge_product crit le ab sa sb h h
  linarith only [pay,sq_nonneg (max 0 s - u),
    mul_le_mul_of_nonneg_left (le_max_right (0 : ℝ) s) hu]

end Erdos917

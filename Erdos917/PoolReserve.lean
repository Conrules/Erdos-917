import Erdos917.PoolStable
import Erdos917.PoolResidual

/-!
# Charging every excluded vertex and the neighbors of a cheapest one
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c x y : V}
    {A W X D U B I : Finset V} {α β d L R w t m T H p q : ℝ}

/-- A reserve for the matching and a row discount after reducing every
excess by the same amount. The row estimate is optional at full price. -/
structure PoolReserve (F : SimpleGraph V) (W : Finset V) (α m w T : ℝ) : Prop where
  non : ∀ x ∈ W, α ≤ cost F 4 x
  prior : ∀ r : ℝ, 0 ≤ r → m*(w-2*r) ≤ ∑ y ∈ W, max 0 (cost F 4 y-α-r)
  row : ∀ x ∈ W, ∀ r : ℝ, 0 ≤ r → 2*r ≤ T → cost F 4 x-α ≤ r →
    m*(w-2*r)+(((W.filter (F.Adj x)).card : ℝ)-m)*(T-2*r) ≤
      ∑ y ∈ W, max 0 (cost F 4 y-α-r)

theorem pool_tail {r : ℝ} (base : ∀ x ∈ W, α ≤ cost F 4 x) (nr : 0 ≤ r)
    (sub : A ⊆ W) (high : ∀ x ∈ A, r ≤ cost F 4 x-α) :
    (∑ x ∈ W, max 0 (cost F 4 x-α-r)) + A.card*r ≤ extraCost F W α := by
  have charge (x) (hx : x ∈ W) :
      max 0 (cost F 4 x-α-r) + (if x ∈ A then r else 0) ≤ cost F 4 x-α := by
    by_cases h : x ∈ A
    · rw [if_pos h,max_eq_right (sub_nonneg.mpr (high x h))]
      exact (sub_add_cancel _ _).le
    rw [if_neg h,add_zero]
    exact max_le (sub_nonneg.mpr (base _ hx)) (sub_le_self _ nr)
  have sum := sum_le_sum charge
  have eq : W.filter (· ∈ A) = A := by
    ext x
    exact mem_filter.trans ⟨fun t => t.2,fun h => ⟨sub h,h⟩⟩
  rw [sum_add_distrib,← sum_filter,eq,sum_const,nsmul_eq_mul] at sum
  exact sum

theorem pool_tail_cost {r l k : ℝ} (nr : 0 ≤ r) (less : r < t)
    (hh : 0 ≤ H) (fee : 2*t ≤ T) (extra : H < (l-t)*T)
    (bill : k*r+(l-r)*(T-2*r) ≤ H) : k*t ≤ H := by
  have pt := nr.trans_lt less
  have pf := lt_of_lt_of_le (show 0 < 2*t by positivity) fee
  have shift : H < (l-r)*T := extra.trans_le (mul_le_mul_of_nonneg_right
    (sub_le_sub_left less.le l) pf.le)
  have eq : k*r*T < 2*r*H := by
    linarith only [mul_le_mul_of_nonneg_right bill pf.le,
      mul_lt_mul_of_pos_right shift (show 0 < T-2*r by linarith only [less,fee])]
  have kt : k*T < 2*H := by
    have rp : 0 < r := lt_of_le_of_ne nr (by
      intro h
      rw [← h] at eq
      linarith only [eq])
    apply lt_of_mul_lt_mul_left _ rp.le
    linarith only [eq]
  by_cases sign : 0 ≤ k
  · linarith only [kt,mul_le_mul_of_nonneg_left fee sign]
  exact (mul_nonpos_of_nonpos_of_nonneg (not_le.mp sign).le pt.le).trans hh

end Erdos917

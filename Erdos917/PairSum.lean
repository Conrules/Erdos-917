import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Charging a symmetric relation by ratios

Any symmetric set of ordered pairs has average cost at least one
when the cost of a pair is a ratio of positive vertex weights.
We will use this for the nonedges and also for the full relation.
-/

namespace Erdos917
open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {R : V → V → Prop} [DecidableRel R]

theorem sum_reverse (sym : ∀ x y, R x y → R y x) (f : V → V → ℝ) :
    (∑ x, ∑ y ∈ univ.filter (R x), f x y) =
      ∑ x, ∑ y ∈ univ.filter (R x), f y x := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases h : R x y
  · rw [if_pos h,if_pos (sym x y h)]
  · rw [if_neg h,if_neg (mt (sym y x) h)]

private theorem two_ratios (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    2 ≤ a * (1 / b) + b * (1 / a) := by
  field_simp
  linarith only [sq_nonneg (a - b)]

/-- The diagonal is allowed to belong to the relation. -/
theorem ratio_sum (sym : ∀ x y, R x y → R y x) (c : V → ℝ) (pos : ∀ x, 0 < c x) :
    (∑ x, ((univ.filter (R x)).card : ℝ)) ≤
      ∑ x, c x * (∑ y ∈ univ.filter (R x), 1 / c y) := by
  let f (x y : V) := c x * (1 / c y)
  have raw : (∑ x, ∑ _y ∈ univ.filter (R x), (2 : ℝ)) ≤
      ∑ x, ∑ y ∈ univ.filter (R x), (f x y + f y x) :=
    sum_le_sum fun x _ => sum_le_sum fun y _ => two_ratios _ _ (pos x) (pos y)
  simp only [sum_const,nsmul_eq_mul,sum_add_distrib] at raw
  rw [← sum_mul,← sum_reverse sym f] at raw
  simp only [mul_sum]
  unfold f at raw
  linarith only [raw]

/-- The complete relation gives the arithmetic-harmonic mean inequality. -/
theorem full_ratio_sum (c : V → ℝ) (pos : ∀ x, 0 < c x) :
    (Fintype.card V : ℝ) ^ 2 ≤ (∑ x, c x) * (∑ x, 1 / c x) := by
  have h := ratio_sum (R := fun _ _ => True) (fun _ _ _ => trivial) c pos
  simpa only [filter_true,card_univ,sum_const,nsmul_eq_mul,← sum_mul,sq] using h

end Erdos917

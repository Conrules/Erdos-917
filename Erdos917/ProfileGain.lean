import Erdos917.ProfileBounds
import Erdos917.GradeSubsets

/-!
# Converting marked edges into a function of the column deficit
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open ColumnElim

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
  {a q β w α D : ℝ} {N : Y → Finset X} {H : Y → Finset Z}
  {u : Y → ℝ} {seen : Y → Prop} {loss : Z → ℝ}

omit [Fintype Y] [Fintype Z] in
theorem gain_formula (aX : (Fintype.card X:ℝ) = a)
    (ha : 0 < a) (hq : 0 < q) (α w : ℝ)
    {y : Y} (e : ((N y).card:ℝ) = a*(1-q*u y)) :
    max (gain N (α*q) w y) 0 = a*q*benefit α q w (u y) := by
  unfold gain benefit
  rw [aX,e,mul_max_of_nonneg _ _ (mul_pos ha hq).le,mul_zero]
  congr 1
  ring

omit [Fintype Z] in
theorem benefit_sum {A : Y → Prop} {J : ℝ} (c : Allows N A w J D)
    (aX : (Fintype.card X:ℝ) = a)
    (ha : 0 < a) (hb : Fintype.card Y ≤ Fintype.card X)
    (e : ∀ y, ((N y).card:ℝ) = a*(1-q*u y))
    (hq : 0 < q) (qh : q ≤ 1/2) (ww : w ≤ 1) (jj : J ≤ 2)
    (a0 : 1/20 ≤ α) (a1 : α ≤ 2) :
    a*q*(∑ y, tested A (fun i => benefit α q w (u i)) y) ≤
      (α*q)^2*J*a^2 + D := by
  have ap : 0 ≤ α := by linarith
  have low : 0 < Fintype.card X := by exact_mod_cast (aX.symm ▸ ha : (0:ℝ) < Fintype.card X)
  have hi : α*q ≤ 1 := by linarith only [mul_le_mul_of_nonneg_right a1 hq.le,qh]
  have h := c.positive low hb ww jj (mul_nonneg ap hq.le) hi
  rw [aX] at h
  apply le_of_eq_of_le _ h
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro y _
  rw [gain_formula aX ha hq α w (e y)]
  by_cases hy : A y <;> simp [tested,hy]

theorem slope_slack (a0 : 1/20 ≤ α) :
    (1:ℝ)/6710886400 ≤ α^2*(1/16777216) := by
  linarith only [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1/20) a0]

end Erdos917.Profile

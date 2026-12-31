import Erdos917.ProfileGain

/-!
# Summing over the possible centers on the opposite shore
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open ColumnElim

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
  {a q β w α D : ℝ} {N : Y → Finset X} {H : Y → Finset Z}
  {u : Y → ℝ} {seen : Y → Prop} {loss : Z → ℝ}

omit [Fintype X] in
theorem center_lower (f : Y → ℝ) (hf : ∀ y, 0 ≤ f y) (seen : Y → Prop)
    (ha : 0 < a) (hq : 0 < q)
    (degree : ∀ y, a*q*(1+u y) ≤ ((H y).card:ℝ)) :
    (a*q)^2 * (∑ y, tested seen (fun i => (1+u i)*f i) y) ≤
      ∑ z, a*q * (∑ y, tested (fun i => seen i ∧ z ∈ H i) f y) := by
  rw [← Finset.mul_sum,sum_comm (s := univ (α := Z)),sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (mul_pos ha hq).le
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro y _
  by_cases sy : seen y
  · simp only [tested,sy,true_and,if_true]
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (degree y) (hf y)
  · simp [tested,sy]

theorem center_finish {B totalFee z : ℝ} (ha : 0 < a) (hq : 0 < q)
    (a0 : 1/20 ≤ α) (size : z = a*(q+β))
    (fee : totalFee ≤ a^3*q^2*(1/6710886400))
    (main : (a*q)^2*B ≤ z*((α*q)^2*(q+β+w)*a^2) + totalFee) :
    1/a*B ≤ α^2*((q+β)*(q+β+w) + 1/16777216) := by
  have s := mul_le_mul_of_nonneg_left (slope_slack a0)
    (by positivity : 0 ≤ a^3*q^2)
  rw [one_div,inv_mul_eq_div,div_le_iff₀ ha]
  apply le_of_mul_le_mul_left _ (pow_pos (mul_pos ha hq) 2)
  rw [size] at main
  linarith only [s,fee,main]

theorem outside_finish {B : ℝ} (ha : 0 < a) (hq : 0 < q) (a0 : 1/20 ≤ α)
    (fee : D ≤ a^2*q*(1/6710886400))
    (main : (a*q)*B ≤ (α*q)^2*w*a^2 + D) :
    1/a*B ≤ α^2*(q*w + 1/16777216) := by
  have s := mul_le_mul_of_nonneg_left (slope_slack a0)
    (by positivity : 0 ≤ a^2*q)
  rw [one_div,inv_mul_eq_div,div_le_iff₀ ha]
  apply le_of_mul_le_mul_left _ (mul_pos ha hq)
  linarith only [s,fee,main]

end Erdos917.Profile

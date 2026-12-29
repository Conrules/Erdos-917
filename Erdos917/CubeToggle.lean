import Erdos917.CubeBand
import Mathlib.Algebra.Field.GeomSum

/-!
# An odd power estimate for two adjacent cube levels
-/

namespace Erdos917.TraceFit.Cube
open Finset
open scoped Classical

variable {D : Type*} [Fintype D] {k : ℕ} {f : ℕ → ℚ}


theorem odd_change (x y : ℚ) (n : ℕ) :
    |x^(2*n+1) - y^(2*n+1)| ≤ |x-y| *(2*(n:ℚ)+1)*((x^2)^n + (y^2)^n) := by
  let a := max |x| |y|
  have b : a^(2*n) ≤ (x^2)^n + (y^2)^n := by
    rw [pow_mul]
    unfold a
    rcases le_total |x| |y| with p|p
    · rw [max_eq_right p,sq_abs]
      exact le_add_of_nonneg_left (by positivity)
    rw [max_eq_left p,sq_abs]
    exact le_add_of_nonneg_right (by positivity)
  have bound : |∑ i ∈ range (2*n+1), x^i*y^(2*n+1-1-i)| ≤
      (2*(n:ℚ)+1)*((x^2)^n+(y^2)^n) := by
    apply (abs_sum_le_sum_abs _ _).trans
    have hcast : (2*(n:ℚ)+1) = ((range (2*n+1)).card:ℚ) := by simp
    rw [hcast,← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro i hi
    have e : i+(2*n+1-1-i)=2*n := by have := mem_range.mp hi; omega
    rw [abs_mul,abs_pow,abs_pow]
    refine le_trans ?_ b
    conv_rhs => rw [← e,pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) _)
      (pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _) (by positivity) (by positivity)
  rw [← geom_sum₂_mul,abs_mul,mul_comm _ |x-y|,mul_assoc]
  exact mul_le_mul_of_nonneg_left bound (abs_nonneg _)

noncomputable def switch (i : D) (s : Finset D) : Finset D :=
  if i ∈ s then s.erase i else insert i s

omit [Fintype D] in
theorem switch_twice (i : D) : Function.Involutive (switch i) := by
  intro s
  by_cases e : i ∈ s <;> simp [switch,e]

omit [Fintype D] in
theorem switch_basis (i j : D) (s : Finset D) :
    basis j (switch i s) = if j = i then -basis i s else basis j s := by
  by_cases h : j = i
  · subst j
    by_cases e : i ∈ s <;> norm_num [basis,switch,e]
  by_cases e : i ∈ s <;> simp [switch,e,basis,h]

end Erdos917.TraceFit.Cube

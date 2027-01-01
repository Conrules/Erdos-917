import Erdos917.ColumnRootLog

/-!
# A second power condition for the logarithmic conflict test
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

open Real Filter Variation
variable {m : ℕ → ℕ} {ε L η : ℝ}

def SquareLog (m : ℕ → ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, (m n:ℝ)^2 ≤ η*n*log n

noncomputable def rootWidth (m : ℕ → ℕ) (n : ℕ) : ℝ := max (√(n:ℝ)) (30*m n)

theorem SquareLog.sublinear (small : SquareLog m) (η : ℝ) (hp : 0 < η) :
    ∀ᶠ n : ℕ in atTop, (30:ℝ)*m n ≤ η*n := by
  filter_upwards [small (η^2/900) (by positivity),eventually_ge_atTop 1] with n f nz
  have np : (0:ℝ) < n := Nat.cast_pos.mpr nz
  have u := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos np)
    (show (0:ℝ) ≤ η^2*n by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [f,u,show 0 ≤ η^2*(n:ℝ) by positivity]

theorem SquareLog.wide (small : SquareLog m) (η : ℝ) (hp : 0 < η) :
    ∀ᶠ n : ℕ in atTop, rootWidth m n ^ 2 ≤ η*n*log n := by
  obtain ⟨M,hM⟩ := exists_nat_gt (exp (1/η))
  filter_upwards [small (η/900) (by positivity),eventually_ge_atTop M] with n f big
  have h := hM.trans_le (Nat.cast_le.mpr big)
  have np := (exp_pos _).trans h
  have l : 1 ≤ log n*η := ((div_lt_iff₀ hp).mp ((lt_log_iff_exp_lt np).mpr h)).le
  unfold rootWidth
  rcases le_total (√(n:ℝ)) (30*m n) with e|e
  · rw [max_eq_right e]
    linarith only [f]
  rw [max_eq_left e,Real.sq_sqrt np.le]
  linarith only [mul_le_mul_of_nonneg_right l np.le]

theorem width_low (m : ℕ → ℕ) (n : ℕ) :
    (n:ℝ) ≤ rootWidth m n ^ 2 := by
  have h := pow_le_pow_left₀ (sqrt_nonneg (n:ℝ))
    (show √(n:ℝ) ≤ rootWidth m n from le_max_left _ _) 2
  rwa [Real.sq_sqrt (Nat.cast_nonneg n)] at h

theorem SquareLog.scale (small : SquareLog m) (hL : 1 ≤ L) (hp : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      stage L (30*m n) (rootWidth m n) n*rootWidth m n ≤ n ∧
      stage L (30*m n) (rootWidth m n) n ≤ exp (η*log n) := by
  filter_upwards [small.wide _ (allowance_pos hL hp),eventually_ge_atTop 1] with n u nz
  have np : (0:ℝ) < n := Nat.cast_pos.mpr nz
  have kp := (sqrt_pos.mpr np).trans_le (show √(n:ℝ) ≤ rootWidth m n from le_max_left _ _)
  exact linear_stage np hL hp kp (width_low m n) u (le_max_right _ _)

end Erdos917.ColumnElim

import Erdos917.CubeSampleCount
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Direction control for a pair of nearly opposite signed sums
-/

namespace Erdos917.TraceFit.Cube
open Finset
open scoped Classical

variable {D : Type*} [Fintype D] {k : ℕ} {f : ℕ → ℚ}

open SimpleGraph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {r t B δ ε : ℝ} {u v x y : E}

theorem small_direction_sum (h : ‖u‖ = 1) (g : ‖v‖ = 1) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (near : ‖r • u + t • v‖ ≤ B) : r * ‖u + v‖ ≤ 2*B := by
  have gap := abs_norm_sub_norm_le (r • u) (-(t • v))
  rw [sub_neg_eq_add,norm_neg,norm_smul,norm_smul,h,g,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg hr,abs_of_nonneg ht,mul_one,mul_one] at gap
  have aux := norm_add_le (r • u + t • v) ((r-t) • v)
  rw [show r • u + t • v + (r-t) • v = r • (u + v) by
        rw [sub_smul,smul_add]; abel,
      norm_smul,norm_smul,g,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hr] at aux
  linarith only [near,gap,aux]

omit [NormedSpace ℝ E] in
theorem transfer_error (hx : ‖x-u‖ ≤ ε) (hy : ‖y-v‖ ≤ ε)
    (near : ‖u+v‖ ≤ B) (lim : B+2*ε ≤ δ) : ‖x+y‖ ≤ δ := by
  have a := norm_add_le (u+v) (x-u+(y-v))
  rw [show u+v+(x-u+(y-v)) = x+y by abel] at a
  linarith only [hx,hy,near,lim,a,norm_add_le (x-u) (y-v)]

theorem antipodal_ne (hx : ‖x‖ = 1) (near : ‖x+y‖ ≤ δ) (small : δ < 2) : y ≠ x := by
  rintro rfl
  rw [← two_smul ℝ,norm_smul,Real.norm_eq_abs,hx] at near
  norm_num at near
  linarith

end Erdos917.TraceFit.Cube

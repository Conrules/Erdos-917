import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Affine truncation for reciprocal row costs
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

variable {ι : Type*} {A : Finset ι}
  {m t q H b k z s u L X Y p d E B R J α : ℝ}
  {w f g h v : ι → ℝ}

noncomputable def rowSlope (k m t : ℝ) : ℝ :=
  max 0 (1+k-k*t/m)

theorem slope_nonneg (k m t : ℝ) : 0 ≤ rowSlope k m t :=
  le_max_left _ _

theorem slope_bound (hk : 0 ≤ k) (hm : 0 < m) (ht : 0 ≤ t) :
    rowSlope k m t ≤ 1+k := by
  have val : 0 ≤ k*t/m := by positivity
  exact max_le (by positivity) (sub_le_self _ val)

theorem slope_cap (hk : 0 < k) (hm : 0 < m) (ht : 0 ≤ t)
    (hb : (1+k)^2 ≤ 4*k*b) : rowSlope k m t * t ≤ b*m := by
  have pos : 0 ≤ b := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hb) (by positivity)
  rw [rowSlope,max_mul_of_nonneg _ _ ht,zero_mul]
  refine max_le (by positivity) ?_
  apply le_of_mul_le_mul_left _ (show 0 < 4*k*m by positivity)
  have goal := mul_le_mul_of_nonneg_right hb (sq_nonneg m)
  have val : 4*k*m*((1+k-k*t/m)*t) = ((1+k)*m)^2-((1+k)*m-2*k*t)^2 := by
    field_simp
    ring
  rw [val]
  nlinarith only [goal,sq_nonneg ((1+k)*m-2*k*t)]

theorem slope_center (hk : 0 ≤ k) (hm : 0 < m) (t : ℝ) :
    rowSlope k m t * (t-m) ≤ t-m := by
  by_cases h : t ≤ m
  · have fac : 1 ≤ rowSlope k m t := by
      refine le_max_of_le_right ?_
      have u : k*t/m ≤ k := (div_le_iff₀ hm).mpr (mul_le_mul_of_nonneg_left h hk)
      linarith
    simpa using mul_le_mul_of_nonpos_right fac (sub_nonpos.mpr h)
  · have ht := le_of_not_ge h
    have fac : rowSlope k m t ≤ 1 := by
      have u : k ≤ k*t/m := (le_div_iff₀ hm).mpr (mul_le_mul_of_nonneg_left ht hk)
      exact max_le zero_le_one (by linarith)
    simpa using mul_le_mul_of_nonneg_right fac (sub_nonneg.mpr ht)

noncomputable def rowBase (H q t : ℝ) : ℝ :=
  max 0 (H-t)*max 0 (q-t)

theorem base_tangent (a : m ≤ H) (b : m ≤ q) (t : ℝ) :
    (H-m)*(q-m)-(H+q-2*m)*(t-m) ≤ rowBase H q t := by
  have pos : 0 ≤ rowBase H q t :=
    mul_nonneg (le_max_left _ _) (le_max_left _ _)
  by_cases h : t ≤ H
  · by_cases j : t ≤ q
    · rw [rowBase,max_eq_right (sub_nonneg.mpr h),max_eq_right (sub_nonneg.mpr j)]
      nlinarith only [sq_nonneg (t-m)]
    · have mono := mul_le_mul_of_nonneg_left (le_of_not_ge j) (sub_nonneg.mpr a)
      have mono' := mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr (b.trans (le_of_not_ge j)))
      nlinarith only [pos,mono,mono']
  · have mono := mul_le_mul_of_nonneg_left (le_of_not_ge h) (sub_nonneg.mpr b)
    have mono' := mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr (a.trans (le_of_not_ge h)))
    nlinarith only [pos,mono,mono']

end Erdos917.Profile

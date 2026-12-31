import Erdos917.ProfileRowEntry

/-!
# Weighting a row by the square root of its unused allowance
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

variable {ι κ : Type*} {A : Finset ι} {T : Finset κ}
  {m t q H b z s u L X Y p d E R J α : ℝ}
  {w f g h v : ι → ℝ} {ω a : κ → ℝ} {row : κ → ι}

noncomputable def rootWeight (t : ℝ) := Real.sqrt (1-t)

theorem root_weight_bounds (ht : 0 ≤ t) :
    0 ≤ rootWeight t ∧ rootWeight t ≤ 1 := by
  refine ⟨Real.sqrt_nonneg _,?_⟩
  unfold rootWeight
  exact Real.sqrt_le_one.mpr (sub_le_self _ ht)

theorem root_weight_cap (ht : 0 ≤ t) (lt : t ≤ 1) :
    rootWeight t * t ≤ Real.sqrt (4/27) := by
  have ps := Real.sqrt_nonneg (4/27)
  have a : (rootWeight t)^2 = 1-t := Real.sq_sqrt (by linarith)
  have b := mul_nonneg (sq_nonneg (3*t-2)) (show 0 ≤ 3*t+1 by linarith)
  have sq : (rootWeight t*t)^2 ≤ (Real.sqrt (4/27))^2 := by
    rw [mul_pow,a,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 4/27)]
    nlinarith only [b]
  exact le_of_sq_le_sq sq ps

theorem root_weight_rational : Real.sqrt (4/27) ≤ (77:ℝ)/200 := by
  rw [Real.sqrt_le_iff]
  norm_num

theorem root_weight_entry (ht : 0 ≤ t) (ha : 0 ≤ u)
    (cap : u ≤ 1-t) (hs : 0 ≤ s) :
    (2*s-s^2)*u ≤ rootWeight t*(2*s*Real.sqrt u-s^2*u) := by
  have low : Real.sqrt u ≤ rootWeight t := Real.sqrt_le_sqrt cap
  have cost : u ≤ rootWeight t * Real.sqrt u := by
    simpa only [Real.mul_self_sqrt ha] using
      mul_le_mul_of_nonneg_right low (Real.sqrt_nonneg u)
  have small := mul_le_mul_of_nonneg_right (root_weight_bounds ht).2 (mul_nonneg (sq_nonneg s) ha)
  linarith only [mul_le_mul_of_nonneg_left cost hs,small]

theorem root_weight_mean (pos : ∀ x ∈ A, 0 ≤ w x) (unit : ∑ x ∈ A, w x = 1)
    (top : ∀ x ∈ A, f x ≤ 1) (mean : ∑ x ∈ A, w x*f x = m) :
    ∑ x ∈ A, w x * rootWeight (f x) ≤ rootWeight m := by
  let c := ∑ x ∈ A, w x * rootWeight (f x)
  have lp (x : ι) (hx : x ∈ A) :
      w x * (2*c*rootWeight (f x)) ≤ w x*((1-f x)+c^2) := by
    apply mul_le_mul_of_nonneg_left _ (pos x hx)
    have a : rootWeight (f x)^2 = 1-f x := Real.sq_sqrt (sub_nonneg.mpr (top x hx))
    nlinarith only [a,sq_nonneg (c-rootWeight (f x))]
  have h := sum_le_sum lp
  have pl : ∑ x ∈ A, w x * (2*c*rootWeight (f x)) = 2*c*c := by
    calc
      _ = ∑ x ∈ A, 2*c*(w x*rootWeight (f x)) := sum_congr rfl fun _ _ => by ring
      _ = _ := (Finset.mul_sum _ _ _).symm
  rw [pl] at h
  simp_rw [mul_add,mul_sub,mul_one] at h
  rw [sum_add_distrib,sum_sub_distrib,←sum_mul,unit,mean] at h
  change c ≤ Real.sqrt (1-m)
  exact Real.le_sqrt_of_sq_le (by linarith only [h])

end Erdos917.Profile

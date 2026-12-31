import Erdos917.ProfileRowSlope

/-!
# Separating the cost of missing columns from the reversal error
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

variable {ι : Type*} {A : Finset ι}
  {m t q H b k z s u L X Y p d E B R J α : ℝ}
  {w f g h v : ι → ℝ}

theorem slope_mass (pos : ∀ x ∈ A, 0 ≤ w x)
    (unit : ∑ x ∈ A, w x = 1) (hk : 0 ≤ k) (hm : 0 < m)
    (mean : ∑ x ∈ A, w x * f x ≤ m) :
    1 ≤ ∑ x ∈ A, w x * rowSlope k m (f x) := by
  have a : (k/m)*(∑ x ∈ A, w x * f x) ≤ k := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hm).mpr (mul_le_mul_of_nonneg_left mean hk)
  have b : ∀ x ∈ A, w x * (1+k) - k/m*(w x * f x) ≤ w x * rowSlope k m (f x) := by
    intro x hx
    calc
      _ = w x * (1+k-k*f x/m) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (pos x hx)
  have h := sum_le_sum b
  rw [sum_sub_distrib,←sum_mul,←mul_sum,unit] at h
  linarith only [h,a]

theorem slope_minorant (hk : 0 ≤ k) (hm : 0 < m) (ht : 0 ≤ t)
    (a : m ≤ H) (b : m ≤ q) (hu : 0 ≤ u) (loss : rowBase H q t ≤ z+H*u) :
    rowSlope k m t*((H-m)*(q-m))-(H+q-2*m)*(t-m)-(1+k)*H*u ≤
      rowSlope k m t*z := by
  have h₁ := mul_le_mul_of_nonneg_left ((base_tangent a b t).trans loss)
    (slope_nonneg k m t)
  have h₂ := mul_le_mul_of_nonneg_left (slope_center hk hm t)
    (show 0 ≤ H+q-2*m by linarith)
  have h₃ := mul_le_mul_of_nonneg_right (slope_bound hk hm ht)
    (mul_nonneg (hm.le.trans a) hu)
  linarith only [h₁,h₂,h₃]

theorem slope_average (pos : ∀ x ∈ A, 0 ≤ w x) (unit : ∑ x ∈ A, w x = 1)
    (hk : 0 ≤ k) (hm : 0 < m) (a : m ≤ H) (b : m ≤ q)
    (rows : ∀ x ∈ A, 0 ≤ f x) (mean : ∑ x ∈ A, w x*f x ≤ m)
    (err : ∀ x ∈ A, 0 ≤ h x) (total : ∑ x ∈ A, w x*h x ≤ E)
    (loss : ∀ x ∈ A, rowBase H q (f x) ≤ g x+H*h x) :
    (∑ x ∈ A, w x*rowSlope k m (f x))*((H-m)*(q-m)-(1+k)*H*E) ≤
      ∑ x ∈ A, w x*rowSlope k m (f x)*g x := by
  have u : ∀ x ∈ A,
      w x*rowSlope k m (f x)*((H-m)*(q-m)) -
        (H+q-2*m)*(w x*f x-w x*m) - (1+k)*H*(w x*h x) ≤
      w x*rowSlope k m (f x)*g x := by
    intro x hx
    have val := mul_le_mul_of_nonneg_left
      (slope_minorant hk hm (rows x hx) a b (err x hx) (loss x hx)) (pos x hx)
    linarith only [val]
  have d := sum_le_sum u
  rw [sum_sub_distrib,sum_sub_distrib,←sum_mul,←mul_sum,←mul_sum,
      sum_sub_distrib,←sum_mul,unit] at d
  have pE : 0 ≤ E := (sum_nonneg fun x hx => mul_nonneg (pos x hx) (err x hx)).trans total
  have pH := hm.trans_le a
  have big := mul_le_mul_of_nonneg_right (slope_mass pos unit hk hm mean)
    (show 0 ≤ (1+k)*H*E by positivity)
  have cent := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ H+q-2*m by linarith)
    (sub_nonpos.mpr mean)
  have fee := mul_le_mul_of_nonneg_left total (show 0 ≤ (1+k)*H by positivity)
  linarith only [d,big,cent,fee]

end Erdos917.Profile

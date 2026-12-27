import Erdos917.ShiftRow
import Erdos917.InternalPrice

/-!
# Paying for the covers selected at successive anchors
-/

namespace Erdos917
open Finset

variable {V : Type*} {D : Finset V} {U g t k h : ℝ} {r e : V → ℝ}

theorem shift_tangent (non : 0 ≤ U) (size : 0 ≤ g)
    (hn : ∀ z ∈ D, 0 ≤ e z)
    (cap : ∀ z ∈ D, 2*r z ≤ g)
    (charge : ∀ z ∈ D, r z*(t-e z) ≤ U)
    (hk : 0 ≤ k) (hh : 0 ≤ h) :
    0 ≤ 4*h*(k*(U+∑ z ∈ D, e z)-∑ z ∈ D, r z)+
      ((1+h)*((2*(D.card : ℝ)+g)/4)-(k/2)*h*t)^2 := by
  let x := (2*(D.card : ℝ)+g)/4
  have pos : 0 ≤ x := by unfold x; positivity
  have work := sum_le_sum cap
  rw [← mul_sum,sum_const,nsmul_eq_mul] at work
  have square : (∑ z ∈ D, r z) ≤ x*x := by
    unfold x
    linarith only [work,sq_nonneg (2*(D.card : ℝ)-g)]
  have raw := sum_le_sum (s := D) fun z hz => show t*r z ≤ U+g/2*e z by
    linarith only [charge z hz,mul_le_mul_of_nonneg_right (cap z hz) (hn z hz)]
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at raw
  have all := sum_nonneg hn
  have pay : t*(∑ z ∈ D, r z) ≤ 2*x*(U+∑ z ∈ D, e z) := by
    unfold x
    linarith only [raw,mul_nonneg size non,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) D.card) all]
  have main := internal_tangent pos (add_nonneg non all) square pay (show 0 ≤ k/2 by positivity) hh
  unfold x at main
  linarith only [main]

end Erdos917
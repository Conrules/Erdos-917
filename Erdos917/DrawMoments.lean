import Erdos917.DrawLaw

/-!
# All successive moments dominate the same first-moment ratio
-/

namespace Erdos917.Draw
open Finset SimpleGraph
open scoped Classical

variable {D : Type*} {U : Finset D} {r : ℝ} {w : D → ℝ}


theorem power_shift {a : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (j : ℕ) :
    r*a^j + r^j*a ≤ a^(j+1) + r^j*r := by
  rw [pow_succ]
  rcases le_total a r with h|h
  · linarith only [mul_nonneg (sub_nonneg.mpr h)
      (sub_nonneg.mpr (pow_le_pow_left₀ ha h j))]
  · linarith only [mul_nonneg (sub_nonneg.mpr h)
      (sub_nonneg.mpr (pow_le_pow_left₀ hr h j))]

theorem shift (hr : 0 ≤ r) (nn : ∀ x ∈ U, 0 ≤ w x)
    (low : U.card*r ≤ ∑ x ∈ U, w x) (j : ℕ) :
    r * (∑ x ∈ U, w x ^ j) ≤ ∑ x ∈ U, w x ^ (j+1) := by
  have h := sum_le_sum (s := U) fun x hx => power_shift (nn x hx) hr j
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul] at h
  linarith only [h,mul_le_mul_of_nonneg_left low (pow_nonneg hr j)]

theorem moments (hr : 0 ≤ r) (nn : ∀ x ∈ U, 0 ≤ w x)
    (low : U.card*r ≤ ∑ x ∈ U, w x) (j : ℕ) :
    U.card*r^j ≤ ∑ x ∈ U, w x ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',← mul_assoc,mul_comm (U.card:ℝ) r,mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih hr).trans (shift hr nn low _)

theorem successive (hr : 0 ≤ r) (nn : ∀ x ∈ U, 0 ≤ w x)
    (low : U.card*r ≤ ∑ x ∈ U, w x) (j u : ℕ) (hu : u ≤ j) :
    r^u * (∑ x ∈ U, w x ^ (j-u)) ≤ ∑ x ∈ U, w x ^ j := by
  induction u with
  | zero => simp
  | succ u ih =>
    have lt : u ≤ j := by omega
    rw [pow_succ,mul_assoc]
    apply le_trans _ (ih lt)
    have h := shift hr nn low (j-(u+1))
    rw [show j-(u+1)+1 = j-u by omega] at h
    exact mul_le_mul_of_nonneg_left h (pow_nonneg hr _)

end Erdos917.Draw

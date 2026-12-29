import Erdos917.ChargeLaw

/-!
# Local expectations under a change of the Bernoulli probabilities
-/

namespace Erdos917.Charge
open Finset SimpleGraph
open scoped Classical

noncomputable section

variable {p r : ℝ}

def ratio (p r : ℝ) (b : Bool) : ℝ := (if b then 1+r else 1) / (1+r*p)

theorem ratio_pos (hp : 0 ≤ p) (hr : 0 ≤ r) (b : Bool) : 0 < ratio p r b := by
  unfold ratio
  split <;> positivity

theorem ratio_mean (hp : 0 ≤ p) (hr : 0 ≤ r) :
    p * ratio p r true + (1-p) * ratio p r false = 1 := by
  simp [ratio]
  field_simp
  ring

theorem ratio_pair (hp : 0 ≤ p) :
    p * (ratio p 1 true * ratio p 1 true) +
      (1-p) * (ratio p 1 false * ratio p 1 false) ≤ Real.exp p := by
  apply le_trans _ (Real.add_one_le_exp p)
  simp only [ratio,if_true,Bool.false_eq_true,if_false,one_mul]
  field_simp
  nlinarith [show 0 ≤ p^3 by positivity]

theorem ratio_inverse (_hp : 0 ≤ p) (hr : 0 ≤ r) :
    p * (1 / ratio p r true) + (1-p) * (1 / ratio p r false) =
      1+r^2*p*(1-p)/(1+r) := by
  simp only [ratio,if_true,Bool.false_eq_true,if_false]
  field_simp
  ring

theorem ratio_inverse_bound (hp : 0 ≤ p) (hr : 0 ≤ r) :
    p * (1 / ratio p r true) + (1-p) * (1 / ratio p r false) ≤ Real.exp (r^2*p) := by
  rw [ratio_inverse hp hr]
  apply le_trans _ (Real.add_one_le_exp _)
  have h : r^2*p*(1-p)/(1+r) ≤ r^2*p :=
    (div_le_iff₀ (by positivity : 0 < 1+r)).mpr
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  linarith

theorem ratio_both (hp : 0 ≤ p) (hr : 0 ≤ r) :
    p * (ratio p 1 true / ratio p r true) + (1-p) * (ratio p 1 false / ratio p r false) =
      1+r^2*p*(1-p)/(1+r)-(1+r*p)*r*p*(1-p)/((1+r)*(1+p)) := by
  simp only [ratio,if_true,Bool.false_eq_true,if_false,one_mul]
  field_simp
  ring

theorem ratio_discount (hp : 0 ≤ p) (up : p ≤ 1/2) (hr : 0 ≤ r) (ur : r ≤ 1/4) :
    r*p/4 ≤ (1+r*p)*r*p*(1-p)/((1+r)*(1+p)) := by
  apply (le_div_iff₀ (by positivity : 0 < (1+r)*(1+p))).mpr
  have h : (1+r)*(1+p) ≤ 2 :=
    (mul_le_mul (show 1+r ≤ 5/4 by linarith) (show 1+p ≤ 3/2 by linarith)
      (by positivity) (by norm_num)).trans (by norm_num)
  calc
    _ ≤ r*p/4*2 := mul_le_mul_of_nonneg_left h (by positivity)
    _ = 1*(r*p)*(1/2) := by ring
    _ ≤ (1+r*p)*(r*p)*(1-p) := mul_le_mul
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))
      (by linarith) (by norm_num) (by positivity)
    _ = _ := by ring

theorem ratio_both_bound (hp : 0 ≤ p) (up : p ≤ 1/2) (hr : 0 ≤ r) (ur : r ≤ 1/4) :
    p * (ratio p 1 true / ratio p r true) + (1-p) * (ratio p 1 false / ratio p r false) ≤
      Real.exp (r^2*p-r*p/4) := by
  rw [ratio_both hp hr]
  apply le_trans _ (Real.add_one_le_exp _)
  have h : r^2*p*(1-p)/(1+r) ≤ r^2*p :=
    (div_le_iff₀ (by positivity : 0 < 1+r)).mpr
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  linarith only [h,ratio_discount hp up hr ur]

end

end Erdos917.Charge

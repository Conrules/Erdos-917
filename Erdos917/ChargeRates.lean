import Erdos917.ChargeLaw

/-!
# A compatible range of parameters for the two random choices
-/

namespace Erdos917.Charge
open Finset SimpleGraph
open scoped Classical

noncomputable section

structure Rates where
  t : ℝ
  b : ℕ
  r : ℝ
  L : ℝ
  K : ℝ
  size : 1 ≤ t
  wide : 100*t ≤ b
  small : 0 ≤ r
  limit : r ≤ 1/4
  positive : 1 ≤ L
  large : 2*Real.exp (L*t) ≤ K
  curve : L*Real.exp (L*t) ≤ K
  gap : 4*b + r^2*L-r*L/(4*t) ≤ -t

variable (d : Rates)

theorem Rates.pos : 0 < d.t := lt_of_lt_of_le zero_lt_one d.size

theorem Rates.length : 0 < (d.b:ℝ) := (by have := d.pos; positivity : 0 < 100*d.t).trans_le d.wide

theorem Rates.scale : 0 < d.L := lt_of_lt_of_le zero_lt_one d.positive

theorem Rates.two : 2 ≤ d.K := by
  have h := Real.one_le_exp (mul_nonneg d.scale.le d.pos.le)
  linarith only [h,d.large]

theorem Rates.top : 0 < d.K := (by norm_num : (0:ℝ) < 2).trans_le d.two

theorem Rates.probe : 2*d.L ≤ d.K := by
  have step := le_mul_of_one_le_right d.scale.le d.size
  linarith only [step,Real.add_one_le_exp (d.L*d.t),d.large]

theorem Rates.inverse : d.t*Real.exp (-d.t) ≤ 1 := by
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith only [Real.add_one_le_exp d.t]

theorem Rates.tail : d.t*Real.exp (-(2*d.b)) ≤ 1 := by
  apply le_trans _ d.inverse
  apply mul_le_mul_of_nonneg_left _ d.pos.le
  rw [Real.exp_le_exp]
  linarith only [d.wide,d.size]

theorem Rates.small_weight {w : ℝ} (hw : 0 ≤ w) (cap : d.K*w ≤ 1) :
    w ≤ 1/2 ∧ d.L*w ≤ 1/2 := by
  constructor
  · linarith only [cap,mul_le_mul_of_nonneg_right d.two hw]
  linarith only [cap,mul_le_mul_of_nonneg_right d.probe hw]

theorem standard_gap {t : ℝ} (a : 1 ≤ t) :
    4*(1000*t)+(1/(1000*t))^2*(10^12*t^3)-
      1/(1000*t)*(10^12*t^3)/(4*t) ≤ -t := by
  have h : 0 < t := by linarith
  field_simp
  nlinarith [sq_nonneg t]

def standard (t : ℕ) (h : 1 ≤ t) : Rates where
  t := t
  b := 1000*t
  r := 1/(1000*t)
  L := 10^12*(t:ℝ)^3
  K := Real.exp (2*(10^12*(t:ℝ)^3)*t)
  size := by exact_mod_cast h
  wide := by push_cast; linarith [(show (0:ℝ) ≤ t by positivity)]
  small := by positivity
  limit := by
    have ht : (1:ℝ) ≤ t := by exact_mod_cast h
    exact (div_le_iff₀ (by positivity : (0:ℝ) < 1000*t)).mpr (by linarith)
  positive := by
    have ht : (1:ℝ) ≤ t := by exact_mod_cast h
    have e := one_le_pow₀ ht (n:=3)
    linarith only [e]
  large := by
    let v := 10^12*(t:ℝ)^3
    have ht : (1:ℝ) ≤ t := by exact_mod_cast h
    have hv : 1 ≤ v := by unfold v; linarith only [one_le_pow₀ ht (n:=3)]
    have f : 1 ≤ v*t := one_le_mul_of_one_le_of_one_le hv ht
    change 2*Real.exp (v*t) ≤ Real.exp (2*v*t)
    rw [show 2*v*t = v*t+v*t by ring,Real.exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith only [f,Real.add_one_le_exp (v*t)])
      (Real.exp_pos _).le
  curve := by
    let v := 10^12*(t:ℝ)^3
    have ht : (1:ℝ) ≤ t := by exact_mod_cast h
    have f : v ≤ v*t := le_mul_of_one_le_right (by unfold v; positivity) ht
    change v*Real.exp (v*t) ≤ Real.exp (2*v*t)
    rw [show 2*v*t = v*t+v*t by ring,Real.exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith only [f,Real.add_one_le_exp (v*t)])
      (Real.exp_pos _).le
  gap := by
    push_cast
    exact standard_gap (by exact_mod_cast h)

end

end Erdos917.Charge

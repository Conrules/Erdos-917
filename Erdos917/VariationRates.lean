import Erdos917.ChargeRates

/-!
# Choosing the utility parameter for the two deterministic variations
-/

namespace Erdos917.Variation
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Charge

open Real

variable {s t : ℕ}

def stretch (d : Rates) (s : ℕ) (hs : 1 ≤ s) : Rates where
  t := d.t
  b := d.b*s
  r := d.r
  L := d.L*s
  K := exp (2*(d.L*s)*d.t)
  size := d.size
  wide := by
    push_cast
    exact d.wide.trans (le_mul_of_one_le_right d.length.le (by exact_mod_cast hs))
  small := d.small
  limit := d.limit
  positive := one_le_mul_of_one_le_of_one_le d.positive (by exact_mod_cast hs)
  large := by
    let v := d.L*s
    have hv : 1 ≤ v := one_le_mul_of_one_le_of_one_le d.positive (by exact_mod_cast hs)
    have f : 1 ≤ v*d.t := one_le_mul_of_one_le_of_one_le hv d.size
    change 2*exp (v*d.t) ≤ exp (2*v*d.t)
    rw [show 2*v*d.t = v*d.t+v*d.t by ring,exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith only [f,add_one_le_exp (v*d.t)])
      (exp_pos _).le
  curve := by
    let v := d.L*s
    have hv : 1 ≤ v := one_le_mul_of_one_le_of_one_le d.positive (by exact_mod_cast hs)
    have f : v ≤ v*d.t := le_mul_of_one_le_right (by linarith) d.size
    change v*exp (v*d.t) ≤ exp (2*v*d.t)
    rw [show 2*v*d.t = v*d.t+v*d.t by ring,exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith only [f,add_one_le_exp (v*d.t)])
      (exp_pos _).le
  gap := by
    push_cast
    have eq : 4*((d.b:ℝ)*s)+d.r^2*(d.L*s)-d.r*(d.L*s)/(4*d.t) =
        (4*d.b+d.r^2*d.L-d.r*d.L/(4*d.t))*s := by ring
    rw [eq]
    have a : (1:ℝ) ≤ s := by exact_mod_cast hs
    linarith only [mul_le_mul_of_nonneg_right d.gap (Nat.cast_nonneg s),
      mul_le_mul_of_nonneg_left a d.pos.le]

def span (t : ℕ) : ℕ := ⌊(1+(t:ℝ))*log (1+t)⌋₊+1

def rates (t : ℕ) (ht : 1 ≤ t) := stretch (standard t ht) (span t) (Nat.succ_pos _)

def growth (x : ℝ) := x^2*(1+log x)

theorem growth_large {x : ℝ} (hx : 1 ≤ x) : x ≤ growth x := by
  have e := log_nonneg hx
  unfold growth
  exact (le_self_pow₀ hx (by decide : (2:ℕ) ≠ 0)).trans
    (le_mul_of_one_le_right (sq_nonneg _) (by linarith))

theorem growth_mono {x y : ℝ} (hx : 1 ≤ x) (e : x ≤ y) : growth x ≤ growth y := by
  have p := zero_lt_one.trans_le hx
  have u := log_nonneg hx
  exact mul_le_mul (pow_le_pow_left₀ p.le e 2) (add_le_add le_rfl (log_le_log p e))
    (by linarith) (sq_nonneg _)

theorem span_bounds (ht : 1 ≤ t) :
    (1+(t:ℝ))*log (1+t) ≤ (span t:ℝ) ∧
    (span t:ℝ) ≤ 3*(t:ℝ)*(1+log t) := by
  have h : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hl := log_nonneg h
  have p : (0:ℝ) < t := zero_lt_one.trans_le h
  unfold span
  push_cast
  constructor
  · exact (Nat.lt_floor_add_one _).le
  have u := log_le_log (show (0:ℝ) < 1+t by positivity)
    (show 1+(t:ℝ) ≤ 2*t by linarith)
  rw [log_mul (by norm_num) p.ne'] at u
  have e : log (1+(t:ℝ)) ≤ 1+log t := by
    linarith only [u,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have nn : 0 ≤ log (1+(t:ℝ)) := log_nonneg (by linarith)
  have f := Nat.floor_le (show 0 ≤ (1+(t:ℝ))*log (1+t) by positivity)
  linarith only [f,h,mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 1+(t:ℝ)),
    mul_le_mul_of_nonneg_right h hl,mul_nonneg p.le hl]

theorem enough (ht : 1 ≤ t) :
    (rates t ht).t*(1+(rates t ht).t)*log (1+(rates t ht).t) ≤ (rates t ht).b := by
  change (t:ℝ)*(1+t)*log (1+t) ≤ ((1000*t*span t:ℕ):ℝ)
  push_cast
  linarith only [mul_le_mul_of_nonneg_left (span_bounds ht).1 (Nat.cast_nonneg t),
    (by positivity : 0 ≤ (t:ℝ)*span t)]

theorem rate_le (ht : 1 ≤ t) : ((rates t ht).b:ℝ) ≤ 3000*growth t := by
  change ((1000*t*span t:ℕ):ℝ) ≤ _
  push_cast
  unfold growth
  linarith only [mul_le_mul_of_nonneg_left (span_bounds ht).2 (Nat.cast_nonneg t)]

end

end Erdos917.Variation

import Erdos917.VariationRates
import Erdos917.VariationVolume

/-!
# Rounding the shorter utility parameter
-/

namespace Erdos917.Variation
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Charge Real

variable {t : ℕ}

def trimmed (d : Rates) (k : ℕ) (lo : 100*d.t ≤ k) (hi : k ≤ d.b) : Rates :=
  { d with
    b := k
    wide := lo
    gap := by
      have e : (k:ℝ) ≤ d.b := by exact_mod_cast hi
      linarith only [e,d.gap] }

def quick (t : ℕ) : ℕ := 100*t + (⌊(t:ℝ)^2*log (1+t)/40⌋₊+1)

theorem quick_wide (t : ℕ) : 100*(t:ℝ) ≤ (quick t:ℝ) := by
  unfold quick
  push_cast
  exact le_add_of_nonneg_right (by positivity)

def quickRates (t : ℕ) (ht : 1 ≤ t) : Rates :=
  trimmed (stretch (standard t ht) (quick t) (by unfold quick; omega))
    (quick t) (quick_wide t)
    (le_mul_of_one_le_left' (show 1 ≤ 1000*t by omega))

theorem quick_scale (ht : 1 ≤ t) :
    (quickRates t ht).t^2*log (1+(quickRates t ht).t) ≤ 40*(quickRates t ht).b := by
  change (t:ℝ)^2*log (1+t) ≤ 40*(quick t:ℝ)
  unfold quick
  push_cast
  linarith only [Nat.lt_floor_add_one ((t:ℝ)^2*log (1+t)/40),Nat.cast_nonneg (α:=ℝ) t]

theorem quick_le (ht : 1 ≤ t) :
    ((quickRates t ht).b:ℝ) ≤ 100*(t:ℝ)+1+growth t/40 := by
  change (quick t:ℝ) ≤ _
  have h : (1:ℝ) ≤ t := by exact_mod_cast ht
  have p : (0:ℝ) < t := zero_lt_one.trans_le h
  have nn : 0 ≤ log (1+(t:ℝ)) := log_nonneg (by linarith)
  have u := log_le_log (show (0:ℝ) < 1+t by positivity)
    (show 1+(t:ℝ) ≤ 2*t by linarith)
  rw [log_mul (by norm_num) p.ne'] at u
  have e : log (1+(t:ℝ)) ≤ 1+log t := by
    linarith only [u,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  unfold quick growth
  push_cast
  linarith only [Nat.floor_le (show 0 ≤ (t:ℝ)^2*log (1+t)/40 by positivity),
    mul_le_mul_of_nonneg_left e (sq_nonneg (t:ℝ))]

end

end Erdos917.Variation

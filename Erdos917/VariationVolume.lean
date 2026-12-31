import Erdos917.VariationRates
import Erdos917.SelectorRare

/-!
# Finite scale estimates for the deterministic variations
-/

namespace Erdos917.Variation
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Charge

open Selector (weight exp_large)

variable {n k v s L E P R : ℝ} {d : Rates}

def volume (d : Rates) (v : ℝ) : ℝ :=
  2*d.t^6*v^5*(2*d.t)*Real.exp d.b^3

theorem short_volume (d : Rates) (hv : 1 ≤ v) :
    2*v*(2*d.t)*Real.exp d.b ≤ volume d v := by
  have u := one_le_pow₀ d.size (n:=6)
  have r : v ≤ v^5 := le_self_pow₀ hv (by decide)
  have e : Real.exp d.b ≤ Real.exp d.b^3 := le_self_pow₀ (exp_large d) (by decide)
  have vp : 0 < v := by linarith
  have := (by have := d.pos; positivity : 0 < 2*d.t)
  unfold volume
  apply mul_le_mul _ e (Real.exp_pos _).le (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by have := d.pos; positivity : 0 < 2*d.t).le
  exact (mul_le_mul_of_nonneg_left r (by norm_num : (0:ℝ) ≤ 2)).trans
    (mul_le_mul_of_nonneg_right (by linarith only [u]) (by positivity))

theorem scaled (hv : 1 ≤ v) (hk : 0 < k) (hs : 0 < s)
    (mass : n ≤ 2*v*s) (scale : n ≤ k^2) (cap : volume d v*k ≤ n) :
    n*((2*d.t)*Real.exp d.b) ≤ k*s := by
  have u := (mul_le_mul_of_nonneg_right (short_volume d hv) hk.le).trans (cap.trans scale)
  have lt : 2*v*(2*d.t)*Real.exp d.b ≤ k := by
    apply le_of_mul_le_mul_right _ hk
    linarith only [u]
  have := (by have := d.pos; positivity : 0 < 2*d.t)
  linarith only [mul_le_mul_of_nonneg_right mass (by positivity : 0 ≤ (2*d.t)*Real.exp d.b),
    mul_le_mul_of_nonneg_right lt hs.le]

theorem mass_cost (hn : 0 < n) (hL : 1 ≤ L)
    (bound : n*((2*d.t)*Real.exp d.b) ≤ k*s) :
    n ≤ L^2*k*s := by
  have u : 1 ≤ (2*d.t)*Real.exp d.b :=
    one_le_mul_of_one_le_of_one_le (by linarith only [d.size]) (exp_large d)
  have h := (le_mul_of_one_le_right hn.le u).trans bound
  linarith only [h,mul_le_mul_of_nonneg_right (one_le_pow₀ hL (n:=2)) (hn.le.trans h)]

theorem cap_weight (hL : 1 ≤ L) (hk : 0 < k) (hs : 0 < s)
    (bound : n*((2*d.t)*Real.exp d.b) ≤ k*s) :
    (2*d.t)*(weight L k s n*Real.exp d.b) ≤ 1 := by
  have lp : 0 < L := by linarith
  unfold weight
  field_simp
  linarith only [bound,
    mul_le_mul_of_nonneg_right (one_le_pow₀ hL (n:=2)) (mul_pos hk hs).le,
    (mul_pos hk hs)]

theorem cost_weight (hn : 0 < n) (hL : 1 ≤ L) (hk : 0 < k) (hs : 0 < s)
    (bound : n*((2*d.t)*Real.exp d.b) ≤ k*s)
    (cost : n*E ≤ 4*d.t*k*L^2*s^2) (fees : P ≤ 4*(d.t*s+E)) :
    weight L k s n^2*P ≤ d.t*s*weight L k s n/8 := by
  have lp : 0 < L := by linarith
  have := d.pos
  have u := mass_cost hn hL bound
  unfold weight
  field_simp
  linarith only [cost,mul_le_mul_of_nonneg_left fees hn.le,
    mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ d.t*s),
    (show 0 < d.t*L^2*k*s^2 by positivity)]

theorem rare_aux (hn : 0 < n) (hL : 1 ≤ L) (hk : 0 < k) (hs : 0 < s) (hv : 0 < v)
    (mass : n ≤ 2*v*s) (cap : volume d v*k ≤ n)
    (exc : R ≤ 72*d.t^6*L^2*k^3*v^2) :
    (2*d.t)*Real.exp d.b^3*n^2*R ≤ 256^2*L^4*k^2*s^3 := by
  have lp : 0 < L := by linarith
  have := (by have := d.pos; positivity : 0 < 2*d.t)
  have cube := pow_le_pow_left₀ hn.le mass 3
  apply le_of_mul_le_mul_left _ (show 0 < v^3 by positivity)
  unfold volume at cap
  have a := mul_le_mul_of_nonneg_left exc
    (by positivity : 0 ≤ v^3*(2*d.t)*Real.exp d.b^3*n^2)
  have b := mul_le_mul_of_nonneg_right cap (by positivity : 0 ≤ 36*L^2*k^2*n^2)
  have c := mul_le_mul_of_nonneg_right cube (by positivity : 0 ≤ 36*L^2*k^2)
  have e := mul_le_mul_of_nonneg_right (one_le_pow₀ hL (n:=2))
    (by positivity : 0 ≤ L^2*k^2*v^3*s^3)
  linarith only [a,b,c,e,(show 0 < L^2*k^2*v^3*s^3 by positivity)]

theorem rare_weight (hn : 0 < n) (hL : 1 ≤ L) (hk : 0 < k) (hs : 0 < s) (hv : 0 < v)
    (mass : n ≤ 2*v*s) (cap : volume d v*k ≤ n)
    (exc : R ≤ 72*d.t^6*L^2*k^3*v^2) :
    d.t*((2*d.t)*(weight L k s n*Real.exp d.b)^3*R) ≤ d.t*s*weight L k s n := by
  have lp : 0 < L := by linarith
  have u := rare_aux hn hL hk hs hv mass cap exc
  rw [mul_assoc d.t s]
  apply mul_le_mul_of_nonneg_left _ d.pos.le
  unfold weight
  field_simp
  linarith only [u]

end

end Erdos917.Variation

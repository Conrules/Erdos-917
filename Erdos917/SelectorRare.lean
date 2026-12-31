import Erdos917.SelectorScale

/-!
# Absorbing every triangle with at least two charges
-/

namespace Erdos917.Selector
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Charge

variable {n k v s L E P R : ℝ} {d : Rates}

theorem rare_aux (hn : 0 < n) (hL : 1 ≤ L) (hk : 0 < k) (hs : 0 < s) (hv : 0 < v)
    (mass : n ≤ 2*v*s) (cap : factor d v*k ≤ n)
    (exc : R ≤ 72*d.t^6*L^2*k^3*v^2) :
    d.K*Real.exp d.b^3*n^2*R ≤ 256^2*L^4*k^2*s^3 := by
  have lp : 0 < L := by linarith
  have := d.top
  have cube := pow_le_pow_left₀ hn.le mass 3
  apply le_of_mul_le_mul_left _ (show 0 < v^3 by positivity)
  unfold factor at cap
  have a := mul_le_mul_of_nonneg_left exc
    (by positivity : 0 ≤ v^3*d.K*Real.exp d.b^3*n^2)
  have b := mul_le_mul_of_nonneg_right cap (by positivity : 0 ≤ 36*L^2*k^2*n^2)
  have c := mul_le_mul_of_nonneg_right cube (by positivity : 0 ≤ 36*L^2*k^2)
  have e := mul_le_mul_of_nonneg_right (one_le_pow₀ hL (n:=2))
    (by positivity : 0 ≤ L^2*k^2*v^3*s^3)
  linarith only [a,b,c,e,(show 0 < L^2*k^2*v^3*s^3 by positivity)]

theorem rare_weight (hn : 0 < n) (hL : 1 ≤ L) (hk : 0 < k) (hs : 0 < s) (hv : 0 < v)
    (mass : n ≤ 2*v*s) (cap : factor d v*k ≤ n)
    (exc : R ≤ 72*d.t^6*L^2*k^3*v^2) :
    d.t*(d.K*(weight L k s n*Real.exp d.b)^3*R) ≤ d.t*s*weight L k s n := by
  have lp : 0 < L := by linarith
  have u := rare_aux hn hL hk hs hv mass cap exc
  rw [mul_assoc d.t s]
  apply mul_le_mul_of_nonneg_left _ d.pos.le
  unfold weight
  field_simp
  linarith only [u]

theorem selection_size (d : Rates) (hL : 1 ≤ L) (hk : 0 < k) (hs : 0 < s)
    {m : ℝ} (large : d.t*s*weight L k s n ≤ 160*m) :
    d.t*n ≤ 40960*L^2*m*k := by
  have lp : 0 < L := by linarith
  unfold weight at large
  field_simp at large
  linarith only [large]

end

end Erdos917.Selector

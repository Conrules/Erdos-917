import Erdos917.ChargeRates

/-!
# The sampling scale for the independent set theorem
-/

namespace Erdos917.Selector
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Charge

variable {n k v s L E P R : ℝ} {d : Rates}

def factor (d : Rates) (v : ℝ) : ℝ :=
  2*d.t^6*v^5*d.K*Real.exp d.b^3

/-- Probability scale for a single copy of a common row. -/
def weight (L k s n : ℝ) : ℝ := n/(256*L^2*k*s)

theorem exp_large (d : Rates) : 1 ≤ Real.exp d.b := Real.one_le_exp d.length.le

theorem short_factor (d : Rates) (hv : 1 ≤ v) :
    2*v*d.K*Real.exp d.b ≤ factor d v := by
  have u := one_le_pow₀ d.size (n:=6)
  have r : v ≤ v^5 := le_self_pow₀ hv (by decide)
  have e : Real.exp d.b ≤ Real.exp d.b^3 := le_self_pow₀ (exp_large d) (by decide)
  have vp : 0 < v := by linarith
  have := d.top
  unfold factor
  apply mul_le_mul _ e (Real.exp_pos _).le (by positivity)
  apply mul_le_mul_of_nonneg_right _ d.top.le
  exact (mul_le_mul_of_nonneg_left r (by norm_num : (0:ℝ) ≤ 2)).trans
    (mul_le_mul_of_nonneg_right (by linarith only [u]) (by positivity))

theorem scaled (hv : 1 ≤ v) (hk : 0 < k) (hs : 0 < s)
    (mass : n ≤ 2*v*s) (scale : n ≤ k^2) (cap : factor d v*k ≤ n) :
    n*(d.K*Real.exp d.b) ≤ k*s := by
  have u := (mul_le_mul_of_nonneg_right (short_factor d hv) hk.le).trans (cap.trans scale)
  have lt : 2*v*d.K*Real.exp d.b ≤ k := by
    apply le_of_mul_le_mul_right _ hk
    linarith only [u]
  have := d.top
  linarith only [mul_le_mul_of_nonneg_right mass (by positivity : 0 ≤ d.K*Real.exp d.b),
    mul_le_mul_of_nonneg_right lt hs.le]

theorem mass_cost (hn : 0 < n) (hL : 1 ≤ L)
    (bound : n*(d.K*Real.exp d.b) ≤ k*s) :
    n ≤ L^2*k*s := by
  have u : 1 ≤ d.K*Real.exp d.b :=
    one_le_mul_of_one_le_of_one_le (by linarith only [d.two]) (exp_large d)
  have h := (le_mul_of_one_le_right hn.le u).trans bound
  linarith only [h,mul_le_mul_of_nonneg_right (one_le_pow₀ hL (n:=2)) (hn.le.trans h)]

theorem cap_weight (hL : 1 ≤ L) (hk : 0 < k) (hs : 0 < s)
    (bound : n*(d.K*Real.exp d.b) ≤ k*s) :
    d.K*(weight L k s n*Real.exp d.b) ≤ 1 := by
  have lp : 0 < L := by linarith
  unfold weight
  field_simp
  linarith only [bound,
    mul_le_mul_of_nonneg_right (one_le_pow₀ hL (n:=2)) (mul_pos hk hs).le,
    (mul_pos hk hs)]

theorem cost_weight (hn : 0 < n) (hL : 1 ≤ L) (hk : 0 < k) (hs : 0 < s)
    (bound : n*(d.K*Real.exp d.b) ≤ k*s)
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

end

end Erdos917.Selector

import Erdos917.BiasUpper

/-!
# From the cubic test to powers of induced matching numbers
-/

namespace Erdos917.Bias
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Charge

open Real

variable {n m k L u : ℝ}

def price (L : ℝ) : ℝ := coefficient L*(1+40960*L^2)^3

theorem price_pos (hL : 1 ≤ L) : 0 < price L := by
  have := coefficient_pos hL
  unfold price
  positivity

theorem pass_of_majorant (hL : 1 ≤ L) (hn : 0 < n) (hm : 0 ≤ m)
    (hk : 1 ≤ k) (scale : n ≤ k^2)
    (one : 1 ≤ u) (dom : m*k ≤ u*n) (power : price L*u^3 ≤ log (n/k)) :
    Pass n L m k := by
  have kp : 0 < k := by linarith only [hk]
  have e : 1+40960*L^2*m*k/n ≤ (1+40960*L^2)*u := by
    rw [← le_sub_iff_add_le',div_le_iff₀ hn]
    linarith only [mul_le_mul_of_nonneg_left dom (by positivity : 0 ≤ 40960*L^2),
      mul_le_mul_of_nonneg_right one hn.le]
  refine ⟨hk,scale,?_⟩
  have h := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) e 3) (coefficient_pos hL).le
  rw [mul_pow,← mul_assoc] at h
  exact h.trans power

theorem pass_of_product (hL : 1 ≤ L) (hn : 0 < n) (hm : 0 ≤ m)
    (hk : 1 ≤ k) (scale : n ≤ k^2)
    (grow : price L ≤ log (n/k))
    (small : price L*(m*k)^3 ≤ n^3*log (n/k)) :
    Pass n L m k := by
  rcases le_total (m*k) n with low|high
  · exact pass_of_majorant hL hn hm hk scale le_rfl (by simpa using low) (by simpa using grow)
  apply pass_of_majorant hL hn hm hk scale (u:=m*k/n)
  · rwa [le_div_iff₀ hn,one_mul]
  · rw [div_mul_cancel₀ _ hn.ne']
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity : 0 < n^3),mul_comm (log _)]
  exact small

theorem pass_of_sixth (hL : 1 ≤ L) (hn : 0 < n) (hm : 0 ≤ m) (mk : m ≤ k)
    (hk : 1 ≤ k) (scale : n ≤ k^2)
    (small : (2*price L+1)*k^6 ≤ n^3*log n) :
    Pass n L m k := by
  have kp : 0 < k := by linarith only [hk]
  have one : 1 ≤ k^2/n := by rwa [le_div_iff₀ hn,one_mul]
  apply pass_of_majorant hL hn hm hk scale one
  · rw [div_mul_cancel₀ _ hn.ne',sq]
    exact mul_le_mul_of_nonneg_right mk kp.le
  have step : (2*price L+1)*(k^2/n)^3 ≤ log n := by
    rw [div_pow,← pow_mul,← mul_div_assoc,div_le_iff₀ (by positivity : 0 < n^3),
      mul_comm (log _)]
    exact small
  have e : log (k^2/n) ≤ (k^2/n)^3 :=
    (log_le_sub_one_of_pos (by positivity)).trans
      ((sub_le_self _ zero_le_one).trans (le_self_pow₀ one (by decide)))
  rw [log_div (by positivity) hn.ne',log_pow] at e
  rw [log_div hn.ne' kp.ne']
  push_cast at e
  linarith only [e,step]

end

end Erdos917.Bias

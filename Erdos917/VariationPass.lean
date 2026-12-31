import Erdos917.VariationGrowth
import Erdos917.VariationUpperEdge

/-!
# Sufficient conditions using a second power and an iterated logarithm
-/

namespace Erdos917.Variation
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Charge

open Real

variable {n m k L u : ℝ}

def price (L : ℝ) : ℝ := coefficient L*growth (1+35840*L^2)

theorem price_one (hL : 1 ≤ L) : 1 ≤ price L := by
  have g : 1 ≤ 1+35840*L^2 := le_add_of_nonneg_right (by positivity)
  exact one_le_mul_of_one_le_of_one_le (by unfold coefficient; linarith only [hL])
    (g.trans (growth_large g))

theorem pass_majorant (hL : 1 ≤ L) (hn : 0 < n) (hm : 0 ≤ m)
    (hk : 1 ≤ k) (scale : n ≤ k^2)
    (one : 1 ≤ u) (dom : m*k ≤ u*n) (power : price L*growth u ≤ log (n/k)) :
    Pass n L m k := by
  have kp : 0 < k := by linarith only [hk]
  have e : 1+35840*L^2*m*k/n ≤ (1+35840*L^2)*u := by
    rw [← le_sub_iff_add_le',div_le_iff₀ hn]
    linarith only [mul_le_mul_of_nonneg_left dom (by positivity : 0 ≤ 35840*L^2),
      mul_le_mul_of_nonneg_right one hn.le]
  refine ⟨hk,scale,?_⟩
  have h := (growth_mono (le_add_of_nonneg_right (by positivity)) e).trans
    (growth_product (le_add_of_nonneg_right (by positivity)) one)
  have u := mul_le_mul_of_nonneg_left h (coefficient_pos hL).le
  rw [← mul_assoc] at u
  exact u.trans power

theorem pass_product (hL : 1 ≤ L) (hn : 0 < n) (hm : 0 ≤ m)
    (hk : 1 ≤ k) (scale : n ≤ k^2)
    (grow : 4*(price L)^2 ≤ log (n/k))
    (small : price L*(m*k)^2*(1+log (log (n/k))) ≤ n^2*log (n/k)) :
    Pass n L m k := by
  apply pass_majorant hL hn hm hk scale (le_max_left 1 (m*k/n))
  · exact (div_le_iff₀ hn).mp (le_max_right _ _)
  apply growth_max (price_one hL) grow
  rw [div_pow,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < n^2),
    mul_comm (log _)]
  exact small

def rate (L : ℝ) : ℝ := 2*price L+1

theorem rate_one (hL : 1 ≤ L) : 1 ≤ rate L := by
  unfold rate
  linarith only [price_one hL]

theorem pass_fourth (hL : 1 ≤ L) (hn : 0 < n) (hm : 0 ≤ m) (mk : m ≤ k)
    (hk : 1 ≤ k) (scale : n ≤ k^2) (big : 1 ≤ log n)
    (small : rate L*k^4*(1+log (log n)) ≤ n^2*log n) :
    Pass n L m k := by
  have kp : 0 < k := by linarith only [hk]
  have one : 1 ≤ k^2/n := by rwa [le_div_iff₀ hn,one_mul]
  apply pass_majorant hL hn hm hk scale one
  · rw [div_mul_cancel₀ _ hn.ne',sq]
    exact mul_le_mul_of_nonneg_right mk kp.le
  have step : rate L*growth (k^2/n) ≤ log n := by
    apply growth_of_product (rate_one hL) one big
    rw [div_pow,← pow_mul,← mul_div_assoc,div_mul_eq_mul_div,
      div_le_iff₀ (by positivity : 0 < n^2),mul_comm (log _)]
    exact small
  have e : log (k^2/n) ≤ growth (k^2/n) :=
    (log_le_sub_one_of_pos (by positivity)).trans
      ((sub_le_self _ zero_le_one).trans (growth_large one))
  rw [log_div (by positivity) hn.ne',log_pow] at e
  rw [log_div hn.ne' kp.ne']
  push_cast at e
  unfold rate at step
  linarith only [e,step]

end

end Erdos917.Variation

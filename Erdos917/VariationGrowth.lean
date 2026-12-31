import Erdos917.VariationRates

/-!
# An elementary inverse estimate for the nearly quadratic growth function
-/

namespace Erdos917.Variation
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Charge

open Real

variable {L D u v h : ℝ}

theorem growth_pos (e : 1 ≤ u) : 0 < growth u :=
  (zero_lt_one.trans_le e).trans_le (growth_large e)

theorem growth_product (hu : 1 ≤ u) (hv : 1 ≤ v) :
    growth (u*v) ≤ growth u*growth v := by
  have up := zero_lt_one.trans_le hu
  have vp := zero_lt_one.trans_le hv
  unfold growth
  rw [log_mul up.ne' vp.ne']
  linarith only [mul_nonneg (sq_nonneg (u*v)) (mul_nonneg (log_nonneg hu) (log_nonneg hv))]

theorem growth_of_product (hd : 1 ≤ D) (hu : 1 ≤ u) (hh : 1 ≤ h)
    (small : D*u^2*(1+log h) ≤ h) : D*growth u ≤ h := by
  have p := zero_lt_one.trans_le hd
  have x := zero_lt_one.trans_le hu
  have s : u ≤ h := by
    apply le_trans _ small
    calc
      _ ≤ u^2 := le_self_pow₀ hu (by decide)
      _ ≤ D*u^2 := le_mul_of_one_le_left (sq_nonneg _) hd
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (log_nonneg hh))
  unfold growth
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl (log_le_log x s))
    (by positivity : 0 ≤ D*u^2)).trans small

theorem large_order (hd : 1 ≤ D) (big : 4*D^2 ≤ h) :
    1 ≤ h ∧ D*(1+log h) ≤ h := by
  have hh : 1 ≤ h := by linarith only [one_le_pow₀ hd (n:=2),big]
  have hp := zero_lt_one.trans_le hh
  have dp := zero_lt_one.trans_le hd
  have l := log_le_sub_one_of_pos (Real.sqrt_pos_of_pos hp)
  rw [Real.log_sqrt hp.le] at l
  have sq := Real.sq_sqrt hp.le
  have q : 2*D ≤ √h := by
    by_contra! no
    have e := pow_lt_pow_left₀ no (Real.sqrt_nonneg h) (by decide : (2:ℕ) ≠ 0)
    linarith only [e,sq,big]
  refine ⟨hh,?_⟩
  linarith only [mul_le_mul_of_nonneg_left l dp.le,
    mul_le_mul_of_nonneg_right q (Real.sqrt_nonneg h),sq,dp]

theorem growth_max (hd : 1 ≤ D) (big : 4*D^2 ≤ h)
    (small : D*u^2*(1+log h) ≤ h) : D*growth (max 1 u) ≤ h := by
  have m := large_order hd big
  rcases le_total 1 u with e|e
  · rw [max_eq_right e]
    exact growth_of_product hd e m.1 small
  rw [max_eq_left e]
  simpa using (growth_of_product hd (u:=1) le_rfl m.1 (by simpa using m.2))

end

end Erdos917.Variation

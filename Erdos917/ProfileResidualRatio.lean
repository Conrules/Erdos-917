import Erdos917.ProfileNarrowPrice

/-!
# Charging only the unpaid part of a close vertex
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

variable {q m d ρ ξ κ η b p F G X J N L R C Z D K t u v w i j x y E H α β γ θ : ℝ}

/-- The optimal constant for the residual fraction of a list entry. -/
noncomputable def residualRatio (q ρ ξ : ℝ) : ℝ :=
  (ξ + (max 0 (ρ-ξ))^2/(4*ρ))/(q+ξ)

theorem residual_quad (pr : 0 < ρ) (zero : 0 ≤ D) :
    (1-D/ρ)*(D+ξ) ≤ ξ + (max 0 (ρ-ξ))^2/(4*ρ) := by
  by_cases h : ρ ≤ ξ
  · rw [max_eq_left (sub_nonpos.mpr h)]
    field_simp
    nlinarith only [mul_nonneg zero (sub_nonneg.mpr h),sq_nonneg D]
  · rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge h))]
    field_simp
    nlinarith only [sq_nonneg (2*D-(ρ-ξ))]

theorem residual_charge (pq : 0 < q) (pr : 0 < ρ) (small : ρ < q)
    (px : 0 ≤ ξ) (zero : 0 ≤ D) (less : D ≤ ρ) (pm : 0 ≤ m)
    (high : q+m ≤ D+d) (low : d ≤ q+ξ) :
    (1-D/ρ)*m ≤ residualRatio q ρ ξ*d := by
  have pe := add_pos_of_pos_of_nonneg pq px
  have pd : 0 ≤ d := by linarith only [high,pm,small,less]
  have a := close_ratio high low (less.trans small.le) (add_nonneg zero px)
  have b := mul_le_mul_of_nonneg_left a
    (sub_nonneg.mpr ((div_le_iff₀ pr).mpr (by simpa using less)) : 0 ≤ 1-D/ρ)
  have c := mul_le_mul_of_nonneg_right (residual_quad (ξ := ξ) pr zero) pd
  unfold residualRatio
  rw [div_mul_eq_mul_div,le_div_iff₀ pe]
  linarith only [b,c]

theorem residual_regular (pq : 0 < q) (pr : 0 < ρ) (small : ρ < q)
    (px : 0 ≤ ξ) (zero : 0 ≤ D) (less : D ≤ ρ) (pm : 0 ≤ m) (pe : 0 < η)
    (high : q+m ≤ D+d) (low : d ≤ q+ξ) :
    1-D/ρ ≤ (residualRatio q ρ ξ + η/(q-ρ)) * (d/(m+η)) := by
  have a := residual_charge pq pr small px zero less pm high low
  have b : η ≤ η/(q-ρ)*d := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr small)]
    exact mul_le_mul_of_nonneg_left (by linarith only [high,pm,less]) pe.le
  rw [←mul_div_assoc,le_div_iff₀ (add_pos_of_nonneg_of_pos pm pe)]
  linarith only [a,b,mul_nonneg (div_nonneg zero pr.le) pe.le]

theorem residual_le (pq : 0 < q) (pr : 0 < ρ) (px : 0 ≤ ξ) :
    residualRatio q ρ ξ ≤ (ξ+ρ/4)/(q+ξ) := by
  unfold residualRatio
  apply div_le_div_of_nonneg_right _ (add_nonneg pq.le px)
  apply add_le_add le_rfl
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 4*ρ)]
  have h := pow_le_pow_left₀ (le_max_left 0 (ρ-ξ))
    (max_le pr.le (sub_le_self ρ px)) 2
  linarith only [h]

end Erdos917.Profile

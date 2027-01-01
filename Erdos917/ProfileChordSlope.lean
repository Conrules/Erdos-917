import Erdos917.ProfileRowOpt
import Erdos917.ProfileRootProduct

/-!
# An affine weight applied to a square root chord
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

variable {ι κ : Type*} {A : Finset ι} {T : Finset κ}
  {m t q H b k z s u L X Y p d E R J α D c : ℝ}
  {w f g h v : ι → ℝ} {ω a : κ → ℝ} {row : κ → ι}

noncomputable def chordWeight (k m t : ℝ) := rowSlope k m t / rootWeight t

theorem chord_envelope (hk : 0 ≤ k) (hm : 0 < m) (steep : (1+k)*m ≤ k)
    (ht : 0 ≤ t) (top : t ≤ 1) :
    rowSlope k m t ≤ (1+k)*(1-t) := by
  have a := mul_le_mul_of_nonneg_right steep ht
  have e : (1+k)*t ≤ k*t/m := (le_div_iff₀ hm).mpr (by linarith only [a])
  exact max_le (mul_nonneg (by positivity) (sub_nonneg.mpr top)) (by linarith only [e])

theorem chord_nonneg (k m t : ℝ) : 0 ≤ chordWeight k m t :=
  div_nonneg (slope_nonneg _ _ _) (Real.sqrt_nonneg _)

theorem chord_factors (hk : 0 ≤ k) (hm : 0 < m) (steep : (1+k)*m ≤ k)
    (ht : 0 ≤ t) (top : t ≤ 1) :
    chordWeight k m t * rootWeight t = rowSlope k m t ∧
    chordWeight k m t ≤ 1+k := by
  have eq : rootWeight t ^ 2 = 1-t := Real.sq_sqrt (sub_nonneg.mpr top)
  have e := chord_envelope hk hm steep ht top
  have p := root_weight_bounds ht
  have b : rowSlope k m t ≤ (1+k)*rootWeight t := by
    apply e.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [eq,mul_le_mul_of_nonneg_right p.2 p.1]
  unfold chordWeight
  rcases p.1.eq_or_lt with zero|pos
  · rw [← zero,mul_zero] at b
    rw [← zero,div_zero,zero_mul]
    exact ⟨le_antisymm (slope_nonneg k m t) b,by positivity⟩
  · exact ⟨div_mul_cancel₀ _ pos.ne',(div_le_iff₀ pos).mpr b⟩

theorem chord_entry (hk : 0 ≤ k) (hm : 0 < m) (steep : (1+k)*m ≤ k)
    (ht : 0 ≤ t) (low : 0 ≤ u) (high : u ≤ 1-t) (hs : 0 ≤ s) :
    (2*s-s^2)*chordWeight k m t*u ≤ rowSlope k m t*(2*s*Real.sqrt u-s^2*u) := by
  have d := chord_factors hk hm steep ht (by linarith only [low,high])
  have e := mul_le_mul_of_nonneg_left (root_weight_entry ht low high hs) (chord_nonneg k m t)
  rw [← d.1]
  linarith only [e]

theorem slope_comparison (hm : 0 < m) (steep : (1+k)*m ≤ k)
    (top : t ≤ 1) (small : m ≤ 1) :
    (t ≤ m → 1-t ≤ rowSlope k m t*(1-m)) ∧
    (m ≤ t → rowSlope k m t*(1-m) ≤ 1-t) := by
  have pc : 0 ≤ k*(1-m)-m := by linarith only [steep]
  have eq : m*((1+k-k*t/m)*(1-m)-(1-t)) = (m-t)*(k*(1-m)-m) := by
    field_simp
    ring
  constructor
  · intro h
    have a : 1-t ≤ (1+k-k*t/m)*(1-m) := by
      apply le_of_mul_le_mul_left _ hm
      linarith only [eq,mul_nonneg (sub_nonneg.mpr h) pc]
    exact a.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr small))
  · intro h
    rw [rowSlope,max_mul_of_nonneg _ _ (sub_nonneg.mpr small),zero_mul]
    refine max_le (sub_nonneg.mpr top) (le_of_mul_le_mul_left ?_ hm)
    linarith only [eq,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) pc]

end Erdos917.Profile

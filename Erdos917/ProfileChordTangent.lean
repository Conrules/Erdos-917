import Erdos917.ProfileChordSlope

/-!
# A supporting line for the weighted square root
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

variable {ι κ : Type*} {A : Finset ι} {T : Finset κ}
  {m t q H b k z s u L X Y p d E R J α D c : ℝ}
  {w f g h v : ι → ℝ} {ω a : κ → ℝ} {row : κ → ι}

theorem chord_tangent (hm : 0 < m) (steep : (1+k)*m ≤ k)
    (top : t ≤ 1) (small : m < 1) :
    m-t ≤ 2*rootWeight m*rowSlope k m t*(rootWeight t-rootWeight m) ∧
    rootWeight m*(m-t) ≤ rowSlope k m t*rootWeight t*(m-t) := by
  let a := rootWeight t
  let b := rootWeight m
  let v := rowSlope k m t
  have ap : 0 ≤ a := Real.sqrt_nonneg _
  have bp : 0 < b := Real.sqrt_pos.mpr (sub_pos.mpr small)
  have asq : a^2 = 1-t := Real.sq_sqrt (sub_nonneg.mpr top)
  have bsq : b^2 = 1-m := Real.sq_sqrt (sub_nonneg.mpr small.le)
  have eq : m-t = (a+b)*(a-b) := by linarith only [asq,bsq]
  have cor := slope_comparison hm steep top small.le
  change m-t ≤ 2*b*v*(a-b) ∧ b*(m-t) ≤ v*a*(m-t)
  rcases le_total t m with le|ge
  · have ab : b ≤ a := Real.sqrt_le_sqrt (sub_le_sub_left le 1)
    have start : a^2 ≤ v*b^2 := by rw [asq,bsq]; exact cor.1 le
    have u : a+b ≤ 2*b*v := by
      apply le_of_mul_le_mul_right _ bp
      linarith only [start,asq,bsq,le,mul_le_mul_of_nonneg_left ab ap]
    have v1 : 1 ≤ v := by
      apply le_of_mul_le_mul_right _ (show 0 < b^2 by positivity)
      linarith only [start,asq,bsq,le]
    exact ⟨eq.le.trans (mul_le_mul_of_nonneg_right u (sub_nonneg.mpr ab)),
      mul_le_mul_of_nonneg_right (ab.trans (le_mul_of_one_le_left ap v1)) (sub_nonneg.mpr le)⟩
  · have ab : a ≤ b := Real.sqrt_le_sqrt (sub_le_sub_left ge 1)
    have start : v*b^2 ≤ a^2 := by rw [asq,bsq]; exact cor.2 ge
    have u : 2*b*v ≤ a+b := by
      apply le_of_mul_le_mul_right _ bp
      linarith only [start,asq,bsq,ge,mul_le_mul_of_nonneg_left ab ap]
    have v1 : v ≤ 1 := by
      apply le_of_mul_le_mul_right _ (show 0 < b^2 by positivity)
      linarith only [start,asq,bsq,ge]
    exact ⟨eq.le.trans (mul_le_mul_of_nonpos_right u (sub_nonpos.mpr ab)),
      mul_le_mul_of_nonpos_right ((mul_le_of_le_one_left ap v1).trans ab) (sub_nonpos.mpr ge)⟩

noncomputable def chordRate (H q m : ℝ) :=
  (H-q*m)/(2*rootWeight m)+q*rootWeight m

theorem chord_rate (pq : 0 ≤ q) (enough : q*m ≤ H) : 0 ≤ chordRate H q m :=
  add_nonneg (div_nonneg (sub_nonneg.mpr enough) (mul_nonneg (by norm_num)
    (Real.sqrt_nonneg _))) (mul_nonneg pq (Real.sqrt_nonneg _))

theorem chord_base (hm : 0 < m) (steep : (1+k)*m ≤ k)
    (top : t ≤ 1) (small : m < 1) (pq : 0 ≤ q) (enough : q*m ≤ H) :
    rowSlope k m t*((H-q*m)*rootWeight m) - chordRate H q m*(t-m) ≤
      rowSlope k m t*((H-q*t)*rootWeight t) := by
  have hp : 0 < 2*rootWeight m :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr (sub_pos.mpr small))
  have ht := chord_tangent hm steep top small
  have a : (m-t)/(2*rootWeight m) ≤ rowSlope k m t*(rootWeight t-rootWeight m) :=
    (div_le_iff₀ hp).mpr (by linarith only [ht.1])
  have b := mul_le_mul_of_nonneg_left a (sub_nonneg.mpr enough)
  have c := mul_le_mul_of_nonneg_left ht.2 pq
  unfold chordRate
  simp only [div_eq_mul_inv] at b ⊢
  linarith only [b,c]

theorem chord_minorant (hk : 0 ≤ k) (hm : 0 < m) (steep : (1+k)*m ≤ k)
    (ht : 0 ≤ t) (top : t ≤ 1) (small : m < 1) (pq : 0 ≤ q)
    (enough : q*m ≤ H) (err : 0 ≤ u) (loss : (H-q*t)*(1-t) ≤ z+H*u) :
    rowSlope k m t*((H-q*m)*rootWeight m) - chordRate H q m*(t-m) - (1+k)*H*u ≤
      chordWeight k m t*z := by
  have a := chord_base hm steep top small pq enough
  have b := chord_factors hk hm steep ht top
  have pos : 0 ≤ H := (mul_nonneg pq hm.le).trans enough
  have e : chordWeight k m t*((H-q*t)*(1-t)) =
      rowSlope k m t*((H-q*t)*rootWeight t) := by
    rw [← b.1,← show rootWeight t^2 = 1-t from Real.sq_sqrt (sub_nonneg.mpr top)]
    ring
  linarith only [a,e,mul_le_mul_of_nonneg_left loss (chord_nonneg k m t),
    mul_le_mul_of_nonneg_right b.2 (mul_nonneg pos err)]

end Erdos917.Profile

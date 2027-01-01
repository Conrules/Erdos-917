import Erdos917.ProfileRootProduct

/-!
# A lower variance bound from a set carrying a prescribed share
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

variable {ι κ : Type*} {A : Finset ι} {T : Finset κ}
  {m t q H b k z s u L X Y p d E R J α D c : ℝ}
  {w f g h v : ι → ℝ} {ω a : κ → ℝ} {row : κ → ι}
  {j ℓ P Q U W M N : ℝ}

/-- A soft indicator v of mass at most j carries at least ℓ of the
remaining fraction. The weight w is a probability measure. -/
structure Capture (A : Finset ι) (w f v : ι → ℝ) (m j ℓ : ℝ) : Prop where
  pos : ∀ x ∈ A, 0 ≤ w x
  unit : ∑ x ∈ A, w x = 1
  mean : ∑ x ∈ A, w x*f x = m
  low : ∀ x ∈ A, 0 ≤ v x
  high : ∀ x ∈ A, v x ≤ 1
  size : ∑ x ∈ A, w x*v x ≤ j
  take : ℓ ≤ ∑ x ∈ A, w x*v x*(1-f x)

theorem Capture.variance_line (a : Capture A w f v m j ℓ)
    (small : 2*j ≤ 1) (top : m ≤ 1) (pd : 0 ≤ D) :
    2*D*(ℓ-j*(1-m))-D^2*j*(1-j) ≤ ∑ x ∈ A, w x*(f x-m)^2 := by
  let c := 2*D*(1-m)+D^2*(1-2*j)
  have pc : 0 ≤ c := add_nonneg
    (mul_nonneg (by positivity) (sub_nonneg.mpr top))
    (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr small))
  have one (x : ι) (hx : x ∈ A) :
      2*D*(w x*v x*(1-f x))-c*(w x*v x)-D^2*j^2*w x+
        2*D*j*(w x*f x-w x*m) ≤ w x*(f x-m)^2 := by
    have sq := mul_nonneg (a.pos x hx) (sq_nonneg (f x-m+D*(v x-j)))
    have diff := mul_nonneg (mul_nonneg (a.pos x hx) (sq_nonneg D))
      (mul_nonneg (a.low x hx) (sub_nonneg.mpr (a.high x hx)))
    unfold c
    linarith only [sq,diff]
  have b := sum_le_sum one
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,←mul_sum,←mul_sum,←mul_sum,←mul_sum,
    sum_sub_distrib,←sum_mul,a.unit,a.mean] at b
  have h := mul_le_mul_of_nonneg_left a.size pc
  unfold c at h b
  linarith only [b,h,mul_le_mul_of_nonneg_left a.take (show 0 ≤ 2*D by positivity)]

theorem Capture.variance (a : Capture A w f v m j ℓ)
    (pj : 0 < j) (small : 2*j ≤ 1) (top : m ≤ 1) (excess : j*(1-m) ≤ ℓ) :
    (ℓ-j*(1-m))^2/(j*(1-j)) ≤ ∑ x ∈ A, w x*(f x-m)^2 := by
  have p : 0 < j*(1-j) := mul_pos pj (by linarith)
  let d := (ℓ-j*(1-m))/(j*(1-j))
  have eq : (ℓ-j*(1-m))^2/(j*(1-j)) = 2*d*(ℓ-j*(1-m))-d^2*j*(1-j) := by
    have hj : 0 < 1-j := by linarith
    dsimp [d]
    field_simp
    ring
  rw [eq]
  exact a.variance_line small top (div_nonneg (sub_nonneg.mpr excess) p.le)

end Erdos917.Profile

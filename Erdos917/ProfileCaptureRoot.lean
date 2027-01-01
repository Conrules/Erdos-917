import Erdos917.ProfileCaptureVariance

/-!
# Two supporting lines for the mean of the remaining square root
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

variable {ι κ : Type*} {A : Finset ι} {T : Finset κ}
  {m t q H b k z s u L X Y p d E R J α D c : ℝ}
  {w f g h v : ι → ℝ} {ω a : κ → ℝ} {row : κ → ι}
  {j ℓ P Q U W M N : ℝ}

theorem root_line (p : 0 < s) (ht : t ≤ 1) :
    rootWeight t ≤ (1/(2*s))*(1-t)+s/2 := by
  have eq : rootWeight t ^ 2 = 1-t := Real.sq_sqrt (sub_nonneg.mpr ht)
  field_simp
  linarith only [sq_nonneg (rootWeight t-s),eq]

theorem Capture.root_lines (a : Capture A w f v m j ℓ)
    (top : ∀ x ∈ A, f x ≤ 1) (rem : 1-m ≤ M) (p : 0 < s) (su : s ≤ u) :
    ∑ x ∈ A, w x*rootWeight (f x) ≤
      (M-ℓ)/(2*s)+(1-j)*s/2 + (ℓ/(2*u)+j*u/2) := by
  have pu := p.trans_le su
  let P := 1/(2*s)
  let Q := 1/(2*u)
  have one (x : ι) (hx : x ∈ A) :
      w x * rootWeight (f x) ≤ P*(w x-w x*f x)+(s/2)*w x+
        (Q-P)*(w x*v x*(1-f x))+((u-s)/2)*(w x*v x) := by
    have e := mul_le_mul_of_nonneg_left (root_line p (top x hx))
      (mul_nonneg (a.pos x hx) (sub_nonneg.mpr (a.high x hx)))
    have d := mul_le_mul_of_nonneg_left (root_line pu (top x hx))
      (mul_nonneg (a.pos x hx) (a.low x hx))
    unfold P Q
    linarith only [e,d]
  have b := sum_le_sum one
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,
    ←mul_sum,sum_sub_distrib,a.unit,a.mean] at b
  have ord : Q ≤ P := one_div_le_one_div_of_le (by positivity) (by linarith only [su])
  have e := mul_le_mul_of_nonpos_left a.take (sub_nonpos.mpr ord)
  have d := mul_le_mul_of_nonneg_left a.size (div_nonneg (sub_nonneg.mpr su) (by norm_num : (0:ℝ) ≤ 2))
  have g := mul_le_mul_of_nonneg_left rem (show 0 ≤ P by unfold P; positivity)
  unfold P Q at b e
  unfold P at g
  simp only [div_eq_mul_inv] at b e d g ⊢
  linarith only [b,e,d,g]

theorem root_optimum (p : 0 < s) (bj : 0 < j) (eq : s^2 = M/j) :
    M/(2*s)+j*s/2 = Real.sqrt (j*M) := by
  have h : s^2*j = M := (eq_div_iff bj.ne').mp eq
  have e : M/(2*s)+j*s/2 = j*s := by
    field_simp
    linarith only [h]
  rw [e]
  have d : j*M = (j*s)^2 := by rw [← h]; ring
  rw [d,Real.sqrt_sq (by positivity)]

theorem Capture.root_bound (a : Capture A w f v m j ℓ)
    (top : ∀ x ∈ A, f x ≤ 1) (rem : 1-m ≤ M) (pj : 0 < j)
    (small : j < 1) (excess : j*M ≤ ℓ) (rest : ℓ < M) :
    ∑ x ∈ A, w x*rootWeight (f x) ≤
      Real.sqrt ((1-j)*(M-ℓ)) + Real.sqrt (j*ℓ) := by
  have pj' := sub_pos.mpr small
  have pp : 0 < (M-ℓ)/(1-j) := div_pos (sub_pos.mpr rest) pj'
  have eq : (M-ℓ)/(1-j) ≤ ℓ/j := (div_le_div_iff₀ pj' pj).mpr (by linarith only [excess])
  have l := Real.sqrt_pos.mpr pp
  have le := Real.sqrt_le_sqrt eq
  have b := a.root_lines top rem l le
  rwa [root_optimum l pj' (Real.sq_sqrt pp.le),
    root_optimum (l.trans_le le) pj (Real.sq_sqrt (pp.le.trans eq))] at b

end Erdos917.Profile

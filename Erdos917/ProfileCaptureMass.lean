import Erdos917.ProfileCaptureVariance

/-!
# Recovering the quadratic term in the total request
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

variable {ι κ : Type*} {A : Finset ι} {T : Finset κ}
  {m t q H b k z s u L X Y p d E R J α D c : ℝ}
  {w f g h v : ι → ℝ} {ω a : κ → ℝ} {row : κ → ι}
  {j ℓ P Q U W M N : ℝ}

theorem variance_mass (pos : ∀ x ∈ A, 0 ≤ w x) (unit : ∑ x ∈ A, w x = 1)
    (pq : 0 ≤ q) (mean : ∑ x ∈ A, w x*f x = m)
    (ph : 0 ≤ H) (total : ∑ x ∈ A, w x*h x ≤ E)
    (loss : ∀ x ∈ A, (H-q*f x)*(1-f x) ≤ g x+H*h x)
    (var : D ≤ ∑ x ∈ A, w x*(f x-m)^2) :
    (H-q*m)*(1-m)-H*E+q*D ≤ ∑ x ∈ A, w x*g x := by
  let c := H+q-2*q*m
  have low (x : ι) (hx : x ∈ A) :
      w x*((H-q*m)*(1-m)) - c*(w x*f x-m*w x) + q*(w x*(f x-m)^2) ≤
        w x*g x+H*(w x*h x) := by
    unfold c
    linarith only [mul_le_mul_of_nonneg_left (loss x hx) (pos x hx)]
  have u := sum_le_sum low
  rw [sum_add_distrib,sum_sub_distrib,←sum_mul,←mul_sum,sum_sub_distrib,←mul_sum,
      ←mul_sum,sum_add_distrib,←mul_sum,unit,mean] at u
  linarith only [u,mul_le_mul_of_nonneg_left total ph,mul_le_mul_of_nonneg_left var pq]

theorem Capture.mass (c : Capture A w f v m j ℓ) (pj : 0 < j)
    (small : 2*j ≤ 1) (rem : 1-m ≤ M)
    (top : m ≤ 1) (excess : j*M ≤ ℓ) (pq : 0 ≤ q)
    (ph : 0 ≤ H) (total : ∑ x ∈ A, w x*h x ≤ E)
    (loss : ∀ x ∈ A, (H-q*f x)*(1-f x) ≤ g x+H*h x) :
    (H-q*m)*(1-m)-H*E+q*((ℓ-j*M)^2/(j*(1-j))) ≤ ∑ x ∈ A, w x*g x := by
  have e := mul_le_mul_of_nonneg_left rem pj.le
  have d := c.variance pj small top (e.trans excess)
  have l : (ℓ-j*M)^2 ≤ (ℓ-j*(1-m))^2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr excess) (sub_le_sub_left e _) _
  have pos : 0 < j*(1-j) := mul_pos pj (by linarith only [small])
  exact variance_mass c.pos c.unit pq c.mean ph total loss
    ((div_le_div_of_nonneg_right l pos.le).trans d)

end Erdos917.Profile

import Erdos917.ProfileRootWeight

/-!
# The mean request after removing rows and reversals
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

variable {ι κ : Type*} {A : Finset ι} {T : Finset κ}
  {m t q H b z s u L X Y p d E R J α : ℝ}
  {w f g h v : ι → ℝ} {ω a : κ → ℝ} {row : κ → ι}

theorem root_mass (pos : ∀ x ∈ A, 0 ≤ w x) (unit : ∑ x ∈ A, w x = 1)
    (pq : 0 ≤ q) (mean : ∑ x ∈ A, w x*f x = m)
    (ph : 0 ≤ H) (total : ∑ x ∈ A, w x*h x ≤ E)
    (loss : ∀ x ∈ A, (H-q*f x)*(1-f x) ≤ g x+H*h x) :
    (H-q*m)*(1-m)-H*E ≤ ∑ x ∈ A, w x*g x := by
  let D := H+q-2*q*m
  have low (x : ι) (hx : x ∈ A) :
      w x*((H-q*m)*(1-m)) - D*(w x*f x-m*w x) ≤ w x*g x+H*(w x*h x) := by
    have a : (H-q*m)*(1-m)-D*(f x-m) ≤ g x+H*h x := by
      unfold D
      linarith only [loss x hx,mul_nonneg pq (sq_nonneg (f x-m))]
    linarith only [mul_le_mul_of_nonneg_left a (pos x hx)]
  have u := sum_le_sum low
  rw [sum_sub_distrib,←sum_mul,←mul_sum,sum_sub_distrib,←mul_sum,
      sum_add_distrib,←mul_sum,unit,mean] at u
  linarith only [u,mul_le_mul_of_nonneg_left total ph]

theorem root_total (into : ∀ e ∈ T, row e ∈ A)
    (pos : ∀ e ∈ T, 0 ≤ ω e) (rows : ∀ x ∈ A, 0 ≤ f x)
    (low : ∀ e ∈ T, 0 ≤ a e) (high : ∀ e ∈ T, a e ≤ 1-f (row e))
    (hs : 0 ≤ s) :
    (2*s-s^2)*(∑ e ∈ T, ω e*a e) ≤
      ∑ e ∈ T, ω e*rootWeight (f (row e))*(2*s*Real.sqrt (a e)-s^2*a e) := by
  rw [mul_sum]
  apply sum_le_sum
  intro e em
  have h := root_weight_entry (rows _ (into e em)) (low e em) (high e em) hs
  linarith only [mul_le_mul_of_nonneg_left h (pos e em)]

end Erdos917.Profile

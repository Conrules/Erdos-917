import Erdos917.ProfileEntryCap

/-!
# Testing the size of a collection of rows at a prescribed threshold
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

variable {ι κ : Type*} {A : Finset ι} {T : Finset κ}
  {m t q H b k z s u L X Y p d E R J α D c : ℝ}
  {w f g h v : ι → ℝ} {ω a : κ → ℝ} {row : κ → ι}

theorem EntryPrice.tail (test : EntryPrice A T row w f ω a α X Y z d 1)
    (pos : ∀ x ∈ A, 0 ≤ w x) (unit : ∑ x ∈ A, w x = 1)
    (pq : 0 ≤ q) (pd : 0 ≤ d) (top : d ≤ 1) (enough : q*d ≤ H)
    (rows : ∀ x ∈ A, f x ≤ d) (err : ∀ x ∈ A, 0 ≤ h x)
    (total : b * (∑ x ∈ A, w x*h x) ≤ E)
    (loss : ∀ x ∈ A, (H-q*f x)*(1-f x) ≤ g x+H*h x)
    (sum : ∑ x ∈ A, w x*g x ≤ ∑ e ∈ T, ω e*a e)
    (ep : ∀ e ∈ T, 0 ≤ ω e) (low : ∀ e ∈ T, 0 ≤ a e)
    (high : ∀ e ∈ T, a e ≤ 1)
    (px : 0 ≤ X) (py : 0 ≤ Y) (pz : 0 ≤ z) (pt : 0 ≤ t) (pu : 0 < u)
    (scale : t*b ≤ α) (defL : L = max 0 ((H-q*d)*(1-d)-H*(E/u)))
    (fail : (d*X+z)*(Y+L) < t*u*L^2) : b < u := by
  by_contra! ge
  have pn : 0 ≤ ∑ x ∈ A, w x*h x :=
    sum_nonneg fun x hx => mul_nonneg (pos x hx) (err x hx)
  have e : ∑ x ∈ A, w x*h x ≤ E/u :=
    (le_div_iff₀ pu).mpr (by linarith only [mul_le_mul_of_nonneg_right ge pn,total])
  have le := (mul_le_mul_of_nonneg_left ge pt).trans scale
  have pa : 0 ≤ α := (mul_nonneg pt pu.le).trans le
  exact not_lt.mpr ((mul_le_mul_of_nonneg_right le (sq_nonneg L)).trans
    (test.bounded_rows pos unit pq pd top enough rows e loss sum ep low high
      pa px py pz defL)) fail

end Erdos917.Profile

import Erdos917.ProfileCaptureRoot
import Erdos917.ProfileCaptureMass

/-!
# A stronger product from a row set carrying a prescribed share
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

variable {ι κ : Type*} {A : Finset ι} {T : Finset κ}
  {m t q H b k z s u L X Y p d E R J α D c : ℝ}
  {w f g h v : ι → ℝ} {ω a : κ → ℝ} {row : κ → ι}
  {j ℓ P Q U W M N : ℝ}

theorem RootTest.concentrated (test : RootTest A T row w f ω a α X Y z)
    (cap : Capture A w f v m j ℓ) (pj : 0 < j) (small : 2*j ≤ 1)
    (rem : 1-m ≤ M) (excess : j*M ≤ ℓ) (rest : ℓ < M) (tm : m ≤ 1)
    (rows : ∀ x ∈ A, 0 ≤ f x) (top : ∀ x ∈ A, f x ≤ 1)
    (pq : 0 ≤ q) (ph : 0 ≤ H) (total : ∑ x ∈ A, w x*h x ≤ E)
    (loss : ∀ x ∈ A, (H-q*f x)*(1-f x) ≤ g x+H*h x)
    (sum : ∑ x ∈ A, w x*g x ≤ ∑ e ∈ T, ω e*a e)
    (into : ∀ e ∈ T, row e ∈ A) (ep : ∀ e ∈ T, 0 ≤ ω e)
    (low : ∀ e ∈ T, 0 ≤ a e) (high : ∀ e ∈ T, a e ≤ 1-f (row e))
    (pa : 0 ≤ α) (px : 0 ≤ X) (py : 0 ≤ Y) (pz : 0 ≤ z)
    (defL : L = max 0 ((H-q*m)*(1-m)-H*E+q*((ℓ-j*M)^2/(j*(1-j)))))
    (defR : R = Real.sqrt ((1-j)*(M-ℓ)) + Real.sqrt (j*ℓ)) :
    α*L^2 ≤ (Real.sqrt (4/27)*X+z)*(R*Y+L) := by
  have big := (cap.mass pj small rem tm excess pq ph total loss).trans sum
  have rid := cap.root_bound top rem pj (by linarith only [small]) excess rest
  rw [← defR] at rid
  have pr : 0 ≤ R := by rw [defR]; positivity
  have val := test (fun x => rootWeight (f x))
    (fun x hx => (root_weight_bounds (rows x hx)).1)
    (fun x hx => (root_weight_bounds (rows x hx)).2)
    (fun x hx => root_weight_cap (rows x hx) (top x hx))
  rw [defL]
  refine price_product (J := ∑ e ∈ T, ω e*a e) pa (by positivity)
    (mul_nonneg pr py) (le_refl 1) (by simpa only [one_mul] using big) ?_
  intro s hs ls
  have u := (mul_le_mul_of_nonneg_left (root_total into ep rows low high hs) pa).trans
    (val s hs ls)
  rw [←mul_assoc] at u
  refine u.trans (add_le_add le_rfl ?_)
  rw [mul_one,←mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left rid (mul_nonneg pa (sq_nonneg s))) py

end Erdos917.Profile

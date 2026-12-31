import Erdos917.ProfileRootMass

/-!
# A product estimate without a factor two on the row error
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

variable {ι κ : Type*} {A : Finset ι} {T : Finset κ}
  {m t q H b z s u L X Y p d E R J α : ℝ}
  {w f g h v : ι → ℝ} {ω a : κ → ℝ} {row : κ → ι}

/-- A weighted test with an entry-specific guaranteed fraction of the second price.
The variable f is the fraction of the allowance lost to missing columns. -/
def RootTest (A : Finset ι) (T : Finset κ) (row : κ → ι)
    (w f : ι → ℝ) (ω a : κ → ℝ) (α X Y z : ℝ) : Prop :=
  ∀ (v : ι → ℝ), (∀ x ∈ A, 0 ≤ v x) → (∀ x ∈ A, v x ≤ 1) →
    (∀ x ∈ A, v x*f x ≤ Real.sqrt (4/27)) →
    ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      α*(∑ e ∈ T, ω e*v (row e)*(2*s*Real.sqrt (a e)-s^2*a e)) ≤
      (Real.sqrt (4/27)*X+z)+α*s^2*(∑ x ∈ A, w x*v x)*Y

theorem RootTest.product (test : RootTest A T row w f ω a α X Y z)
    (pos : ∀ x ∈ A, 0 ≤ w x) (unit : ∑ x ∈ A, w x = 1)
    (rows : ∀ x ∈ A, 0 ≤ f x) (top : ∀ x ∈ A, f x ≤ 1)
    (mean : ∑ x ∈ A, w x*f x = m)
    (pq : 0 ≤ q) (ph : 0 ≤ H) (total : ∑ x ∈ A, w x*h x ≤ E)
    (loss : ∀ x ∈ A, (H-q*f x)*(1-f x) ≤ g x+H*h x)
    (sum : ∑ x ∈ A, w x*g x ≤ ∑ e ∈ T, ω e*a e)
    (into : ∀ e ∈ T, row e ∈ A) (ep : ∀ e ∈ T, 0 ≤ ω e)
    (low : ∀ e ∈ T, 0 ≤ a e) (high : ∀ e ∈ T, a e ≤ 1-f (row e))
    (pa : 0 ≤ α) (px : 0 ≤ X) (py : 0 ≤ Y) (pz : 0 ≤ z)
    (defL : L = max 0 ((H-q*m)*(1-m)-H*E)) :
    α*L^2 ≤ (Real.sqrt (4/27)*X+z)*(rootWeight m*Y+L) := by
  have big := (root_mass pos unit pq mean ph total loss).trans sum
  have small := root_weight_mean pos unit top mean
  have val := test (fun x => rootWeight (f x))
    (fun x hx => (root_weight_bounds (rows x hx)).1)
    (fun x hx => (root_weight_bounds (rows x hx)).2)
    (fun x hx => root_weight_cap (rows x hx) (top x hx))
  rw [defL]
  refine price_product (J := ∑ e ∈ T, ω e*a e) pa (by positivity)
    (mul_nonneg (Real.sqrt_nonneg _) py) (le_refl 1) (by simpa only [one_mul] using big) ?_
  intro s hs ls
  have u := (mul_le_mul_of_nonneg_left (root_total into ep rows low high hs) pa).trans
    (val s hs ls)
  rw [←mul_assoc] at u
  refine u.trans (add_le_add le_rfl ?_)
  rw [mul_one,←mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left small (mul_nonneg pa (sq_nonneg s))) py

end Erdos917.Profile

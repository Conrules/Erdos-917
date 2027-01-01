import Erdos917.ProfileChordAverage

/-!
# Product bounds for entry prices with an affine row weight
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

variable {ι κ : Type*} {A : Finset ι} {T : Finset κ}
  {m t q H b k z s u L X Y p d E R J α D c : ℝ}
  {w f g h v : ι → ℝ} {ω a : κ → ℝ} {row : κ → ι}

/-- Test an entry-specific guaranteed price with arbitrary bounded row weights. -/
def EntryPrice (A : Finset ι) (T : Finset κ) (row : κ → ι)
    (w f : ι → ℝ) (ω a : κ → ℝ) (α X Y z d u : ℝ) : Prop :=
  ∀ (v : ι → ℝ), (∀ x ∈ A, 0 ≤ v x) → (∀ x ∈ A, v x ≤ u) →
    (∀ x ∈ A, v x*f x ≤ d) →
    ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      α*(∑ e ∈ T, ω e*v (row e)*(2*s*Real.sqrt (a e)-s^2*a e)) ≤
      d*X+z+α*s^2*(∑ x ∈ A, w x*v x)*Y

theorem EntryPrice.chord (test : EntryPrice A T row w f ω a α X Y z (b*m) (1+k))
    (pos : ∀ x ∈ A, 0 ≤ w x) (unit : ∑ x ∈ A, w x = 1)
    (hk : 0 < k) (hm : 0 < m) (steep : (1+k)*m ≤ k)
    (hb : (1+k)^2 ≤ 4*k*b) (pq : 0 ≤ q) (enough : q*m ≤ H) (small : m < 1)
    (rows : ∀ x ∈ A, 0 ≤ f x) (top : ∀ x ∈ A, f x ≤ 1)
    (mean : ∑ x ∈ A, w x*f x ≤ m)
    (err : ∀ x ∈ A, 0 ≤ h x) (total : ∑ x ∈ A, w x*h x ≤ E)
    (loss : ∀ x ∈ A, (H-q*f x)*(1-f x) ≤ g x+H*h x)
    (sum : ∑ x ∈ A, w x*chordWeight k m (f x)*g x ≤
      ∑ e ∈ T, ω e*chordWeight k m (f (row e))*a e)
    (into : ∀ e ∈ T, row e ∈ A) (ep : ∀ e ∈ T, 0 ≤ ω e)
    (low : ∀ e ∈ T, 0 ≤ a e) (high : ∀ e ∈ T, a e ≤ 1-f (row e))
    (pa : 0 ≤ α) (px : 0 ≤ X) (py : 0 ≤ Y) (pz : 0 ≤ z)
    (defL : L = max 0 ((H-q*m)*rootWeight m-(1+k)*H*E)) :
    α*L^2 ≤ (b*m*X+z)*(Y+L) := by
  have pb : 0 ≤ b := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hb) (by positivity)
  have big := (chord_average pos unit hk.le hm steep pq enough small top
    rows mean err total loss).trans sum
  have val := test (fun x => rowSlope k m (f x)) (fun _ _ => slope_nonneg _ _ _)
    (fun x hx => slope_bound hk.le hm (rows x hx))
    (fun x hx => slope_cap hk hm (rows x hx) hb)
  rw [defL]
  refine price_product pa (by positivity) py (slope_mass pos unit hk.le hm mean) big ?_
  intro s hs ls
  rw [mul_assoc α]
  exact (mul_le_mul_of_nonneg_left (chord_total hk.le hm steep into ep rows low high hs)
    pa).trans (val s hs ls)

end Erdos917.Profile

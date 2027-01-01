import Erdos917.ProfileClippedTotal
import Erdos917.ProfileClippedTransfer

/-!
# Choosing one column for both estimates
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L P Q X Y X₀ Y₀ : Finset V} {u v x y z p a b : V}
  {r k h s n d α μ : ℕ} {q θ β δ E τ η : ℝ}
  {w : V} {F : V → V → V → Fin 5} {f : V → Fin 5}
  {Ω : ℝ} {κ ν : ℕ}
  {D H X₁ Y₁ : Finset V} {i j : Fin 5} {M m l t g : ℝ}
  {T : Finset (V × V)} {K : Finset V} {ω : V × V → ℝ} {ϕ : V → ℝ}
  {Z : V → Finset V} {L₀ : V → Prop}
  {J D₁ D₂ : Finset V} {d₀ : V → ℕ}

/-- For one and the same column we get a cap on the discount,
a transfer of missing pairs, and a bound on all admissible weights. -/
theorem ContactPlan.transfer_column (c : ContactPlan G A U R Z)
    (s : Parts G A B C O q θ r) (columns : W.Nonempty) :
    ∃ w ∈ W,
      clipSum G A B U R Z q w ≤ planCost U.card (A.card*q) ∧
      clipSum G A B U R Z q w ≤ (Z w).card*((U.card:ℝ)-(Z w).card) ∧
      clipSum G A B U R Z q w + vacancies G A B + vacancies G (A \ Z w) C ≤
        A.card*(A.card*q) ∧
      ∀ (T : Finset (V × V)) (ω : V × V → ℝ) (ϕ : V → ℝ), T ⊆ A ×ˢ W →
        (∀ w ∈ W, 0 ≤ ϕ w) → (∑ w ∈ W, ϕ w) ≤ 1 →
        (∀ e ∈ T, ω e ≤ ϕ e.2) →
        (∑ e ∈ T, clipped G A B U R Z q e*ω e) ≤ clipSum G A B U R Z q w := by
  obtain ⟨w,wm,best⟩ := exists_max_image W (clipSum G A B U R Z q) columns
  obtain ⟨l,m⟩ := c.clipSum_bound s w
  exact ⟨w,wm,l,m,c.transfer s w,fun _ _ _ sub pos unit cap =>
    clip_total s sub pos unit cap best⟩

end Erdos917.Profile

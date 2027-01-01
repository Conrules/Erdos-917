import Erdos917.ProfileThird

/-!
# Exact size bounds at a ratio of one third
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
  {c₁ c₂ c₃ : V → V} {e : V × V} {ρ ξ ℓ γ : ℝ}
  {j₀ : ℕ} {S₁ S₂ D₀ : Finset V} {w₀ : V}
  {i₀ h₀ : ℕ} {t₁ : ℝ}

theorem third_sizes {u v : ℝ} (a0 : 0 < l) (q0 : 0 < q)
    (ord : β ≤ 1-β) (ratio : 3*q ≤ β)
    (one : u*(l*β) ≤ l^2*q) (two : v*(l*(1-β)) ≤ l^2*q) :
    2*u ≤ l*(1-β)+l*q ∧ 2*v ≤ l*β+l*q ∧
    u+l*q ≤ l*(1-β) ∧ v+l*q ≤ l*β ∧
    u+2*v ≤ l ∧ 2*u+v ≤ l := by
  have bp : 0 < β := by linarith only [ratio,q0]
  have gp : 0 < 1-β := bp.trans_le ord
  have rr := third_margin bp (by linarith only [ord]) ratio
  have rs : 2*q ≤ (β+q)*(1-β) := by
    linarith only [rr,mul_le_mul_of_nonneg_left ord q0.le]
  have a : 2*u ≤ l*(1-β)+l*q := by
    apply le_of_mul_le_mul_right _ (mul_pos a0 bp)
    linarith only [one,mul_le_mul_of_nonneg_left rr (sq_nonneg l)]
  have b : 2*v ≤ l*β+l*q := by
    apply le_of_mul_le_mul_right _ (mul_pos a0 gp)
    linarith only [two,mul_le_mul_of_nonneg_left rs (sq_nonneg l)]
  have sm : 3*u ≤ l := by
    apply le_of_mul_le_mul_right _ (mul_pos a0 bp)
    linarith only [one,mul_le_mul_of_nonneg_left ratio (sq_nonneg l)]
  have lg : 3*v ≤ l := by
    apply le_of_mul_le_mul_right _ (mul_pos a0 gp)
    linarith only [two,mul_le_mul_of_nonneg_left (ratio.trans ord) (sq_nonneg l)]
  exact ⟨a,b,by linarith only [a,mul_le_mul_of_nonneg_left (ratio.trans ord) a0.le],
    by linarith only [b,mul_le_mul_of_nonneg_left ratio a0.le],
    by linarith only [sm,lg],by linarith only [sm,lg]⟩

end Erdos917.Profile

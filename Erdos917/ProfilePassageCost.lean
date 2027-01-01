import Erdos917.ProfilePassageLeft

/-!
# Charging the low columns in both mixed rectangles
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

theorem SparseTo.lows (h : SparseTo G P Y τ) (r : ℕ) :
    P.card*((Y.card:ℝ)-τ)+(lowColumns G P Y r).card*(τ-r) ≤ vacancies G P Y := by
  let X := lowColumns G P Y r
  have sub : X ⊆ P := low_sub
  have t : SparseTo G (P \ X) Y τ := fun _ m => h _ (sdiff_subset m)
  have e := t.cost
  rw [card_remove sub] at e
  change _ + X.card*(τ-r) ≤ _
  linarith only [e,(low_sparse G P Y r).cost,vacancies_split (G := G) (C := Y) sub]

theorem SparsePair.lows (h : SparsePair G B C τ P Q) (r : ℕ) :
    P.card*((C.card:ℝ)-Q.card-τ)+Q.card*((B.card:ℝ)-P.card-τ)+
      (((lowColumns G P (C \ Q) r).card:ℝ)+(lowColumns G Q (B \ P) r).card)*(τ-r) ≤
      vacancies G B C := by
  have a := (h.toC.lows r).trans (vacancies_side (C := C) sdiff_subset)
  have b := (h.toB.lows r).trans (vacancies_mono h.right)
  rw [card_remove h.right] at a
  rw [card_remove h.left,vacancies_swap] at b
  linarith only [a,b,vacancies_split (G := G) (C := C) h.left]

theorem low_increment {i j r₀ κ₀ : ℝ}
    (positive : 0 < τ) (nonneg : 0 ≤ η) (loss : 0 ≤ r₀) (lt : 2*r₀ ≤ τ)
    (gap : 4*r₀ ≤ κ₀)
    (left : τ+κ₀ < i+r₀+η) (right : τ+κ₀ < j+r₀) :
    2*τ^2-τ*η+τ*κ₀/4 < (i+j)*(τ-r₀) := by
  have step : 0 < τ-r₀ := by linarith only [lt,positive]
  have inc : 0 < i+j-(2*τ+2*κ₀-2*r₀-η) := by linarith only [left,right]
  linarith only [mul_pos inc step,mul_nonneg nonneg loss,
    mul_nonneg (sub_nonneg.mpr gap) positive.le,
    mul_nonneg (sub_nonneg.mpr lt) (show 0 ≤ κ₀-r₀ by linarith only [gap,loss])]

theorem Passage.cost (h : Passage G A B C O R P Q D q β r d k p y z)
    (cross : ∀ c ∈ C \ Q, A.card*q < ((hits G (B \ P) c).card:ℝ))
    (width : (Q.card:ℝ) ≤ D.card+η) (nonneg : 0 ≤ η)
    (trace : 2*(r:ℝ) ≤ A.card*q) (margin : 4*r ≤ k) :
    P.card*(A.card*β-Q.card)+Q.card*(A.card*(1-β)-P.card)+
      2*(A.card*q)^2-A.card*q*η+A.card*q*k/4 < vacancies G B C := by
  have e := low_increment (mul_pos h.tests.parts.pos h.tests.parts.q0) nonneg
    (Nat.cast_nonneg (α := ℝ) r) trace (κ₀ := k)
    (by exact_mod_cast margin) (h.left_mass cross width nonneg) h.right_mass
  have a := h.pair.lows r
  rw [h.tests.parts.side,h.tests.parts.other] at a
  linarith only [a,e]

end Erdos917.Profile

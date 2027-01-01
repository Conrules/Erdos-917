import Erdos917.ProfilePassageCost

/-!
# The cost of the two sparse subsets exceeds the entire allowance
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

theorem mixed_floor {u v : ℝ} (pos : 0 ≤ τ)
    (side : τ ≤ u) (other : τ ≤ v) (room : u+τ ≤ g)
    (width : v+τ ≤ t) (large : 3*τ ≤ g) (sum : u+2*v ≤ g+t) :
    (g+t)*τ ≤ u*(t-v)+v*(g-u)+2*τ^2-τ*max 0 (u+v-g-τ) := by
  let l := max 0 (u+v-g-τ)
  have a : l ≤ t-τ-v := max_le (by linarith only [width]) (by linarith only [sum])
  have b : l ≤ v-τ := max_le (by linarith only [other]) (by linarith only [room,pos])
  have c : 0 ≤ l := le_max_left _ _
  change _ ≤ _ - τ*l
  linarith only [
    mul_nonneg (sub_nonneg.mpr side) (sub_nonneg.mpr a),
    mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr room),
    mul_nonneg c (sub_nonneg.mpr large)]

theorem Passage.wide (h : Passage G A B C O R P Q D q β r d k p y z) (margin : 4*r ≤ k) :
    A.card*q ≤ (P.card:ℝ) ∧ A.card*q ≤ (Q.card:ℝ) := by
  have a : (r:ℝ) ≤ k := Nat.cast_le.mpr (by omega)
  have t : ((lowColumns G Q (B \ P) r).card:ℝ) ≤ Q.card :=
    Nat.cast_le.mpr (card_le_card low_sub)
  exact ⟨by linarith only [h.first_mass,hits_le G P z,hits_le G A z,
      Nat.cast_nonneg (α := ℝ) k],
    by linarith only [h.right_mass,a,t]⟩

theorem Passage.above (h : Passage G A B C O R P Q D q β r d k p y z)
    (cross : ∀ c ∈ C \ Q, A.card*q < ((hits G (B \ P) c).card:ℝ))
    (width : A.card*(1-β)+A.card*q ≤ (P.card:ℝ)+D.card)
    (side : (P.card:ℝ)+A.card*q ≤ A.card*(1-β))
    (other : (Q.card:ℝ)+A.card*q ≤ A.card*β)
    (large : 3*q ≤ 1-β)
    (sum : (P.card:ℝ)+2*(Q.card:ℝ) ≤ A.card)
    (trace : 2*(r:ℝ) ≤ A.card*q) (margin : 4*r ≤ k) :
    (A.card:ℝ)^2*q+A.card*q*k/4 < vacancies G B C := by
  obtain ⟨a,b⟩ := h.wide margin
  have m := mixed_floor (mul_pos h.tests.parts.pos h.tests.parts.q0).le a b side other
    (by linarith only [mul_le_mul_of_nonneg_left large h.tests.parts.pos.le])
    (by linarith only [sum])
  have e := le_max_right (0:ℝ) ((P.card:ℝ)+Q.card-A.card*(1-β)-A.card*q)
  have f := h.cost (η := max 0 ((P.card:ℝ)+Q.card-A.card*(1-β)-A.card*q))
    cross (by linarith only [width,e])
    (le_max_left 0 ((P.card:ℝ)+Q.card-A.card*(1-β)-A.card*q)) trace margin
  linarith only [m,f]

end Erdos917.Profile

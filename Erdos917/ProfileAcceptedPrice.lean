import Erdos917.ProfileSideTest

/-!
# The two real prices at an outside vertex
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

/-- The first charge is zero if the point has no neighbor in A. -/
noncomputable def firstPrice (G : SimpleGraph V) (A : Finset V) (τ : ℝ) (p : V) :=
  if (hits G A p).Nonempty then max 0 (τ-(hits G A p).card) else 0

def Active (G : SimpleGraph V) (A B P : Finset V) (τ : ℝ) (p : V) :=
  ∃ y ∈ hits G (B \ P) p, (A.card:ℝ) ≤ ((hits G A y).card:ℝ)+τ

/-- This price uses contacts in the retained set, with the second bound
restoring the full degree into the part. -/
noncomputable def sidePrice (G : SimpleGraph V) (A B P : Finset V)
    (q τ : ℝ) (p : V) :=
  if Active G A B P τ p then
    max 0 (min (A.card*q-(hits G (B \ P) p).card)
      ((A.card:ℝ)+A.card*q-(hits G A p).card-(hits G B p).card))
  else 0

theorem first_le (G : SimpleGraph V) (A : Finset V) (τ : ℝ) (p : V) :
    firstPrice G A τ p ≤ max 0 (τ-(hits G A p).card) := by
  unfold firstPrice
  split
  · exact le_rfl
  · exact le_max_left _ _

theorem side_le (G : SimpleGraph V) (A B P : Finset V) (q τ : ℝ) (p : V) :
    sidePrice G A B P q τ p ≤ max 0 (A.card*q-(hits G (B \ P) p).card) := by
  unfold sidePrice
  split
  · exact max_le_max le_rfl (min_le_left _ _)
  · exact le_max_left _ _

theorem side_high (h : 0 < sidePrice G A B P q τ p) :
    Active G A B P τ p ∧ sidePrice G A B P q τ p ≤ A.card*q-(hits G (B \ P) p).card ∧
    sidePrice G A B P q τ p ≤ (A.card:ℝ)+A.card*q-(hits G A p).card-(hits G B p).card := by
  unfold sidePrice at *
  split at h
  · rename_i ha
    rw [if_pos ha,max_eq_right (lt_of_not_ge (fun le => by
      rw [max_eq_left le] at h
      exact lt_irrefl _ h)).le]
    exact ⟨ha,min_le_left _ _,min_le_right _ _⟩
  · exact False.elim (lt_irrefl _ h)

theorem first_price_zero (empty : ¬(hits G A p).Nonempty) (τ : ℝ) :
    firstPrice G A τ p = 0 ∧ ((hits G A p).card:ℝ) = 0 := by
  have e := not_nonempty_iff_eq_empty.mp empty
  exact ⟨if_neg empty,by rw [e,card_empty,Nat.cast_zero]⟩

end Erdos917.Profile

import Erdos917.ProfileRestore

/-!
# Extra missing pairs forced by two reversed classes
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

theorem outer_sdiff (small : U ⊆ P) :
    (B \ U) \ (P \ U) = B \ P := by
  ext v
  simp only [mem_sdiff]
  exact ⟨fun h => ⟨h.1.1,fun vp => h.2 ⟨vp,h.1.2⟩⟩,
    fun h => ⟨⟨h.1,fun e => h.2 (small e)⟩,fun e => h.2 e.1⟩⟩

theorem residual_rectangles (pB : P ⊆ B) (qC : Q ⊆ C) (xp : X ⊆ P) (yq : Y ⊆ Q)
    (left : SparseTo G P (C \ Q) τ) (right : SparseTo G Q (B \ P) τ) :
    ((P.card:ℝ)-X.card)*(C.card-(Q.card:ℝ)-τ) +
      ((Q.card:ℝ)-Y.card)*(B.card-(P.card:ℝ)-τ) ≤
    vacancies G (B \ X) (C \ Y) := by
  have sub : P \ X ⊆ B \ X := sdiff_subset_sdiff pB (Subset.refl X)
  have other : Q \ Y ⊆ C \ Y := sdiff_subset_sdiff qC (Subset.refl Y)
  have e : SparseTo G (P \ X) ((C \ Y) \ (Q \ Y)) τ := by
    rw [outer_sdiff yq]
    exact fun v hv => left v (sdiff_subset hv)
  have d : SparseTo G (Q \ Y) ((B \ X) \ (P \ X)) τ := by
    rw [outer_sdiff xp]
    exact fun v hv => right v (sdiff_subset hv)
  have s := sparse_cross sub other e d
  rw [card_remove xp,card_remove yq,card_remove (xp.trans pB),card_remove (yq.trans qC)] at s
  linarith only [s]

theorem residual_cost (pB : P ⊆ B) (qC : Q ⊆ C) (xp : X ⊆ P) (yq : Y ⊆ Q)
    (left : SparseTo G P (C \ Q) τ) (right : SparseTo G Q (B \ P) τ)
    (newL : SparseTo G X (C \ Y) (τ-δ)) (newR : SparseTo G Y (B \ X) (τ-η))
    (loadX : η ≤ X.card) (loadY : δ ≤ Y.card) :
    P.card*((C.card:ℝ)-Q.card-τ+δ) + Q.card*((B.card:ℝ)-P.card-τ+η) ≤
    vacancies G B C := by
  have a := newL.cost.trans (vacancies_side (C := C) sdiff_subset)
  rw [card_remove (yq.trans qC)] at a
  have b := newR.cost
  rw [card_remove (xp.trans pB),vacancies_swap] at b
  have e := residual_rectangles pB qC xp yq left right
  have s : vacancies G X C + vacancies G (B \ X) C = vacancies G B C :=
    vacancies_split (xp.trans pB)
  have t : vacancies G (B \ X) Y + vacancies G (B \ X) (C \ Y) = vacancies G (B \ X) C := by
    rw [vacancies_swap G _ Y,vacancies_swap G _ (C \ Y),vacancies_swap G _ C]
    exact vacancies_split (yq.trans qC)
  have i : (X.card:ℝ) ≤ P.card := Nat.cast_le.mpr (card_le_card xp)
  have j : (Y.card:ℝ) ≤ Q.card := Nat.cast_le.mpr (card_le_card yq)
  linarith only [a,b,e,s,t,
    mul_nonneg (sub_nonneg.mpr i) (sub_nonneg.mpr loadY),
    mul_nonneg (sub_nonneg.mpr j) (sub_nonneg.mpr loadX)]

end Erdos917.Profile

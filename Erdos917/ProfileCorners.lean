import Erdos917.ProfileIncidence

/-!
# A missing pair bound from two sets of sparse incidences
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W P Q X Y X₀ Y₀ : Finset V} {u v x y z p : V}
  {r k h : ℕ} {q θ β δ E : ℝ}

theorem vacancies_side (s : W ⊆ C) : vacancies G B W ≤ vacancies G B C := by
  rw [vacancies_swap G B W,vacancies_swap G B C]
  exact vacancies_mono s

theorem missing_pieces (pB : P ⊆ B) (xB : X ⊆ B \ P) (qC : Q ⊆ C)
    (yC : Y ⊆ C) (xx : X₀ ⊆ X) (yy : Y₀ ⊆ Y) :
    vacancies G P (C \ Y) + vacancies G ((B \ P) \ X) Q +
      (vacancies G X Y₀ + vacancies G X₀ (Y \ Y₀)) ≤ vacancies G B C := by
  have a : vacancies G X Y₀ + vacancies G X (Y \ Y₀) = vacancies G X Y := by
    rw [vacancies_swap G X Y₀,vacancies_swap G X (Y \ Y₀),vacancies_swap G X Y]
    exact vacancies_split yy
  have b : vacancies G P C + vacancies G (B \ P) C = vacancies G B C := vacancies_split pB
  have c : vacancies G X C + vacancies G ((B \ P) \ X) C = vacancies G (B \ P) C :=
    vacancies_split xB
  have s : vacancies G P (C \ Y) ≤ vacancies G P C := vacancies_side sdiff_subset
  have t : vacancies G ((B \ P) \ X) Q ≤ vacancies G ((B \ P) \ X) C := vacancies_side qC
  have i : vacancies G X₀ (Y \ Y₀) ≤ vacancies G X (Y \ Y₀) := vacancies_mono xx
  have j : vacancies G X Y ≤ vacancies G X C := vacancies_side yC
  linarith only [a,b,c,s,t,i,j]

theorem corner_mass {b c v w x y x₀ y₀ d : ℝ}
    (xb : x ≤ b-v) (yc : y ≤ c-w) (dx : d ≤ x₀) (dy : d ≤ y₀)
    (xx : x₀ ≤ x) (yy : y₀ ≤ y) (dv : d ≤ v) (dw : d ≤ w) :
    d*(b+c-2*d)+(v-d)*(w-d) ≤
      v*(c-y)+(b-v-x)*w+x*y₀+x₀*(y-y₀) := by
  linarith only [mul_nonneg (sub_nonneg.mpr xb) (sub_nonneg.mpr dw),
    mul_nonneg (sub_nonneg.mpr yc) (sub_nonneg.mpr dv),
    mul_nonneg (sub_nonneg.mpr dy) (sub_nonneg.mpr (dx.trans xx)),
    mul_nonneg (sub_nonneg.mpr dx) (sub_nonneg.mpr yy)]

theorem card_remove (s : U ⊆ B) :
    ((B \ U).card:ℝ) = B.card - (U.card:ℝ) := by
  rw [card_sdiff_of_subset s,Nat.cast_sub (card_le_card s)]

theorem corner_floor (pB : P ⊆ B) (qC : Q ⊆ C) (xB : X ⊆ B \ P) (yC : Y ⊆ C \ Q)
    (xx : X₀ ⊆ X) (yy : Y₀ ⊆ Y) (dx : δ ≤ X₀.card) (dy : δ ≤ Y₀.card)
    (dv : δ ≤ P.card) (dw : δ ≤ Q.card)
    (first : ∀ u ∈ P, ∀ v ∈ C \ Y, ¬G.Adj u v)
    (second : ∀ u ∈ (B \ P) \ X, ∀ v ∈ Q, ¬G.Adj u v) :
    δ*((B.card:ℝ)+C.card-2*δ) + (P.card-δ)*(Q.card-δ) ≤
      vacancies G B C + between G X Y₀ + between G X₀ Y := by
  have s := missing_pieces (G := G) pB xB qC (yC.trans sdiff_subset) xx yy
  have e₁ := between_vacancies G P (C \ Y)
  have e₂ := between_vacancies G ((B \ P) \ X) Q
  have e₃ := between_vacancies G X Y₀
  have e₄ := between_vacancies G X₀ (Y \ Y₀)
  rw [between_empty first,card_remove (yC.trans sdiff_subset)] at e₁
  rw [between_empty second,card_remove xB,card_remove pB] at e₂
  rw [card_remove yy] at e₄
  have e₅ : between G X₀ (Y \ Y₀) ≤ between G X₀ Y := between_mono (Subset.refl _) sdiff_subset
  have x : (X.card:ℝ) ≤ B.card-(P.card:ℝ) := by
    rw [← card_remove pB]
    exact Nat.cast_le.mpr (card_le_card xB)
  have y : (Y.card:ℝ) ≤ C.card-(Q.card:ℝ) := by
    rw [← card_remove qC]
    exact Nat.cast_le.mpr (card_le_card yC)
  have calcM := corner_mass x y dx dy (Nat.cast_le.mpr (card_le_card xx))
    (Nat.cast_le.mpr (card_le_card yy)) dv dw
  linarith only [s,e₁,e₂,e₃,e₄,e₅,calcM]

end Erdos917.Profile

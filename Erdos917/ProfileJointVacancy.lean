import Erdos917.ProfileColumnVacancy
import Erdos917.ProfileCommonRecover

/-!
# Joint cost of a reversed row and all columns with large missing degree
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

/-- The entire rectangle of retained columns is still available after charging a split. -/
theorem SparsePair.keep_split (h : SparsePair G B C (A.card*q) P Q)
    (s : Parts G A B C O q θ r) (ax : x ∈ A) (c : Dye G x y r f)
    (t : Tints G x f r {i,j}) (di : i ≠ 4) (dj : j ≠ 4)
    (sub : group B f j ⊆ P) (other : group C f i ⊆ Q)
    (hiB : rowGap G A B x q < ((group B f j).card:ℝ))
    (hiC : rowGap G A C x q < ((group C f i).card:ℝ)) :
    splitCost G A B C P Q q θ r x + vacancies G (B \ P) (C \ Q) ≤ vacancies G B C := by
  have v := s.open_view ax c
  have d := split_keep h.left h.right sub other h.toC h.toB
    (v.shade_sparse (tints_exchange t) dj) (v.shade_sparse t di)
    (by linarith only [hiB,Nat.cast_nonneg (α := ℝ) r])
    (by linarith only [hiC,Nat.cast_nonneg (α := ℝ) r])
  rw [s.side,s.other] at d
  unfold splitCost
  linarith only [d]

theorem SparsePair.two_costs (h : SparsePair G B C (A.card*q) P Q)
    (s : Parts G A B C O q θ r) (ax : x ∈ A) (c : Dye G x y r f)
    (t : Tints G x f r {i,j}) (di : i ≠ 4) (dj : j ≠ 4)
    (sub : group B f j ⊆ P) (other : group C f i ⊆ Q)
    (split : ¬ ((∀ u ∈ B, f u ≠ j) ∧ ∀ v ∈ C, f v ≠ i)) :
    splitCost G A B C P Q q θ r x +
      (thinCols G (B \ P) C (A.card*q)).card*(A.card*q-Q.card) ≤ vacancies G B C := by
  have hiB := lt_of_not_ge (fun h => split (s.clear_one ax c t di dj h))
  have hiC := lt_of_not_ge (fun h =>
    split (s.flip.clear_one ax c (tints_exchange t) dj di h).symm)
  exact (add_le_add le_rfl (thin_vacancies G (B \ P) C Q (A.card*q))).trans
    (h.keep_split s ax c t di dj sub other hiB hiC)

theorem SparsePair.close_row (h : SparsePair G B C (A.card*q) P Q)
    (s : Parts G A B C O q θ r) (ax : x ∈ A) (c : Dye G x y r f)
    (t : Tints G x f r {i,j}) (di : i ≠ 4) (dj : j ≠ 4)
    (sub : group B f j ⊆ P) (other : group C f i ⊆ Q)
    (gap : vacancies G B C < splitCost G A B C P Q q θ r x +
      vacancies G (B \ P) (C \ Q)) :
    (∀ u ∈ B, f u ≠ j) ∧ (∀ v ∈ C, f v ≠ i) := by
  by_contra split
  have hiB := lt_of_not_ge (fun h => split (s.clear_one ax c t di dj h))
  have hiC := lt_of_not_ge (fun h =>
    split (s.flip.clear_one ax c (tints_exchange t) dj di h).symm)
  exact not_le.mpr gap (h.keep_split s ax c t di dj sub other hiB hiC)

end Erdos917.Profile

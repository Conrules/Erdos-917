import Erdos917.ProfileOutsidePair

/-!
# A common pair of exceptional sets for all admissible reversals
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

structure CommonPair (G : SimpleGraph V) (B C : Finset V) (τ Ω g t : ℝ)
    (P Q : Finset V) : Prop where
  sparse : SparsePair G B C τ P Q
  outsideB : ∀ y ∈ B \ P, τ < ((hits G (C \ Q) y).card:ℝ)
  outsideC : ∀ z ∈ C \ Q, τ < ((hits G (B \ P) z).card:ℝ)
  includeAll : ∀ (X Y : Finset V) (δ : ℝ), Reversal G B C τ Ω δ X Y → X ⊆ P ∧ Y ⊆ Q
  first : P.card*t ≤ vacancies G B C
  second : Q.card*g ≤ vacancies G B C
  both : P.card*(t-Q.card)+Q.card*(g-P.card)+min (P.card:ℝ) Q.card*Ω ≤ vacancies G B C

theorem CutRange.common_pair (c : CutRange G B C τ Ω g t)
    (posB : ∀ y ∈ B, τ < ((hits G C y).card:ℝ))
    (posC : ∀ z ∈ C, τ < ((hits G B z).card:ℝ)) :
    ∃ P Q, CommonPair G B C τ Ω g t P Q := by
  by_cases exists_seed : ∃ X Y δ, Reversal G B C τ Ω δ X Y
  · obtain ⟨X,Y,δ,d⟩ := exists_seed
    obtain ⟨P,Q,m⟩ := d.maximal c
    obtain ⟨a,b,e⟩ := m.costs d c
    exact ⟨P,Q,m.small.sparse,fun _ => m.outside_B d c,fun _ => m.outside_C d c,
      fun _ _ _ => m.closed d c,a,b,e⟩
  have nn := vacancies_nonneg G B C
  refine ⟨∅,∅,⟨empty_subset _,empty_subset _,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · exact fun _ x => False.elim (notMem_empty _ x)
  · exact fun _ x => False.elim (notMem_empty _ x)
  · simpa using posB
  · simpa using posC
  · exact fun X Y δ d => False.elim (exists_seed ⟨X,Y,δ,d⟩)
  · simpa using nn
  · simpa using nn
  · simpa using nn

theorem Parts.common_pair (s : Parts G A B C O q θ r)
    (c : CutRange G B C (A.card*q) Ω g t) :
    ∃ P Q, CommonPair G B C (A.card*q) Ω g t P Q := by
  apply c.common_pair
  · intro y m
    linarith only [s.BC_degree m,Nat.cast_nonneg (α := ℝ) r]
  · intro y m
    linarith only [s.flip.BC_degree m,Nat.cast_nonneg (α := ℝ) r]

end Erdos917.Profile

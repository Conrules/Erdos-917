import Erdos917.ProfileThirdSum
import Erdos917.ProfileMatchingCharge

/-!
# A uniform bound for the three real prices on one common pair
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
  {c₁ c₂ c₃ : V → V} {e : ℕ} {ε : ℝ} {ρ ξ ℓ γ : ℝ}
  {j₀ : ℕ} {S₁ S₂ D₀ : Finset V} {w₀ : V}
  {i₀ h₀ : ℕ} {t₁ : ℝ}

variable [Fintype V]

/-- A single retained set works for all admissible cores. The pair P,Q is
chosen for the whole core, including both kinds of target tests. -/
structure ThirdCharges (G : SimpleGraph V) (R : Finset V) (δ ε : ℝ) : Prop where
  retained : (Fintype.card V:ℝ)-R.card ≤ ε*Fintype.card V
  pays : ∀ {A B C O : Finset V} {q β : ℝ} {e : ℕ},
    Parts G A B C O q β e → β ≤ 1-β → 3*q ≤ β → A ⊆ R → B ∪ C ⊆ R →
    δ*Fintype.card V ≤ e → δ*Fintype.card V ≤ A.card*q →
    vacancies G B C ≤ (A.card:ℝ)^2*q →
    ∃ (P Q : Finset V) (r : ℕ), (2:ℝ)*r ≤ ε*Fintype.card V ∧
      CommonPair G B C (A.card*q) (A.card*q+r) (A.card*(1-β)) (A.card*β) P Q ∧
      Anchors G A (B \ P) (C \ Q) r ∧ TwoSides G A (B \ P) (C \ Q) r ∧
      Anchors G (recovered G A B C P Q q β r) B C r ∧
      (∀ p ∈ R, thirdPrice G A B C P Q q β p ≤ expense G A B C q p + 2*r) ∧
      (∑ p ∈ O, thirdPrice G A B C P Q q β p) ≤
        (∑ p ∈ O, expense G A B C q p)+ε*(Fintype.card V:ℝ)^2

theorem Space.third (sp : Space (δ/3) (ε/2) η k h)
    (one : 1 ≤ η*Fintype.card V)
    (u : WideCores G R η d (k+3)) : ThirdCharges G R δ ε := by
  let n := Fintype.card V
  have nn := Nat.cast_nonneg (α := ℝ) n
  have ep : 0 ≤ η := sp.pos.le
  have dp : 0 ≤ δ := by linarith only [ep,sp.width]
  refine ⟨u.cores.cost.trans (mul_le_mul_of_nonneg_right
    (by linarith only [sp.small,ep]) nn),?_⟩
  intro A B C O q β e parts half ratio ra rt margin size small
  have scaled : δ/3*(n:ℝ) ≤ δ*n := mul_le_mul_of_nonneg_right (by linarith only [dp]) nn
  obtain ⟨r,t,lo,hi,sum,rt',len,width,cost⟩ := sp.room one (scaled.trans margin)
    (scaled.trans size) (show (B ∪ C).card ≤ n from card_le_univ _)
  subst e
  have base := parts.weaken_margin (show r ≤ r+t by omega)
  have core := u.cores.test base half ra rt lo
  have s : SpineTests G A B C O R q β r d k t h :=
    ⟨core.probe,parts,small,u.wide base lo,len,sp.one,width,rt',cost⟩
  have step : 6*(r:ℝ) ≤ δ*n := by
    linarith only [hi,mul_le_mul_of_nonneg_right sp.width nn]
  have delta : 2*(r:ℝ) ≤ A.card*q := by
    linarith only [step,size,Nat.cast_nonneg (α := ℝ) r]
  have wide : 4*r ≤ t := by
    rw [Nat.cast_add] at margin
    have w : 4*(r:ℝ) ≤ t := by linarith only [step,margin,Nat.cast_nonneg (α := ℝ) r]
    exact_mod_cast w
  obtain ⟨P,Q,pair,restored,left,right⟩ := s.choose_third half ratio delta wide
  have both : 2*(r:ℝ) ≤ ε*n := by
    linarith only [hi,mul_le_mul_of_nonneg_right sp.small nn,mul_nonneg ep nn]
  refine ⟨P,Q,r,both,pair,left.anchors,left.alt,restored,
    fun _ hp => left.payment right half core.budget hp,?_⟩
  have sub : O \ R ⊆ (univ : Finset V) \ R := by
    intro p hp
    exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hp).2⟩
  have loss : ((O \ R).card:ℝ) ≤ (univ \ R).card := Nat.cast_le.mpr (card_le_card sub)
  rw [card_remove (subset_univ R),card_univ] at loss
  have oc : (O.card:ℝ) ≤ n := Nat.cast_le.mpr (card_le_univ _)
  have ac : (A.card:ℝ) ≤ n := Nat.cast_le.mpr (card_le_univ _)
  have a₁ := mul_le_mul oc hi (Nat.cast_nonneg (α := ℝ) r) nn
  have a₂ := mul_le_mul (loss.trans u.cores.cost) ac (by positivity) (mul_nonneg ep nn)
  have a₃ := mul_le_mul_of_nonneg_right sp.small (sq_nonneg (n:ℝ))
  apply (left.total right half ratio core.budget).trans
  dsimp only [n] at *
  linarith only [a₁,a₂,a₃,mul_nonneg ep (sq_nonneg (Fintype.card V:ℝ))]

end Erdos917.Profile

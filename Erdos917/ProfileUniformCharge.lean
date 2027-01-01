import Erdos917.ProfileSpineRoom

/-!
# Uniform contact prices with an arbitrary quadratic error
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L T : Finset V} {u v x y z p b : V}
  {r k d i j ℓ t h n : ℕ} {q β : ℝ} {w : ℕ → V} {f : V → Fin 5}
  {α κ ν : ℕ} {Ω : ℝ}
  {δ η ε : ℝ} {μ e : ℕ}

variable [Fintype V]

/-- The retained set is fixed before any choice of core or prices.
Sizes and the minimum degree margin use the original order n. -/
structure FullCharges (G : SimpleGraph V) (R : Finset V) (δ ε : ℝ) : Prop where
  retained : (Fintype.card V:ℝ)-R.card ≤ ε*Fintype.card V
  pays : ∀ {A B C O : Finset V} {q β Ω : ℝ} {e α κ ν : ℕ},
    Parts G A B C O q β e → β ≤ 1-β → A ⊆ R → B ∪ C ⊆ R →
    δ*Fintype.card V ≤ e → δ*Fintype.card V ≤ A.card*q →
    vacancies G B C ≤ (A.card:ℝ)^2*q →
    (α:ℝ) ≤ A.card*β → (κ:ℝ) ≤ A.card*q → (ν:ℝ) ≤ A.card*q →
    Rate A.card (A.card*q) (A.card*β) α Ω →
    (fund G A O α:ℝ)+(fund G B O κ:ℝ)+(fund G C O ν:ℝ) ≤
      Ω*(∑ p ∈ O, expense G A B C q p)+ε*(Fintype.card V:ℝ)^2

theorem Space.full (sp : Space δ ε η k h) (one : 1 ≤ η*Fintype.card V)
    (u : WideCores G R η d (k+3)) : FullCharges G R δ ε := by
  let n := Fintype.card V
  have nn := Nat.cast_nonneg (α := ℝ) n
  have ep : 0 ≤ η := sp.pos.le
  refine ⟨u.cores.cost.trans (mul_le_mul_of_nonneg_right
    (by linarith only [sp.small,ep]) nn),?_⟩
  intro A B C O q β Ω e α κ ν parts half ra rt margin size small left mid right rate
  obtain ⟨r,t,lo,hi,sum,rt',len,width,cost⟩ := sp.room one margin size
    (show (B ∪ C).card ≤ n from card_le_univ _)
  subst e
  have base := parts.weaken_margin (show r ≤ r+t by omega)
  have core := u.cores.test base half ra rt lo
  have s : SpineTests G A B C O R q β r d k t h :=
    ⟨core.probe,parts,small,u.wide base lo,len,sp.one,width,rt',cost⟩
  have each : ∀ p ∈ R, (contact G A α p:ℝ) + (selected G B B κ p:ℝ) +
      (selected G C C ν p:ℝ) ≤ Ω*expense G A B C q p+r := by
    intro p hp
    rw [selected_full,selected_full]
    exact s.simultaneous hp half core.budget left mid right rate
  have total := three_funds (O := O) (zero_le_one.trans rate.low) (Nat.cast_nonneg r) each
  rw [selectedFund_full,selectedFund_full] at total
  have sub : O \ R ⊆ (univ : Finset V) \ R := by
    intro p hp
    exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hp).2⟩
  have loss : ((O \ R).card:ℝ) ≤ (univ \ R).card := Nat.cast_le.mpr (card_le_card sub)
  rw [card_remove (subset_univ R),card_univ] at loss
  have oc : (O.card:ℝ) ≤ n := Nat.cast_le.mpr (card_le_univ _)
  have ac : (A.card:ℝ) ≤ n := Nat.cast_le.mpr (card_le_univ _)
  have caps : (α:ℝ)+κ+ν ≤ 2*n := by
    have b : β+2*q ≤ 2 := by linarith only [parts.far,parts.q0,parts.le]
    linarith only [ac,left,mid,right,mul_le_mul_of_nonneg_left b parts.pos.le]
  have a₁ := mul_le_mul oc hi (Nat.cast_nonneg (α := ℝ) r) nn
  have a₂ := mul_le_mul (loss.trans u.cores.cost) caps (by positivity)
    (mul_nonneg ep nn)
  have a₃ := mul_le_mul_of_nonneg_right sp.small (sq_nonneg (n:ℝ))
  apply total.trans
  dsimp only [n] at *
  linarith only [a₁,a₂,a₃]

theorem FullCharges.unit (u : FullCharges G R δ ε)
    (parts : Parts G A B C O q β e) (half : β ≤ 1-β)
    (ra : A ⊆ R) (rt : B ∪ C ⊆ R)
    (margin : δ*Fintype.card V ≤ e) (size : δ*Fintype.card V ≤ A.card*q)
    (small : vacancies G B C ≤ (A.card:ℝ)^2*q) (range : 2*q+β ≤ 1) :
    (fund G A O ⌊A.card*β⌋₊:ℝ)+(fund G B O ⌊A.card*q⌋₊:ℝ)+
      (fund G C O ⌊A.card*q⌋₊:ℝ) ≤
      (∑ p ∈ O, expense G A B C q p)+ε*(Fintype.card V:ℝ)^2 := by
  have left := Nat.floor_le (mul_nonneg parts.pos.le (parts.q0.le.trans parts.le))
  have mid := Nat.floor_le (mul_nonneg parts.pos.le parts.q0.le)
  have rate : Rate A.card (A.card*q) (A.card*β) ⌊A.card*β⌋₊ 1 := by
    apply unit_rate
    left
    linarith only [left,mul_le_mul_of_nonneg_left range parts.pos.le]
  simpa only [one_mul] using u.pays parts half ra rt margin size small left mid mid rate

end Erdos917.Profile
